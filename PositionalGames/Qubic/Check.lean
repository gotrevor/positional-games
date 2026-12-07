import PositionalGames.Qubic.Bits
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# The strategic-certificate checker

Implements the replay rule of `docs/strategic-format.md`.  A certificate is a dictionary from
canonical X-to-move positions to X's move.  `checkCert txt x0 o0`:

1. parses the dictionary (untrusted);
2. replays it from the root `(x0, o0)` by the replay rule (`explore`, untrusted), collecting every
   canonical X-to-move position reached that is not an immediate X win: the closure `K`, each entry
   with a *hint* - a VCF line (`vcfSearch`, a memoized search as in `search/qubic/src/search.rs`) or X's move
   (the forced block, else the dictionary's);
3. checks every `K` entry against its hint with `localOK` (trusted, proved sound in
   `PositionalGames.Qubic.Sound`): the VCF line really is a continuous-threat win (`vcfOK`), or X's move leaves O no
   line-completing reply and every O reply is either an immediate X win or maps under a symmetry
   onto a `K` entry with fewer empty cells.

Everything marked *untrusted* only affects which certificates are accepted, never soundness: its
output is re-checked (a symmetry by recomputing the image, a move by checking the cell is empty, a
`K` index by comparing the entry, a VCF line move by move).
-/
namespace PositionalGames.Qubic

abbrev Key := BB × BB

/-! ## Lines as bitboards -/

structure LineT where
  cells : List Cell
  mask : BB
  bits : List BB

def mkLine (L : List Cell) : LineT := ⟨L, maskOf L, L.map bit⟩

def lineTab : List LineT := lines.map mkLine

/-- Does `b` contain a whole line? -/
def hasLine (b : BB) : Bool := lineTab.any fun l => (b &&& l.mask) == l.mask

/-- The one cell of line `l` missing from `b` (as a bitboard), or `0` if not exactly one is
missing. -/
@[inline] def lineThreat (l : LineT) (b : BB) : BB :=
  let r := l.mask &&& ~~~b
  if l.bits.any (· == r) then r else 0

/-- The cells `c ∉ b` such that `b + c` contains a line.  (Occupied cells included: the caller
masks with the empty cells, which gives Rust's `threats`.) -/
def threatsRaw (b : BB) : BB := lineTab.foldl (fun acc l => acc ||| lineThreat l b) 0

/-! ## Untrusted bit helpers -/

/-- Population count (untrusted; used for branching and the termination measure, which is
re-checked). -/
@[inline] def popcount (b : UInt64) : Nat :=
  let m1 : UInt64 := 0x5555555555555555
  let m2 : UInt64 := 0x3333333333333333
  let m4 : UInt64 := 0x0f0f0f0f0f0f0f0f
  let h1 : UInt64 := 0x0101010101010101
  let b : UInt64 := b - ((b >>> (1 : UInt64)) &&& m1)
  let b : UInt64 := (b &&& m2) + ((b >>> (2 : UInt64)) &&& m2)
  let b : UInt64 := (b + (b >>> (4 : UInt64))) &&& m4
  ((b * h1) >>> (56 : UInt64)).toNat

/-- Count of trailing zeros of a nonzero word (untrusted). -/
@[inline] def ctz (b : UInt64) : Nat := Id.run do
  let mut b := b
  let mut n := 0
  if b &&& 0xffffffff == 0 then n := n + 32; b := b >>> 32
  if b &&& 0xffff == 0 then n := n + 16; b := b >>> 16
  if b &&& 0xff == 0 then n := n + 8; b := b >>> 8
  if b &&& 0xf == 0 then n := n + 4; b := b >>> 4
  if b &&& 0x3 == 0 then n := n + 2; b := b >>> 2
  if b &&& 0x1 == 0 then n := n + 1
  return n

/-- Some member of `b`, if `b ≠ 0` (the guess is checked). -/
@[inline] def pick (b : BB) : Option Cell :=
  if b == 0 then none else
    let k : Cell := ⟨ctz b % 64, Nat.mod_lt _ (by decide)⟩
    if has b k then some k else none

/-- Cells that give `a` a new threat: empty cells of lines with 2 of `a` and none of `d`
(untrusted: VCF candidates). -/
def makers (a d : BB) : BB :=
  lineTab.foldl (fun acc l =>
    if (l.mask &&& d) == 0 && popcount (l.mask &&& a) == 2 then acc ||| (l.mask &&& ~~~a) else acc)
    0

/-! ## VCF -/

/-- `vcfOK w a d`: the attacker `a`, to move against `d`, wins by the continuous-threat line `w`
(the attacker's moves; each defender reply is forced).  `[]`: the attacker completes a line now.
`m :: w`: `m` is empty, blocks every defender threat, and leaves the attacker threats `T`; if `T` has
two cells the attacker wins next move, else the defender must take the one cell `t` and `w` wins
from there. -/
def vcfOK : List Cell → BB → BB → Bool
  | [], a, d => (threatsRaw a &&& ~~~(a ||| d)) != 0
  | m :: w, a, d =>
    let e := ~~~(a ||| d)
    let D := threatsRaw d &&& e
    has e m && (D &&& ~~~bit m) == 0 &&
      (let a' := a ||| bit m
       let T := threatsRaw a' &&& (e &&& ~~~bit m)
       match pick T with
       | none => false
       | some t => (T &&& ~~~bit t) != 0 || vcfOK w a' (d ||| bit t))

@[inline] def cellOf (n : Nat) : Cell := ⟨n % 64, Nat.mod_lt _ (by decide)⟩

/-- The VCF search of `Solver::vcf_move` (untrusted): a winning line for `a` (to move) against `d`,
if one exists.  `fail` memoizes positions with none. -/
partial def vcfSearch (a d : BB) (fail : Std.HashSet Key) :
    Option (List Cell) × Std.HashSet Key := Id.run do
  let e := ~~~(a ||| d)
  if (threatsRaw a &&& e) != 0 then return (some [], fail)
  if fail.contains (a, d) then return (none, fail)
  let D := threatsRaw d &&& e
  if (D &&& (D - 1)) != 0 then return (none, fail.insert (a, d))
  let mut cands := if D != 0 then D else makers a d
  let mut fail := fail
  while cands != 0 do
    let m := cellOf (ctz cands)
    cands := cands &&& (cands - 1)
    let a2 := a ||| bit m
    let t := threatsRaw a2 &&& (e &&& ~~~bit m)
    if t == 0 then continue
    if (t &&& (t - 1)) != 0 then return (some [m], fail)
    let (r, f') := vcfSearch a2 (d ||| t) fail
    fail := f'
    if let some w := r then return (some (m :: w), fail)
  return (none, fail.insert (a, d))

/-! ## Symmetries -/

/-- A cell permutation, as the table of images. -/
abbrev Perm := Array Cell

def Perm.app (p : Perm) (c : Cell) : Cell := p.getD c.val c

def coords (c : Cell) : Nat × Nat × Nat := (c.val % 4, c.val / 4 % 4, c.val / 16)

def Perm.ofFn (f : Nat × Nat × Nat → Nat × Nat × Nat) : Perm :=
  Array.ofFn fun c : Fin 64 => let (x, y, z) := f (coords c); cellAt x y z

def Perm.comp (p q : Perm) : Perm := Array.ofFn fun c : Fin 64 => p.app (q.app c)

def Perm.inv (p : Perm) : Perm :=
  Array.ofFn fun d : Fin 64 => (allCells.find? (fun c => p.app c == d)).getD d

/-- `io = (0 1)(2 3)` ("inside-out") and `ie = (1 2)` ("internal exchange"). -/
def io (i : Nat) : Nat := [1, 0, 3, 2].getD i i
def ie (i : Nat) : Nat := [0, 2, 1, 3].getD i i

/-- Generators: axis swap, axis rotation, a reflection, and the two uniform coordinate maps. -/
def gens : List Perm :=
  [Perm.ofFn (fun (x, y, z) => (y, x, z)), Perm.ofFn (fun (x, y, z) => (y, z, x)),
   Perm.ofFn (fun (x, y, z) => (3 - x, y, z)), Perm.ofFn (fun (x, y, z) => (io x, io y, io z)),
   Perm.ofFn (fun (x, y, z) => (ie x, ie y, ie z))]

def idPerm : Perm := Perm.ofFn id

/-- The group generated by `gens`, by closure (breadth first, identity first).  Irreducible: proofs
never evaluate it (`native_decide` does). -/
@[irreducible] def group : Array Perm := Id.run do
  let mut out : Array Perm := #[idPerm]
  let mut i := 0
  for _ in [0:1000] do
    if h : i < out.size then
      let p := out[i]
      for g in gens do
        let q := g.comp p
        if !out.contains q then out := out.push q
      i := i + 1
  return out

/-- `f` maps every line onto (a superset of) a line. -/
def mapsLines (f : Cell → Cell) : Bool :=
  lines.all fun L => lines.any fun L' => L'.all fun c => (L.map f).contains c

/-- `p` is a permutation of the cells (with inverse `p.inv`) preserving the lines both ways. -/
def permOK (p : Perm) : Bool :=
  let q := p.inv
  allCells.all (fun c => q.app (p.app c) == c && p.app (q.app c) == c) &&
    mapsLines p.app && mapsLines q.app

/-- The image of a bitboard under `p` (trusted; cell by cell). -/
def apSlow (p : Perm) (b : BB) : BB :=
  allCells.foldl (fun acc c => acc ||| (if has b c then bit (p.app c) else 0)) 0

/-! ## Canonical forms (untrusted: byte tables, as in `search/qubic/src/sym.rs`) -/

/-- `tabs[2048 g + 256 k + v]` = image under `group[g]` of byte `v` at byte position `k`. -/
@[irreducible] def mkTabs : Array UInt64 := Id.run do
  let mut t : Array UInt64 := Array.mkEmpty (group.size * 2048)
  for p in group do
    for k in [0:8] do
      for v in [0:256] do
        t := t.push (apSlow p ((UInt64.ofNat v) <<< (UInt64.ofNat (8 * k))))
  return t

@[inline] def img (t : Array UInt64) (g : Nat) (b : UInt64) : UInt64 := Id.run do
  let mut r : UInt64 := 0
  let base := 2048 * g
  for k in [0:8] do
    r := r ||| t[base + 256 * k + ((b >>> (UInt64.ofNat (8 * k))) &&& 255).toNat]!
  return r

/-- Index of a group element taking `(x, o)` to its canonical form: the lexicographic minimum of
`(x, o)` over the group. -/
def canonIdx (t : Array UInt64) (x o : BB) : Nat := Id.run do
  let mut bx := x
  let mut bo := o
  let mut bg := 0
  for g in [0:group.size] do
    let ix := img t g x
    if ix ≤ bx then
      let io := img t g o
      if ix < bx || io < bo then
        bx := ix; bo := io; bg := g
  return bg

def canon (t : Array UInt64) (x o : BB) : BB × BB :=
  let g := canonIdx t x o
  (img t g x, img t g o)

/-! ## The local check -/

/-- How a `K` entry is won: by a VCF line, or by X's move. -/
inductive Hint where
  | vcf (w : List Cell)
  | move (m : Cell)
deriving Inhabited

structure Ctx where
  G : Array Perm
  K : Array (Key × Hint)
  idx : Std.HashMap Key Nat
  tabs : Array UInt64

/-- Termination measure: empty cells (computed by the untrusted `popcount`; the checker only
compares it). -/
@[inline] def measure (x o : BB) : Nat := 64 - popcount (x ||| o)

/-- The symmetry `cx.G[g]` maps `(x, o)` onto a `K` entry whose measure is below `n`. -/
def inKAt (cx : Ctx) (n g : Nat) (x o : BB) : Bool :=
  match cx.G[g]? with
  | none => false
  | some p =>
    let k := (apSlow p x, apSlow p o)
    match cx.idx.get? k with
    | none => false
    | some i => (cx.K[i]?.map (·.1)) == some k && decide (measure k.1 k.2 < n)

/-- X to move at `(x, o)`: the canonicalizing symmetry (untrusted) maps it onto a `K` entry whose
measure is below `n`. -/
def inK (cx : Ctx) (n : Nat) (x o : BB) : Bool := inKAt cx n (canonIdx cx.tabs x o) x o

/-- The check at the X-to-move position `(x, o)` with hint `h`. -/
def localOK (cx : Ctx) (x o : BB) (h : Hint) : Bool :=
  !hasLine o &&
  match h with
  | .vcf w => vcfOK w x o
  | .move m =>
    let e := ~~~(x ||| o)
    let x' := x ||| bit m
    let e' := e &&& ~~~bit m
    let T := threatsRaw x' &&& e'
    has e m && e' != 0 && (threatsRaw o &&& e') == 0 &&
      allCells.all fun c =>
        !has e' c || (T &&& ~~~bit c) != 0 || inK cx (measure x o) x' (o ||| bit c)

/-! ## Replay (untrusted) -/

/-- X's move by the replay rule: the forced block if O threatens exactly one cell, else the
dictionary's move. -/
def chooseMove (dict : Std.HashMap Key Cell) (x o e : BB) : Option Cell :=
  let D := threatsRaw o &&& e
  if D != 0 && (D &&& (D - 1)) == 0 then some (cellOf (ctz D)) else dict.get? (x, o)

/-- The replay rule from the root: the closure `K` of canonical X-to-move positions reached (not
counting immediate X wins after O's move), each with its hint.  `none` if some position has no
move. -/
def explore (tabs : Array UInt64) (dict : Std.HashMap Key Cell) (x0 o0 : BB) :
    Option (Array (Key × Hint)) := Id.run do
  let mut stack : Array Key := #[canon tabs x0 o0]
  let mut seen : Std.HashSet Key := {}
  let mut fail : Std.HashSet Key := {}
  let mut out : Array (Key × Hint) := #[]
  while true do
    match stack.back? with
    | none => break
    | some (x, o) =>
      stack := stack.pop
      if seen.contains (x, o) then continue
      seen := seen.insert (x, o)
      let (r, f') := vcfSearch x o fail
      fail := f'
      if let some w := r then
        out := out.push ((x, o), .vcf w)
        continue
      let e := ~~~(x ||| o)
      match chooseMove dict x o e with
      | none => return none
      | some m =>
        out := out.push ((x, o), .move m)
        let x' := x ||| bit m
        let e' := e &&& ~~~bit m
        let T := threatsRaw x' &&& e'
        for c in allCells do
          if has e' c && (T &&& ~~~bit c) == 0 then
            stack := stack.push (canon tabs x' (o ||| bit c))
  return some out

/-! ## Parsing (untrusted) -/

def hexVal (c : Char) : UInt64 :=
  if '0' ≤ c ∧ c ≤ '9' then (c.toNat - '0'.toNat).toUInt64
  else if 'a' ≤ c ∧ c ≤ 'f' then (c.toNat - 'a'.toNat + 10).toUInt64
  else if 'A' ≤ c ∧ c ≤ 'F' then (c.toNat - 'A'.toNat + 10).toUInt64
  else 0

def parseHex (s : String) : UInt64 := s.foldl (fun acc c => (acc <<< 4) ||| hexVal c) 0

/-- One `x_hex o_hex move` entry per line. -/
def parseDict (txt : String) : Std.HashMap Key Cell := Id.run do
  let mut m : Std.HashMap Key Cell := {}
  for line in txt.splitOn "\n" do
    match (line.splitOn " ").filter (· ≠ "") with
    | [xs, os, ms] =>
      let n := ms.toNat!
      if h : n < 64 then
        m := m.insert (parseHex xs, parseHex os) ⟨n, h⟩
    | _ => pure ()
  return m

/-! ## The checker -/

def mkCtx (G : Array Perm) (tabs : Array UInt64) (K : Array (Key × Hint)) : Ctx :=
  { G, K, tabs, idx := K.foldl (init := ({} : Std.HashMap Key Nat))
      fun (m : Std.HashMap Key Nat) k => m.insert k.1 m.size }

/-- Every `K` entry passes the local check, and the root maps onto a `K` entry. -/
def Ctx.ok (cx : Ctx) (x0 o0 : BB) : Bool :=
  cx.K.all (fun k => localOK cx k.1.1 k.1.2 k.2) && inK cx 65 x0 o0

/-- The checker with symmetry group `G` and canonicalization tables `tabs` as parameters (so the
soundness proof is generic in them). -/
def checkWith (G : Array Perm) (tabs : Array UInt64) (txt : String) (x0 o0 : BB) : Bool :=
  match explore tabs (parseDict txt) x0 o0 with
  | none => false
  | some K => (mkCtx G tabs K).ok x0 o0

/-- **The checker**: the certificate text `txt` proves X (to move) wins from `(x0, o0)`. -/
def checkCert (txt : String) (x0 o0 : BB) : Bool := checkWith group mkTabs txt x0 o0

/-- Statistics for a certificate: `(dictionary entries, |K|)`, or `none` if the replay fails. -/
def certStats (txt : String) (x0 o0 : BB) : Nat × Option Nat :=
  let dict := parseDict txt
  (dict.size, (explore mkTabs dict x0 o0).map (·.size))

end PositionalGames.Qubic
