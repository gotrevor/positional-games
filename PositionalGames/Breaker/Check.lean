import PositionalGames.Game

-- Lean 4.36 resolves `==` / list membership on `Nat` and `UInt8` through order-package
-- instances that depend on `Classical.choice`; keep the decidable-equality instances.
attribute [local instance high] instBEqOfDecidableEq instLawfulBEq

/-!
# Breaker certificate checker

A `Bool` port of `checker/check.py` `white_node` (claim "white") in
`gotrevor/snaky-15x15`, over bitmask cell sets.  Its symmetry guard is deliberately stricter than the
Python original: it fixes the full position rather than only its normalization; both released
certificates pass this guard.  It reads a certificate from the compact ASCII string written by
`scripts/encode.py` and is run by `native_decide` as precompiled code.

Rules it relies on (each needs a lemma in `Sound.lean`):
  R1 monotone-white : an extra White stone never hurts White.
  R2 irrelevant-cell: a Black move on a cell in no live placement needs no child.
  R3 symmetry       : a board symmetry fixing the full Black and White cell sets lets a child
                      for `g c` cover `c`.
  R4 paving         : disjoint free pairs, every live placement contains a pair => White wins.

Encoding: alphabet of 92 printable ASCII chars (33..126 without `"` and `\`); a cell is one
char, 91 means "no reply".  Node = kind (`P` = 80 / `M`) + count (2 chars, base 92) +
payload; `P`: two chars per pair; `M`: per entry Black move, White reply, child (4 chars).
-/
namespace PositionalGames.Breaker

def alpha (c : UInt8) : Nat :=
  let x := c.toNat
  let y := x - 33
  let y := if x > 34 then y - 1 else y
  if x > 92 then y - 1 else y

def rd (b : ByteArray) (i k : Nat) : Nat := Id.run do
  let mut x := 0
  for j in [0:k] do x := x * 92 + alpha (b.get! (i + j))
  return x

def nodeOffsets (b : ByteArray) : Array Nat := Id.run do
  let mut offs : Array Nat := #[]
  let mut i := 0
  for _ in [0:b.size] do
    if i ≥ b.size then break
    offs := offs.push i
    let cnt := rd b (i + 1) 2
    i := i + 3 + (if b.get! i == 80 then 2 * cnt else 6 * cnt)
  return offs

def bit (c : Nat) : Nat := 1 <<< c
def mask (l : List Nat) : Nat := l.foldl (fun m c => m ||| bit c) 0
def mem (c m : Nat) : Bool := (m >>> c) % 2 == 1

def symmetries (R C : Nat) : Array (Array Nat) := Id.run do
  let maps : List (Nat → Nat → Nat × Nat) :=
    [fun r c => (r, c), fun r c => (R - 1 - r, c), fun r c => (r, C - 1 - c),
     fun r c => (R - 1 - r, C - 1 - c)] ++
    (if R == C then [fun r c => (c, r), fun r c => (R - 1 - c, r), fun r c => (c, R - 1 - r),
                     fun r c => (R - 1 - c, R - 1 - r)] else [])
  let mut out := #[]
  for f in maps do
    let mut g := Array.replicate (R * C) 0
    for r in [0:R] do
      for c in [0:C] do
        let (r2, c2) := f r c
        g := g.set! (r * C + c) (r2 * C + c2)
    out := out.push g
  return out

def permute (g : Array Nat) (N m : Nat) : Nat :=
  (List.range N).foldl
    (fun out c => if mem c m then out ||| bit g[c]! else out) 0

/-- Whether a stored move covers `c` through a symmetry fixing the represented position. -/
def symmetryCovers (syms : Array (Array Nat)) (N B W c moves : Nat) : Bool :=
  syms.any fun g =>
    permute g N B == B && permute g N W == W && mem g[c]! moves

/-- Validate a forward/inverse pair of cell arrays and the forward array's action on every
placement mask.  This is run once when the certificate checker starts, rather than at every
move node. -/
def symmetryPairValid (pl : Array Nat) (N : Nat) (g ginv : Array Nat) : Bool :=
  g.size == N && ginv.size == N &&
    (List.range N).all (fun x =>
      g[x]! < N && ginv[x]! < N && ginv[g[x]!]! == x && g[ginv[x]!]! == x) &&
    pl.all (fun p => pl.any fun q => permute g N p == q)

/-- Every symmetry used for move coverage has a validated inverse in the same array. -/
def symmetriesValid (syms : Array (Array Nat)) (pl : Array Nat) (N : Nat) : Bool :=
  syms.all fun g => syms.any fun ginv => symmetryPairValid pl N g ginv

/-- Every cell named by a placement is a board cell.  Keeping this as a checked startup
invariant lets the soundness proof remain independent of the geometry implementation. -/
def placementsBounded (P : List (List Nat)) (N : Nat) : Bool :=
  P.all fun p => p.all fun x => x < N

structure Ctx where
  b : ByteArray
  offs : Array Nat
  N : Nat
  pl : Array Nat
  syms : Array (Array Nat)

/-- Read the `cnt` paving pairs stored at a `P` node. -/
def readPavingPairs (b : ByteArray) (off cnt : Nat) : List (Nat × Nat) :=
  (List.range cnt).map fun k =>
    (alpha (b.get! (off + 3 + 2 * k)), alpha (b.get! (off + 4 + 2 * k)))

/-- Linear-time validation of pair endpoints.  `used` records endpoints already seen. -/
def pavingPairsValidAux (free : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | used, (x, y) :: pairs =>
      x != y && mem x free && mem y free && !mem x used && !mem y used &&
        pavingPairsValidAux free (used ||| bit x ||| bit y) pairs

def pavingPairMask (p : Nat × Nat) : Nat := bit p.1 ||| bit p.2

/-- Check the paving payload of a `P` node against the live placement masks. -/
def checkPaving (free : Nat) (live : Array Nat) (pairs : List (Nat × Nat)) : Bool :=
  pavingPairsValidAux free 0 pairs &&
    let pairMasks := pairs.toArray.map pavingPairMask
    live.all fun p => pairMasks.any fun q => q &&& p == q

/-- One decoded entry of an `M` node: Black's move, White's reply (`91` means pass),
and the child node reached after those moves. -/
structure MoveEntry where
  black : Nat
  white : Nat
  child : Nat
deriving Repr

/-- Read the `cnt` move entries stored at an `M` node. -/
def readMoveEntries (b : ByteArray) (off cnt : Nat) : List MoveEntry :=
  (List.range cnt).map fun k =>
    let e := off + 3 + 6 * k
    { black := alpha (b.get! e), white := alpha (b.get! (e + 1)),
      child := rd b (e + 2) 4 }

/-- Bitmask of the Black moves explicitly represented by an `M` node. -/
def moveMask (entries : List MoveEntry) : Nat :=
  entries.foldl (fun moves e => moves ||| bit e.black) 0

/-- Linear-time validation of the moves and replies in an `M` payload.  `used` records
Black moves already represented by earlier entries. -/
def moveEntriesValidAux (free : Nat) : Nat → List MoveEntry → Bool
  | _, [] => true
  | used, e :: entries =>
      mem e.black free && !mem e.black used &&
        (e.white == 91 || (mem e.white free && e.white != e.black)) &&
        moveEntriesValidAux free (used ||| bit e.black) entries

/-- Every relevant move is explicit or is carried to an explicit move by a validated board
symmetry fixing the represented position. -/
def moveEntriesCover (syms : Array (Array Nat)) (N B W rel moves : Nat) : Bool :=
  (List.range N).all fun c =>
    !mem c rel || mem c moves || symmetryCovers syms N B W c moves

/-- Proof-facing decomposition of an `M` node into payload validation, move coverage, and
recursive child checks.  The recursive checker is supplied as `next`, keeping this helper
nonrecursive and its three obligations independently accessible to the soundness proof. -/
def checkMoveEntries (syms : Array (Array Nat)) (N free rel B W : Nat)
    (entries : List MoveEntry) (next : Nat → Nat → Nat → Bool) : Bool :=
  let moves := moveMask entries
  moveEntriesValidAux free 0 entries &&
    moveEntriesCover syms N B W rel moves &&
    entries.all fun e =>
      let W' := if e.white == 91 then W else W ||| bit e.white
      next e.child (B ||| bit e.black) W'

def checkNode (ctx : Ctx) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, i, B, W =>
    let N := ctx.N
    let full := bit N - 1
    let free := full ^^^ (B ||| W)
    let live := ctx.pl.filter (fun p => p &&& W == 0)
    if live.any (fun p => p &&& B == p) then false
    else
      let off := ctx.offs[i]!
      let b := ctx.b
      let cnt := rd b (off + 1) 2
      if b.get! off == 80 then
        checkPaving free live (readPavingPairs b off cnt)
      else
        let entries := readMoveEntries b off cnt
        let rel := live.foldl (· ||| ·) 0 &&& free
        checkMoveEntries ctx.syms N free rel B W entries (checkNode ctx fuel)

def checkCert (R C root : Nat) (B W : List Nat) (data : String) : Bool :=
  let b := data.toUTF8
  let P := Snaky.placements R C Snaky.snaky
  let ctx : Ctx := { b, offs := nodeOffsets b, N := R * C,
                     pl := (P.map mask).toArray, syms := symmetries R C }
  placementsBounded P ctx.N && symmetriesValid ctx.syms ctx.pl ctx.N &&
    checkNode ctx 200 root (mask B) (mask W)

end PositionalGames.Breaker
