/-!
# Qubic: 4 × 4 × 4 tic-tac-toe

The rules, stated without reference to any checker.

* A **cell** is a point `(x, y, z)` with coordinates in `{0, 1, 2, 3}`, numbered
  `16 z + 4 y + x` (Patashnik's numbering), so a cell is a `Fin 64`.
* A **line** is four cells `(x_k, y_k, z_k)`, `k = 0, 1, 2, 3`, where each coordinate is either
  constant, ascending (`k`) or descending (`3 - k`), and not all three are constant.  A line and its
  reversal are the same line; there are 76 lines (`lines_length`).
* X moves first; the players alternately claim an empty cell.  The first player to own all four
  cells of a line wins.  A full board with no completed line is a draw.

`XWins p`: X is to move at `p` and can force a win.  `OLoses p`: O is to move at `p` and X can
force a win.  No Mathlib: everything is `List`/`Fin`/`Bool`.
-/
namespace PositionalGames.Qubic

/-- A cell of the board, numbered `16 z + 4 y + x`. -/
abbrev Cell := Fin 64

/-- The cell with coordinates `(x, y, z)` (each in `0 … 3`). -/
def cellAt (x y z : Nat) : Cell := ⟨(16 * z + 4 * y + x) % 64, Nat.mod_lt _ (by decide)⟩

/-- How one coordinate moves along a line: constant `k`, ascending, or descending. -/
inductive Dir where
  | const (k : Fin 4)
  | up
  | down
deriving DecidableEq, Repr

/-- The value of a coordinate at step `i` of a line. -/
def Dir.at : Dir → Fin 4 → Nat
  | .const k, _ => k
  | .up, i => i
  | .down, i => 3 - i.val

def Dir.isConst : Dir → Bool
  | .const _ => true
  | _ => false

def dirs : List Dir := [.const 0, .const 1, .const 2, .const 3, .up, .down]

/-- A line pattern is *normal* if not all coordinates are constant and the first non-constant one
ascends.  Each line has exactly two patterns (it and its reversal), one of them normal. -/
def normal : Dir × Dir × Dir → Bool
  | (a, b, c) => match [a, b, c].find? (fun d => !d.isConst) with
    | some .up => true
    | _ => false

/-- The four cells of the line with pattern `(a, b, c)`, in order. -/
def lineOf : Dir × Dir × Dir → List Cell
  | (a, b, c) => [0, 1, 2, 3].map fun (i : Fin 4) => cellAt (a.at i) (b.at i) (c.at i)

/-- The winning lines. -/
def lines : List (List Cell) :=
  ((dirs.flatMap fun a => dirs.flatMap fun b => dirs.map fun c => (a, b, c)).filter normal).map
    lineOf

/-- There are 76 lines: 48 rows/columns/pillars, 24 plane diagonals, 4 space diagonals. -/
theorem lines_length : lines.length = 76 := by decide

/-- Every line has four distinct cells. -/
theorem lines_four_cells : lines.all (fun L => L.length == 4 && L.Nodup) = true := by decide

/-- No line is listed twice (as a set of cells). -/
theorem lines_distinct : lines.Pairwise (fun L L' => !L'.all (L.contains ·)) := by decide

/-! ## Positions and the win predicate -/

/-- A position: the cells X owns and the cells O owns. -/
structure Pos where
  X : Cell → Bool
  O : Cell → Bool

/-- The empty board. -/
def start : Pos := ⟨fun _ => false, fun _ => false⟩

/-- Cell `c` is empty at `p`. -/
def Pos.Empty (p : Pos) (c : Cell) : Prop := p.X c = false ∧ p.O c = false

/-- The set `S` of cells contains a whole line. -/
def HasLine (S : Cell → Bool) : Prop := ∃ L ∈ lines, ∀ c ∈ L, S c = true

/-- `S` with cell `m` added. -/
def add (S : Cell → Bool) (m : Cell) : Cell → Bool := fun c => decide (c = m) || S c

/-- X claims cell `m`. -/
def Pos.playX (p : Pos) (m : Cell) : Pos := { p with X := add p.X m }

/-- O claims cell `c`. -/
def Pos.playO (p : Pos) (c : Cell) : Pos := { p with O := add p.O c }

/-- `XWins p`: X is to move at `p` and can force a win.  Either X completes a line now (`win`),
or X moves to `m` (`move`) so that O, now to move, has an empty cell to play, no O move completes
an O line, and after every O move X again wins. -/
inductive XWins : Pos → Prop
  | win (p : Pos) (m : Cell) (hm : p.Empty m) (hl : HasLine (p.playX m).X) : XWins p
  | move (p : Pos) (m : Cell) (hm : p.Empty m)
      (hfree : ∃ c, (p.playX m).Empty c)
      (hsafe : ∀ c, (p.playX m).Empty c → ¬ HasLine ((p.playX m).playO c).O)
      (hwin : ∀ c, (p.playX m).Empty c → XWins ((p.playX m).playO c)) : XWins p

/-- `OLoses p`: O is to move at `p` and X wins: O has an empty cell to play, no O move completes
an O line, and after every O move X wins. -/
def OLoses (p : Pos) : Prop :=
  (∃ c, p.Empty c) ∧ (∀ c, p.Empty c → ¬ HasLine (p.playO c).O) ∧
    ∀ c, p.Empty c → XWins (p.playO c)

theorem XWins.of_oLoses {p : Pos} {m : Cell} (hm : p.Empty m) (h : OLoses (p.playX m)) :
    XWins p :=
  XWins.move p m hm h.1 h.2.1 h.2.2

/-! ## Sanity anchors -/

/-- Number of lines through a cell. -/
def degree (c : Cell) : Nat := (lines.filter (·.contains c)).length

/-- Cell 0 (a corner) lies on 7 lines; cell 1 (on an edge) on 4. -/
theorem degree_0 : degree 0 = 7 := by decide
theorem degree_1 : degree 1 = 4 := by decide

/-- 16 cells lie on 7 lines (corners and the inner 2 × 2 × 2 core), 48 on 4. -/
theorem degrees :
    ((List.finRange 64).filter (degree · == 7)).length = 16 ∧
    ((List.finRange 64).filter (degree · == 4)).length = 48 := by decide

end PositionalGames.Qubic
