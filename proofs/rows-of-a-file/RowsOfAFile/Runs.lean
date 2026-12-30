import RowsOfAFile.Bytes

/-!
# Pieces and runs

How the rows of a table are cut into pieces and put into runs (`pieces` and `Front::piece` of `write.rs`), and how a row is found again (`Rows::runs`, `new`, `at` and `first_of` of `read.rs`).
-/

namespace RowsOfAFile

open Out

/-- `a.div_ceil(b)`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

theorem ceilDiv_lt {a b k : Nat} (hb : 0 < b) : k < ceilDiv a b ↔ k * b < a := by
  unfold ceilDiv
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hb, Nat.add_mul]
  omega

theorem ceilDiv_pos {a b : Nat} (hb : 0 < b) (ha : 0 < a) : 0 < ceilDiv a b := (ceilDiv_lt hb).mpr (by omega)

/-! ## As they're written -/

/-- A piece as the writer has it: its table, its group, its rows from `first` to `last` (which isn't one of them), and how many it has at most, as a power of two. -/
structure Piece where
  table : Nat
  group : Nat
  first : Nat
  last : Nat
  shift : Nat
deriving Repr, DecidableEq

/-- A run as the front says it: `RunRow`. -/
structure RunRow where
  row : Nat
  piece : Nat
  shift : Nat
  group : Nat
deriving Repr, DecidableEq

/-- `pieces`: the rows from `first` to `last` in one piece, or in halves where that would be too long: `long` says of the rows from one to another whether they've more than `MOST_UNPACKED` bytes. -/
def halves (long : Nat → Nat → Bool) (table group : Nat) : (shift first last : Nat) → List Piece
  | 0, first, last => [⟨table, group, first, last, 0⟩]
  | s + 1, first, last =>
    if long first last then
      halves long table group s first (min last (first + 2 ^ s)) ++ if first + 2 ^ s < last then halves long table group s (first + 2 ^ s) last else []
    else [⟨table, group, first, last, s + 1⟩]

/-- What `of_rows` makes of one entry of `runs`: `(from..to).step_by(1 << shift)`, and of each block its pieces. -/
def blocks (long : Nat → Nat → Bool) (table group shift first last : Nat) : List Piece :=
  if first < last then halves long table group shift first (min last (first + 2 ^ shift)) ++ blocks long table group shift (first + 2 ^ shift) last else []
termination_by last - first
decreasing_by have := Nat.two_pow_pos shift; omega

/-- The runs of one table, and how many pieces there are so far. -/
def newRun (count : Nat) (p : Piece) : RunRow := ⟨p.first, count, p.shift, p.group⟩

/-- `goes_on` in `Front::piece`. -/
def goesOn (count : Nat) (run : RunRow) (p : Piece) : Bool := run.shift = p.shift ∧ run.group = p.group ∧ run.row + (count - run.piece) * 2 ^ p.shift = p.first

/-- What `Front::piece` does to the runs of the piece's own table. -/
def addPiece (count : Nat) (runs : List RunRow) (p : Piece) : List RunRow := match runs.getLast? with
  | some run => if goesOn count run p then runs else runs ++ [newRun count p]
  | none => runs ++ [newRun count p]

/-- `Front::piece`, piece by piece, from the `count`-th on: what comes of the runs of the table `t`. -/
def runsOf (t : Nat) : (count : Nat) → (runs : List RunRow) → List Piece → List RunRow
  | _, runs, [] => runs
  | count, runs, p :: ps => runsOf t (count + 1) (if p.table = t then addPiece count runs p else runs) ps

/-- `end` in `Front::bytes`. -/
def endRun (rows : Nat) (last : RunRow) : RunRow := ⟨rows, last.piece + ceilDiv (rows - last.row) (2 ^ last.shift), 0, 0⟩

/-- The array `Runs` of the table `t`, which has so many rows: none where it has no pieces. -/
def putRuns (t rows : Nat) (all : List Piece) : List RunRow := match (runsOf t 0 [] all).getLast? with
  | some last => runsOf t 0 [] all ++ [endRun rows last]
  | none => []

/-! ## As they're read -/

/-- `Run`. -/
structure Run where
  row : Nat
  piece : Nat
  shift : Nat
  before : Nat
deriving Repr, DecidableEq

/-- The loop in `Rows::runs`, where the file has so many pieces; `isFirst` is `i == 0`. -/
def runsLoop (pieces : Nat) : (isFirst : Bool) → (before : Nat) → List RunRow → Out (List Run)
  | _, _, [] => ok []
  | _, before, [r] => ok [⟨r.row, r.piece, r.shift, before⟩]
  | isFirst, before, r :: next :: l =>
    if r.row < next.row ∧ r.shift < 32 ∧ (isFirst = true → r.row = 0) then
      let its := ceilDiv (next.row - r.row) (2 ^ r.shift)
      if r.piece + its > pieces ∨ (l = [] ∧ r.piece + its ≠ next.piece) then no else
      if before + its < 2 ^ 32 ∧ before + its ≤ pieces then do
        let l ← runsLoop pieces false (before + its) (next :: l)
        ok (⟨r.row, r.piece, r.shift, before⟩ :: l)
      else no
    else no

/-- `l[i]`. -/
def idx {α : Type} (l : List α) (i : Nat) : Out α := match l[i]? with
  | some a => ok a
  | none => panics

theorem idx_is {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : idx l i = ok a := by rw [idx, h]

/-- `Rows`. -/
structure Rows where
  n : Nat
  runs : List Run
  near : List Nat
  by_ : Nat

/-- How many pieces a table has: `Rows::pieces`. -/
def Rows.pieces (t : Rows) : Nat := match t.runs.getLast? with
  | some r => r.before
  | none => 0

/-- `while runs[at + 1].row <= row { at += 1 }`. -/
def skip (runs : List Run) (row at_ : Nat) : Out Nat :=
  match h : runs[at_ + 1]? with
  | none => panics
  | some r => if r.row ≤ row then skip runs row (at_ + 1) else ok at_
termination_by runs.length - at_
decreasing_by have := (List.getElem?_eq_some_iff.mp h).1; omega

/-- The loop that fills `near`: `k` marks more, from the `mark`-th on. -/
def nearLoop (runs : List Run) (by_ : Nat) : (k mark at_ : Nat) → Out (List Nat)
  | 0, _, _ => ok []
  | k + 1, mark, at_ => do
    let at_ ← skip runs (mark * 2 ^ by_) at_
    let l ← nearLoop runs by_ k (mark + 1) at_
    ok (at_ :: l)

/-- The check of a run's pieces in `Rows::new`: `n` of them, from the `k`-th on; `sizes` are all pieces' lengths unpacked. (`MOST_UNPACKED` is 2^16.) -/
def sizesLoop (sizes : List Nat) (run : Run) (rows : Nat) : (n k : Nat) → Out Unit
  | 0, _ => ok ()
  | n + 1, k => do
    let unpacked ← idx sizes (run.piece + k)
    if k * 2 ^ run.shift > rows then panics else
    if unpacked < min (rows - k * 2 ^ run.shift) (2 ^ run.shift) ∨ (run.shift > 0 ∧ unpacked > 2 ^ 16) then no else
    sizesLoop sizes run rows n (k + 1)

/-- The check of all runs. -/
def runsSizes (sizes : List Nat) : List Run → Out Unit
  | r :: next :: l => do
    let _ ← sizesLoop sizes r (next.row - r.row) (next.before - r.before) 0
    runsSizes sizes (next :: l)
  | _ => ok ()

/-- `u32::BITS - n.leading_zeros()`, for a number of 32 bits. -/
def bitsOf : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + bitsOf ((n + 1) / 2)

/-- `Rows::new`. (`MARKED` is 12.) How many marks there are says nothing of what's found, only of how fast. -/
def newRows (sizes : List Nat) (runs : List Run) : Out Rows := match runs.getLast? with
  | none => ok ⟨0, [], [], 0⟩
  | some last => do
    let _ ← runsSizes sizes runs
    let n := if runs.length = 1 then 0 else last.row
    let by_ := bitsOf n - min 12 (bitsOf runs.length + 1)
    let near ← nearLoop runs by_ (ceilDiv n (2 ^ by_)) 0 0
    ok ⟨n, runs, near, by_⟩

/-- `At`. -/
structure At where
  piece : Nat
  ordinal : Nat
  first : Nat
  rows : Nat
  place : Nat
deriving Repr, DecidableEq

/-- `for _ in 0..4 { if self.runs[i + 1].row > row { break; } i += 1; }`, so many more times. -/
def someSteps (runs : List Run) (row : Nat) : (n i : Nat) → Out Nat
  | 0, i => ok i
  | n + 1, i => do
    let next ← idx runs (i + 1)
    if next.row > row then ok i else someSteps runs row n (i + 1)

/-- `self.runs[i..end].partition_point(|run| run.row <= row) - 1`, behind `i`: how many hold before the first one that doesn't. -/
def halved (t : Rows) (row mark i : Nat) : Out Nat :=
  let end_ := match t.near[mark + 1]? with
    | some next => next + 1
    | none => t.runs.length
  if i ≤ end_ ∧ end_ ≤ t.runs.length then
    match ((t.runs.drop i).take (end_ - i)).findIdx fun r => !decide (r.row ≤ row) with
    | 0 => panics
    | k + 1 => ok (i + k)
  else panics

/-- `Rows::at`: the run that has the row. -/
def runAt (t : Rows) (row : Nat) : Out Nat := do
  let i ← idx t.near (row >>> t.by_)
  let i ← someSteps t.runs row 4 i
  let next ← idx t.runs (i + 1)
  if next.row ≤ row then halved t row (row >>> t.by_) i else ok i

/-- `Rows::at`. -/
def rowAt (t : Rows) (row : Nat) : Out At := do
  let i ← runAt t row
  let run ← idx t.runs i
  let next ← idx t.runs (i + 1)
  let k := (row - run.row) >>> run.shift
  let first := run.row + k <<< run.shift
  ok ⟨run.piece + k, run.before + k, first, min (next.row - first) (1 <<< run.shift), row - first⟩

/-- `Rows::first_of`: where the first row is of the table's `ordinal`-th piece. -/
def firstOf (t : Rows) (ordinal : Nat) : Out At :=
  match t.runs.findIdx fun r => !decide (r.before ≤ ordinal) with
  | 0 => no
  | i + 1 => do
    let run ← idx t.runs i
    let _ ← of t.runs[i + 1]?
    let row := run.row + (ordinal - run.before) * 2 ^ run.shift
    if row < 2 ^ 32 ∧ row < t.n then rowAt t row else no

end RowsOfAFile
