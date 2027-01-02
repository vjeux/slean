import RowsOfAFile.ValuesTheorem
import RowsOfAFile.Names
import RowsOfAFile.Index
import RowsOfAFile.Decoded
import RowsOfAFile.Ordinals
import RowsOfAFile.Lz4Pack

/-!
# Whoever asks for a row of a file that was written gets it

All kinds of rows together, with how they're cut into pieces and found again: `of_rows`, `Source::piece` and `Front` of `write.rs`, `Form::row`, `whole` and `work` of `read.rs`.
-/

namespace RowsOfAFile

open Out

/-! ## The tables -/

/-- What kind of rows a table has: the `match` in `Form::work`. -/
inductive Kind where
  | names
  | texts
  | levels
  | lists
  | exprs
  | values
  | consts
  | parts
  | index (named : Bool)
deriving Repr, DecidableEq

/-- `Table`, by its number. -/
def kindOf : Nat → Kind
  | 0 => .names
  | 2 => .levels
  | 3 | 9 => .lists
  | 4 => .exprs
  | 8 => .values
  | 10 => .consts
  | 11 => .parts
  | 12 => .index false
  | 13 => .index true
  | _ => .texts

/-- How many tables there are. -/
def TABLES : Nat := 18

/-- What a file is made of: the rows of its tables. `texts` and `lists` have a list for each table of that kind; an index has pairs of a hash and a number, and `functions` are the names of the rows of `CodeIndex`. A module is its 16 numbers in the front (`module::ROW`). -/
structure Content where
  names : List Name
  texts : Nat → List Bytes
  levels : List Level
  lists : Nat → List (List Nat)
  exprs : List Expr
  values : List Value
  consts : List Const
  parts : List Part
  index : Nat → List (Nat × Nat)
  functions : List Nat
  shapes : List Shape
  modules : List (List Nat)

/-- `Source::count`. -/
def Content.count (s : Content) (t : Nat) : Nat := match kindOf t with
  | .names => s.names.length
  | .texts => (s.texts t).length
  | .levels => s.levels.length
  | .lists => (s.lists t).length
  | .exprs => s.exprs.length
  | .values => s.values.length
  | .consts => s.consts.length
  | .parts => s.parts.length
  | .index _ => (s.index t).length

/-- The rows from `a` to `b`. -/
def between {α : Type} (l : List α) (a b : Nat) : List α := (l.drop a).take (b - a)

theorem length_between {α : Type} {l : List α} {a b : Nat} (h : b ≤ l.length) : (between l a b).length = b - a := by simp [between]; omega
theorem between_at {α : Type} {l : List α} {a b i : Nat} (h : i < b - a) : (between l a b)[i]? = l[a + i]? := by rw [between, List.getElem?_take_of_lt h, List.getElem?_drop]
theorem mem_between {α : Type} {l : List α} {a b : Nat} {x : α} (h : x ∈ between l a b) : x ∈ l := List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- `Source::piece`: the bytes of the rows from `a` to `b` of the table `t`. -/
def Content.piece (s : Content) (t a b : Nat) : Bytes := match kindOf t with
  | .names => putNames a (between s.names a b)
  | .texts => putTexts (between (s.texts t) a b)
  | .levels => putColumns 3 ((between s.levels a b).mapIdx fun i l => levelNumbers (a + i) l)
  | .lists => putLists (between (s.lists t) a b)
  | .exprs => putExprs a (between s.exprs a b)
  | .values => putValues s.shapes a (between s.values a b)
  | .consts => putColumns 6 ((between s.consts a b).map constNumbers)
  | .parts => putColumns 7 ((between s.parts a b).map partNumbers)
  | .index named => putIndex (between (s.index t) a b) (if named then between s.functions a b else [])

/-! ## A file as its reader has it -/

/-- A row, as whoever asks for one gets it. -/
inductive Row where
  | name (n : Name)
  | text (b : Bytes)
  | level (l : Level)
  | list (l : List Nat)
  | expr (e : Expr)
  | value (kind tag : Nat) (scalars : Bytes) (refs : List Ref)
  | const (c : Const)
  | part (p : Part)
  | index (hash number : Nat) (function : Option Nat)
deriving Repr, DecidableEq

/-- An open file: of each table its rows (`Rows`); what each piece says, with 16 bytes behind it; and of the front what's asked for beside that. `makers` is how many of these there are. -/
structure Opened where
  tables : Nat → Rows
  bytes : Nat → Out Bytes
  begins : Nat → List Nat
  firsts : Nat → List Nat
  shapes : List Shape
  makers : Nat
  modules : List (List Nat)

/-- What there is in the room where something is worked out, before that: nobody knows. -/
structure Junk where
  byte : Nat → UInt8
  word : Nat → Nat

/-- So many bytes, and so many words. -/
def Junk.bytes (j : Junk) (n : Nat) : Bytes := (List.range n).map j.byte
def Junk.words (j : Junk) (n : Nat) : Words := ⟨n, j.word⟩

@[simp] theorem Junk.length_bytes (j : Junk) (n : Nat) : (j.bytes n).length = n := by simp [Junk.bytes]

/-- How much of all its rows' the front says that this piece has: only of the strings (1), of the lists of levels (3) and of the values (8). -/
def Opened.its (f : Opened) (t ordinal : Nat) : Out (Option Nat) := if t = 1 ∨ t = 3 ∨ t = 8 then do
    let next ← idx (f.begins t) (ordinal + 1)
    let this ← idx (f.begins t) ordinal
    ok (some (← sub next this))
  else ok none

/-- `ValueView::fields`: each reference, compared with the row that it's of. -/
def earlierAll (id : Nat) : List Ref → Out (List Ref)
  | [] => ok []
  | r :: l => do
    let r ← earlier id r
    let l ← earlierAll id l
    ok (r :: l)

/-- The row `id` of the table `t`: `Form::at`, `piece`, `work`, and what's made of that (`Form::name`, `level`, `expr`, `value`, `constant`, `parts`, `bytes_of`, `found`). `c` says which rows there are, for the numbers in expressions
(`RowCheck`). What was worked out once stays: it's the same each time, by `proofs/RoomForBytes.lean`. -/
def Opened.ask (f : Opened) (j : Junk) (c : Checks) (t id : Nat) : Out Row :=
  if id ≥ (f.tables t).n then no else do
  let a ← rowAt (f.tables t) id
  let b ← f.bytes a.piece
  match kindOf t with
  | .names => do
    let w ← nameWork b a.first a.rows (j.bytes (← nameSize b a.rows))
    ok (.name (← nameRight id (← nameAt w a.rows a.place)))
  | .texts => do
    let w ← textWork b a.rows (← f.its t a.ordinal) (j.words (a.rows + 2))
    ok (.text (← textRow b w a.place))
  | .levels => do
    let w ← columnsWork b 4 a.rows 3 (j.words (a.rows * 3))
    ok (.level (← levelAt w a.place id))
  | .lists => do
    let w ← listWork b a.rows (← f.its t a.ordinal) (j.words (listSize b a.rows))
    ok (.list (← listNumbers w a.rows a.place (a.place + 1)))
  | .exprs => do
    let w ← exprWork b a.rows (j.bytes (← exprSize b a.rows))
    ok (.expr (← exprRow b w id a.place c))
  | .values => do
    let w ← valueWork b a.rows f.shapes (← of (← f.its t a.ordinal)) (j.words (← valueSize b a.rows))
    let r ← valueRow b f.shapes w a.place
    ok (.value r.shape.kind r.shape.tag r.scalars (← earlierAll id (← refsAll b w r id)))
  | .consts => do
    let w ← columnsWork b 4 a.rows 6 (j.words (a.rows * 6))
    ok (.const (← constAt w a.place))
  | .parts => do
    let w ← columnsWork b 8 a.rows 7 (j.words (a.rows * 7))
    ok (.part (← partAt w a.place f.makers f.modules))
  | .index named => do
    let w ← indexWork b (← idx (f.firsts t) a.ordinal) a.rows named (j.words (indexSize a.rows named))
    ok (.index (← w.get (2 * a.place)) (← w.get (2 * a.place + 1)) (← if named then some <$> w.get (2 * a.rows + a.place) else ok none))

/-- The row that was written. -/
def Content.row (s : Content) (t id : Nat) : Option Row := match kindOf t with
  | .names => s.names[id]?.map .name
  | .texts => (s.texts t)[id]?.map .text
  | .levels => s.levels[id]?.map .level
  | .lists => (s.lists t)[id]?.map .list
  | .exprs => s.exprs[id]?.map .expr
  | .values => s.values[id]?.map fun v => .value v.kind v.tag v.scalars v.refs
  | .consts => s.consts[id]?.map .const
  | .parts => s.parts[id]?.map .part
  | .index named => (s.index t)[id]?.map fun r => .index r.1 r.2 (if named then s.functions[id]? else none)

end RowsOfAFile
