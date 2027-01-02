import RowsOfAFile.Whole
import RowsOfAFile.OfLean
import Std.Data.HashMap

/-!
# Is this what slean writes and reads?

`lake exe tie LIST`: each line of the file LIST begins with the path of a file that slean wrote. The model of `RowsOfAFile` opens it and reads each row of each table, then writes a file of these rows: that has to be the same one, byte for byte. So what's proved of the model is about the bytes that slean writes, with both ways to pack.

Where the line goes on, ` = NAME LEVEL PATH LEVEL PATH …`, it says which module that is and of which official files the file was made, in the order in which it has them. Then the model of `walk.rs` and `own.rs` goes through the objects of these: it has to come to the rows of slean's file, each table's in the same order, and to the same constants, heads and
numbers of the module.

BLAKE3 isn't here (nothing that's proved goes by what it is): what the file says of its own parts stands for it, and only for these.
-/

open RowsOfAFile

def done! {α : Type} (what : String) : Out α → IO α
  | .ok a => return a
  | .no => throw (.userError s!"{what}: an error")
  | .panics => throw (.userError s!"{what}: a panic")

/-- The modules' rows: the 16 numbers, and the 32 bytes behind them. -/
def modulesOf (b : Bytes) : Out (List (List Nat × Bytes)) := rowsOf 96 (fun x => do .ok (← moduleRow x, x.drop 64)) b

/-- The makers' texts. -/
def makersOf : (n : Nat) → Bytes → List (Bytes × Bytes)
  | 0, _ => []
  | n + 1, b =>
    let x := le (b.take 4)
    let y := le ((b.drop (4 + x)).take 4)
    ((b.drop 4).take x, (b.drop (8 + x)).take y) :: makersOf n (b.drop (8 + x + y))

def Junk.none : Junk := ⟨fun _ => 0xA5, fun _ => 0xA5A5A5A5⟩
def Checks.all : Checks := ⟨fun _ => true, fun _ => true, fun _ => true, fun _ => true, fun _ => true, fun _ => true, fun _ => true⟩

/-- The rows of a piece, each as `Opened.ask` makes it, with what's worked out of the piece done once. (Whatever this does, a wrong row makes another file.) -/
def pieceRows (f : Opened) (t ordinal : Nat) : Out (Array Row) := do
  let a ← firstOf (f.tables t) ordinal
  let b ← f.bytes a.piece
  let j := Junk.none
  let each : (Nat → Out Row) → Out (Array Row) := fun row => (List.range a.rows).foldl (fun all i => do
    let all ← all
    .ok (all.push (← row i))) (.ok #[])
  match kindOf t with
  | .names => do
    let w ← nameWork b a.first a.rows (j.bytes (← nameSize b a.rows))
    each fun i => do .ok (.name (← nameRight (a.first + i) (← nameAt w a.rows i)))
  | .texts => do
    let w ← textWork b a.rows (← f.its t a.ordinal) (j.words (a.rows + 2))
    each fun i => do .ok (.text (← textRow b w i))
  | .levels => do
    let w ← columnsWork b 4 a.rows 3 (j.words (a.rows * 3))
    each fun i => do .ok (.level (← levelAt w i (a.first + i)))
  | .lists => do
    let w ← listWork b a.rows (← f.its t a.ordinal) (j.words (listSize b a.rows))
    each fun i => do .ok (.list (← listNumbers w a.rows i (i + 1)))
  | .exprs => do
    let w ← exprWork b a.rows (j.bytes (← exprSize b a.rows))
    each fun i => do .ok (.expr (← exprRow b w (a.first + i) i Checks.all))
  | .values => do
    let w ← valueWork b a.rows f.shapes (← Out.of (← f.its t a.ordinal)) (j.words (← valueSize b a.rows))
    each fun i => do
      let r ← valueRow b f.shapes w i
      .ok (.value r.shape.kind r.shape.tag r.scalars (← earlierAll (a.first + i) (← refsAll b w r (a.first + i))))
  | .consts => do
    let w ← columnsWork b 4 a.rows 6 (j.words (a.rows * 6))
    each fun i => do .ok (.const (← constAt w i))
  | .parts => do
    let w ← columnsWork b 8 a.rows 7 (j.words (a.rows * 7))
    each fun i => do .ok (.part (← partAt w i f.makers f.modules))
  | .index named => do
    let w ← indexWork b (← idx (f.firsts t) a.ordinal) a.rows named (j.words (indexSize a.rows named))
    each fun i => do .ok (.index (← w.get (2 * i)) (← w.get (2 * i + 1)) (← if named then some <$> w.get (2 * a.rows + i) else .ok none))

def enough! {α : Type} (what : String) : Option (Out α) → IO α
  | none => throw (.userError s!"{what}: too few rounds")
  | some x => done! what x

/-- The rows that the model makes of a module's official files against `s`, those of slean's file. -/
def tieObjects (name : String) (files : List (Nat × String)) (s : Content) : IO Bool := do
  let mut images := []
  let mut officials := []
  for (level, path) in files do
    let i := OfLean.imageOf (← IO.FS.readBinFile path)
    images := images ++ [i]
    officials := officials ++ [(⟨level, OfLean.rootOf i⟩ : Official Nat)]
  let rounds := 10 ^ 9
  let (n, room) ← enough! "its name" (nameParts (K := OfLean.beside) ((name.splitOn ".").map (·.toUTF8.toList)) 0 (Room.new _ Nat))
  let ((consts, heads), room) ← enough! "its objects" (addAll (OfLean.graph images) rounds officials [] [] room)
  let mut right := true
  let isIt := fun (what : String) (same : Bool) => do
    unless same do IO.println s!"{name}: another {what} of the objects"
    return same
  for t in List.range 10 do
    let its := (room.table t).map RawRow.row
    right := (← isIt s!"table {t}" (decide (its.length = s.count t) && (its.zipIdx.all fun (x, i) => s.row t i = some x))) && right
  right := (← isIt "constant" (decide (consts = s.consts))) && right
  right := (← isIt "head" (decide (heads.length = s.parts.length) && heads.all fun h => s.parts.any fun p =>
    decide ((p.module, p.level, p.isModule, p.imports, p.entries, p.extra) = (0, h.level, h.isModule, h.imports, h.entries, h.extra) ∧ p.last - p.first = h.last - h.first ∧ (h.first < h.last → p.first = h.first)))) && right
  let numbers := s.modules.headD []
  right := (← isIt "row of the module" (decide (s.modules = [moduleNumbers (fun i => numbers.getD i 0) heads] ∧ numbers.getD 0 0 = n))) && right
  if right then IO.println s!"{name}: {(List.range 10).map fun t => (room.table t).length} rows, {consts.length} constants, {heads.length} official files: the same of the objects"
  return right

def tie (line : String) : IO Bool := do
  let (path, objects) := match line.splitOn " = " with
    | [path, objects] => (path, objects.splitOn " ")
    | _ => (line, [])
  let all : Bytes := (← IO.FS.readBinFile path).toList
  let head := all.take 64
  let number := (head.drop 16).take 16
  let length := le ((head.drop 12).take 4)
  let front := (all.drop 64).take length
  let slots ← done! "the front" (frontNew front)
  let array := fun what table => done! s!"array {what} of {table}" (slots.array front what table)
  let rows ← done! "the pieces" (rowsOf 24 pieceRow (← array 1 0))
  let (_, end_) ← done! "the pieces" (beginsLoop 0 (64 + length) rows)
  let file := all.take end_
  let mut sums : Std.HashMap Bytes Bytes := {}
  sums := sums.insert (head.take 32 ++ front) (head.drop 32)
  for (r, c) in rows.zipIdx do
    sums := sums.insert ((file.drop (64 + length + lengthBefore rows c)).take r.length ++ zeros (padded r.length - r.length)) (r.sum ++ zeros 16)
  let sums' := sums
  let hash : Bytes → Bytes := fun x => sums'.getD x (zeros 32)
  let known ← done! "open" (openFile hash number file)
  let opened := known.opened hash file fun _ => []
  let count := fun t => (opened.tables t).n
  let mut tables : Array (List Row) := #[]
  for t in List.range TABLES do
    let mut its := #[]
    for ordinal in List.range (opened.tables t).pieces do
      its := its ++ (← done! s!"piece {ordinal} of table {t}" (pieceRows opened t ordinal))
    tables := tables.push its.toList
  let rowsOf' := fun {α : Type} (t : Nat) (f : Row → Option α) => (tables.getD t []).filterMap f
  let mods ← done! "the modules" (modulesOf (← array 3 0))
  let s : Content := {
    names := rowsOf' 0 fun | .name n => some n | _ => none
    texts := fun t => rowsOf' t fun | .text b => some b | _ => none
    levels := rowsOf' 2 fun | .level l => some l | _ => none
    lists := fun t => rowsOf' t fun | .list l => some l | _ => none
    exprs := rowsOf' 4 fun | .expr e => some e | _ => none
    values := rowsOf' 8 fun | .value kind tag scalars refs => some ⟨kind, tag, refs, scalars⟩ | _ => none
    consts := rowsOf' 10 fun | .const c => some c | _ => none
    parts := rowsOf' 11 fun | .part p => some p | _ => none
    index := fun t => rowsOf' t fun | .index h n _ => some (h, n) | _ => none
    functions := rowsOf' 13 fun | .index _ _ f => f | _ => none
    shapes := known.shapes
    modules := mods.map (·.1) }
  let isLibrary := all.getD 8 0 = 1
  -- the groups' ends: where the runs of a later one begin
  let mut runs : Array (List RunRow) := #[]
  for t in List.range TABLES do
    runs := runs.push (← done! s!"the runs of {t}" (rowsOf 12 runRow (← array 0 t))).dropLast
  let runs' := runs
  let ends := (if isLibrary then [0, 1, 2, 3, 4, 5, 6, 7] else [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 255]).map fun g => Ending.mk g fun t =>
    if t < 10 then match (runs'.getD t []).find? fun r => r.group > g with
      | some r => r.row
      | none => count t
    else 0
  let levels ← match mods with
    | m :: _ => done! "the first module" (levelsOf m.1)
    | [] => pure []
  let pairs ← done! "the modules by name" (rowsOf 8 (fun x => do .ok (← wordOf 4 x 0, ← wordOf 4 x 1)) (← array 4 0))
  let ofTwo ← done! "the names of two" (rowsOf 4 wordRow (← array 7 0))
  let parts ← done! "the official files" (rowsOf 24 (fun x => .ok x) (← array 10 0))
  let makers := makersOf (slots 9 0).2 (front.drop (slots 9 0).1)
  let given : Given := {
    isLibrary, number, levels, ends
    kind := all.getD 8 0
    flags := all.getD 9 0
    modules := mods
    rest := ⟨pairs, ofTwo, parts, makers⟩ }
  let made ← done! "write" (ofRows hash given s)
  let differ := (made.zip file).findIdx fun (a, b) => a != b
  let counts := (List.range TABLES).map count
  if made = file then
    IO.println s!"{path}: {file.length} bytes, {rows.length} pieces, rows {counts}: the same"
    let rec files : List String → List (Nat × String)
      | level :: path :: more => (level.toNat!, path) :: files more
      | _ => []
    match objects with
    | name :: more => tieObjects name (files more) s
    | [] => return true
  else
    IO.println s!"{path}: another file: {made.length} bytes and {file.length}, from {differ} on; rows {counts}"
    return false

def main (args : List String) : IO UInt32 := do
  let [list] := args | throw (.userError "usage: tie LIST")
  let mut right := true
  for line in ← IO.FS.lines list do
    right := (← tie line) && right
  return if right then 0 else 1
