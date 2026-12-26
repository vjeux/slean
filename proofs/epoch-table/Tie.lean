import EpochTable
open EpochTable

/-!
`tie TRACE`: what the tables of `engines/slean-term/src/by_number.rs` did, one call after another, done again by the model that
`EpochTable.lean` proves right. It has to give the same and to leave the same: the epoch, which pages are there, and what the places of
those hold. `the_table_is_the_proved_one`, in that file, writes the trace, and `the_sparse_table_is_the_proved_one` that of the other
table, whose lines begin with `sparse`: there it's the places and the values.
-/

/-- The table, with the list of its pages: whether of an overlay's numbers, and which one there. -/
structure State where
  table : Table Nat := .new
  pages : List (Bool × Nat) := []

/-- The same table, its pages as arrays: each write leaves one more function around the last. -/
def State.compact (s : State) : State :=
  let held := s.pages.map fun (l, p) =>
    ((l, p), Array.ofFn (n := 64) fun i => ((s.table.entries l p).map fun page => page i).getD (0, 0))
  let entries (l : Bool) (p : Nat) := (held.lookup (l, p)).map fun page i => page.getD i (0, 0)
  { s with table := { s.table with entries } }

def nat! (w : String) : IO Nat := match w.toNat? with
  | some n => return n
  | none => throw (.userError s!"no number: {w}")

/-- Whether the places of the page `p` from the `i`-th on hold what the words say. -/
def holds (page : Nat → Nat × Nat) (i : Nat) : List String → IO Bool
  | [] => return i == 64
  | epoch :: value :: ws => do
    if page i == (← nat! epoch, ← nat! value) then holds page (i + 1) ws else return false
  | _ => return false

/-- The other table, with the list of its pages. -/
structure Other where
  table : Sparse Nat := .new
  pages : List (Bool × Nat) := []

def Other.compact (s : Other) : Other :=
  let held := s.pages.map fun (l, p) =>
    ((l, p), Array.ofFn (n := 64) fun i => ((s.table.places l p).map fun page => page i).getD 0)
  let places (l : Bool) (p : Nat) := (held.lookup (l, p)).map fun page i => page.getD i 0
  { s with table := { s.table with places } }

def mark! : String → IO Mark
  | "1" => return .first
  | "2" => return .second
  | w => throw (.userError s!"no mark: {w}")

/-- What the words `ws` say of the other table: it then, and whether that's right. -/
def Other.line (s : Other) (ws : List String) : IO (Other × Bool) := do
  let ask (c : Ask Nat) (said : Said Nat) : Other × Bool :=
    match s.table.step c with
    | none => (s, false)
    | some (table, a) =>
      let pages := match c with
        | .mark id _ | .set id _ => s.pages.insert (isLocal id, index id / 64)
        | _ => s.pages
      (Other.compact { table, pages }, a == said)
  match ws with
  | ["new"] => return ({}, true)
  | ["get", id, said] => return ask (.get (← nat! id)) (.inl said.toNat?)
  | ["has", id, k, said] => return ask (.has (← nat! id) (← mark! k)) (.inr (said == "true"))
  | ["mark", id, k, said] => return ask (.mark (← nat! id) (← mark! k)) (.inr (said == "true"))
  | ["set", id, v, said] => return ask (.set (← nat! id) (← nat! v)) (.inl said.toNat?)
  | "values" :: vs => return (s, s.table.values == (← vs.mapM nat!).toArray)
  | ["pages", n] => return (s, s.pages.length == (← nat! n))
  | "page" :: l :: p :: places =>
    let some page := s.table.places (l == "1") (← nat! p) | return (s, false)
    return (s, (← places.mapM nat!) == (List.range 64).map page)
  | ws => throw (.userError s!"what is this? {ws}")

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "usage: tie TRACE")
  let mut s : State := {}
  let mut other : Other := {}
  let mut (calls, pages, wrong) := (0, 0, 0)
  for line in (← IO.FS.readFile file).splitOn "\n" do
    let mut right := true
    match (line.splitOn " ").filter (· != "") with
    | [] => right := true
    | ["new"] => s := {}
    | ["get", id, said] =>
      right := (s.table.step 0 (.get (← nat! id))).2 == said.toNat? && (said.isNat || said == "-")
      calls := calls + 1
    | ["entry", id, old, new] =>
      let (id, new) := (← nat! id, ← nat! new)
      let (table, was) := s.table.step 0 (.update id fun _ => new)
      right := was == some (← nat! old)
      s := State.compact { table, pages := s.pages.insert (isLocal id, index id / 64) }
      calls := calls + 1
    | ["clear"] =>
      let table := (s.table.step 0 .clear).1
      s := { table, pages := s.pages.filter fun (l, p) => (table.entries l p).isSome }
      calls := calls + 1
    | ["epoch", now] => right := s.table.epoch == (← nat! now)
    | ["questions", more] =>
      -- (so many that ask nothing, up to the last epoch: `Table.clear` counts one by one)
      let more ← nat! more
      right := s.table.epoch + more < 2 ^ 32
      s := { s with table := { s.table with epoch := s.table.epoch + more } }
    | ["pages", n] => right := s.pages.length == (← nat! n)
    | "page" :: l :: p :: places =>
      match s.table.entries (l == "1") (← nat! p) with
      | some page => right := ← holds page 0 places
      | none => right := false
      pages := pages + 1
    | "sparse" :: ws =>
      (other, right) ← other.line ws
      if ws.head? == some "page" then pages := pages + 1 else calls := calls + 1
    | ws => throw (.userError s!"what is this? {ws}")
    if !right then
      wrong := wrong + 1
      if wrong ≤ 8 then IO.println s!"NOT AS THE MODEL SAYS: {line.take 200}"
  IO.println s!"{calls} calls, {pages} whole pages; {wrong} differ"
  return if wrong == 0 && calls > 0 then 0 else 1
