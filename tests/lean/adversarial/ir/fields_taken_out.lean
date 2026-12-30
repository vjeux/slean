/-!
Adversarial IR test (spec 006 FR16, spec 015 FR124, spec 048 FR22): `{ s with table := s.table.insert k }`, where `s` is read again behind the insert. Lean's
compiler counts the table once more for the call, since `s` holds it too, so whoever changes it makes a copy. Where nobody else holds `s`, and nobody reads
its table again, compiled code takes the table out of `s` instead, and the copy isn't made. Each function here does that on some of its ways, and is given
an object that's its own alone, one that its caller keeps, one whose table somebody keeps, and one whose table's slots somebody keeps. What was kept must stay
as it was. Then those where the field must stay: it's read again, by the function or by one that the whole object is given to; or the object is only lent.
-/

/-- Numbers by their remainder, and the names of all that are there, the last one last. -/
structure Table where
  slots : Array Nat
  names : Array String
  count : Nat

/-- What has a table, and other things beside it. -/
structure Search where
  table : Table
  next : Array Nat
  label : String
  count : Nat

def Table.show (t : Table) : String := s!"{t.slots} {t.names} {t.count}"
def Search.show (s : Search) : String := s!"[{s.table.show} | {s.next} {s.label} {s.count}]"

@[noinline] partial def Table.find (slots : Array Nat) (k i left : Nat) : Nat :=
  if left == 0 then slots.size + 1
  else if slots[i]! == 0 then i
  else if slots[i]! == k then slots.size
  else find slots k ((i + 1) % slots.size) (left - 1)

@[noinline] def Table.grow (t : Table) : Option Table :=
  if t.slots.size > 20 then none else
  let old := t.slots
  let slots := old.foldl (init := Array.replicate (old.size * 2) 0) fun s k =>
    if k == 0 then s else s.set! (find s k (k % s.size) s.size) k
  some { t with slots }

@[inline] def Table.place (t : Table) (k : Nat) : Option (Table × Bool) :=
  let i := find t.slots k (k % t.slots.size) t.slots.size
  if i == t.slots.size then some (t, false)
  else if i < t.slots.size then
    let ⟨slots, names, count⟩ := t
    some ({ slots := slots.set! i k, names := names.push (toString k), count := count + 1 }, true)
  else none

@[inline] def Table.insert (t : Table) (k : Nat) : Option (Table × Bool) :=
  if t.count * 2 ≥ t.slots.size then
    match t.grow with
    | some t => t.place k
    | none => none
  else t.place k

@[inline] def visit (k : Nat) (s : Search) : Search :=
  match s.table.insert k with
  | some (table, true) => { table, next := s.next.push k, label := s.label, count := s.count + 1 }
  | some (table, false) => { table, next := s.next, label := s.label.push '+', count := s.count }
  | none => { s with label := "full" }

/-! The field is taken out on some of the ways, and what's left of the object is read, or written into, behind that. -/

@[noinline] def once (s : Search) (k : Nat) : Search :=
  let s := if k % 3 == 0 then visit (k / 3 + 1) s else if k % 3 == 1 then s else visit (k + 1) s
  { s with count := s.count + 1 }
@[noinline] partial def turns (s : Search) (k : Nat) : Search :=
  if k == 0 then s else
  turns (if k % 4 == 0 then s else if k % 4 == 1 then visit (k * 7 % 11 + 1) s else visit k s) (k - 1)
/-- Two tables, one of which goes into the other's place, or back into its own. -/
@[noinline] def two (s t : Search) (k : Nat) : Search × Search :=
  if k % 4 == 3 then (s, t) else
  match s.table.insert k, t.table.insert (k + 1) with
  | some (a, true), some (b, _) => if k % 2 == 0 then ({ s with table := b }, { t with table := a }) else ({ s with table := a }, { t with table := b })
  | some (a, false), _ => ({ s with table := a, count := 0 }, t)
  | _, _ => (t, s)
/-- What the function gets is changed by a closure, which nobody knows. -/
@[noinline] def applied (s : Search) (f : Table → Option (Table × Bool)) (k : Nat) : Search :=
  if k % 3 == 1 then { s with count := 9 } else
  match f s.table with
  | some (table, true) => { s with table, next := s.next.push k }
  | some (table, false) => { s with table, label := s.label ++ "?" }
  | none => s
/-- `x[i] := y`, where `y` came from there and was changed in place: Lean's compiler leaves the store out. -/
@[noinline] def back (s : Search) (k : Nat) : Search :=
  match s with
  | { table := ⟨slots, names, count⟩, next, label, count := n } =>
    if k % 2 == 0 then { table := ⟨slots.set! 0 k, names, count⟩, next, label, count := n } else { table := ⟨slots, names.push "back", count⟩, next, label, count := n + 1 }
/-- Rows in a table of rows, one of them changed. -/
@[noinline] partial def rows (all : Array (Array Nat)) (k : Nat) : Array (Array Nat) :=
  if k == 0 then all else
  let r := k % all.size
  rows (if k % 5 == 0 then all else all.set! r (all[r]!.push (all[(r + 1) % all.size]!.size + k))) (k - 1)

/-! The field stays. -/

@[noinline] def lent (s : @& Search) (k : Nat) : Option (Table × Bool) × Nat := (s.table.insert k, s.count + s.label.length)
@[noinline] def again (s : Search) (k : Nat) : Search × Nat :=
  if k % 3 == 1 then (s, 0) else
  match s.table.insert k with
  | some (table, true) => ({ s with table, count := s.count + 1 }, s.table.names.size)
  | some (table, false) => ({ s with table }, table.names.size)
  | none => (s, s.table.count)
@[noinline] def whole (s : Search) (k : Nat) : Search × String :=
  if k % 3 == 1 then (s, "") else
  match s.table.insert k with
  | some (table, true) => ({ s with table, count := s.count + 1 }, s.show)
  | some (table, false) => ({ s with table }, s.label)
  | none => (s, "none")
@[noinline] def held (s : Search) (k : Nat) : Option (Table × Bool) × (Unit → String) :=
  if k % 3 == 1 then (none, fun _ => s.label) else (s.table.insert k, fun _ => s.show)

def new (args k : Nat) : Search :=
  let s : Search := { table := { slots := .replicate 4 args, names := #[], count := 0 }, next := #[], label := toString k, count := 0 }
  (List.range k).foldl (fun s i => once s (i * 2)) s

def main (args : List String) : IO Unit := do
  let n := args.length
  let kept := new n 6
  let table := kept.table
  let slots := (new n 9).table.slots
  let each := fun (what : String) (f : Search → Nat → String) => do
    for k in List.range 9 do
      let mine := f (new n 5) k
      let shared := f kept k
      let its := f { kept with label := "its table" } k
      let inner := f { kept with table := { table with slots } } k
      IO.println s!"{what} {k}: {mine}\n  {shared}\n  {its}\n  {inner}"
      if kept.show != (new n 6).show || table.show != kept.table.show || slots != (new n 9).table.slots then IO.println s!"CHANGED {kept.show} {table.show} {slots}"
  let maybe := fun (t : Option (Table × Bool)) => match t with
    | some (t, b) => s!"{t.show} {b}"
    | none => "none"
  each "once" fun s k => (once s k).show
  each "turns" fun s k => (turns s (k * 9)).show
  each "two" fun s k => let (a, b) := two s (new n k) k; a.show ++ b.show
  each "two of one" fun s k => let (a, b) := two s s k; a.show ++ b.show
  each "applied" fun s k => (applied s (·.insert (k + 3)) k).show ++ (applied (once s k) (fun t => (t.insert k).map fun (t, b) => (t, !b)) (k + 1)).show
  each "applied, and it keeps it" fun s k => (applied s (fun t => t.insert table.count |>.map fun (u, b) => ({ u with names := u.names ++ t.names }, b)) k).show
  each "back" fun s k => (back (back s k) (k + 1)).show
  each "lent" fun s k => s!"{maybe (lent s k).1} {(lent s k).2} {s.show}"
  each "again" fun s k => let (t, m) := again s k; s!"{t.show} {m}"
  each "whole" fun s k => let (t, m) := whole s k; s!"{t.show} {m}"
  each "held" fun s k => let (t, f) := held s k; s!"{maybe t} {f ()}"
  -- lent, with one holder: whoever has it changes it behind that
  IO.println s!"lent, held once: {maybe (lent (once (new n 3) 4) 8).1}"
  let table := Array.replicate 3 #[n]
  IO.println s!"rows: {rows table 14} {rows (rows table 3) 14} {rows #[table[0]!, #[1, 2]] 7} {table}"
  -- a search that tasks were given: threads share it, and this one reads it meanwhile
  let tasks := (List.range 8).map fun i => Task.spawn fun _ => (List.range 60).foldl (fun h j => mixHash h (hash ((once kept (i + j)).show ++ (turns kept (j % 7)).show))) 7
  let here := (List.range 60).foldl (fun h j => mixHash h (hash (once kept j).show)) 7
  IO.println s!"tasks: {tasks.map Task.get} {here} {kept.show}"
  -- and one that a task made, given back
  let t := Task.spawn fun _ => new n 7
  IO.println s!"a task's: {(once t.get 5).show} {t.get.show} {(turns (Task.spawn fun _ => new n 4).get 9).show}"
