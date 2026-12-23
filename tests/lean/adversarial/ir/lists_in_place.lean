/-!
Lists and arrays that are their owner's alone, someone else's too, partly so, constants or another
thread's: what a function makes of one in place shows in no other (spec 002 FR34).
-/

@[noinline] def fresh (n k : Nat) : List Nat := (List.range n).map (· * 7 % 5 + k)
def constant : List Nat := [3, 1, 4, 1, 5]

-- Lean's functions themselves, not copies made for one function
@[noinline, nospecialize] def rev {α : Type} (l : List α) : List α := l.reverse
@[noinline, nospecialize] def revOnto {α : Type} (l acc : List α) : List α := l.reverseAux acc
@[noinline, nospecialize] def app {α : Type} (l m : List α) : List α := l ++ m
@[noinline, nospecialize] def mapped {α β : Type} (f : α → β) (l : List α) : List β := l.map f
@[noinline, nospecialize] def mapLoop {α β : Type} (f : α → β) (l : List α) (acc : List β) : List β := List.mapTR.loop f l acc
@[noinline, nospecialize] def kept {α : Type} (p : α → Bool) (l : List α) : List α := l.filter p
@[noinline, nospecialize] def keptLoop {α : Type} (p : α → Bool) (l acc : List α) : List α := List.filterTR.loop p l acc
@[noinline, nospecialize] def flat {α β : Type} (f : α → List β) (l : List α) : List β := l.flatMap f
@[noinline, nospecialize] def some? {α β : Type} (f : α → Option β) (l : List α) : List β := l.filterMap f
@[noinline, nospecialize] def arr {α : Type} (l : List α) : Array α := l.toArray
@[noinline, nospecialize] def back {α : Type} (a : Array α) : List α := a.toList
@[noinline, nospecialize] def onto {α : Type} (a : Array α) (l : List α) : Array α := a.appendList l
@[noinline] def upTo (n : Nat) (acc : List Nat) : List Nat := List.range.loop n acc

/-- What is done with a list, and with the numbers, lists and strings in one. -/
def ops : List (String × (List Nat → List Nat)) := [
  ("reverse", rev), ("reverse twice", fun l => rev (rev l)), ("reverseAux", fun l => revOnto l [7, 8]),
  ("append", fun l => app l [7, 8]), ("append nil", fun l => app l []), ("append to nil", fun l => app [] l),
  ("append to a constant", fun l => app constant l), ("append a constant", fun l => app l constant),
  ("append itself", fun l => app l l), ("append its reverse", fun l => app l (rev l)),
  ("map", mapped (· + 1)), ("map itself in", fun l => mapped (fun x => x + l.length) l),
  ("map to numbers past a word", fun l => mapped (· / 2) (mapped (· + 2 ^ 64) l)),
  ("map loop", fun l => mapLoop (· * 2) l [9, 9, 1]), ("map loop onto itself", fun l => mapLoop (· * 2) l l),
  ("filter", kept (· % 2 == 1)), ("filter none", kept fun _ => false), ("filter all", kept fun _ => true),
  ("filter the first", fun l => kept (· != l.headD 0) l), ("filter loop", fun l => keptLoop (· % 2 == 1) l [9, 6]),
  ("filter loop onto itself", fun l => keptLoop (· % 2 == 0) l l),
  ("flatMap", flat fun x => [x, x + 1]), ("flatMap to itself", fun l => flat (fun x => if x % 2 == 0 then l else [x]) l),
  ("flatMap to a constant", flat fun x => if x % 2 == 0 then constant else []),
  ("filterMap", some? fun x => if x % 2 == 0 then none else some (x * 10)),
  ("toArray, toList", fun l => back (arr l)), ("onto an array", fun l => back (onto #[1, 2] l)),
  ("onto its own array", fun l => back (onto (arr l) l)), ("range onto it", upTo 3)]

/-- The list `n` long in every ownership a list can have, with what still holds its cells. -/
def forms (n : Nat) : IO (List (String × List Nat × List (List Nat))) := do
  let own := fresh n 0
  let shared := fresh n 1
  let tail := fresh n 2
  let cell := (tail.drop 1)
  let task ← IO.wait (Task.spawn fun _ => fresh n 3)
  let handed ← IO.wait (Task.spawn fun _ => fresh n 4)
  let r ← IO.mkRef (fresh n 5)
  return [("its own", own, []), ("shared", shared, [shared]), ("before a shared tail", 9 :: 8 :: tail, [tail]),
    ("a shared tail alone", cell, [tail]), ("a constant", constant, [constant]), ("before a constant", 6 :: constant, [constant]),
    ("another thread's", task, []), ("another thread's, shared", handed, [handed]), ("a reference's", ← r.get, [← r.get]),
    ("before another thread's", 2 :: handed, [handed])]

-- arrays: what grows or changes one in place
@[noinline, nospecialize] def both {α : Type} (a b : Array α) : Array α := a ++ b
@[noinline] def pushAll (a : Array Nat) (n : Nat) : Array Nat := Id.run do
  let mut a := a
  for i in [0:n] do a := a.push (100 + i)
  return a
def arrayOps : List (String × (Array Nat → Array Nat)) := [
  ("push", (·.push 7)), ("push forty", (pushAll · 40)), ("append", (both · #[7, 8])), ("append itself", fun a => both a a),
  ("append to it", both #[7, 8]), ("append a list", (onto · [7, 8, 9])), ("append to nothing", both #[]), ("set", fun a => if a.isEmpty then a else a.set! 0 9),
  ("reverse", (·.reverse)), ("map", (·.map (· + 1))), ("pop, push", fun a => a.pop.push 5)]
def arrayForms (n : Nat) : IO (List (String × Array Nat × List (Array Nat))) := do
  let shared := (fresh n 1).toArray
  let handed ← IO.wait (Task.spawn fun _ => (fresh n 2).toArray)
  let r ← IO.mkRef (fresh n 5).toArray
  return [("its own", (fresh n 0).toArray, []), ("shared", shared, [shared]), ("with room", pushAll #[] n, []),
    ("another thread's", ← IO.wait (Task.spawn fun _ => (fresh n 3).toArray), []), ("another thread's, shared", handed, [handed]), ("a reference's", ← r.get, [← r.get])]

def main : IO Unit := do
  for (name, f) in ops do
    IO.println name
    for n in [0, 1, 2, 5, 40] do
      for (form, l, held) in ← forms n do
        IO.println s!"  {n} {form}: {f l}; held {held}"
  -- values that are objects: a list of lists and of strings, whose elements go on being shared
  let inner := [fresh 3 0, [], fresh 2 1]
  let words := inner.map toString
  IO.println s!"{app (rev inner) inner} {mapped (fun (l : List Nat) => rev l) inner} {kept (fun (l : List Nat) => l != []) inner} {flat (fun (l : List Nat) => l) inner} {inner}"
  IO.println s!"{app words words} {mapped (· ++ "!") words} {kept (· != "[]") words} {arr words} {words}"
  -- a function that keeps the list it is called for, and one that keeps what it is given
  let seen ← IO.mkRef ([] : List (List Nat))
  for n in [0, 1, 5] do
    for (_, l, _) in ← forms n do
      let m := mapped (fun x => (x, l)) l
      seen.modify (l :: ·)
      IO.println s!"{m.length} {m.map (·.1)} {(m.map (·.2)).all (· == l)} {kept (fun p => p.1 % 2 == 0) m}"
  IO.println s!"{← seen.get}"
  for (name, f) in arrayOps do
    for n in [0, 1, 2, 5, 40] do
      for (form, a, held) in ← arrayForms n do
        IO.println s!"{name} {n} {form}: {f a}; held {held}"
  let named := #[["x"], [], ["y", "z"]]
  IO.println s!"{both named named} {named.push ["w"]} {onto named [[]]} {named}"
  IO.println s!"{List.range 0} {List.range 1} {List.range 7} {upTo 0 []} {upTo 2 constant} {constant}"
#eval main
