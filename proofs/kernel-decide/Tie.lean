import KernelDecide.Follow
open Rules

/-! `tie FILE`: programs that the machine made, one after the other with a line `.` behind each, and what it did with them (`rules/followed.rs` writes them). Each is held against the kernel's
steps, and its run done again (`File.follow`). `tie --pipe`: the same on the input, and a line for each on the output: `right`, or what isn't. -/

/-- What's not right with a program and its run, if anything. -/
def wrong (f : File) (log : List String) : Option String := if let some c := f.behind then
    some s!"it isn't said that this stands before the declaration: {(f.names[c]?).getD ""}"
  -- (in a wrong import `Bool.true` can have arguments: then there's no word for it, and nothing comes to it)
  else if (f.boolTerm true).isNone then if f.ended = "true" then some "`true`, for which there's no word" else none
  else match f.follow log with
  | .error e => some e
  | .ok (some _) => if f.ended = "true" then none else some s!"`true`, and the machine says {f.ended}"
  | .ok none => if f.ended = "true" then some "it doesn't come to `true`" else none

/-- The lines up to the one that's a dot: the program's, and those behind `L`, the run's. -/
partial def read (h : IO.FS.Stream) (f : File := {}) (log : Array String := #[]) (runs := false) : IO (Option (File × List String)) := do
  let l ← h.getLine
  if l.isEmpty then return none
  let l := (l.dropEndWhile (· == '\n')).toString
  if l == "." then return some (f, log.toList)
  else if runs then read h f (log.push l) true
  else if l == "L" then read h f log true
  else read h (f.line l) log false

partial def pipe (i o : IO.FS.Stream) : IO Unit := do
  match ← read i with
  | none => return
  | some (f, log) =>
    o.putStrLn ((wrong f log).getD "right")
    o.flush
    pipe i o

partial def all (i : IO.FS.Stream) (right true_ : Nat := 0) (bad : Nat := 0) : IO (Nat × Nat × Nat) := do
  match ← read i with
  | none => return (right, true_, bad)
  | some (f, log) => match wrong f log with
    | none => all i (right + 1) (if f.ended = "true" then true_ + 1 else true_) bad
    | some w =>
      IO.println s!"not right: {f.question}: {w}"
      all i right true_ (bad + 1)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--pipe"] =>
    pipe (← IO.getStdin) (← IO.getStdout)
    return 0
  | [file] =>
    let (right, true_, bad) ← all (.ofHandle (← IO.FS.Handle.mk file .read))
    IO.println s!"{right + bad} programs, {true_} of them come to `true`; {bad} not right"
    return if bad = 0 then 0 else 1
  | _ => throw (.userError "usage: tie FILE | --pipe")
