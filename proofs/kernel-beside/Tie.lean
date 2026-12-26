import KernelBeside
open KernelBeside

/-!
`tie TRACE`: what the kernel's row of theorems said of declarations whose checks were made ahead of their turns by several threads, done
again by the model that `beside_right` is about: each answer has to be the one that the check gives in its turn, one after the other, and
each of the environment's constants the same at the end. And of each check that was found ahead of its turn, in whichever environment that
was: it has to be honest (what the kernel noted that it read is what the model's check reads there), and what the kernel made of it in its
turn what `answer` does. `the_row_is_the_proved_one` (ports/slean-kernel-lean/src/ahead.rs) writes the trace.
-/

/-- A constant: its name's number, and which of those that got in under that name it is. -/
abbrev Const := Nat × Nat

/-- A check as a tree of questions: with none left it says yes or no; else it asks for a constant and goes on by whether that's there, and by
whether the one that's there is an even or an odd one. -/
inductive Tree where
  | done (yes : Bool)
  | ask (n : Nat) (missing even odd : Tree)
  deriving Inhabited

def Tree.check : Tree → Asks Nat Const Bool
  | .done yes => .done yes
  | .ask n missing even odd => .ask n fun
    | none => missing.check
    | some c => if c.2 % 2 = 0 then even.check else odd.check

/-- A declaration: the name that it's of, which one of that name it is, and its check. -/
structure Decl where
  name : Nat
  which : Nat
  tree : Tree
  deriving Inhabited

def kernel : Kernel Nat Const Bool Decl where
  check d := d.tree.check
  add d yes e := if yes then fun n => if n = d.name then some (d.name, d.which) else e n else e

def nat! (w : String) : IO Nat := match w.toNat? with
  | some n => return n
  | none => throw (.userError s!"no number: {w}")

/-- The tree that these words begin with, and the words after it. -/
partial def tree! : List String → IO (Tree × List String)
  | "yes" :: ws => return (.done true, ws)
  | "no" :: ws => return (.done false, ws)
  | "ask" :: n :: ws => do
    let (missing, ws) ← tree! ws
    let (even, ws) ← tree! ws
    let (odd, ws) ← tree! ws
    return (.ask (← nat! n) missing even odd, ws)
  | ws => throw (.userError s!"no check: {ws.take 3}")

/-- `NAME WHICH ...`: which constants are there. -/
partial def constants! : List String → IO (List (Nat × Option Const))
  | [] => return []
  | n :: "none" :: ws => return (← nat! n, none) :: (← constants! ws)
  | n :: w :: ws => return (← nat! n, some (← nat! n, ← nat! w)) :: (← constants! ws)
  | ws => throw (.userError s!"no constants: {ws}")

def Env.of (cs : List (Nat × Option Const)) : Env Nat Const := fun n => ((cs.find? (·.1 = n)).bind (·.2))

structure Tally where
  rows : Nat := 0
  turns : Nat := 0
  yes : Nat := 0
  found : Nat := 0
  used : Nat := 0
  wrong : Nat := 0

def Tally.say (t : Tally) (what : String) : IO Tally := do
  if t.wrong < 8 then IO.println s!"row {t.rows}, turn {t.turns}: {what}"
  return { t with wrong := t.wrong + 1 }

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "usage: tie TRACE")
  let mut t : Tally := {}
  let mut names := 0
  -- what the turns said by the model, and what the environment is by now
  let mut env : Env Nat Const := fun _ => none
  let mut decls : List Decl := []
  let mut found : List (Option (Found Nat Const Bool)) := []
  let mut said : List Bool := []
  for l in (← IO.FS.readFile file).splitOn "\n" do
    match (l.splitOn " ").filter (· != "") with
    | ["row", n] =>
      t := { t with rows := t.rows + 1 }
      (names, env, decls, found, said) := (← nat! n, fun _ => none, [], [], [])
    | "turn" :: name :: which :: ws =>
      let (tree, ws) ← tree! ws
      let d : Decl := { name := ← nat! name, which := ← nat! which, tree }
      t := { t with turns := t.turns + 1 }
      -- `nothing SAYS`, or `yes USED SAYS READ / ENVIRONMENT`
      let mut f : Option (Found Nat Const Bool) := none
      let says ← match ws with
        | ["nothing", says] => pure (says == "yes")
        | "ahead" :: used :: says :: ws =>
          let [read, there] := ws.splitOn "/" | throw (.userError "what it read, and where?")
          let read ← constants! read
          let there := Env.of (← constants! there)
          t := { t with found := t.found + 1 }
          -- (honest: the environment that it was found in gives this answer, and this is what was read; the kernel notes each name once)
          let reads := (tree.check.read there).eraseDups
          unless tree.check.run there do t ← t.say "the kernel found a yes where the check says no"
          unless reads.all read.contains && read.all reads.contains do t ← t.say s!"the kernel noted {read}, the check read {reads}"
          let holds := read.all fun p => env p.1 = p.2
          t := { t with used := t.used + holds.toNat }
          unless holds = (used == "used") do t ← t.say s!"it holds by the model: {holds}; by the kernel: {used}"
          f := some { answer := true, read }
          pure (says == "yes")
        | ws => throw (.userError s!"what came of it? {ws.take 3}")
      let mine := answer kernel d f env
      t := { t with yes := t.yes + mine.toNat }
      unless mine = says do t ← t.say s!"the kernel says {says}, the model {mine}"
      env := kernel.add d mine env
      (decls, found, said) := (decls ++ [d], found ++ [f], said ++ [says])
    | "end" :: ws =>
      -- the two of the theorem, on this row
      let (one, last) := inOrder kernel decls fun _ => none
      let (other, last') := beside kernel (decls.zip found) fun _ => none
      unless one = said && other = said do t ← t.say "other answers than one after the other"
      let there := Env.of (← constants! ws)
      unless (List.range names).all fun n => there n = last n && last n = last' n do t ← t.say "another environment at the end"
    | [] => pure ()
    | w => throw (.userError s!"what is this? {w.take 3}")
  IO.println s!"{t.rows} rows, {t.turns} turns, {t.yes} yes; {t.found} found ahead, {t.used} of them used; {t.wrong} differ"
  return if t.wrong == 0 && t.rows > 0 then 0 else 1
