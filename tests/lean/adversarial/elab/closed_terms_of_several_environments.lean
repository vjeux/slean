import Lean
open Lean Elab Command Term

/-!
A closed term that makes a reference, asked by closures that several environments made. Each command is elaborated in an environment of its own, and
an elaborator that it declares is a closure over that one. Stock Lean's evaluation goes on in an interpreter of another environment where it calls
such a closure, and what that one computed goes when it returns.
-/

/-- A reference that each evaluation makes once: `cell ()` is a closed term. -/
unsafe def cellImpl (_ : Unit) : IO.Ref Nat := unsafeBaseIO (IO.mkRef 0)
@[noinline, implemented_by cellImpl] opaque cell (_ : Unit) : IO.Ref Nat
/-- Counts it on by `n`: the sum so far in this evaluation. -/
@[noinline] def bump (n : Nat) : BaseIO Nat := (cell ()).modifyGet fun x => (x + n, x + n)
@[noinline] def twice (f : Nat → BaseIO Nat) (n : Nat) : BaseIO Nat := do
  let a ← f n
  let b ← f n
  return a * 1000 + b
@[noinline] def plain (n : Nat) : BaseIO Nat := pure (n % 7)

/-- Reads the constant through a call. -/
@[noinline] def viaCall (n : Nat) : BaseIO Nat := do
  let a ← bump n
  let b ← bump n
  return a * 1000 + b
/-- Closes over what reads it. -/
@[noinline] def viaClosure (n : Nat) : BaseIO Nat := twice bump n
elab "t_call" : term => do return mkNatLit (← viaCall 1)
elab "t_closure" : term => do return mkNatLit (← viaClosure 1)
elab "t_twice" : term => do return mkNatLit (← twice viaClosure 1)
-- called from outside
#eval (t_call, t_closure, t_twice)
#eval (t_call, t_closure, t_twice)
-- from inside the evaluation of a later environment
elab "#both " t:term : command => do
  let a ← liftTermElabM do instantiateMVars (← elabTerm t none)
  let b ← liftTermElabM do instantiateMVars (← elabTerm t none)
  let c ← bump 100
  let d ← bump 100
  logInfo m!"{a} {b} {c} {d}"
#both t_call
#both t_closure
#both t_twice
#both t_call
-- one evaluation inside of another, and back in the first one
elab "#nested " t:term : command => do
  let c ← twice bump 100
  let a ← liftTermElabM do instantiateMVars (← elabTerm t none)
  let d ← twice bump 100
  let b ← liftTermElabM do instantiateMVars (← elabTerm t none)
  logInfo m!"{c} {a} {d} {b}"
#nested t_call
#nested t_closure
#nested t_twice

-- a closure that one command makes stands in the environment (an elaborator's), and a later one's evaluation calls it, or a task of it
elab "a_call " n:num : term => do return mkNatLit (← viaCall n.getNat)
elab "a_closure " n:num : term => do return mkNatLit (← viaClosure n.getNat)
elab "a_twice " n:num : term => do return mkNatLit (← twice viaCall n.getNat)
elab "#calls " t:term : command => do
  -- (this command's own evaluation, and in it those of the term elaborators, each of another environment)
  let own ← twice bump 10
  let a ← liftTermElabM do return (← instantiateMVars (← elabTerm t none))
  let own' ← viaCall 10
  let b ← liftTermElabM do return (← instantiateMVars (← elabTerm t none))
  let task ← BaseIO.asTask (twice viaClosure 1)
  let task' ← BaseIO.mapTask (fun n => twice viaCall (n % 2 + 1)) task
  let c := task'.get
  logInfo m!"{own} {a} {own'} {b} {task.get} {c}"
#calls a_call 1
#calls a_closure 1
#calls a_twice 1
#calls (a_call 1, a_closure 2, a_twice 3)
#calls a_call 1
#eval (a_call 1, a_closure 1, a_twice 1)
-- closures of several environments handed to one function that calls each twice
@[noinline] def all (fs : List (Nat → BaseIO Nat)) (n : Nat) : BaseIO (List Nat) := fs.mapM fun f => twice f n
#eval all [bump, viaCall, viaClosure, twice bump, twice viaClosure] 1
#eval show IO Unit from do
  let t ← BaseIO.asTask (all [bump, viaCall, viaClosure, twice bump, twice viaClosure] 1)
  let u ← BaseIO.asTask (all [viaClosure, bump] 1)
  IO.println s!"{t.get} {u.get}"

syntax "kept_a" : term
syntax "kept_b" : term
elab_rules : term | `(kept_a) => do return mkRawNatLit (← bump 1)
elab_rules : term | `(kept_b) => do return mkRawNatLit (← twice bump 1)
/-- Elaborators of an environment, as functions of a number. -/
def elabs (k : SyntaxNodeKind) : CommandElabM (Nat → BaseIO Nat) := do
  let env ← getEnv
  let some e := (termElabAttribute.getEntries env k).head? | throwError "none"
  let ctx ← read; let s ← get
  return fun _ => do
    let run : IO (Nat) := do
      let (r, _) ← ((e.value (mkNode k #[]) none).run {} {} |>.run' {}).toIO { fileName := "", fileMap := default } { env }
      return r.1.rawNatLit?.getD 0
    match (← run.toBaseIO) with | .ok n => return n | .error e => dbg_trace "{e}"; return 999
elab "#tasks" : command => do
  let a ← elabs `termKept_a
  let b ← elabs `termKept_b
  -- in this evaluation
  let r ← twice a 1
  let s ← twice b 1
  let own ← twice bump 1
  -- each in a task
  let t ← BaseIO.asTask (twice a 1)
  let u ← BaseIO.asTask (twice b 1)
  let v ← BaseIO.asTask (twice bump 1)
  let w ← BaseIO.asTask (do return [← twice a 1, ← twice bump 1, ← a 1, ← bump 1, ← b 1, ← twice b 1])
  logInfo m!"{r} {s} {own}; {t.get} {u.get} {v.get}; {w.get}"
#tasks
#tasks

/-- Runs what it's given, one after the other, twice. (Made hot below, so that it's compiled at the usual setting too.) -/
@[noinline] def round (fs : List (Nat → BaseIO Nat)) (n : Nat) : BaseIO (List Nat) := do
  let mut r := []
  for f in fs do r := (← f n) :: r
  for f in fs do r := (← f n) :: r
  return r.reverse
@[noinline] def warmRounds (n : Nat) : BaseIO Nat := do
  let mut r := 0
  for i in [0:n] do r := (r + (← round [plain, plain] i).length) % 1000
  return r
#eval show IO Unit from do IO.println s!"{← warmRounds 5000}"
abbrev F := Nat → BaseIO Nat
syntax "f_one" : term
syntax "f_two" : term
syntax "f_three" : term
elab_rules : term | `(f_one) => do return mkRawNatLit (← bump 1)
elab_rules : term | `(f_two) => do return mkRawNatLit (← bump 10)
elab_rules : term | `(f_three) => do return mkRawNatLit (← bump 100)
def handler (k : SyntaxNodeKind) : CommandElabM F := do
  let env ← getEnv
  let some e := (termElabAttribute.getEntries env k).head? | throwError "none"
  return fun _ => do
    let run : IO Nat := do
      let (r, _) ← ((e.value (mkNode k #[]) none).run {} {} |>.run' {}).toIO { fileName := "", fileMap := default } { env }
      return r.1.rawNatLit?.getD 0
    match (← run.toBaseIO) with | .ok n => return n | .error _ => return 999
elab "#rounds" : command => do
  let h1 ← handler `termF_one
  let h2 ← handler `termF_two
  let h3 ← handler `termF_three
  let mine : F := bump
  for fs in [[h1, h2], [h1, h2, h3], [mine, h1], [h1, mine], [mine, h1, mine], [mine, mine], [h2, h2]] do
    let t ← BaseIO.asTask (round fs 1000)
    logInfo m!"{t.get} {← round fs 1000}"
#rounds
#rounds
