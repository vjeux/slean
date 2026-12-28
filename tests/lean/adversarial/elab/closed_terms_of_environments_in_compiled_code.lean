import Lean
open Lean Elab Command

/-!
Closures that several environments made (an elaborator that a later command takes from the environment, a macro), which compiled code calls, in a
task and in an evaluation. Each runs in its own environment: with the evaluation's constants where that's the one that runs, else with its own.
-/

namespace Lists
unsafe def cellImpl (_ : Unit) : IO.Ref Nat := unsafeBaseIO (IO.mkRef 0)
@[noinline, implemented_by cellImpl] opaque cell (_ : Unit) : IO.Ref Nat
@[noinline] def bump (n : Nat) : BaseIO Nat := (cell ()).modifyGet fun x => (x + n, x + n)
@[noinline] def plain (n : Nat) : BaseIO Nat := pure (n % 7)
@[noinline] def rare (g h : Nat → BaseIO Nat) (n : Nat) : BaseIO (List Nat) := do return [← g n, ← h n, ← g n, ← h n]
@[noinline] def outer (g h : Nat → BaseIO Nat) (n : Nat) : BaseIO (List Nat) := do
  if n > 90000 then return (← rare g h (n - 90000)) ++ (← rare h g (n - 90000)) ++ [← g 100, ← h 100]
  return [(← g n) % 7]
@[noinline] def warm (n : Nat) : BaseIO Nat := do
  let mut r := 0
  for i in [0:n] do r := (r + (← outer plain plain i).length) % 1000
  return r
#eval show IO Unit from do IO.println s!"{← warm 6000}"
abbrev F := Nat → BaseIO Nat
def other : F := bump
def mine : F := fun n => do return (← bump n) + 0
elab "#acts" : command => do
  let env ← getEnv
  let get (n : Name) : CommandElabM F := do
    match unsafe (env.evalConst F {} n) with
    | .ok f => pure f
    | .error e => throwError e
  let o ← get ``other
  let m ← get ``mine
  for (g, h) in [(o, o), (bump, o), (o, bump), (m, o), (bump, bump), (bump, m)] do
    let t ← BaseIO.asTask (outer g h 90001)
    logInfo m!"{t.get} {← outer g h 90001}"
#acts
#acts
end Lists

namespace Twice
unsafe def cellImpl (_ : Unit) : IO.Ref Nat := unsafeBaseIO (IO.mkRef 0)
@[noinline, implemented_by cellImpl] opaque cell (_ : Unit) : IO.Ref Nat
@[noinline] def bump (n : Nat) : BaseIO Nat := (cell ()).modifyGet fun x => (x + n, x + n)
@[noinline] def twice (f : Nat → BaseIO Nat) (n : Nat) : BaseIO Nat := do
  let a ← f n
  let b ← f n
  return a * 1000 + b
@[noinline] def plain (n : Nat) : BaseIO Nat := pure (n % 7)
@[noinline] def warm (n : Nat) : BaseIO Nat := do
  let mut r := 0
  for i in [0:n] do r := (r + (← twice plain i)) % 1000
  return r
#eval show IO Unit from do IO.println s!"{← warm 5000}"
abbrev F := Nat → BaseIO Nat
def acts : Array F := #[twice bump, bump]
elab "#twice_acts" : command => do
  let env ← getEnv
  let fs ← match unsafe (env.evalConst (Array F) {} ``acts) with
    | .ok f => pure f
    | .error e => throwError e
  for f in fs do logInfo m!"{← f 1} {← f 1} {← twice f 1} {← twice bump 10}"
#twice_acts
#twice_acts
end Twice

namespace Macros
unsafe def cellImpl (_ : Unit) : IO.Ref Nat := unsafeBaseIO (IO.mkRef 0)
@[noinline, implemented_by cellImpl] opaque cell (_ : Unit) : IO.Ref Nat
@[noinline] def bump (n : Nat) : BaseIO Nat := (cell ()).modifyGet fun x => (x + n, x + n)
unsafe def countImpl (n : Nat) : Nat := unsafeBaseIO (bump n)
@[noinline, implemented_by countImpl] opaque count (n : Nat) : Nat
@[noinline] def number (s : Syntax) : Nat := (s.isNatLit?).getD 999
syntax "mac_one " num : term
syntax "mac_two " num : term
@[macro Macros.termMac_one_] def oneImpl : Macro := fun s => return Syntax.mkNumLit (toString (count (number (s.getArg 1))))
@[macro Macros.termMac_two_] def twoImpl : Macro := fun s => return Syntax.mkNumLit (toString (count (10 * number (s.getArg 1))))
/-- One of the program's own that is no macro of the file, for the evaluation that begins in a task. -/
@[noinline] def own : Macro := fun s => return Syntax.mkNumLit (toString (count (100 * number (s.getArg 1))))
/-- Calls what it's given itself, each twice: closures of several environments, straight from compiled code. -/
@[noinline] def round (ms : List Macro) (s : Syntax) (c : Macro.Context) (st : Macro.State) : List Nat := Id.run do
  let mut r := []
  for _ in [0:2] do
    for m in ms do
      r := (match m s c st with | .ok s _ => number s | .error .. => 998) :: r
  return r.reverse
@[noinline] def plain : Macro := fun s => return s
@[noinline] def warm (n : Nat) (c : Macro.Context) (st : Macro.State) : Nat := Id.run do
  let mut r := 0
  for i in [0:n] do r := (r + (round [plain, plain] (Syntax.mkNumLit (toString (i % 5))) c st).length) % 1000
  return r
def context (r : MacroScope) : Macro.Context := { methods := default, quotContext := `M, currMacroScope := r, ref := .missing }
#eval warm 5000 (context 0) default
elab "#macro_rounds" : command => do
  let env ← getEnv
  let of (k : Name) : CommandElabM Macro := do
    let some e := (macroAttribute.getEntries env k).head? | throwError "none"
    return e.value
  let m1 ← of `Macros.termMac_one_
  let m2 ← of `Macros.termMac_two_
  let arg : Syntax := Syntax.mkNumLit "1"
  let s := mkNode `Macros.termMac_one_ #[mkAtom "mac_one ", arg]
  let c := context 0
  for ms in [[m1], [m2], [m1, own], [own, m1], [own, m1, own], [own, m1, m2], [m1, own, m2, own]] do
    let t ← BaseIO.asTask (do return round ms s c default)
    let u := Task.map (fun (s : Syntax) => round ms s c default) (Task.pure s.raw)
    let v := Task.map (round ms s c) (Task.pure default)
    logInfo m!"{t.get} {u.get} {v.get} {round ms s c default}"
#macro_rounds
#macro_rounds
end Macros
