-- lean_exe: supportInterpreter = true
import Lean
/-!
A program that evaluates Lean code has what `lean` has for it (spec 035 FR33). An error in a function that compiled code
calls comes back from the evaluation, and the text goes on (spec 015 FR90); the kernel counts its steps anew with each
command's task (spec 014 FR40); and what was kept of an import isn't read once the program has let go of it: its file is
the program's to empty then (spec 003 FR17). Until Dec 24, 2026 the first two ended the program or refused right proofs,
and the third was a bus error.
-/
open Lean Elab

/-- What Lean says of `text` in `env`, and the environment behind it. -/
def elaborated (env : Environment) (text : String) : IO (Environment × List String) := do
  let s ← IO.processCommands (Parser.mkInputContext text "<text>") {} (Command.mkState env)
  return (s.commandState.env, ← s.commandState.messages.toList.mapM (·.toString))

def errors := "
open Lean
@[extern \"nobody_has_this\"] opaque nobody (e : Expr) : Expr
def ab : Expr := mkApp (mkConst `a) (mkConst `b)
#eval toString (ab.replace fun e => if e.isConst then some (nobody e) else none)
#eval toString (ab.replace fun e => if e.isConst then some (mkConst `c) else none)
@[extern \"nobody_has_this_one\"] opaque nobodys (n : Nat) : Nat
def later : Thunk Nat := Thunk.mk fun _ => nobodys 3
#eval later.get
#eval #[3, 1, 2].qsort fun a b => nobodys a < b
#eval #[3, 1, 2].qsort (· < ·)
"

def steps := "
set_option Elab.async false
set_option maxHeartbeats 100
theorem long : (List.range 10000000).foldl (· + ·) 0 = 49999995000000 := by decide +kernel
theorem short : (List.range 10).foldl (· + ·) 0 = 45 := by decide +kernel
theorem shorter : 2 + 2 = 4 := by decide +kernel
"

/-- What `value{k}` of the module `name` says, evaluated on a thread of its own, which is gone when the import goes. (Stock
Lean keeps each name of a function that it looks up where it first met it, past the import too. So each module's function
has a name of its own, and calls only what `errors` called before.) -/
unsafe def valueOf (name : Name) (k : Nat) : IO String := do
  let env ← importModules #[{ module := name }] {}
  let asked ← IO.asTask (prio := .dedicated) do
    let value ← IO.ofExcept (env.evalConst Expr {} (.mkSimple s!"value{k}"))
    return toString value
  let said ← IO.ofExcept (← IO.wait asked)
  env.freeRegions
  return said

unsafe def run : IO Unit := do
  initSearchPath (← findSysroot) ["."]
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean.Util.ReplaceExpr }] {} (loadExts := true)
  for text in [errors, steps] do
    for said in (← elaborated env text).2 do IO.print said
  -- (more than slean keeps the functions of at once)
  for k in [0:12] do
    let name := Name.mkSimple s!"Kept{k}"
    let text := s!"open Lean\ndef value{k} : Expr :=\n  (mkApp (mkConst `a) (mkConst `b)).replace fun e => if e.isConst then some (mkConst `k{k}) else none"
    let (made, said) ← elaborated (env.setMainModule name) text
    for said in said do IO.print said
    let file := s!"{name}.olean"
    writeModule made file
    IO.println (← valueOf name k)
    IO.FS.writeFile file ""

@[implemented_by run] opaque runSafe : IO Unit
def main : IO Unit := runSafe
