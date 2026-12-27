-- spec 040 FR133: a file that says what it finds of all that the others change. It says the same in a `lean` of its own, and in a process where they
-- have run and run beside it.
module
import all Lean.Shell
import Lean
open Lean Elab Command
partial def deep (n : Nat) : Nat := if n = 0 then 0 else 1 + deep (n - 1)
def panics (n : Nat) : Nat := if n = 0 then panic! "found" else n
macro "a_macro_of_this_file" : term => `(41 + 1)
-- what a thread finds: its stack holds a recursion, the kernel works on it, and its standard streams are the process's
def thread (env : Environment) (n : Nat) : IO String := do
  let length := mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) (mkApp (mkConst ``List.range) (toExpr 40))
  let steps := match Kernel.isDefEq env {} length (toExpr 40) with | .ok b => s!"{b}" | .error _ => "an error"
  let read := (← (← IO.getStdin).getLine).length
  IO.println "a thread's standard output"
  IO.eprintln "a thread's standard error"
  return s!"{deep n} {steps} {read}"
-- (first of all, so that what the threads print comes before every message)
run_cmd do
  let env ← getEnv
  let first ← IO.rand 0 1000000
  let tasks ← (Array.range 12).mapM fun i => IO.asTask (prio := if i % 2 = 0 then .default else .dedicated) (thread env (60000 + i))
  for t in tasks do logInfo m!"a thread: {← IO.ofExcept (← IO.wait t)}"
  logInfo m!"this thread: {← thread env 60000}"
  logInfo m!"the random numbers go on from the seed of `random.lean`: {first == (randNat (mkStdGen 7) 0 1000000).1}"
  logInfo m!"in the root directory: {(← IO.Process.getCurrentDir) == "/"}, places for modules: {(← searchPathRef.get).length}"
  logInfo m!"linters: {(← lintersRef.get).size}, attributes: {(← attributeMapRef.get).size}"
  logInfo m!"tokens: {(← Parser.builtinTokenTable.get).values.size}, categories: {(← Parser.builtinParserCategoriesRef.get).toList.length}"
theorem kernel : (List.range 400).foldl (· + ·) 0 = 79800 := by decide +kernel
theorem simplifies (p q r : Prop) (h : p ∧ q ∧ r) : r ∧ q ∧ p := by simp_all
#eval (Array.replicate (8 * 1024 * 1024) 0).size
#eval panics 0
#eval a_macro_of_this_file
