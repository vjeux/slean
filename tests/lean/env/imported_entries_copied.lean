import Lean.Compiler.IR.CompilerM
import Lean.Elab.Command
import Lean.Util.ShareCommon
/-!
spec 017 FR72: a function that copies an object whatever it is, `shareCommon`, copies a module's entries, also where nobody has read them
yet: the copy has as many as what it was made of, and as Lean's.
-/
open Lean Elab Command

/-- How many entries a module has of the table `ext`, and how many of all. -/
def many (d : ModuleData) (ext : Name) : Nat × Nat :=
  let of (p : Name → Bool) := d.entries.foldl (fun n (e, es) => if p e then n + es.size else n) 0
  (of (· == ext), of fun _ => true)

def dataOf (m : Name) : CommandElabM ModuleData := do
  let env ← getEnv
  let some i := env.getModuleIdx? m | throwError "no module {m}"
  return env.header.moduleData[i]!

run_cmd do
  let d ← dataOf `Init.ShareCommon
  let copy := _root_.ShareCommon.shareCommon' d
  logInfo m!"the copy: {many copy `Lean.IR.declMapExt}"
  logInfo m!"what it's made of: {many d `Lean.IR.declMapExt}"

-- the other one, with a state
run_cmd do
  let d ← dataOf `Init.Dynamic
  let copy := Lean.ShareCommon.shareCommon d
  logInfo m!"the copy: {many copy `Lean.IR.declMapExt}"
  logInfo m!"what it's made of: {many d `Lean.IR.declMapExt}"
