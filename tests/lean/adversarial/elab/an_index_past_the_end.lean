module
public meta import Lean
import all Lean.Data.Json.Printer
import all Lean.Elab.PreDefinition.Mutual
import all Lean.Elab.PreDefinition.Structural.IndPred
import all Lean.Elab.PreDefinition.PartialFixpoint.Main
import all Lean.PrettyPrinter.Delaborator.TopDownAnalyze
/-!
spec 001 FR11, spec 002 FR36: `xs[i]!` past the end says "Error: index out of bounds" on the error output, as every such place of
compiled Lean does, and Lean goes on with the type's default. Each function here is called with an array that's too short; what it says
on the error output comes out as an `#eval`'s.
-/
open Lean Meta Elab

meta section

def nat : Expr := mkConst ``Nat

/-- What `x` prints, and how it ends. -/
def said (what : String) (x : MetaM String) : MetaM Unit := do
  let (out, r) ← IO.FS.withIsolatedStreams (observing x)
  IO.println s!"{what}: {out.trimAscii} {← match r with | .ok s => pure s | .error e => e.toMessageData.toString}"

-- a queue of JSON to print, where the values or the keys are missing
#eval said "a value" do return Json.compress.go (← pure "") { kinds := #[.json], values := #[], objectFieldKeys := #[] }
#eval said "a key" do return Json.compress.go (← pure "") { kinds := #[.objectField], values := #[.null], objectFieldKeys := #[] }

-- no function at all
#eval said "from one with one argument" <| Term.TermElabM.run' do
  Mutual.addPreDefsFromUnary ({}, #[]) #[] #[] { (default : PreDefinition) with declName := `one, type := nat, value := mkNatLit 1 }
  return s!"{(← getEnv).contains `one}"
#eval said "partial_fixpoint" <| Term.TermElabM.run' do partialFixpoint ({}, #[]) #[]; return "done"

-- a motive that's out of the positions
open Structural in
#eval said "a motive" <| withLocalDeclD `x nat fun x => do
  let info : RecArgInfo := { (default : RecArgInfo) with recArgPos := 0 }
  let ctx : Meta.IndPredBelow.RecursionContext := { belows := {}, motives := .insert {} x.fvarId! (3, x) }
  return s!"{← replaceIndPredRecApp info ctx 0 #[#[0]] x #[x]}"

-- a type of a metavariable's with fewer arguments than that of the argument
open PrettyPrinter.Delaborator TopDownAnalyze in
#eval said "out parameters" <|
  withLocalDeclD `F (.forallE `a (mkApp (.const ``outParam [2]) (.sort 1)) (.sort 1) .default) fun F =>
  withLocalDeclD `x (mkApp F nat) fun x => withLocalDeclD `y F fun y => do
    let ((), s) ← (inspectOutParams x y).run (default : TopDownAnalyze.Context) |>.run {}
    return s!"{s.postponed.size}"
