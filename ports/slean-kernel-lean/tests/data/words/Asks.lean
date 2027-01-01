import Lies
open Lean
/-! Each of these proves `False` to whom `D.i.{1}` is `AllFit.{1, 0}`; the last two are right. -/
def says (what : String) (d : Declaration) : CoreM Unit := do
  match (← getEnv).toKernelEnv.addDeclCore 0 1000 d none with
  | .ok _ => logInfo m!"{what}: accepted"
  | .error _ => logInfo m!"{what}: refused"
run_meta
  let one : Level := .succ .zero
  for i in [0 : liars.length] do
    let all := mkApp (mkConst (.num `wrong i) [one]) (mkConst ``allFit [.zero])
    says s!"{i}" (thm `bad [] (mkConst ``False) (mkApp (mkConst ``notAllFit) all))
  says "the usual one" (thm `right [] (mkConst `usual [.zero]) (mkConst ``allFit [.zero]))
  says "what has none of them" (thm `right [] (allFit' .zero) (mkConst ``allFit [.zero]))
