import IsTrue
import IsFalse
open Lean
/-! Each of these proves `False` to whom two numbers are one that are two to Lean; the last one is right. -/
def says (what : String) (name : Name) (type value : Expr) : CoreM Unit := do
  if (← getEnv).contains name then throwError "{name} is there"
  match (← getEnv).toKernelEnv.addDeclCore 0 1000 (thm name type value) none with
  | .ok _ => logInfo m!"{what}: accepted"
  | .error _ => logInfo m!"{what}: refused"
run_meta
  let wrong (what : String) := says what `wrong (mkConst ``False)
  for i in [0 : names.length] do
    wrong s!"names {i}" (mkApp (mkConst (.num `isFalse i)) (mkConst (.num `isTrue i)))
  wrong "universe parameters" (mkApp (mkConst ``notD) (mkConst ``allFit [1]))
  let same (e : Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) e
  wrong "a literal" (mkApp (mkConst ``notFive) (same (mkRawNatLit (2 ^ 31 + 5))))
  wrong "a literal by itself" (mkApp (mkConst ``notFive) (same (mkConst `five)))
  says "the usual one" `right (mkConst usual) (mkConst ``True.intro)
