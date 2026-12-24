module
import Of.ByTheWay
import Of.Deep
meta import Of.ByTheWay
meta import Of.Deep
/-! `Of.ByTheWay` has `deep` of a module that this file doesn't have. -/
#guard byTheWay 1 == 1001
theorem right : byTheWay 1 = 1001 := by native_decide
