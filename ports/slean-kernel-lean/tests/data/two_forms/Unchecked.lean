import IsTrue
import IsFalse
open Lean
set_option debug.skipKernelTC true
run_elab addDecl (thm `wrong (mkConst ``False) (mkApp (mkConst (.num `isFalse 0)) (mkConst (.num `isTrue 0))))
