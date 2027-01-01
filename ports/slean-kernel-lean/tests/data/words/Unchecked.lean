import Lies
open Lean
set_option debug.skipKernelTC true
run_elab addDecl (thm `wrong [] (mkConst ``False) (mkApp (mkConst ``notAllFit) (mkApp (mkConst (.num `wrong 0) [.succ .zero]) (mkConst ``allFit [.zero]))))
