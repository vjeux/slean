import IsFalse
open Lean
/-! The second name of each two is imported, and the first one is this file's own. -/
run_elab
  for (n, _) in names, i in [0 : names.length] do
    try addDecl (prop n [] (mkConst ``True))
    catch _ => logInfo m!"names {i}: not declared"
    let value := mkApp (mkConst (.num `isFalse i)) (.app (.lam `h (mkConst n) (.bvar 0) .default) (mkConst ``True.intro))
    match (← getEnv).toKernelEnv.addDeclCore 0 1000 (thm `wrong (mkConst ``False) value) none with
    | .ok _ => logInfo m!"names {i}: accepted"
    | .error _ => logInfo m!"names {i}: refused"
