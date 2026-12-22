import Lean
open Lean Meta

/-! mkDiagSynthPendingFailure against Lean: no failures give the empty summary, failures give
one `type_class` trace node each. -/

#eval show MetaM Unit from do
  let s ← mkDiagSynthPendingFailure {}
  IO.println s!"empty: {s.data.size} max={s.max}"
  let f : PHashMap Expr MessageData := ({} : PHashMap Expr MessageData).insert (mkNatLit 1) m!"first failure" |>.insert (mkNatLit 2) m!"second failure"
  let s ← mkDiagSynthPendingFailure f
  IO.println s!"failures: {s.data.size} max={s.max}"
  for d in s.data do
    IO.println (← d.toString)
