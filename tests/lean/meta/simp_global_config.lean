import Lean
open Lean Meta

/-! withSimpGlobalConfig against Lean: the action runs under the configuration for global simp
theorems (reducible transparency, no iota, no projection reduction, no zetaDelta), restored
afterwards. -/

#eval show MetaM Unit from do
  let before ← getTransparency
  let inside ← withSimpGlobalConfig do
    let c ← getConfig
    return (← getTransparency, c.iota, c.zetaDelta)
  IO.println s!"{repr before} / {repr inside.1} iota={inside.2.1} zetaDelta={inside.2.2} / after {repr (← getTransparency)}"
