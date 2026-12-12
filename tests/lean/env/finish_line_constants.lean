import Lean
open Lean Meta

/-!
spec 016 FR37: computed constants that now have Rust behind them (their modules initialize through
`init!`). Each prints the value the module's initializer computed, which must match the reference.
-/

#eval simpGlobalConfig.key
#eval (simpGlobalConfig.config.iota, simpGlobalConfig.config.zetaDelta, simpGlobalConfig.config.beta,
  simpGlobalConfig.config.zeta, simpGlobalConfig.config.proj == .no,
  simpGlobalConfig.config.transparency == .reducible, simpGlobalConfig.config.unificationHints,
  simpGlobalConfig.config.proofIrrelevance, simpGlobalConfig.config.offsetCnstrs,
  simpGlobalConfig.config.etaStruct == .all, simpGlobalConfig.config.univApprox,
  simpGlobalConfig.config.zetaUnused, simpGlobalConfig.config.zetaHave)
#eval Lean.Elab.Tactic.Do.SpecAttr.simpSPredConfig.key
#eval (Lean.Elab.Tactic.VCGen.SpecAttr.explicitSpecPrio, Lean.Elab.Tactic.VCGen.SpecAttr.starSpecPrio,
  Lean.Elab.Tactic.VCGen.SpecAttr.unfoldSpecPrio)
#eval Lean.Elab.Tactic.Do.SpecAttr.mkSpecExt.name
#eval Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecExt.name
