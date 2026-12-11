import Lean
open Lean Meta

/-! Simp.mkContext and Context.setConfig against Lean: `arith` kept once its support theorems
exist, `backward.dsimp.instances`, the clamped discharge depth, and the Meta and index
configurations derived from the simp configuration. -/

def showCtx (ctx : Simp.Context) : MetaM Unit := do
  IO.println s!"arith={ctx.config.arith} instances={ctx.config.instances} depth={ctx.maxDischargeDepth}"
  IO.println s!"meta: proj={repr ctx.metaConfig.config.proj} beta={ctx.metaConfig.config.beta} zeta={ctx.metaConfig.config.zeta} transparency={repr ctx.metaConfig.config.transparency}"
  IO.println s!"index: proj={repr ctx.indexConfig.config.proj} zetaDelta={ctx.indexConfig.config.zetaDelta} etaStruct={repr ctx.indexConfig.config.etaStruct}"

#eval show MetaM Unit from do
  showCtx (← Simp.mkContext { arith := true, maxDischargeDepth := 5000000000, zeta := false })
  showCtx (← Simp.mkContext { proj := false, zetaDelta := true, etaStruct := .none })

set_option backward.dsimp.instances true in
#eval show MetaM Unit from do
  let ctx ← Simp.mkContext {}
  showCtx ctx
  showCtx (← ctx.setConfig { beta := false, proj := false })
