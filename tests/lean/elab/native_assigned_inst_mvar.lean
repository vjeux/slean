/-!
spec 027 FR28: `try_synthesize_inst_mvars` MUST still synthesize and unify `oldVal =?= val` for
an instance metavariable already assigned by `propagateExpectedType` or argument unification
(matching `Lean.Elab.Term.synthesizeInstMVarCore`, `TermElabM.lean:1239-1273`), so inner
metavariables such as `?mγ` in `Mathlib.Probability.Kernel.Disintegration.StandardBorel`
(`@fst α β ℝ mα mβ ?mγ (κ.map (Prod.map id (embeddingReal Ω)))`) are resolved.
-/

class MS (α : Type) where dummy : Unit
instance instProdMS {α β : Type} [MS α] [MS β] : MS (α × β) := ⟨()⟩
opaque MyReal : Type
instance instRealMS : MS MyReal := ⟨()⟩

opaque Ker (α β : Type) [MS α] [MS β] : Type
axiom fst {α β γ : Type} {mα : MS α} {mβ : MS β} {mγ : MS γ}
    (κ : @Ker α (β × γ) mα (@instProdMS β γ mβ mγ)) : @Ker α β mα mβ
axiom map {α β γ : Type} {mα : MS α} {mβ : MS β} [mγ : MS γ]
    (κ : @Ker α β mα mβ) (f : β → γ) : @Ker α γ mα mγ
axiom compProd {α β γ : Type} {mα : MS α} {mβ : MS β} {mγ : MS γ}
    (κ : @Ker α β mα mβ) (η : @Ker (α × β) γ (@instProdMS α β mα mβ) mγ) :
    @Ker α (β × γ) mα (@instProdMS β γ mβ mγ)
axiom embed (Ω : Type) : Ω → MyReal

theorem test_sb {α β Ω : Type} {mα : MS α} {mβ : MS β} {mΩ : MS Ω}
    (κ : Ker α (β × Ω)) (η : Ker (α × β) MyReal)
    (hη : compProd (fst (map κ (Prod.map (id : β → β) (embed Ω)))) η
        = map κ (Prod.map (id : β → β) (embed Ω))) :
    compProd (fst (map κ (Prod.map (id : β → β) (embed Ω)))) η
      = map κ (Prod.map (id : β → β) (embed Ω)) := hη

set_option pp.all true
#check @test_sb
