import Lean
import Std.Internal.Do
/-!
spec 023 FR99: `Expr.instantiateLevelParams` without parameters gives back the term itself. slean's walked it for some callers, which
simplifies its levels: the rule `Sym.mkBackwardRuleFromExpr` makes of a proof had `p + 1` where Lean's has `max 1 (p + 1)`, and so had the
proofs `vcgen` writes.
-/
open Lean Meta
universe u v
axiom F.{a, b} (α : Type a) (m : Type a → Type b) (x : PUnit.{max (a+1) (b+1)}) : Prop
axiom G.{a, b} {α : Type a} {m : Type a → Type b} (h : ∀ x : PUnit.{max (a+1) (b+1)}, F α m x) : F α m ⟨⟩
def lv (e : Expr) : String := toString <| Id.run do
  let mut out : Array String := #[]
  for l in (collect e #[]) do out := out.push (toString l)
  return out
where collect (e : Expr) (acc : Array Level) : Array Level := match e with
  | .const _ us => us.foldl (fun a u => a.push u) acc
  | .app f a => collect a (collect f acc)
  | .lam _ t b _ | .forallE _ t b _ => collect b (collect t acc)
  | .sort u => acc.push u
  | .mdata _ e | .proj _ _ e => collect e acc
  | _ => acc
def go (p : Level) : MetaM Unit := do
  withLocalDeclD `m (← mkArrow (.sort 1) (.sort (.succ p))) fun m => do
    let c ← mkConstWithFreshMVarLevels ``G
    let ty ← inferType c
    let (xs, _, concl) ← forallMetaTelescope ty
    let goal := mkApp3 (mkConst ``F [0, p]) (mkConst ``Nat) m (mkConst ``PUnit.unit [mkLevelMax 1 (.succ p)])
    IO.println s!"isDefEq {← isDefEq concl goal}"
    IO.println s!"concl: {lv (← instantiateMVars concl)}"
    let prf := mkAppN c xs
    IO.println s!"proof: {lv (← instantiateMVars prf)}"
    IO.println s!"its type: {lv (← instantiateMVars (← inferType prf))}"
    let h := xs[2]!
    IO.println s!"h's type: {lv (← instantiateMVars (← inferType h))}"
    let r ← abstractMVars prf
    IO.println s!"abstractMVars: {lv r.expr} {r.paramNames}"
    let r ← abstractMVars (← inferType prf)
    IO.println s!"abstractMVars of the type: {lv r.expr}"
    let mv ← mkFreshExprMVar none
    IO.println s!"isDefEq {← isDefEq mv (← inferType h)}"
    IO.println s!"assigned: {lv (← instantiateMVars mv)}"
    let hint ← mkExpectedTypeHint prf (← inferType prf)
    IO.println s!"hint: {lv (← instantiateMVars hint)}"
    let hh ← mkAppM ``id #[h]
    IO.println s!"mkAppM: {lv (← instantiateMVars hh)}"
    let hh ← mkAppM ``And.intro #[prf, prf]
    IO.println s!"mkAppM: {lv (← instantiateMVars hh)}"
    let r ← abstractMVars hh
    IO.println s!"abstractMVars: {lv r.expr}"
    let r ← Sym.mkBackwardRuleFromExpr r.expr r.paramNames.toList
    IO.println s!"rule: {lv r.expr} type {lv r.pattern.pattern} {r.pattern.varTypes.map lv}"
run_meta go (.param `p)
run_meta go 0
run_meta go (.succ (.param `p))

/-! The proof `vcgen` writes. -/
set_option experimental.vcgen true
set_option grind.warning false
open Lean.Order Std.Internal.Do
theorem fr [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts] (n : Nat) :
    ⦃ fun s => ⌜s = n⌝ ⦄ (do let a ← get; set (a + 1); pure a : StateT Nat m Nat) ⦃ fun r s => ⌜r = n ∧ s = n + 1⌝ ⦄ := by
  vcgen <;> simp_all
set_option pp.universes true in
set_option pp.proofs true in
set_option pp.explicit true in
#print fr
