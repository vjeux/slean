module
public import Lean
public meta import Lean
open Lean Meta Elab Command

/-! `simp` where only what a `module` shows to others is seen (`withExporting`). In two places Lean looks at everything that the module
has all the same (`withoutExporting`): where `letToHave` type-checks a term, and where a hypothesis becomes a theorem under
`contextual`. After that it sees as before. -/

/-! `letToHave`, by name and by `simp`: the value of `M` isn't shown, that of `E` is. -/

public def M : Nat := 5
public axiom z : Fin M
@[expose] public def E : Nat := 5
public axiom w : Fin E

meta def aLet (arg : Name) : MetaM Expr := do
  let fin5 := mkApp (mkConst ``Fin) (mkNatLit 5)
  let body := mkNatAdd (mkApp2 (mkConst ``Fin.val) (mkNatLit 5) (.bvar 0)) (.bvar 1)
  return .letE `x (mkConst ``Nat) (mkNatLit 0) (mkApp (.lam `y fin5 body .default) (mkConst arg)) false

meta def askLet (exporting : Bool) (arg : Name) : MetaM Unit := do
  withExporting (isExporting := exporting) do
    let e ← aLet arg
    let h ← letToHave e
    let cfg : Simp.Config := { zeta := false, zetaHave := false, beta := false }
    let ctx ← Simp.mkContext cfg (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← Simp.main e ctx
    logInfo m!"{exporting} {arg}: {h.isLet && h.letNondep!} {r.expr.isLet && r.expr.letNondep!} {(← getEnv).isExporting}"

run_meta askLet false ``z
run_meta askLet true ``z
run_meta askLet false ``w
run_meta askLet true ``w

/-! A hypothesis: the values of `NotTwo` and `Both` aren't shown, that of `NotThree` is. What comes of `Both` is a projection of the
hypothesis, whose type can't be worked out any more. -/

@[reducible] public def NotTwo (a : Nat) : Prop := ¬a = 2
@[reducible] public def Both (a b : Nat) : Prop := a = 2 ∧ b = 2
@[reducible, expose] public def NotThree (a : Nat) : Prop := ¬a = 3

meta def ask (exporting : Bool) (e : MetaM Expr) : MetaM Unit := do
  withExporting (isExporting := exporting) do
    let e ← e
    let ctx ← Simp.mkContext { contextual := true } (simpTheorems := #[{}]) (congrTheorems := ← getSimpCongrTheorems)
    let said ← try
        let (r, _) ← simp e ctx
        pure m!"{r.expr}"
      catch ex => pure m!"throws: {ex.toMessageData}"
    logInfo m!"{exporting}: {said} {(← getEnv).isExporting}"

/-- `∀ a b : Nat, p a → q a` -/
meta def under (p : Expr → Expr → Expr) : MetaM Expr :=
  withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `b (mkConst ``Nat) fun b => do
    let eqs := (← mkEq a (mkNatLit 2), ← mkEq a (mkNatLit 3), ← mkEq b (mkNatLit 2))
    mkForallFVars #[a, b] (← mkArrow (p a b) (mkAnd eqs.1 (mkAnd eqs.2.1 eqs.2.2)))

run_meta ask false (under fun a _ => mkApp (mkConst ``NotTwo) a)
run_meta ask true (under fun a _ => mkApp (mkConst ``NotTwo) a)
run_meta ask false (under fun a _ => mkApp (mkConst ``NotThree) a)
run_meta ask true (under fun a _ => mkApp (mkConst ``NotThree) a)
run_meta ask false (under fun a b => mkApp2 (mkConst ``Both) a b)
run_meta ask true (under fun a b => mkApp2 (mkConst ``Both) a b)
