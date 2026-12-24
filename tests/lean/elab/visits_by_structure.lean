import Lean
/-!
spec 023 FR117: Lean's own walks through a term that go through a part once, by what it is and not by which object it is
(`MonadCacheT ExprStructEq`): what they do at a part shows it.
-/
open Lean Meta Elab

/-- What `forEachExprWithExposedLevelMVars` gives for the places in `e` that hold a universe metavariable. -/
def shown (e : Expr) : Term.TermElabM (Array String) := do
  let out ← IO.mkRef #[]
  Term.forEachExprWithExposedLevelMVars e fun e => do
    let e ← instantiateMVars e
    out.modify (·.push (toString (← ppExpr e)))
  out.get

set_option pp.mvars false
set_option pp.universes true

/-- A constant once more, as another object. -/
@[noinline] def copy : Expr → Expr
  | .const n us => .const n (us.map fun u => .mvar { name := u.mvarId!.name })
  | e => e

run_elab do
  let u ← mkFreshLevelMVar
  let unit := mkConst ``PUnit.unit [u]
  let ty := mkConst ``PUnit [u]
  let sort := mkSort u
  let one := mkRawNatLit 1
  let pair (a b : Expr) := mkApp4 (mkConst ``Prod.mk [u, u]) ty ty a b
  let terms : Array (String × Expr) := #[
    ("a constant", unit),
    ("a sort", sort),
    ("under an annotation", .mdata {} unit),
    ("an argument", mkApp (mkConst ``Nat.succ) unit),
    ("a head", mkApp2 (mkConst ``id [u]) ty one),
    ("two arguments", pair unit unit),
    ("two copies", pair unit (copy unit)),
    ("a binder's type", .lam `x ty (.bvar 0) .default),
    ("a binder's body", .lam `x (mkConst ``Nat) unit .default),
    ("a product", .forallE `x ty (copy ty) .default),
    ("a let", .letE `x ty unit unit false),
    ("a let's copies", .letE `x (copy ty) (copy unit) (pair (copy unit) (.bvar 0)) false),
    ("a projection", .proj ``Prod 0 (pair unit unit)),
    ("a sort in a product", .forallE `x sort (.sort 0) .default),
    ("no metavariable", mkConst ``PUnit.unit [.one])]
  for (what, e) in terms do
    logInfo m!"{what}: {(← shown e).toList}"

-- As a user meets it: what the error names is the whole application.
def shape.{u, v} (x : Nat) : String := (fun (_ : PUnit.{u}) (_ : PUnit.{v}) => s!"{x}") ⟨⟩ ⟨⟩
def g1 := #[1, 2].map shape

-- `Expr.resolveBinderNameHint`: of two equal bodies, the hint in the first one counts.
theorem pair_eq (p : (Nat → Nat) × (Nat → Nat)) (f : Nat → Nat) (h : ∀ x, p.1 x = f x) (h' : ∀ x, p.2 x = f x) :
    p = (fun x => binderNameHint x f (f x), fun y => binderNameHint y f (f y)) :=
  Prod.ext (funext h) (funext h')
example (p : (Nat → Nat) × (Nat → Nat)) (h : ∀ x, p.1 x = x + 1) (h' : ∀ x, p.2 x = x + 1) : p = (id, id) := by
  rw [pair_eq p (fun better => better + 1) h h']
  trace_state
  sorry
