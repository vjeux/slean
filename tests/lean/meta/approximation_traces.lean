import Lean
/-!
spec 027 FR67: what `trace.Meta.isDefEq` shows of the approximations for a metavariable applied to what isn't a pattern: one argument
after the other compared (`foApprox`), and the constant function (`constApprox`): when it's tried though it isn't allowed, what's left of
the arguments at each step, and what is assigned. Each question under the three settings that `Meta` has for them.
-/
open Lean Meta

def Tactic (α : Type) := List α
def ITactic := Tactic Unit

def exactly (x : MetaM Bool) : MetaM Bool :=
  withConfig ({ · with foApprox := false, ctxApprox := false, quasiPatternApprox := false, constApprox := false }) x

/-- Whether `f` applied to `args` is `v`, and `f` then: with nothing approximated, with `approxDefEq` and with `fullApproxDefEq`. -/
def ask (f : MetaM Expr) (args : Array Expr) (v : Expr) : MetaM Unit := do
  for (how, approx) in [("exactly", exactly), ("approximately", approxDefEq), ("all approximations", fullApproxDefEq)] do
    let s ← saveState
    let f ← f
    let yes ← withOptions (·.setBool `trace.Meta.isDefEq true) <| approx <| isDefEq (mkAppN f args) v
    let says ← addMessageContextFull m!"{how}: {yes}, {← instantiateMVars f}"
    s.restore
    logInfo says

run_meta
  let nat := mkConst ``Nat
  let toType ← mkArrow (.sort 1) (.sort 1)
  let toNat ← mkArrow nat nat
  let new (ty : Expr) : MetaM Expr := mkFreshExprMVar ty (userName := `f)
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => do
    -- no argument is a variable
    ask (new toNat) #[mkNatLit 1] (mkNatLit 2)
    ask (new toNat) #[mkNatLit 1] (mkNatAdd a b)
    -- a definition is unfolded for one more try
    ask (new toType) #[mkConst ``Unit] (mkConst ``ITactic)
    ask (new toType) #[nat] (mkConst ``ITactic)
    -- a variable, then what isn't one
    ask (new (← mkArrow nat toNat)) #[a, mkNatLit 1] (mkNatAdd a b)
    ask (new (← mkArrow nat toNat)) #[a, a] (mkNatAdd a a)
    ask (new (← mkArrow nat (← mkArrow nat toNat))) #[a, b, a] (mkNatAdd a b)
    -- a value that isn't beta reduced
    ask (new toNat) #[mkNatLit 1] (.app (.lam `x nat (mkNatAdd (.bvar 0) (mkNatLit 3)) .default) b)
    -- arguments and values with metavariables that have values
    let m ← new nat
    m.mvarId!.assign (mkNatLit 5)
    ask (new toNat) #[m] (mkNatAdd m b)
  -- the variable `a` is one of the metavariable's own context, `c` isn't
  withLocalDeclD `a nat fun a => do
    let f ← new (← mkArrow nat toNat)
    withLocalDeclD `c nat fun c => do
      ask (pure f) #[a, mkNatLit 1] (mkNatAdd a (mkNatLit 7))
      ask (pure f) #[c, mkNatLit 1] (mkNatAdd c a)
      withLocalDeclD `d nat fun d => ask (pure f) #[c, mkNatLit 1] (mkNatAdd c d)
  -- a goal with one argument to fill, as under a binder
  withLocalDeclD `P (← mkArrow nat (.sort 0)) fun P => do
    let f ← mkFreshExprMVarAt (← getLCtx) (← getLocalInstances) (← mkArrow nat (.sort 0)) (numScopeArgs := 1)
    ask (pure f) #[mkNatLit 1] (mkApp P (mkNatLit 2))
    ask (pure f) #[mkNatLit 1] (mkApp P (mkNatLit 1))
