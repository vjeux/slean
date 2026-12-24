import Lean

/-!
`dsimp` visits a `fun`, a `∀` or a `let` again when it's through with its parts (`dpost`, `transformWithCache`'s `visitPost`),
and does so where the binders' variables are still in the local context, with their local instances. Whoever gives `dsimp` a
method or a `dsimproc` finds them there, and a `dsimp` theorem with an instance argument can take one of those instances.
-/

open Lean Meta

axiom g : Nat → Nat
axiom P : Nat → Prop
class Small (n : Nat) : Prop where out : n < 9
axiom h (n : Nat) [Small n] : Nat

/-- The names of the variables, each `✝` left out, and how many of them are local instances. -/
def variables : MetaM String := do
  let mut names := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do names := names.push d.userName.eraseMacroScopes
  return s!"{names.toList}, {(← getLocalInstances).size} instances"

def seen (e : Expr) (cfg : Simp.Config := {}) (before := false) : MetaM Unit := do
  let calls ← IO.mkRef #[]
  let tell (e : Expr) : SimpM Simp.DStep := do
    if e.isLambda || e.isForall || e.isLet then calls.modify (·.push s!"  {e.ctorName}: {← variables}")
    return .continue
  let methods : Simp.Methods := if before then { dpre := tell } else { dpost := tell }
  let (r, _) ← Simp.dsimpMain e (← Simp.mkContext cfg) (methods := methods)
  IO.println s!"{← ppExpr r}"
  for c in ← calls.get do IO.println c

def nat := mkConst ``Nat
def g' (e : Expr) := mkApp (mkConst ``g) e
def small (e : Expr) := mkApp (mkConst ``Small) e

run_meta withLocalDeclD `a nat fun a => do
  -- one binder of each kind, and none
  seen (g' a)
  seen (mkLambda `x .default nat (g' (mkBVar 0)))
  seen (mkForall `x .default nat (mkApp (mkConst ``P) (mkBVar 0)))
  seen (mkLet `x nat a (g' (mkBVar 0))) { zeta := false }
  seen (mkHave `x nat a (g' (mkBVar 0))) { zeta := false }
  -- one that nothing uses goes away
  seen (mkLet `x nat a (g' a)) { zeta := false }
  -- several at once, and one in another
  seen (mkLambda `x .default nat (mkLambda `y .default nat (mkLambda `z .default nat (mkBVar 1))))
  seen (mkLambda `x .default nat (g' (mkApp (mkLambda `y .default nat (g' (mkBVar 0))) (mkBVar 0)))) { beta := false }
  seen (mkLambda `x .default (← mkArrow nat nat) (mkForall `y .default nat (mkLet `z nat (mkApp (mkBVar 1) (mkBVar 0))
    (mkApp (mkConst ``P) (mkBVar 0))))) { zeta := false }
  -- a local instance
  seen (mkLambda `n .default nat (mkLambda `i .instImplicit (small (mkBVar 0)) (mkApp2 (mkConst ``h) (mkBVar 1) (mkBVar 0))))
  -- before its parts, a binder's variables aren't there yet
  seen (mkLambda `x .default nat (mkLambda `y .default nat (mkBVar 1))) {} true

/-! A `dsimproc` of a file's own, which sees every term. -/

dsimproc_decl tells (_) := fun e => do
  if e.isLambda || e.isForall then logInfo m!"{e.ctorName}: {← variables}"
  return .continue

example (a : Nat) (f : (Nat → Nat) → Nat) (e : f (fun x => x + a) = 3) : f (fun x => x + (id a)) = 3 := by
  dsimp only [tells, id]
  exact e

example : ∀ x y : Nat, id x = y → x = id y := by
  dsimp only [tells, id]
  exact fun _ _ h => h

/-! One that goes by what it finds there: under a hypothesis like the `fun`'s own, `one` is written as `1`. -/

def one : Nat := 1
dsimproc_decl underItself (fun _ => _) := fun e => do
  let .lam n d b bi := e | return .continue
  unless b.isConstOf ``one do return .continue
  for l in ← getLCtx do
    if l.type == d && !l.isImplementationDetail then return .done (.lam n d (mkNatLit 1) bi)
  return .continue

example (Q : (3 < 9 → Nat) → Prop) (h : Q fun _ => 1) : Q fun _ => one := by
  dsimp only [underItself]
  exact h

/-! A theorem about a `fun` that needs an instance: the one that the `fun` itself brings is there. -/

theorem one_eq [Small 7] : (fun _ : Small 7 => one) = fun _ => 1 := rfl

example (Q : (Small 7 → Nat) → Prop) (h : Q fun _ => 1) : Q fun _ => one := by
  dsimp only [one_eq]
  exact h

/-- error: `dsimp` made no progress -/
#guard_msgs in
example (Q : (Small 8 → Nat) → Prop) (h : Q fun _ => 1) : Q fun _ => one := by
  dsimp only [one_eq]
  exact h
