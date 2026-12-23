import Lean
/-!
spec 027 FR55: a type class goal under a binder that a unification hint alone solves. The metavariables the hint makes are in
the local context of the search, with the binder's variable, as Lean's are; made in the question's own, they took no value
with that variable in it, and the goal failed.
-/
open Lean Meta

structure Mag where
  carrier : Type
  op : carrier → carrier → carrier
def finMag (n : Nat) : Mag := ⟨Fin (n + 1), fun a _ => a⟩
def fnMag (α β : Type) (b : β) : Mag := ⟨α → β, fun _ _ _ => b⟩

unif_hint finHint (n k : Nat) (m : Mag) where
  n =?= k
  m =?= finMag k ⊢ m.carrier =?= Fin (n + 1)

class Good (α : Type) where g : Nat
class Fam (F : Nat → Type) where f : Nat
class Two (α : Type) (n : Nat) where t : Nat

example (n : Nat) [h : ∀ m : Mag, Good m.carrier] : Good (Fin (n + 1)) := inferInstance
example [h : ∀ m : Mag, Good m.carrier] : ∀ n : Nat, Good (Fin (n + 1)) := inferInstance
example [h : ∀ m : Mag, Good m.carrier] [∀ (F : Nat → Type) [∀ n, Good (F n)], Fam F] : Fam fun n => Fin (n + 1) := inferInstance
example [h : ∀ (m : Mag) (n : Nat), Two m.carrier n] : ∀ n k : Nat, Two (Fin (n + 1)) k := inferInstance

run_meta do
  let nat := mkConst ``Nat
  let good := mkConst ``Good
  let all ← withLocalDeclD `m (mkConst ``Mag) fun m => do mkForallFVars #[m] (.app good (mkApp (mkConst ``Mag.carrier) m))
  let goal ← withLocalDeclD `n nat fun n => do mkForallFVars #[n] (.app good (.app (mkConst ``Fin) (← mkAdd n (mkNatLit 1))))
  withLocalDecl `h .instImplicit all fun h => do
    logInfo m!"{← synthInstance? goal} {h}"
    let r ← forallTelescope goal fun _ b => do
      let m ← mkFreshExprMVar (mkConst ``Mag)
      return m!"{← isDefEq (.app good (mkApp (mkConst ``Mag.carrier) m)) b} {(← instantiateMVars m).getAppFn}"
    logInfo r
    -- under a binder of `isDefEq`'s own
    let f ← mkFreshExprMVar (← mkArrow nat (mkConst ``Mag))
    let l := mkLambda `n .default nat (.app good (mkApp (mkConst ``Mag.carrier) (.app f (.bvar 0))))
    let r := mkLambda `n .default nat (.app good (.app (mkConst ``Fin) (mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat (mkApp2 (mkConst ``instHAdd [0]) nat (mkConst ``instAddNat)) (.bvar 0) (mkNatLit 1))))
    logInfo m!"{← isDefEq l r} {← instantiateMVars f}"
