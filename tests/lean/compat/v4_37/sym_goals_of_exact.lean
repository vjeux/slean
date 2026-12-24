import Lean

/-!
spec 027 FR47, GitHub #41. `sym => … exact k` leaves a goal with parts of the type of `k`, and `simp [x]` closes `f 0 = f 0` only where
the two sides are one object. That's so in Lean, since the type holds one `0`. An equal type that was met before has another one: a
thread that takes the proof up has met the statement's or an earlier proof's, or none, so without `Elab.async` nothing shows.

First 150 theorems, whose proofs go to other threads: with the type of `k` itself and with that of `k a`, which `inferType` makes.
Then #41's own proof, where an equal type or a part of it is met right before `exact`. And one that Lean refuses: the `0` of `k a 0` is
another one than that of `x : a = 0`.
-/

theorem use_imp {A B Pk : Prop} (k : (A → B) → Pk) (h : A → B) : Pk := k h

macro "ends_with " t:term : grind => `(grind| (apply use_imp; exact $t; intro x; simp [x]))

open Lean in
macro "theorems " n:num : command => do
  let mut all := #[]
  for i in [0:n.getNat] do
    let name (s : String) := mkIdent (.mkSimple s!"{s}{i}")
    all := all.push <| ← `(theorem $(name "whole") (a : Nat) (Pk : Prop) (f : Nat → Nat) (k : (a = 0 → f a = f 0) → Pk) : Pk := by
      sym +verbose => ends_with k)
    all := all.push <| ← `(theorem $(name "applied") (a : Nat) (Pk : Prop) (f : Nat → Nat) (k : ∀ n : Nat, (n = 0 → f n = f 0) → Pk) :
      Pk := by sym +verbose => ends_with (k a))
    all := all.push <| ← `(theorem $(name "beside") (a : Nat) (Pk : Prop) (f : Nat → Nat) (k : ∀ n : Nat, (n = 0 → f n = f 0) → Pk)
      (_h : f a = f 0 → f 0 = f a) : Pk := by sym +verbose => ends_with (k a))
  return ⟨mkNullNode all⟩

theorems 50

/-- error: `sym` has failed -/
#guard_msgs (error, substring := true) in
theorem two_zeros (a : Nat) (Pk : Prop) (f : Nat → Nat) (k : ∀ n m : Nat, (n = 0 → f n = f m) → Pk) : Pk := by
  sym => ends_with (k a 0)

/-! On one thread: `first` takes its first branch where the goal is closed, and the axioms say so. -/

open Lean Meta Elab Tactic

/-- `e` built again, each part another object. -/
partial def again : Expr → Expr
  | .app f a => .app (again f) (again a)
  | .forallE n d b i => .forallE n (again d) (again b) i
  | .const n us => .const n (us.map id)
  | .lit (.natVal n) => .lit (.natVal n)
  | .fvar x => .fvar ⟨x.name⟩
  | e => e

def meet (e : Expr) : MetaM Unit := do discard <| isDefEq (← mkFreshExprMVar (mkSort 0)) e

/-- `meets t` asks `isDefEq` about terms equal to the type of `t` (`(A → B) → Pk`) and to its parts, each of objects of its own. -/
syntax (name := meets) "meets " ident term : grind

open Lean.Elab.Tactic.Grind in
@[grind_tactic meets] def evalMeets : GrindTactic := fun stx => do
  (← getMainGoal).withContext do
    let t ← inferType (← Lean.Elab.Term.elabTerm stx[2] none)
    let .forallE _ d@(.forallE _ a b _) _ _ := t | throwError "a type of another form"
    let ts := match stx[1].getId with
      | `type => [t, again t]
      | `domain => [again d]
      | `left => [again a]
      | `right => [again b]
      | _ => []
    ts.forM (meet ·)

axiom cheat : False

-- `k` itself, and `k a`
macro "boom " i:ident " whole " part:ident : command => `(
  def $i : Nat := by
    first
    | (have _h : ∀ (a : Nat) (Pk : Prop) (f : Nat → Nat) (_ : (a = 0 → f a = f 0) → Pk), Pk := by
        intro a Pk f k
        sym =>
          apply use_imp
          meets $part k
          exact k
          intro x
          simp [x])
      exact cheat.elim
    | exact 2
  #print axioms $i)
macro "boom " i:ident " applied " part:ident : command => `(
  def $i : Nat := by
    first
    | (have _h : ∀ (a : Nat) (Pk : Prop) (f : Nat → Nat) (_ : ∀ n : Nat, (n = 0 → f n = f 0) → Pk), Pk := by
        intro a Pk f k
        sym =>
          apply use_imp
          meets $part (k a)
          exact k a
          intro x
          simp [x])
      exact cheat.elim
    | exact 2
  #print axioms $i)

boom w0 whole nothing
boom w1 whole type
boom w2 whole domain
boom w3 whole left
boom w4 whole right
boom a0 applied nothing
boom a1 applied type
boom a2 applied domain
boom a3 applied left
boom a4 applied right
