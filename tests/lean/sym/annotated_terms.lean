import Lean
import Std.Tactic.BVDecide
/-!
spec 023 FR100: `cbv`, `bv_normalize` and `grind` on goals with metadata around the function of an application (`(mdata Eq) a b`), which
Lean's `match_expr` goes through. slean's `evalGround` had a list of the functions it knows, asked first and without looking under
metadata: `cbv` left `(mdata Not) True` to a slower way, and `bv_normalize` left the first goal open.
-/
open Lean Meta Elab Tactic
partial def heads (e : Expr) : Expr := match e with
  | .app (.const c us) a => .app (.mdata (KVMap.empty.insert `tag (.ofBool true)) (.const c us)) (heads a)
  | .app f a => .app (heads f) (heads a)
  | .forallE n d b bi => .forallE n (heads d) (heads b) bi
  | .lam n d b bi => .lam n (heads d) (heads b) bi
  | e => e
/-- The goal with metadata around the function of every application of a constant. -/
elab "annotate" : tactic => do
  let g ← getMainGoal
  replaceMainGoal [← g.replaceTargetDefEq (heads (← instantiateMVars (← g.getType)))]
set_option pp.mdata true
set_option pp.proofs true
theorem c1 {α : Type} {b : Bool} {a a' : α} : b = true → (bif b then a else a') = a := by annotate; intros; bv_normalize
theorem c2 {n : Nat} (x : BitVec n) : ¬ (x < x) := by annotate; intros; bv_normalize
theorem c3 (x : BitVec 8) : x + 0#8 = x ∧ x &&& x = x := by annotate; bv_normalize
theorem c4 : (¬ True) = False := by annotate; cbv
theorem c5 : 2 + 3 = 5 := by annotate; cbv
theorem c6 : (3 : Int) * 4 - 2 = 10 := by annotate; cbv
theorem c7 : (3#8 + 4#8).toNat = 7 := by annotate; cbv
theorem c8 (x y : Nat) (f : Nat → Nat) : x = y → f (x + 0) = f (2 * y - y) := by annotate; grind
theorem c9 (x y : Int) (f : Int → Int) : 2 * x = 2 * y → f (x + 0) = f (3 * y - 2 * x) := by annotate; grind
theorem c10 (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by annotate; grind
#print c1
#print c2
#print c3
#print c4
#print c5
#print c6
#print c7
#print c8
#print c9
#print c10

/-! A function whose name is written with a dot isn't the function of that name in a namespace. -/
def «Nat.gcd» (_ _ : Nat) : Nat := 7
example : «Nat.gcd» 4 6 = 7 := by cbv
example : «Nat.gcd» 4 6 = 7 := by grind [«Nat.gcd»]
example : «Nat.gcd» 4 6 = 2 := by cbv
