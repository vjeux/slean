import Lean
/-! `Kernel.whnf` and `Kernel.isDefEq` of `K`'s rule, where the proof's type has a metavariable: Lean's kernel leaves the proof as it is there (`to_cnstr_when_K`). (By
adversarial-tests.) -/
open Lean Meta
axiom h {α : Type} (x : α) : x = x
axiom hh {α : Type} (x : α) : HEq x x
axiom acc {α : Type} (r : α → α → Prop) (x : α) : Acc r x
def ask (what : String) (e : Expr) (r : Expr) : MetaM Unit := do
  let env ← getEnv
  let show' (e : Except Kernel.Exception Expr) : String := match e with | .ok e => toString e | .error _ => "error"
  let showB (e : Except Kernel.Exception Bool) : String := match e with | .ok e => toString e | .error _ => "error"
  IO.println s!"{what}: whnf {show' (Kernel.whnf env {} e)}; isDefEq {showB (Kernel.isDefEq env {} e r)}, turned round {showB (Kernel.isDefEq env {} r e)}"
run_meta do
  let nat := mkConst ``Nat
  let m : Expr := .mvar ⟨`m⟩
  let m2 : Expr := .mvar ⟨`m2⟩
  let f : Expr := .fvar ⟨`f⟩
  let rec' (T a b p : Expr) := mkAppN (mkConst ``Eq.rec [1, 1]) #[T, a, mkLambda `b .default T (mkLambda `h .default (mkApp3 (mkConst ``Eq [1]) T (a.liftLooseBVars 0 1) (mkBVar 0)) nat), mkNatLit 5, b, p]
  let five := mkNatLit 5
  let p (x : Expr) := mkApp2 (mkConst ``h) nat x
  ask "a number" (rec' nat (mkNatLit 1) (mkNatLit 1) (p (mkNatLit 1))) five
  ask "a metavariable" (rec' nat m m (p m)) five
  ask "a free variable" (rec' nat f f (p f)) five
  ask "a term with a metavariable" (rec' nat (mkApp (mkConst ``Nat.succ) m) (mkApp (mkConst ``Nat.succ) m) (p (mkApp (mkConst ``Nat.succ) m))) five
  ask "the type is a metavariable" (rec' m2 (mkNatLit 1) (mkNatLit 1) (mkApp2 (mkConst ``h) m2 (mkNatLit 1))) five
  ask "a metavariable among the parameters alone" (rec' nat m (mkNatLit 1) (mkApp2 (mkConst ``h) nat (mkNatLit 1))) five
  ask "a level's metavariable" (mkAppN (mkConst ``Eq.rec [1, .mvar ⟨`l⟩]) #[nat, mkNatLit 1, mkLambda `b .default nat (mkLambda `h .default (mkApp3 (mkConst ``Eq [.mvar ⟨`l⟩]) nat (mkNatLit 1) (mkBVar 0)) nat), five, mkNatLit 1, p (mkNatLit 1)]) five
  let isZero (x : Expr) := mkApp4 (mkConst ``Nat.rec [1]) (mkLambda `x .default nat nat) five (mkLambda `k .default nat (mkLambda `r .default nat (mkNatLit 6))) x
  ask "a case over it" (isZero (rec' nat m m (p m))) (mkNatLit 6)
  let and' (a b : Expr) := mkAppN (mkConst ``And.rec [1]) #[mkConst ``True, mkConst ``True, mkLambda `h .default (mkApp2 (mkConst ``And) (mkConst ``True) (mkConst ``True)) nat, mkLambda `a .default (mkConst ``True) (mkLambda `b .default (mkConst ``True) five), mkApp4 (mkConst ``And.intro) (mkConst ``True) (mkConst ``True) a b]
  ask "a pair of proofs" (and' m m2) five
  let trueRec (x : Expr) := mkAppN (mkConst ``True.rec [1]) #[mkLambda `h .default (mkConst ``True) nat, five, x]
  ask "True.rec of a metavariable" (trueRec m) five
  ask "True.rec of a free variable" (trueRec f) five
  let k := mkApp2 (mkConst ``Eq.refl [1]) nat m
  ask "Eq.refl of a metavariable" (rec' nat m m k) five
  ask "proofs" (p m) (mkApp2 (mkConst ``Eq.refl [1]) nat m)
  ask "metavariables" m m2
  ask "one metavariable" m m
