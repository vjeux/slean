/-! spec 020 FR10: native type class resolution compares its table's keys, its answers and its
cache's keys as Lean's `HashMap Expr` does, with `Expr.eqv` (binder names and binder infos
ignored): the second subgoal `P (fun y => y)` finds the entry of the first, `P (fun x => x)`, and
its answer is that entry's, `instP fun x => x`, as in Lean. -/

class P (f : Nat → Nat) : Prop

instance instP (f : Nat → Nat) : P f := ⟨⟩

class Q (a b : Nat → Nat) : Prop

instance instQ (a b : Nat → Nat) [P a] [P b] : Q a b := ⟨⟩

set_option pp.explicit true
set_option pp.funBinderTypes true
#synth Q (fun x => x) (fun y => y)
#synth Q (fun (x : Nat) => x + 1) (fun (y : Nat) => y + 1)
#synth Q (fun ⦃x : Nat⦄ => x) (fun (y : Nat) => y)
