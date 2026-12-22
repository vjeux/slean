-- #23 / F6: non-MData BlockTc::whnf recursor must match stock leanchecker
structure Box where
  val : Nat
def useF (P : Prop) (_ : P) : Prop := True
inductive Foo : Nat → Prop
  | base : Foo 0
  | step :
      (f : @Box.rec (fun _ => Prop) (fun v => (n : Nat) → Foo (v + n)) ((fun b : Box => b) ⟨0⟩)) →
      useF (Foo 0) (f 0) →
      Foo 1
#print axioms Foo.rec
