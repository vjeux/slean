-- #26: BlockTc::whnf must preserve MData through Quot.lift head for official leanchecker
def q : Type → Type :=
  Quot.lift (r := fun (_ _ : Unit) => True) (fun _ => fun α => α → Prop) (fun _ _ _ => rfl) (Quot.mk _ ())
inductive BarQuot : q (@& Nat) where
  | mk (n : Nat) : BarQuot n
