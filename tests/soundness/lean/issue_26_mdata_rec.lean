-- #26: BlockTc::whnf must preserve MData through Rec head for official leanchecker
def r : Type → Type :=
  Nat.rec (motive := fun _ => Type → Type) (fun α => α → Prop) (fun _ ih => ih) 2
inductive BarRec : r (@& Nat) where
  | mk (n : Nat) : BarRec n
