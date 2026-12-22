-- #26: BlockTc::whnf must preserve MData through Proj head for official leanchecker
def p : (Type → Type) × Unit := (fun α => α → Prop, ())
inductive BarProj : p.1 (@& Nat) where
  | mk (n : Nat) : BarProj n
