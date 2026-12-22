-- #17: inductive type reducing through delta must preserve MData for official leanchecker
def IdxTy (α : Type) : Type := α → Prop
inductive Bar17 : IdxTy (@& Nat) where
  | mk (n : Nat) : Bar17 n
