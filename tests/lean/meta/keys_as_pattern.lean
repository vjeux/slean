import Lean
open Lean Meta

/-! DiscrTree.keysAsPattern against Lean: the keys of terms read back as patterns (constants
with universe parameters and arguments, nested applications in parentheses, stars, literals,
arrows, projections, a free variable), and leftover keys ignored. -/

structure P where
  x : Nat
  y : Nat

def showKeys (e : Expr) : MetaM Unit := do
  let keys ← DiscrTree.mkPath e
  IO.println s!"{← (← addMessageContext (← DiscrTree.keysAsPattern keys)).toString}"

#eval show MetaM Unit from do
  showKeys (← mkAppM ``HAdd.hAdd #[mkNatLit 1, ← mkAppM ``Nat.succ #[mkNatLit 2]])
  showKeys (← mkAppM ``List.cons #[mkStrLit "a", ← mkAppOptM ``List.nil #[mkConst ``String]])
  showKeys (← mkArrow (mkConst ``Nat) (mkConst ``Bool))
  let m ← mkFreshExprMVar (mkConst ``Nat)
  showKeys (← mkAppM ``Nat.add #[m, m])
  withLocalDeclD `p (mkConst ``P) fun p => do
    showKeys (.proj ``P 1 p)
    showKeys (← mkAppM ``Nat.succ #[p.proj ``P 0])
  withLocalDeclD `f (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) fun f => do
    let keys ← DiscrTree.mkPath (mkApp f (mkNatLit 3))
    IO.println s!"{← (← addMessageContext (← DiscrTree.keysAsPattern keys)).toString}"
    IO.println s!"{← (← addMessageContext (← DiscrTree.keysAsPattern (keys ++ #[.star, .other]))).toString}"
    IO.println s!"{← (← addMessageContext (← DiscrTree.keysAsPattern #[.const ``Nat.add 2, .lit (.natVal 1)])).toString}"
