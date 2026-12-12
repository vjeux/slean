import Lean
open Lean Meta

/-! DiscrTree.Key.arity, DiscrTree.insertIfSpecific and throwLetTypeMismatchMessage against
Lean: key arities (constant, projection, arrow, star), insertion skipped for `*` and `Eq * * *`
paths and done otherwise, and the let/have type-mismatch message. -/

@[noinline] def insertN (d : DiscrTree Nat) (e : Expr) (v : Nat) : MetaM (DiscrTree Nat) :=
  d.insertIfSpecific e v

#eval show MetaM Unit from do
  IO.println s!"{(DiscrTree.Key.const ``Nat.add 2).arity} {(DiscrTree.Key.proj ``Prod 0 3).arity} {DiscrTree.Key.arrow.arity} {DiscrTree.Key.star.arity}"
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let d : DiscrTree Nat := {}
  let d ← insertN d m 1
  let d ← insertN d (← mkEq m m) 2
  let d ← insertN d (← mkAppM ``Nat.succ #[m]) 3
  IO.println s!"{(← d.getUnify (← mkAppM ``Nat.succ #[mkNatLit 1])).size} {d.toArray.size}"
  withLetDecl `x (mkConst ``Nat) (mkConst ``Bool.true) fun x => do
    try throwLetTypeMismatchMessage x.fvarId! catch e => IO.println s!"{← e.toMessageData.toString}"
  withLetDecl `y (mkConst ``Nat) (mkConst ``Bool.false) (nondep := true) fun y => do
    try throwLetTypeMismatchMessage y.fvarId! catch e => IO.println s!"{← e.toMessageData.toString}"
