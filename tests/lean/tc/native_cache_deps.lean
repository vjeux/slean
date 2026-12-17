import Lean

/-!
spec 020 FR10: the native resolution answers as Lean's search, and the cache entries its answers
leave depend on what Lean's would. A resolution's cached `none` stops holding once a scoped
unification hint, a scoped instance or a scoped `reducible` attribute comes into effect (the
answer's recorded dependencies: the unification hints' generation, the instances' generation, the
declaration change log), and its later `some` once the scope is gone; the native engine's own
memos (a goal's discrimination tree candidates kept across environments) follow the same changes.
-/

open Lean Meta Elab Command

structure Magma where
  α   : Type
  mul : α → α → α

def Nat.Magma : Magma := ⟨Nat, Nat.mul⟩

class K2 (α β : Type) where

instance (α : Type) : K2 α α := ⟨⟩

namespace Algebra
scoped unif_hint (s : Magma) where
  s =?= Nat.Magma |- s.α =?= Nat
end Algebra

/-- `K2 Nat.Magma.α Nat` resolves only with the scoped hint. -/
def hintQuery : Expr :=
  mkApp2 (mkConst ``K2) (mkApp (mkConst ``Magma.α) (mkConst ``Nat.Magma)) (mkConst ``Nat)

/-- info: false true false -/
#guard_msgs in
run_meta do
  let before := (← synthInstance? hintQuery).isSome
  (pushScope : CoreM Unit)
  (activateScoped `Algebra : CoreM Unit)
  let active := (← synthInstance? hintQuery).isSome
  (popScope : CoreM Unit)
  let after := (← synthInstance? hintQuery).isSome
  logInfo m!"{before} {active} {after}"

class K (α : Type) where

namespace Foo
scoped instance : K Nat := ⟨⟩
end Foo

/-- info: false true false -/
#guard_msgs in
run_meta do
  let q := mkApp (mkConst ``K) (mkConst ``Nat)
  let before := (← synthInstance? q).isSome
  (pushScope : CoreM Unit)
  (activateScoped `Foo : CoreM Unit)
  let active := (← synthInstance? q).isSome
  (popScope : CoreM Unit)
  let after := (← synthInstance? q).isSome
  logInfo m!"{before} {active} {after}"

class KR (α : Type) where

instance : KR Nat := ⟨⟩

/-- A wrapper whose class resolution goes through `Nat` only while it is reducible (Lean's cache
keeps `KP (List T)`'s answer across the scope: the subgoal's change is not among its dependencies). -/
def T := Nat

class KP (α : Type) where

instance (α : Type) [KR α] : KP (List α) := ⟨⟩

namespace Bar
set_option allowUnsafeReducibility true in
attribute [scoped reducible] T
end Bar

/-- info: false true false / false false false -/
#guard_msgs in
run_meta do
  let q := mkApp (mkConst ``KR) (mkConst ``T)
  let qp := mkApp (mkConst ``KP) (mkApp (mkConst ``List [Level.one]) (mkConst ``T))
  let before := (← synthInstance? q).isSome
  let beforeP := (← synthInstance? qp).isSome
  (pushScope : CoreM Unit)
  (activateScoped `Bar : CoreM Unit)
  let active := (← synthInstance? q).isSome
  let activeP := (← synthInstance? qp).isSome
  (popScope : CoreM Unit)
  let after := (← synthInstance? q).isSome
  let afterP := (← synthInstance? qp).isSome
  logInfo m!"{before} {active} {after} / {beforeP} {activeP} {afterP}"
