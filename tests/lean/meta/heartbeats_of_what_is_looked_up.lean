import Lean
/-! spec 001 FR5: before `Meta` works something out it looks into its caches. slean's engine has terms of its own, so it writes the
term as one of Lean's objects for that, and compares it with the filed one. Lean has the object already: that's slean's work
alone, and none of it is a heartbeat. (Until Dec 28, 2026 it was, and how much depended on which of the objects the thread still
had from the commands before: `stdMap_apply` of quantum-topology, which takes 180 thousand in Lean 4.33.1, took 155 to 210
thousand and was refused now and then.) Each question here counts no more than the most that stock Lean 4.33.1 to 4.37.1 takes for
it; the least is 7,390, 7,806 and 2,374. -/
open Lean Meta

structure S where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat)
  (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Nat)
def g (x y : Nat) : Nat := x + y
class C (n : Nat) : Prop
instance (n : Nat) : C n where
class L (n : Nat) where
  val : Nat

def beats (x : MetaM Unit) : MetaM Nat := do
  let h0 ← IO.getNumHeartbeats
  x
  return (← IO.getNumHeartbeats) - h0

def ask (what : String) (most : Nat) (xs : Array Expr) (f : Expr → MetaM Unit) : MetaM Unit := do
  let n ← beats (xs.forM f)
  IO.println s!"{what}: {if n ≤ most then "right" else s!"{n}, too many"}"

run_meta do
  let nat := mkConst ``Nat
  let numbers := (Array.range 40).map mkRawNatLit
  let body := mkAppN (mkConst ``S.mk) (numbers.map fun i => mkApp2 (mkConst ``g) (.bvar 0) i)
  let val := Expr.lam `x nat body .default
  addAndCompile (.defnDecl (← mkDefinitionValInferringUnsafe `s [] (← mkArrow nat (mkConst ``S)) val (.regular 1)))
  let xs := numbers.map fun i => mkApp2 (mkConst ``g) i (mkRawNatLit 7)
  let value (x : Expr) (k : Nat) := mkApp (mkConst `s) (mkApp2 (mkConst ``g) x (mkRawNatLit k))
  ask "a definition's value" 7900 xs fun x => discard <| whnf (value x 0)
  ask "the type of its value" 8400 xs fun x => do discard <| inferType (← whnf (value x 1))
  -- An instance that's in the cache, asked for where there are 60 others.
  let search (x : Expr) : MetaM Unit := discard <| synthInstance? (mkApp (mkConst ``C) x)
  let rec below : Nat → MetaM Unit → MetaM Unit
    | 0, k => k
    | n + 1, k => withLocalDecl `l .instImplicit (mkApp (mkConst ``L) (mkRawNatLit n)) fun _ => below n k
  below 60 do
    xs.forM search
    ask "an instance, again" 2700 xs search
