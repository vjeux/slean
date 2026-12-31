import Lean
/-! spec 001 FR5: from v4.37.0 on the walk behind a definition's unfolding (`smartUnfoldingReduce?`) asks of each `ite`, `dite`, `cond`, `&&` and `||` what its condition
selects, and goes on in that argument alone. What it takes for each is no more than in stock Lean 4.37.0 and 4.37.1, and at least three quarters of that; and a computation whose
argument doubles with each step ends at the limit there, too. -/
open Lean Meta

def twice : Nat → Nat → Nat := fun n x => Nat.add (match n with | 0 => 0 | n + 1 => twice n (Nat.add x x)) x
axiom zero : Nat
axiom b : Bool
axiom p : Prop
axiom d : Decidable p

def unfold (x : Expr) : MetaM Unit := do
  let some _ ← withTransparency .default <| unfoldDefinition? (mkApp2 (mkConst ``twice) (mkNatLit 3) x) | throwError "stays as it is"

def beats (x : MetaM Unit) : MetaM Nat := do
  let h0 ← IO.getNumHeartbeats
  x
  return (← IO.getNumHeartbeats) - h0

/-- `n` such parts, one in the other. -/
def nest (n : Nat) (f : Expr → Expr) : Expr := n.fold (fun _ _ e => f e) (mkConst `zero)

/-- What 400 more of them count, beside what stock Lean takes for one. -/
def ask (what : String) (leans : Nat) (f : Expr → Expr) : MetaM Unit := do
  unfold (nest 400 f)
  let a ← beats (unfold (nest 400 f))
  let b ← beats (unfold (nest 800 f))
  let n := b - a
  let said := if n > leans * 400 + 40 then s!"{n}, too many" else if n < leans * 300 then s!"{n}, too few" else "right"
  IO.println s!"{what}: {said}"

set_option maxRecDepth 100000 in
run_meta do
  let (nat, z) := (mkConst ``Nat, mkConst ``Nat.zero)
  let ite (n : Name) (c i t e : Expr) : Expr := mkApp5 (mkConst n [1]) nat c i t e
  ask "&&" 14 (mkApp2 (mkConst ``Bool.and) (mkConst ``b) ·)
  ask "||" 14 (mkApp2 (mkConst ``Bool.or) (mkConst ``b) ·)
  ask "cond" 24 (mkApp4 (mkConst ``cond [1]) nat (mkConst ``b) · z)
  ask "ite" 33 (ite ``ite (mkConst ``p) (mkConst ``d) · z)
  ask "dite" 51 (ite ``dite (mkConst ``p) (mkConst ``d) · z)
  ask "&&, by true" 7 (mkApp2 (mkConst ``Bool.and) (mkConst ``true) ·)
  ask "cond, by true" 7 (mkApp4 (mkConst ``cond [1]) nat (mkConst ``true) · z)
  ask "ite, by True" 11 (ite ``ite (mkConst ``True) (mkConst ``instDecidableTrue) · z)

/-- What's doubled stands in the argument of a condition that nobody knows. -/
noncomputable def sum : Nat → Nat → Nat := fun n x => Nat.add x (match n with | 0 => 0 | n + 1 => sum n (cond b x x))
set_option maxHeartbeats 1000 in
run_meta do
  let _ ← whnf (mkApp2 (mkConst ``sum) (mkNatLit 60) (mkConst `zero))
  IO.println "ends"
