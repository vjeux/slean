import Lean
/-! spec 001 FR5: to unfold a definition whose body holds a `match`, `Meta` goes through all that the body becomes
(`smartUnfoldingReduce?`), its arguments included, and through a part as often as it occurs. An argument that has a part twice, which has
one twice, and so on, is gone through a number of times that doubles with each step, and nothing but the limit of heartbeats stops
it. slean counted nothing there: a theorem of vjeux/lean-web went on for more than ten minutes on Lean 4.36.0, where stock Lean
stops after one. For each kind of part the count is no more than stock Lean 4.33.1 to 4.37.1 take, and at least three quarters of it. -/
open Lean Meta

def twice : Nat → Nat → Nat := fun n x => Nat.add (match n with | 0 => 0 | n + 1 => twice n (Nat.add x x)) x
axiom zero : Nat

def unfold (x : Expr) : MetaM Unit := do
  let some _ ← withTransparency .default <| unfoldDefinition? (mkApp2 (mkConst ``twice) (mkNatLit 3) x) | throwError "stays as it is"

def beats (x : MetaM Unit) : MetaM Nat := do
  let h0 ← IO.getNumHeartbeats
  x
  return (← IO.getNumHeartbeats) - h0

/-- `n` such parts, one in the other. -/
def nest (n : Nat) (f : Expr → Expr) : Expr := n.fold (fun _ _ e => f e) (mkConst `zero)

/-- What 400 more of them count, beside what stock Lean takes for one, the least and the most of six versions. -/
def ask (what : String) (least most : Nat) (f : Expr → Expr) : MetaM Unit := do
  unfold (nest 400 f)
  let a ← beats (unfold (nest 400 f))
  let b ← beats (unfold (nest 800 f))
  let n := b - a
  let said := if n > most * 400 + 40 then s!"{n}, too many" else if n < least * 300 then s!"{n}, too few" else "right"
  IO.println s!"{what}: {said}"

set_option maxRecDepth 100000 in
run_meta do
  let nat := mkConst ``Nat
  let fn (n : Nat) : Expr := n.fold (fun _ _ e => .lam `x nat e .default) (.bvar 0)
  ask "an application" 3 5 (mkApp (mkConst ``Nat.succ) ·)
  ask "a projection" 2 2 (mkProj ``Prod 0 ·)
  ask "metadata" 2 2 (mkMData {} ·)
  ask "a function" 29 32 (mkApp · (fn 1))
  ask "one of two variables" 44 49 (mkApp · (fn 2))
  ask "one of five" 89 97 (mkApp · (fn 5))
  ask "a let" 31 34 (mkApp · (.letE `x nat (mkConst ``Nat.zero) (.bvar 0) false))
  ask "a have" 31 34 (mkApp · (.letE `x nat (mkConst ``Nat.zero) (.bvar 0) true))

/-- `zero + zero`, that and itself, `n` times: `2^n` places of `zero`. -/
def doubled : Nat → Expr
  | 0 => mkConst `zero
  | n + 1 => let t := doubled n; mkApp2 (mkConst ``Nat.add) t t

/- Nobody asks for the limit inside: the walk ends, and what's asked next is over it. -/
set_option maxHeartbeats 1000 in
run_meta do
  for n in [6, 18] do
    unfold (doubled n)
    let _ ← whnf (mkApp2 (mkConst ``twice) (mkNatLit n) (mkConst `zero))
    IO.println s!"after {n} steps: goes on"

/- A computation whose argument doubles with each step: to its end it would take `2^60`. -/
def sum : Nat → Nat → Nat := fun n x => Nat.add x (match n with | 0 => 0 | n + 1 => sum n (Nat.add x x))
set_option maxHeartbeats 1000 in
example : sum 60 zero = 1 := by rfl
set_option maxHeartbeats 1000 in
run_meta do
  let _ ← whnf (mkApp2 (mkConst ``sum) (mkNatLit 60) (mkConst `zero))
  IO.println "ends"
