import Lean
open Lean Meta

/-! spec 001 FR5: `simp`'s and `dsimp`'s Rust walks charge heartbeats per visited subterm. Lean's
`Simp.main` (`simpLoop`/`visit`) and `dsimp` (`transformWithCache` at `SimpM`) allocate per visit:
`Simp.Step`/`Result` objects, monadic frames, the cache inserts, `congrArgs`' and `withApp`'s
arrays. slean's walks allocate far less, so a doomed `simp` ran several times more steps than
Lean before `maxHeartbeats` stopped it.

Each case prints whether the heartbeats of a `simp`/`dsimp` call without lemmas on an `n`-deep
tower are in a range per level that contains Lean's own count and excludes both a walk that
charges almost nothing and a uniform charge that makes plain applications dearer than Lean's.
Applications charge by their arguments and telescopes by their binders, since that is where
Lean's allocations are. Measured per level in stock Lean: `Nat.succⁿ y` simp 55, dsimp 92;
`y + (y + … + y)` simp 176, dsimp 140.

Since Dec 24, 2026 a step charges three quarters of what Lean's takes, and the terms that slean makes for the methods of
the call, which are Lean's here, don't count: per level 17, 35, 52 and 50. A tree of 2^20 leaves, which stock Lean's `simp`
gives up at the default limit after 22 s, takes slean 32 s to its end. -/

set_option maxRecDepth 100000

/-- `Nat.succ (Nat.succ (… e))`, `n` deep. -/
def succTower : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => mkApp (mkConst ``Nat.succ) (succTower n e)

/-- `y + (y + (… + y))`, `n` additions. -/
def addTower (y : Expr) : Nat → MetaM Expr
  | 0 => return y
  | n + 1 => do mkAppM ``HAdd.hAdd #[y, ← addTower y n]

/-- The heartbeats `x` uses. -/
def heartbeatsOf (x : MetaM Unit) : MetaM Nat := do
  let h0 ← IO.getNumHeartbeats
  x
  let h1 ← IO.getNumHeartbeats
  return h1 - h0

/-- Prints whether `used` is between `lo` and `hi` heartbeats per level of an `n`-deep tower. -/
def report (what : String) (n used lo hi : Nat) : MetaM Unit :=
  IO.println s!"{what} {n}: {lo} to {hi} per level: {decide (lo * n ≤ used ∧ used ≤ hi * n)}"

/-- `Simp.main e` and `dsimp e` without simp lemmas or simprocs. -/
def simpAndDSimp (e : Expr) : MetaM (Nat × Nat) := do
  let ctx ← Simp.mkContext (simpTheorems := #[{}]) (congrTheorems := {})
  let s ← heartbeatsOf do let _ ← Simp.main e ctx (methods := {})
  let d ← heartbeatsOf do let _ ← dsimp e ctx
  return (s, d)

#eval show MetaM Unit from do
  withLocalDeclD `y (mkConst ``Nat) fun y => do
    for n in [100, 1000] do
      let (s, d) ← simpAndDSimp (succTower n y)
      report "simp succ" n s 14 60
      report "dsimp succ" n d 30 105
    for n in [100, 400] do
      let (s, d) ← simpAndDSimp (← addTower y n)
      report "simp add" n s 44 190
      report "dsimp add" n d 42 150
