import Lean
open Lean Meta
/-!
Theorems that wait for the kernel while others are checked, so that some are checked ahead of their turns (spec 014 FR107): right ones, wrong
ones, ones that name others, that name one that never comes, that stand twice, that are too long or too deep, and ones whose environment changes
between the check and the turn. Stock Lean checks one after the other: what the file says has to be the same. (What the kernel refuses has
"(refused)" before it: where that's put away, the file has a module, too.)
-/

-- A sum that takes the kernel some milliseconds: `decide` leaves it to the kernel.
def work (seed : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => ((seed + n) * (seed + n) % 7 != 9) && work seed n

/-! ## Many right ones -/
theorem a1 : work 1 900 = true := by decide +kernel
theorem a2 : work 2 900 = true := by decide +kernel
theorem a3 : work 3 900 = true := by decide +kernel
theorem a4 : work 4 900 = true := by decide +kernel
theorem a5 : work 5 900 = true := by decide +kernel
theorem a6 : work 6 900 = true := by decide +kernel
theorem a7 : work 7 900 = true := by decide +kernel
theorem a8 : work 8 900 = true := by decide +kernel

/-! ## Ones that name the ones before, and one another -/
theorem b1 : work 1 900 = true ∧ work 2 900 = true := ⟨a1, a2⟩
theorem b2 : (work 3 900 && work 4 900) = true := by rw [a3, a4]; rfl
theorem b3 : work 1 900 = true ∧ (work 3 900 && work 4 900) = true := ⟨b1.1, b2⟩
def half := (work 5 900 && work 6 900)
theorem b4 : half = true := by unfold half; rw [a5, a6]; rfl
@[irreducible] def other := work 9 500
theorem b5 : other = true := by unfold other; decide +kernel
mutual
theorem even_ (n : Nat) : n = n := match n with | 0 => rfl | m + 1 => congrArg (· + 1) (odd_ m)
theorem odd_ (n : Nat) : n = n := match n with | 0 => rfl | m + 1 => congrArg (· + 1) (even_ m)
end

/-! ## Wrong ones between right ones, which the kernel alone sees -/
def theorem_ (name : Name) (type value : Expr) : MetaM Unit :=
  addDecl (.thmDecl { name, levelParams := [], type, value })
def of (seed n : Nat) (says : Bool) : MetaM (Expr × Expr) := do
  let w := mkApp2 (mkConst ``work) (toExpr seed) (toExpr n)
  return (← mkEq w (toExpr says), ← mkEqRefl (toExpr says))
-- (refused)
run_meta do
  for i in [0:8] do
    let (type, value) ← of i 700 (i % 3 != 0)
    try theorem_ (.num `c i) type value catch e => logInfo m!"{i}: {e.toMessageData}"
-- (refused)
run_meta do
  for i in [0:8] do
    let (type, value) ← of i 700 (i % 3 != 0)
    theorem_ (.num `d i) type value

/-! ## One that names what never comes, and one that names a wrong one -/
-- (refused)
run_meta do
  let (type, _) ← of 1 700 true
  theorem_ `e1 type (mkConst `never)
run_meta do
  let (type, _) ← of 0 700 false
  theorem_ `e2 type (mkConst (.num `d 0))
#print axioms e2
theorem e3 : work 11 900 = true := by decide +kernel

/-! ## Twice under one name -/
theorem f1 : work 12 900 = true := by decide +kernel
-- (refused)
theorem f1 : work 13 900 = true := by decide +kernel
theorem f2 : work 12 900 = true := f1

/-! ## An unknown constant, then one of that name -/
-- (refused)
run_meta do
  let (type, _) ← of 21 900 true
  theorem_ `g1 type (mkConst `g2)
theorem g2 : work 21 900 = true := by decide +kernel
theorem g3 : work 21 900 = true := g2

/-! ## Limits -/
-- (refused)
set_option maxRecDepth 60 in
run_meta do
  let mut value := mkConst ``Nat.zero
  for _ in [0:3000] do value := .mdata {} value
  theorem_ `h1 (← mkEq (mkConst ``Nat.zero) (mkConst ``Nat.zero)) (← mkEqRefl value)
theorem h2 : work 31 900 = true := by decide +kernel

/-! ## What's checked where nothing is, and one after it -/
set_option debug.skipKernelTC true in
theorem i1 : work 41 900 = true := by decide +kernel
theorem i2 : work 41 900 = true := i1
set_option Elab.async false in
theorem i3 : work 42 900 = true := by decide +kernel
theorem i4 : work 42 900 = true := i3

/-! ## An environment put back -/
run_meta do
  let env ← getEnv
  let (type, value) ← of 51 900 true
  theorem_ `j1 type value
  setEnv env
  let (type, value) ← of 52 900 true
  theorem_ `j1 type value
  theorem_ `j2 type (mkConst `j1)
theorem j3 : work 52 900 = true := j1
-- (refused)
theorem j4 : work 51 900 = true := j1

#print axioms b3
#print axioms j3
run_meta do
  let env ← getEnv
  let mine := env.constants.map₂.foldl (fun out n c => if c.isTheorem && !n.isInternal then out.push n.toString else out) #[]
  logInfo m!"{mine.qsort (· < ·)}"
