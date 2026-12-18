import Lean
/-!
spec 014 FR41: kernel checks whose outcome a speculative check (on unless `SLEAN_OFF=par-kernel`) must not
change. The oracle runs slean's tests with and without the switch against the reference:
- a declaration the kernel rejects, then declarations that use it (the rejected one becomes an
  axiom, and its message comes from the real check);
- a deterministic timeout inside the kernel, at the same point;
- chains of theorems and definitions that use the ones before them, and a definition the kernel
  must unfold;
- declarations of the same name on separate branches (`example`, auxiliary lemmas).
-/
open Lean Elab Command

-- The kernel's rejection, in words both kernels print (spec 014 FR31: slean's prints no terms).
/-- error: (kernel) declaration type mismatch, 'bad' -/
#guard_msgs (substring := true) in
run_cmd liftCoreM <| addDecl <| .thmDecl {
  name := `bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }

theorem usesBad : 1 = 2 := bad.elim

/-- info: 'usesBad' depends on axioms: [bad] -/
#guard_msgs in
#print axioms usesBad

-- A check that times out in the kernel, and one within the limit: the kernel's check of
-- `sumUpTo 30000` is far past `maxHeartbeats 399`, `sumUpTo 3000`'s well within 400, in stock Lean
-- v4.33.1 to v4.37.0 (whose own boundary for `sumUpTo 3000` is 265 up to v4.36.0 and 295 in
-- v4.37.0) and in slean, whose kernel does not count Lean's heartbeats (spec 014 DEC-16): no check
-- is near its limit. `slowFirst`'s long check comes first, so that the speculative checks of the two
-- finish before their real checks start (the one at 400 is used, the one at 399 times out and the
-- real check reports it).
def addKernelDecide (n : Name) (len : Nat) : Elab.Term.TermElabM Unit := do
  let total := len * (len - 1) / 2
  let type ← Elab.Term.elabType (← `((List.range $(quote len)).foldl (· + ·) 0 = $(quote total)))
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars type
  let inst ← Meta.synthInstance (mkApp (mkConst ``Decidable) type)
  let value := mkApp3 (mkConst ``of_decide_eq_true) type inst
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  addDecl (.thmDecl { name := n, levelParams := [], type, value })

set_option maxHeartbeats 0 in
run_elab addKernelDecide `slowFirst 12000

/-- error: (kernel) deterministic timeout -/
#guard_msgs in
set_option maxHeartbeats 399 in
run_elab addKernelDecide `sumUpTo30000Timeout 30000

set_option maxHeartbeats 400 in
run_elab addKernelDecide `sumUpTo3000 3000

def double (n : Nat) : Nat := n + n
theorem double_two : double 2 = 4 := rfl
theorem c1 : double 3 = 6 := rfl
theorem c2 : double 3 = 6 ∧ double 2 = 4 := ⟨c1, double_two⟩
theorem c3 (n : Nat) : double n = 2 * n := by unfold double; omega
theorem c4 : double 10 = 20 := by rw [c3]
def quad (n : Nat) : Nat := double (double n)
theorem c5 : quad 3 = 12 := rfl
theorem c6 (n : Nat) : quad n = 4 * n := by simp only [quad, c3]; omega
theorem c7 : ∀ n, quad n = double n + double n := by intro n; simp only [quad, c3]; omega
theorem c8 : quad 5 = 20 ∧ c5 = c5 := ⟨by decide, rfl⟩

example : double 1 = 2 := rfl
example : double 1 = 2 := by decide
example (n : Nat) : quad n = 4 * n := c6 n

@[simp] theorem s1 (n : Nat) : double n = n + n := rfl
theorem s2 (a b : Nat) : double a + double b = double (a + b) := by simp; omega
theorem s3 (a b : Nat) : double (a + b) = double b + double a := by simp; omega

/-- info: 'c8' does not depend on any axioms -/
#guard_msgs in
#print axioms c8
