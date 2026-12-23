import Lean
/-!
spec 027 FR65: `simp +ground` unfolds definitions only. An `opaque` constant's value and a theorem's proof are not to be
looked into, so a goal about them stays as it is, alone, below a function, in a hypothesis and in a type.
-/
opaque secret : Nat := 5
opaque twice (n : Nat) : Nat := n + n
theorem known : 1 = 1 := rfl
def open_ : Nat := 5
/-! Used with a hypothesis; not equal to its value. -/
example (h : secret = 7) : secret = 7 := by simp +ground [h]
example : secret = 5 := by simp +ground
example : twice 2 = 4 := by simp +ground
example : open_ = 5 := by simp +ground
/-! Beside something that does simplify. -/
example (f : Nat → Nat) (h : f secret = 0) (k : f 3 = f secret) : f (1 + 2) = 0 := by
  simp +ground
  trace_state
  rw [k, h]
example (f : Nat → Nat) (h : f secret = 0) : 1 + 1 = 2 ∧ f secret = 0 := by
  simp +ground
  trace_state
  exact h
example (f : Nat → Nat) (h : ∀ n, f n = n) : f secret + 0 = secret := by
  simp +ground only [h, Nat.add_zero]
/-! A theorem as an argument. -/
example (p : (1 = 1) → Nat) (h : p known = 3) : p known = 3 ∧ 1 + 1 = 2 := by
  simp +ground
  exact h
/-! In a type: `IO.RealWorld` is a definition over an `opaque` one. -/
example (h : ST.Ref IO.RealWorld Nat = Nat) (g : ST.Ref IO.RealWorld Nat = Nat → False) : False := by
  simp +ground at h
  trace_state
  exact g h
open Lean Meta in
run_meta do
  let ctx ← Simp.mkContext (config := { ground := true })
  for e in [mkConst ``secret, mkApp (mkConst ``twice) (mkNatLit 2), mkConst ``known, mkConst ``open_, mkApp (mkConst ``Nat.lt_irrefl) (mkNatLit 5),
      mkApp2 (mkConst ``ST.Ref) (mkConst ``IO.RealWorld) (mkConst ``Nat)] do
    let (r, _) ← simp e ctx
    logInfo m!"{e} => {r.expr}"
/-! A tactic that asks only whether `simp +ground` succeeds: the definition's value must be the one it has in Lean. -/
def chosen : Nat := by
  first
  | (fail_if_success (have : secret = 5 := by simp +ground))
    exact 2
  | exact 1
#print axioms chosen
#eval chosen
example (h : secret = 7) : True := by
  first
  | (fail_if_success (simp +ground at h)); trace "nothing"; trivial
  | trace "something"; trivial
