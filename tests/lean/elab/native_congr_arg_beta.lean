-- spec 027 FR28: `elab_app_args` uses `instantiate_beta_rev_range` (`State.getFType`,
-- `src/Lean/Elab/App.lean`) so `congrArg (fun x => k * x) h` beta-reduces `(fun x => k * x) a` in
-- the resulting equality type (regression on `Init.Grind.Ring.CommSolver:2059:8`).

example (k a b : Nat) (h : a = b) : k * a = k * b := by
  have h1 := congrArg (k * ·) h
  -- Must match `k * a = k * b` directly (not `(fun x => k * x) a = (fun x => k * x) b`)
  exact h1

example (k a b c : Nat) (h : a * b = c) : k * a * b = k * c := by
  have h1 := congrArg (k * ·) h
  rw [← Nat.mul_assoc] at h1
  exact h1
