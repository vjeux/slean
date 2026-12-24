import Lean
-- spec 043 FR27: two edited commands, a function with a proof in it and a theorem whose proof has the function's
-- induction principle worked out. The command below asks the environment for the principle by its name alone.
open Lean Elab Command

def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (n a b : Nat) : Nat :=
  if h : n < 2 then 0 else pick (g (n / 2) (a + 1) (b + 1)) (have _ := g (n / 2) a b; rfl)
termination_by n
decreasing_by all_goals exact less _ h
theorem uses (n a b : Nat) : g n a b = g n a b := by
  have := @g.induct
  rfl

theorem unrelated : 1 + 1 = 2 := rfl

run_cmd do
  let principle := (← getEnv).find? `g.induct
  liftTermElabM do logInfo m!"{principle.map (·.type)}"
-- lsp-edits: next version, spliced
import Lean
-- spec 043 FR27: two edited commands, a function with a proof in it and a theorem whose proof has the function's
-- induction principle worked out. The command below asks the environment for the principle by its name alone.
open Lean Elab Command

def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (n a b : Nat) : Nat :=
  if h : n < 2 then 0 else pick (g (n / 2) (a + 1) (b + 1)) (have _ := g (n / 2) b a; rfl)
termination_by n
decreasing_by all_goals exact less _ h
theorem uses (n a b : Nat) : g n a b = g n a b := by
  have := (@g.induct)
  rfl

theorem unrelated : 1 + 1 = 2 := rfl

run_cmd do
  let principle := (← getEnv).find? `g.induct
  liftTermElabM do logInfo m!"{principle.map (·.type)}"
-- lsp-edits: next version, spliced
import Lean
-- spec 043 FR27: two edited commands, a function with a proof in it and a theorem whose proof has the function's
-- induction principle worked out. The command below asks the environment for the principle by its name alone.
open Lean Elab Command

def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (n a b : Nat) : Nat :=
  if h : n < 2 then 0 else pick (g (n / 2) (a + 1) (b + 1)) (have _ := g (n / 2) a b; rfl)
termination_by n
decreasing_by all_goals exact less _ h
theorem uses (n a b : Nat) : g n a b = g n a b := by
  have := @g.induct
  rfl

theorem unrelated : 1 + 1 = 2 := rfl

run_cmd do
  let principle := (← getEnv).find? `g.induct
  liftTermElabM do logInfo m!"{principle.map (·.type)}"
