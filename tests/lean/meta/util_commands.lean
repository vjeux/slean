import Lean

/-! Util.TestExtern's `test_extern` and Util.Reprove's `reprove` commands, against Lean: extern
functions that agree with their reference implementation, a function with neither attribute, a
non-application, theorems reproved by `simp` and `decide`, a tactic that fails, and an unknown
name. -/

test_extern Nat.add 3 4
test_extern String.length "hello"
test_extern Array.size #[1, 2, 3]
test_extern id 3
test_extern fun x : Nat => x

theorem foo : 1 + 1 = 2 := rfl
theorem bar (n : Nat) : n + 0 = n := by simp
reprove foo bar by simp
reprove foo by decide
reprove bar by decide
reprove nonexistent by simp
