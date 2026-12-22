import Lean

/-! `MonadSimp SimpM`'s `simp` (Simp/Main.lean:289) and the have-telescope simplification that is
generic over `MonadSimp`, against Lean: simp through nested `have`s whose values and body change,
whose body is unchanged (`.rfl`), and with dependent haves. -/

example (a : Nat) : (have x := a + 0; have y := x + 0; y + x) = a + a := by simp
example (a : Nat) : (have x := a; x) = a := by simp
example (a b : Nat) (h : a = b) : (have x := a + 0; x + b) = b + b := by simp [h]
example (n : Nat) : (have xs := List.replicate n 0; xs.length + 0) = n := by simp
