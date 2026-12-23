/-! `dsimp` decides an `if` whose condition or instance has metadata around it. -/
example (x y : Nat) : (if no_index (2 < 3) then x else y) = x := by dsimp
example (x y : Nat) : (if no_index (3 < 2) then x else y) = y := by dsimp
example (x y : Nat) : (if h : no_index (2 < 3) then x + (if h : 2 < 3 then 0 else 1) else y) = x := by dsimp
example (x y : Nat) : @ite Nat (no_index (2 < 3)) (no_index (Nat.decLt 2 3)) x y = x := by dsimp
example (x y : Nat) : @dite Nat (no_index (3 < 2)) (no_index (Nat.decLt 3 2)) (fun _ => x) (fun _ => y) = y := by dsimp
example (x y : Nat) : @ite Nat (no_index True) (no_index instDecidableTrue) x y = x := by dsimp
example (x y : Nat) : @ite Nat (no_index False) (no_index instDecidableFalse) x y = y := by dsimp only
example (x y : Nat) (h : (if no_index (2 < 3) then x else y) = 4) : x = 4 := by dsimp at h; exact h
example (x y : Nat) : (if no_index (2 < 3) then x else y) = x := by simp
example (x y : Nat) : (if no_index (2 < 3) then x else y) = x := by simp only [↓reduceIte, Nat.reduceLT]
