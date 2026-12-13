/-!
spec 036 FR5 Layer 2 (v4.33): exercises `Command.State` (11 fields before `prevLinterStates` /
`codeQualityEntryTasks` in v4.35), `runLinters`, `printRecursor` (without `sigOnly`), `#print`,
and `BitVec`/`omega`/`decide`/`grind`.
-/
#print Nat.rec

theorem omega_test (a b : Nat) (h : a + b = 10) (h2 : a = 4) : b = 6 := by
  omega

theorem bv_simp_test (x : BitVec 8) : x + 0#8 = x := by
  simp

theorem grind_test (a b c : Int) (h1 : a = b) (h2 : b = c) : a + 1 = c + 1 := by
  grind

#eval (1#8 + 2#8).toNat
