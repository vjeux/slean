/-!
spec 036 FR5: Lean v4.37.0's simp drift, which slean runs from Rust ports. The BitVec simprocs
leave a literal whose width is past `isSafeBitVecWidth` unevaluated (BuiltinSimprocs/BitVec.lean).
The BitVec, Fin and Nat left shifts that `checkShiftLeft` rejects warn (unless `warnExponents` is
off) and stay unevaluated (BuiltinSimprocs/{BitVec,Fin,Nat}.lean). The Nat offset simprocs prove
`x + k = y + k`, `x + k ≤ y + k`, `x + k - k` and `x + k - (y + k)` with the `cancel` lemmas
(BuiltinSimprocs/Nat.lean). The linear arithmetic simprocs prove with the `_k` certificate lemmas
and reify a negative numeral as one literal (Simp/Arith). `simp` skips the match equations whose
literal patterns differ from the discriminants (Simp/Rewrite.lean). The output is compared with
stock Lean's.
-/

set_option linter.unusedSimpArgs false

-- Widths past 32 bits: not evaluated.
#check_tactic_failure (BitVec.allOnes 4294967296) by simp only [BitVec.reduceAllOnes]
#check_tactic (BitVec.allOnes 4) ~> 15#4 by simp only [BitVec.reduceAllOnes]
#check_tactic_failure (BitVec.ofNat 4294967296 17) by simp only [BitVec.reduceOfNat]
#check_tactic (BitVec.ofNat 4 17) ~> 1#4 by simp only [BitVec.reduceOfNat]
#check_tactic_failure (BitVec.ofInt 4294967296 (-1)) by simp only [BitVec.reduceOfInt]
#check_tactic (BitVec.ofInt 4 (-1)) ~> 15#4 by simp only [BitVec.reduceOfInt]
#check_tactic_failure (BitVec.ofNatClamp 4294967296 5) by simp only [BitVec.reduceOfNatClamp]
#check_tactic (BitVec.ofNatClamp 4 20) ~> 15#4 by simp only [BitVec.reduceOfNatClamp]
#check_tactic_failure ((5#8).setWidth 4294967296) by simp only [BitVec.reduceSetWidth]
#check_tactic ((5#8).setWidth 4) ~> 5#4 by simp only [BitVec.reduceSetWidth]
#check_tactic_failure ((5#8).signExtend 4294967296) by simp only [BitVec.reduceSignExtend]
#check_tactic ((255#8).signExtend 12) ~> 4095#12 by simp only [BitVec.reduceSignExtend]
#check_tactic_failure (BitVec.setWidth' (by decide : 8 ≤ 4294967296) 5#8) by
  simp only [BitVec.reduceSetWidth']
#check_tactic (BitVec.setWidth' (by decide : 8 ≤ 12) 5#8) ~> 5#12 by
  simp only [BitVec.reduceSetWidth']
#check_tactic_failure ((0#8).shiftLeftZeroExtend 4294967290) by
  simp only [BitVec.reduceShiftLeftZeroExtend]
#check_tactic ((5#8).shiftLeftZeroExtend 2) ~> 20#10 by
  simp only [BitVec.reduceShiftLeftZeroExtend]
#check_tactic_failure (BitVec.extractLsb' 0 4294967296 5#8) by simp only [BitVec.reduceExtractLsb']
#check_tactic (BitVec.extractLsb' 1 3 13#8) ~> 6#3 by simp only [BitVec.reduceExtractLsb']
#check_tactic_failure (BitVec.extractLsb 4294967296 0 5#8) by simp only [BitVec.reduceExtractLsb]
#check_tactic (BitVec.extractLsb 3 1 13#8) ~> 6#3 by simp only [BitVec.reduceExtractLsb]
#check_tactic_failure (BitVec.replicate 4294967296 1#1) by simp only [BitVec.reduceReplicate]
#check_tactic (BitVec.replicate 3 2#2) ~> 42#6 by simp only [BitVec.reduceReplicate]
#check_tactic (5#4 ++ 3#4) ~> 83#8 by simp only [BitVec.reduceAppend]
#check_tactic (BitVec.ofFin (5 : Fin (2 ^ 4))) ~> 5#4 by simp only [BitVec.reduceBitVecOfFin]

-- Left shifts past `shiftLeft.threshold` (65536 by default): a warning, and no evaluation.
example : (5#8 <<< 70000 = 5#8 <<< 70000) ∧ True := by
  simp only [BitVec.reduceHShiftLeft, and_true]
example : (BitVec.shiftLeft 5#8 70000 = BitVec.shiftLeft 5#8 70000) ∧ True := by
  simp only [BitVec.reduceShiftLeft, and_true]
example : ((5#8).shiftLeftZeroExtend 70000 = (5#8).shiftLeftZeroExtend 70000) ∧ True := by
  simp only [BitVec.reduceShiftLeftZeroExtend, and_true]
example : ((3 : Fin 100000) <<< (70000 : Fin 100000) = (3 : Fin 100000) <<< 70000) ∧ True := by
  simp only [Fin.reduceShiftLeft, and_true]
example : ((5 : Nat) <<< 70000 = (5 : Nat) <<< 70000) ∧ True := by
  simp only [Nat.reduceShiftLeft, and_true]
-- `warnExponents := false`: no warning.
example : ((5 : Nat) <<< 70000 = (5 : Nat) <<< 70000) ∧ True := by
  simp -warnExponents only [Nat.reduceShiftLeft, and_true]
-- Zero shifts and shifts under the threshold are evaluated.
#check_tactic (0#8 <<< 70000) ~> 0#8 by simp only [BitVec.reduceHShiftLeft]
#check_tactic (5#8 <<< 3) ~> 40#8 by simp only [BitVec.reduceHShiftLeft]
#check_tactic (BitVec.shiftLeft 5#8 3) ~> 40#8 by simp only [BitVec.reduceShiftLeft]
#check_tactic ((3 : Fin 16) <<< (2 : Fin 16)) ~> 12 by simp only [Fin.reduceShiftLeft]
#check_tactic ((5 : Nat) <<< 3) ~> 40 by simp only [Nat.reduceShiftLeft]
set_option shiftLeft.threshold 100000 in
#check_tactic (5#8 <<< 70000) ~> 0#8 by simp only [BitVec.reduceHShiftLeft]

-- The Nat offset simprocs: equal offsets cancel, different ones keep their lemmas.
theorem eq_diff (x y : Nat) (h : x + 2 = y + 2) : x = y := by
  simp only [Nat.reduceEqDiff] at h; exact h
#print eq_diff
theorem eq_diff_lt (x y : Nat) (h : x + 2 = y + 5) : x = y + 3 := by
  simp only [Nat.reduceEqDiff] at h; exact h
#print eq_diff_lt
theorem beq_diff (x y : Nat) (h : (x + 2 == y + 2) = true) : (x == y) = true := by
  simp only [Nat.reduceBeqDiff] at h; exact h
#print beq_diff
theorem bne_diff (x y : Nat) (h : (x + 2 != y + 2) = true) : (x != y) = true := by
  simp only [Nat.reduceBneDiff] at h; exact h
#print bne_diff
theorem le_diff (x y : Nat) (h : x + 2 ≤ y + 2) : x ≤ y := by
  simp only [Nat.reduceLeDiff] at h; exact h
#print le_diff
theorem le_diff_lt (x y : Nat) (h : x + 2 ≤ y + 5) : x ≤ y + 3 := by
  simp only [Nat.reduceLeDiff] at h; exact h
#print le_diff_lt
theorem sub_diff (x : Nat) : x + 2 - 2 = x := by
  simp only [Nat.reduceSubDiff]
#print sub_diff
theorem sub_diff_lt (x : Nat) : x + 2 - 5 = x - 3 := by
  simp only [Nat.reduceSubDiff]
#print sub_diff_lt
theorem sub_add_diff (x y : Nat) : x + 2 - (y + 2) = x - y := by
  simp only [Nat.reduceSubDiff]
#print sub_add_diff
theorem sub_add_diff_lt (x y : Nat) : x + 2 - (y + 5) = x - (y + 3) := by
  simp only [Nat.reduceSubDiff]
#print sub_add_diff_lt

-- Linear arithmetic: the `_k` certificates, and a negative numeral reified as one literal.
theorem int_le (x y : Int) : (x + y + 1 ≤ y + x + 3) = True := by
  simp +arith
#print int_le
theorem nat_le (x y : Nat) : (x + y + 1 ≤ y + x + 3) = True := by
  simp +arith
#print nat_le
theorem int_neg_lit (x : Int) : (x + -3 = 0) = (x = 3) := by
  simp +arith
#print int_neg_lit

-- `simp` on a `match` over many `String` literals.
def kw : String → Nat
  | "a" => 1 | "b" => 2 | "c" => 3 | "d" => 4 | "e" => 5 | _ => 0
#check_tactic (kw "d") ~> 4 by simp only [kw]
#check_tactic (kw "z") ~> 0 by simp [kw]
