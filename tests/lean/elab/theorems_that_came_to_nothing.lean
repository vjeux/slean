import Lean
/-! spec 023 FR124: a theorem whose proof came to nothing isn't there as it was stated, and what asks for all of it hears that, once the
proof has ended: where Lean's functions ask for a constant's whole (`getConstInfo`), so do those here, though its statement is known before.
Each use of 13 theorems, most of which come to nothing. Everything prints what stock Lean prints. (Until Dec 25, 2026 `grind`, `instance`,
`default_instance`, `elab_as_elim` and `exact?` took what had been stated.) -/

universe u v
open Lean Elab Tactic in
elab "true_intro" : tactic => do (← getMainGoal).assign (mkConst ``True.intro)

/-! ## An unfinished statement -/

theorem t1_1⟨ (n : Nat) : n = n + 0 := rfl
example (n : Nat) (h : ∀ m : Nat, m = m + 0 → False) : False := by grind [t1_1]

theorem t1_2⟨ (n : Nat) : n = n + 0 := rfl
example (n m : Nat) (f : Nat → Nat) : (f n = f m) ↔ n = m := by grind only [t1_2]

theorem t1_3⟨ (n : Nat) : n = n + 0 := rfl
example (n : Nat) : n = n + 0 := by apply t1_3

theorem t1_4⟨ (n : Nat) : n = n + 0 := rfl
example (n : Nat) : n = n + 0 := by rw [t1_4]

theorem t1_5⟨ (n : Nat) : n = n + 0 := rfl
example (n : Nat) (h : n = 1) : n + 0 = 1 := by simp only [← t1_5]; exact h

theorem t1_6⟨ (n : Nat) : n = n + 0 := rfl
example (n : Nat) : n = n + 0 := by exact t1_6 n

theorem t1_7⟨ (n : Nat) : n = n + 0 := rfl
example (n : Nat) : n = n + 0 := by solve_by_elim [t1_7]

theorem t1_8⟨ (n : Nat) : n = n + 0 := rfl
attribute [elab_as_elim] t1_8

theorem t1_9⟨ (n : Nat) : n = n + 0 := rfl
attribute [local instance] t1_9

theorem t1_10⟨ (n : Nat) : n = n + 0 := rfl
attribute [default_instance] t1_10

theorem t1_11⟨ (n : Nat) : n = n + 0 := rfl
attribute [local simp] t1_11

theorem t1_12⟨ (n : Nat) : n = n + 0 := rfl
attribute [local ext] t1_12

theorem t1_13⟨ (n : Nat) : n = n + 0 := rfl
attribute [local grind =] t1_13

theorem t1_14⟨ (n : Nat) : n = n + 0 := rfl
#check @t1_14

theorem t1_15⟨ (n : Nat) : n = n + 0 := rfl
#print t1_15

theorem t1_16⟨ (n : Nat) : n = n + 0 := rfl
#print axioms t1_16

/-! ## No proof -/

theorem t2_1 (n : Nat) : n = n + 0
example (n : Nat) (h : ∀ m : Nat, m = m + 0 → False) : False := by grind [t2_1]

theorem t2_2 (n : Nat) : n = n + 0
example (n m : Nat) (f : Nat → Nat) : (f n = f m) ↔ n = m := by grind only [t2_2]

theorem t2_3 (n : Nat) : n = n + 0
example (n : Nat) : n = n + 0 := by apply t2_3

theorem t2_4 (n : Nat) : n = n + 0
example (n : Nat) : n = n + 0 := by rw [t2_4]

theorem t2_5 (n : Nat) : n = n + 0
example (n : Nat) (h : n = 1) : n + 0 = 1 := by simp only [← t2_5]; exact h

theorem t2_6 (n : Nat) : n = n + 0
example (n : Nat) : n = n + 0 := by exact t2_6 n

theorem t2_7 (n : Nat) : n = n + 0
example (n : Nat) : n = n + 0 := by solve_by_elim [t2_7]

theorem t2_8 (n : Nat) : n = n + 0
attribute [elab_as_elim] t2_8

theorem t2_9 (n : Nat) : n = n + 0
attribute [local instance] t2_9

theorem t2_10 (n : Nat) : n = n + 0
attribute [default_instance] t2_10

theorem t2_11 (n : Nat) : n = n + 0
attribute [local simp] t2_11

theorem t2_12 (n : Nat) : n = n + 0
attribute [local ext] t2_12

theorem t2_13 (n : Nat) : n = n + 0
attribute [local grind =] t2_13

theorem t2_14 (n : Nat) : n = n + 0
#check @t2_14

theorem t2_15 (n : Nat) : n = n + 0
#print t2_15

theorem t2_16 (n : Nat) : n = n + 0
#print axioms t2_16

/-! ## Its proof names a universe that the statement lacks -/

theorem t3_1 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
example (n : Nat) (h : ∀ m : Nat, m = m + 0 → False) : False := by grind [t3_1]

theorem t3_2 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
example (n m : Nat) (f : Nat → Nat) : (f n = f m) ↔ n = m := by grind only [t3_2]

theorem t3_3 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
example (n : Nat) : n = n + 0 := by apply t3_3

theorem t3_4 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
example (n : Nat) : n = n + 0 := by rw [t3_4]

theorem t3_5 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
example (n : Nat) (h : n = 1) : n + 0 = 1 := by simp only [← t3_5]; exact h

theorem t3_6 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
example (n : Nat) : n = n + 0 := by exact t3_6 n

theorem t3_7 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
example (n : Nat) : n = n + 0 := by solve_by_elim [t3_7]

theorem t3_8 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
attribute [elab_as_elim] t3_8

theorem t3_9 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
attribute [local instance] t3_9

theorem t3_10 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
attribute [default_instance] t3_10

theorem t3_11 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
attribute [local simp] t3_11

theorem t3_12 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
attribute [local ext] t3_12

theorem t3_13 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
attribute [local grind =] t3_13

theorem t3_14 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
#check @t3_14

theorem t3_15 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
#print t3_15

theorem t3_16 (n : Nat) : n = n + 0 := (fun (_ : Type u) => rfl) PUnit
#print axioms t3_16

/-! ## A universe of its own, and no proof -/

theorem t4_1 (α : Type u) (n : Nat) : n = n + 0
example (n : Nat) (h : ∀ m : Nat, m = m + 0 → False) : False := by grind [t4_1]

theorem t4_2 (α : Type u) (n : Nat) : n = n + 0
example (n m : Nat) (f : Nat → Nat) : (f n = f m) ↔ n = m := by grind only [t4_2]

theorem t4_3 (α : Type u) (n : Nat) : n = n + 0
example (n : Nat) : n = n + 0 := by apply t4_3

theorem t4_4 (α : Type u) (n : Nat) : n = n + 0
example (n : Nat) : n = n + 0 := by rw [t4_4]

theorem t4_5 (α : Type u) (n : Nat) : n = n + 0
example (n : Nat) (h : n = 1) : n + 0 = 1 := by simp only [← t4_5]; exact h

theorem t4_6 (α : Type u) (n : Nat) : n = n + 0
example (n : Nat) : n = n + 0 := by exact t4_6 Nat n

theorem t4_7 (α : Type u) (n : Nat) : n = n + 0
example (n : Nat) : n = n + 0 := by solve_by_elim [t4_7]

theorem t4_8 (α : Type u) (n : Nat) : n = n + 0
attribute [elab_as_elim] t4_8

theorem t4_9 (α : Type u) (n : Nat) : n = n + 0
attribute [local instance] t4_9

theorem t4_10 (α : Type u) (n : Nat) : n = n + 0
attribute [default_instance] t4_10

theorem t4_11 (α : Type u) (n : Nat) : n = n + 0
attribute [local simp] t4_11

theorem t4_12 (α : Type u) (n : Nat) : n = n + 0
attribute [local ext] t4_12

theorem t4_13 (α : Type u) (n : Nat) : n = n + 0
attribute [local grind =] t4_13

theorem t4_14 (α : Type u) (n : Nat) : n = n + 0
#check @t4_14

theorem t4_15 (α : Type u) (n : Nat) : n = n + 0
#print t4_15

theorem t4_16 (α : Type u) (n : Nat) : n = n + 0
#print axioms t4_16

/-! ## A wrong proof -/

theorem t5_1 (n : Nat) : n = n + 0 := by exact zz
example (n : Nat) (h : ∀ m : Nat, m = m + 0 → False) : False := by grind [t5_1]

theorem t5_2 (n : Nat) : n = n + 0 := by exact zz
example (n m : Nat) (f : Nat → Nat) : (f n = f m) ↔ n = m := by grind only [t5_2]

theorem t5_3 (n : Nat) : n = n + 0 := by exact zz
example (n : Nat) : n = n + 0 := by apply t5_3

theorem t5_4 (n : Nat) : n = n + 0 := by exact zz
example (n : Nat) : n = n + 0 := by rw [t5_4]

theorem t5_5 (n : Nat) : n = n + 0 := by exact zz
example (n : Nat) (h : n = 1) : n + 0 = 1 := by simp only [← t5_5]; exact h

theorem t5_6 (n : Nat) : n = n + 0 := by exact zz
example (n : Nat) : n = n + 0 := by exact t5_6 n

theorem t5_7 (n : Nat) : n = n + 0 := by exact zz
example (n : Nat) : n = n + 0 := by solve_by_elim [t5_7]

theorem t5_8 (n : Nat) : n = n + 0 := by exact zz
attribute [elab_as_elim] t5_8

theorem t5_9 (n : Nat) : n = n + 0 := by exact zz
attribute [local instance] t5_9

theorem t5_10 (n : Nat) : n = n + 0 := by exact zz
attribute [default_instance] t5_10

theorem t5_11 (n : Nat) : n = n + 0 := by exact zz
attribute [local simp] t5_11

theorem t5_12 (n : Nat) : n = n + 0 := by exact zz
attribute [local ext] t5_12

theorem t5_13 (n : Nat) : n = n + 0 := by exact zz
attribute [local grind =] t5_13

theorem t5_14 (n : Nat) : n = n + 0 := by exact zz
#check @t5_14

theorem t5_15 (n : Nat) : n = n + 0 := by exact zz
#print t5_15

theorem t5_16 (n : Nat) : n = n + 0 := by exact zz
#print axioms t5_16

/-! ## A wrong statement -/

theorem t6_1 (n : Nat) : n = m + 0 := rfl
example (n : Nat) (h : ∀ m : Nat, m = m + 0 → False) : False := by grind [t6_1]

theorem t6_2 (n : Nat) : n = m + 0 := rfl
example (n m : Nat) (f : Nat → Nat) : (f n = f m) ↔ n = m := by grind only [t6_2]

theorem t6_3 (n : Nat) : n = m + 0 := rfl
example (n : Nat) : n = n + 0 := by apply t6_3

theorem t6_4 (n : Nat) : n = m + 0 := rfl
example (n : Nat) : n = n + 0 := by rw [t6_4]

theorem t6_5 (n : Nat) : n = m + 0 := rfl
example (n : Nat) (h : n = 1) : n + 0 = 1 := by simp only [← t6_5]; exact h

theorem t6_6 (n : Nat) : n = m + 0 := rfl
example (n : Nat) : n = n + 0 := by exact t6_6 n

theorem t6_7 (n : Nat) : n = m + 0 := rfl
example (n : Nat) : n = n + 0 := by solve_by_elim [t6_7]

theorem t6_8 (n : Nat) : n = m + 0 := rfl
attribute [elab_as_elim] t6_8

theorem t6_9 (n : Nat) : n = m + 0 := rfl
attribute [local instance] t6_9

theorem t6_10 (n : Nat) : n = m + 0 := rfl
attribute [default_instance] t6_10

theorem t6_11 (n : Nat) : n = m + 0 := rfl
attribute [local simp] t6_11

theorem t6_12 (n : Nat) : n = m + 0 := rfl
attribute [local ext] t6_12

theorem t6_13 (n : Nat) : n = m + 0 := rfl
attribute [local grind =] t6_13

theorem t6_14 (n : Nat) : n = m + 0 := rfl
#check @t6_14

theorem t6_15 (n : Nat) : n = m + 0 := rfl
#print t6_15

theorem t6_16 (n : Nat) : n = m + 0 := rfl
#print axioms t6_16

/-! ## Of any universe, a wrong statement -/

theorem t7_1 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
example (n : Nat) (h : ∀ m : Nat, m = m + 0 → False) : False := by grind [t7_1]

theorem t7_2 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
example (n m : Nat) (f : Nat → Nat) : (f n = f m) ↔ n = m := by grind only [t7_2]

theorem t7_3 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
example (n : Nat) : n = n + 0 := by apply t7_3

theorem t7_4 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
example (n : Nat) : n = n + 0 := by rw [t7_4]

theorem t7_5 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
example (n : Nat) (h : n = 1) : n + 0 = 1 := by simp only [← t7_5]; exact h

theorem t7_6 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
example (n : Nat) : n = n + 0 := by exact t7_6 n n

theorem t7_7 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
example (n : Nat) : n = n + 0 := by solve_by_elim [t7_7]

theorem t7_8 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
attribute [elab_as_elim] t7_8

theorem t7_9 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
attribute [local instance] t7_9

theorem t7_10 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
attribute [default_instance] t7_10

theorem t7_11 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
attribute [local simp] t7_11

theorem t7_12 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
attribute [local ext] t7_12

theorem t7_13 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
attribute [local grind =] t7_13

theorem t7_14 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
#check @t7_14

theorem t7_15 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
#print t7_15

theorem t7_16 {α : Type _} (n : Nat) (a : α) : n = m + 0 := rfl
#print axioms t7_16

/-! ## Of any universe, and the kernel refuses its proof -/

theorem t8_1 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
example (n : Nat) (h : ∀ m : Nat, m = m + 0 → False) : False := by grind [t8_1]

theorem t8_2 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
example (n m : Nat) (f : Nat → Nat) : (f n = f m) ↔ n = m := by grind only [t8_2]

theorem t8_3 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
example (n : Nat) : n = n + 0 := by apply t8_3

theorem t8_4 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
example (n : Nat) : n = n + 0 := by rw [t8_4]

theorem t8_5 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
example (n : Nat) (h : n = 1) : n + 0 = 1 := by simp only [← t8_5]; exact h

theorem t8_6 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
example (n : Nat) : n = n + 0 := by exact t8_6 n n

theorem t8_7 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
example (n : Nat) : n = n + 0 := by solve_by_elim [t8_7]

theorem t8_8 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
attribute [elab_as_elim] t8_8

theorem t8_9 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
attribute [local instance] t8_9

theorem t8_10 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
attribute [default_instance] t8_10

theorem t8_11 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
attribute [local simp] t8_11

theorem t8_12 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
attribute [local ext] t8_12

theorem t8_13 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
attribute [local grind =] t8_13

theorem t8_14 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
#check @t8_14

theorem t8_15 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
#print t8_15

theorem t8_16 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := by true_intro
#print axioms t8_16

/-! ## Of one universe, and the kernel refuses its proof -/

theorem t9_1 (n : Nat) : n = n + 0 := by true_intro
example (n : Nat) (h : ∀ m : Nat, m = m + 0 → False) : False := by grind [t9_1]

theorem t9_2 (n : Nat) : n = n + 0 := by true_intro
example (n m : Nat) (f : Nat → Nat) : (f n = f m) ↔ n = m := by grind only [t9_2]

theorem t9_3 (n : Nat) : n = n + 0 := by true_intro
example (n : Nat) : n = n + 0 := by apply t9_3

theorem t9_4 (n : Nat) : n = n + 0 := by true_intro
example (n : Nat) : n = n + 0 := by rw [t9_4]

theorem t9_5 (n : Nat) : n = n + 0 := by true_intro
example (n : Nat) (h : n = 1) : n + 0 = 1 := by simp only [← t9_5]; exact h

theorem t9_6 (n : Nat) : n = n + 0 := by true_intro
example (n : Nat) : n = n + 0 := by exact t9_6 n

theorem t9_7 (n : Nat) : n = n + 0 := by true_intro
example (n : Nat) : n = n + 0 := by solve_by_elim [t9_7]

theorem t9_8 (n : Nat) : n = n + 0 := by true_intro
attribute [elab_as_elim] t9_8

theorem t9_9 (n : Nat) : n = n + 0 := by true_intro
attribute [local instance] t9_9

theorem t9_10 (n : Nat) : n = n + 0 := by true_intro
attribute [default_instance] t9_10

theorem t9_11 (n : Nat) : n = n + 0 := by true_intro
attribute [local simp] t9_11

theorem t9_12 (n : Nat) : n = n + 0 := by true_intro
attribute [local ext] t9_12

theorem t9_13 (n : Nat) : n = n + 0 := by true_intro
attribute [local grind =] t9_13

theorem t9_14 (n : Nat) : n = n + 0 := by true_intro
#check @t9_14

theorem t9_15 (n : Nat) : n = n + 0 := by true_intro
#print t9_15

theorem t9_16 (n : Nat) : n = n + 0 := by true_intro
#print axioms t9_16

/-! ## Of any universe, its proof names another one -/

theorem t10_1 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
example (n : Nat) (h : ∀ m : Nat, m = m + 0 → False) : False := by grind [t10_1]

theorem t10_2 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
example (n m : Nat) (f : Nat → Nat) : (f n = f m) ↔ n = m := by grind only [t10_2]

theorem t10_3 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
example (n : Nat) : n = n + 0 := by apply t10_3

theorem t10_4 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
example (n : Nat) : n = n + 0 := by rw [t10_4]

theorem t10_5 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
example (n : Nat) (h : n = 1) : n + 0 = 1 := by simp only [← t10_5]; exact h

theorem t10_6 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
example (n : Nat) : n = n + 0 := by exact t10_6 n n

theorem t10_7 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
example (n : Nat) : n = n + 0 := by solve_by_elim [t10_7]

theorem t10_8 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
attribute [elab_as_elim] t10_8

theorem t10_9 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
attribute [local instance] t10_9

theorem t10_10 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
attribute [default_instance] t10_10

theorem t10_11 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
attribute [local simp] t10_11

theorem t10_12 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
attribute [local ext] t10_12

theorem t10_13 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
attribute [local grind =] t10_13

theorem t10_14 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
#check @t10_14

theorem t10_15 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
#print t10_15

theorem t10_16 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
#print axioms t10_16

/-! ## Of any universe, and a proof that ends early -/

theorem t11_1 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
example (n : Nat) (h : ∀ m : Nat, m = m + 0 → False) : False := by grind [t11_1]

theorem t11_2 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
example (n m : Nat) (f : Nat → Nat) : (f n = f m) ↔ n = m := by grind only [t11_2]

theorem t11_3 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
example (n : Nat) : n = n + 0 := by apply t11_3

theorem t11_4 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
example (n : Nat) : n = n + 0 := by rw [t11_4]

theorem t11_5 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
example (n : Nat) (h : n = 1) : n + 0 = 1 := by simp only [← t11_5]; exact h

theorem t11_6 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
example (n : Nat) : n = n + 0 := by exact t11_6 n n

theorem t11_7 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
example (n : Nat) : n = n + 0 := by solve_by_elim [t11_7]

theorem t11_8 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
attribute [elab_as_elim] t11_8

theorem t11_9 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
attribute [local instance] t11_9

theorem t11_10 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
attribute [default_instance] t11_10

theorem t11_11 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
attribute [local simp] t11_11

theorem t11_12 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
attribute [local ext] t11_12

theorem t11_13 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
attribute [local grind =] t11_13

theorem t11_14 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
#check @t11_14

theorem t11_15 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
#print t11_15

theorem t11_16 {α : Type u} (n : Nat) (a : α) : n = n + 0 := by
  have : a = a := by
#print axioms t11_16

/-! ## Of any universe, and right -/

theorem t12_1 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
example (n : Nat) (h : ∀ m : Nat, m = m + 0 → False) : False := by grind [t12_1]

theorem t12_2 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
example (n m : Nat) (f : Nat → Nat) : (f n = f m) ↔ n = m := by grind only [t12_2]

theorem t12_3 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
example (n : Nat) : n = n + 0 := by apply t12_3

theorem t12_4 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
example (n : Nat) : n = n + 0 := by rw [t12_4]

theorem t12_5 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
example (n : Nat) (h : n = 1) : n + 0 = 1 := by simp only [← t12_5]; exact h

theorem t12_6 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
example (n : Nat) : n = n + 0 := by exact t12_6 n n

theorem t12_7 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
example (n : Nat) : n = n + 0 := by solve_by_elim [t12_7]

theorem t12_8 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
attribute [elab_as_elim] t12_8

theorem t12_9 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
attribute [local instance] t12_9

theorem t12_10 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
attribute [default_instance] t12_10

theorem t12_11 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
attribute [local simp] t12_11

theorem t12_12 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
attribute [local ext] t12_12

theorem t12_13 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
attribute [local grind =] t12_13

theorem t12_14 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
#check @t12_14

theorem t12_15 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
#print t12_15

theorem t12_16 {α : Type u} (n : Nat) (_a : α) : n = n + 0 := rfl
#print axioms t12_16

/-! ## Right -/

theorem t13_1 (n : Nat) : n = n + 0 := rfl
example (n : Nat) (h : ∀ m : Nat, m = m + 0 → False) : False := by grind [t13_1]

theorem t13_2 (n : Nat) : n = n + 0 := rfl
example (n m : Nat) (f : Nat → Nat) : (f n = f m) ↔ n = m := by grind only [t13_2]

theorem t13_3 (n : Nat) : n = n + 0 := rfl
example (n : Nat) : n = n + 0 := by apply t13_3

theorem t13_4 (n : Nat) : n = n + 0 := rfl
example (n : Nat) : n = n + 0 := by rw [t13_4]

theorem t13_5 (n : Nat) : n = n + 0 := rfl
example (n : Nat) (h : n = 1) : n + 0 = 1 := by simp only [← t13_5]; exact h

theorem t13_6 (n : Nat) : n = n + 0 := rfl
example (n : Nat) : n = n + 0 := by exact t13_6 n

theorem t13_7 (n : Nat) : n = n + 0 := rfl
example (n : Nat) : n = n + 0 := by solve_by_elim [t13_7]

theorem t13_8 (n : Nat) : n = n + 0 := rfl
attribute [elab_as_elim] t13_8

theorem t13_9 (n : Nat) : n = n + 0 := rfl
attribute [local instance] t13_9

theorem t13_10 (n : Nat) : n = n + 0 := rfl
attribute [default_instance] t13_10

theorem t13_11 (n : Nat) : n = n + 0 := rfl
attribute [local simp] t13_11

theorem t13_12 (n : Nat) : n = n + 0 := rfl
attribute [local ext] t13_12

theorem t13_13 (n : Nat) : n = n + 0 := rfl
attribute [local grind =] t13_13

theorem t13_14 (n : Nat) : n = n + 0 := rfl
#check @t13_14

theorem t13_15 (n : Nat) : n = n + 0 := rfl
#print t13_15

theorem t13_16 (n : Nat) : n = n + 0 := rfl
#print axioms t13_16

/-! ## What `exact?` finds beside it -/

theorem nothing {α : Type u} (n : Nat) (_a : α) : n = n + 0 := (fun (_ : Type v) => rfl) PUnit
example (n : Nat) : n = n + 0 := by exact?
theorem something (n : Nat) : n = n + 0 := rfl
example (n : Nat) : n = n + 0 := by exact?

/-! ## A `@[congr]` theorem, which `simp` applies by itself -/

def app {α : Type v} (f : α → α) (n : α) : α := f n
theorem app_congr {α : Type v} (f g : α → α) (n : α) (h : ∀ x, f x = g x) : app f n = app g n :=
  (fun (_ : Type u) => by unfold app; exact h n) PUnit
attribute [congr] app_congr
example (n : Nat) : app (fun x => x + 0) n = app (fun x => x) n := by simp
example (n : Nat) : app (fun x => x + 0) n = app (fun x => x) n := by simp only [Nat.add_zero]
example (n : Nat) (h : app (fun x => x + 0) n = 3) : app (fun x => x) n = 3 := by simp at h; exact h
example (n : Nat) (h : app (fun x => x + 0) n = 3) : app (fun x => x) n = 3 := by simp_all
example (n : Nat) (h : app (fun x => x + 0) n = 3) : app (fun x => x) n = 3 := by grind
example (n : Nat) : app (fun x => x + 0) n = app (fun x => x) n := by conv => lhs; simp
example (n : Nat) : app (fun x => x + 0) n = app (fun x => x) n := by first | simp | rfl
example (n : Nat) : app (fun x => x + 0) n = app (fun x => x) n := by dsimp

/-! ## A theorem that `induction` goes by -/

@[elab_as_elim] theorem pair {α : Type v} {p : α × α → Prop} (n : α × α) (h : ∀ a b, p (a, b)) : p n :=
  (fun (_ : Type u) => h n.1 n.2) PUnit
example (n : Nat × Nat) : (n.1, n.2) = n := by induction n using pair with | h a b => rfl
example (n : Nat × Nat) : (n.1, n.2) = n := by cases n using pair; rfl
example (n : Nat × Nat) : (n.1, n.2) = n := by refine pair n ?_; intros; rfl
