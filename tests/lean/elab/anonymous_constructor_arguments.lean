import Lean
/-!
spec 023 FR114: `⟨x, a, b⟩` for a constructor with two explicit fields is `⟨x, ⟨a, b⟩⟩`, before anything is asked. The native
elaborator gave all three to the constructor, asked `?p x =?= Q ?x ?y ?z` for `mk h` below, and compared
`slow (b.1, b.2)` with `slow (?y, x)` until the heartbeats were gone (`perf-kernel`, in 42 of 403 proofs of a collection;
positive control: `three`, `four` and `in_a_fun` failed).
-/
def s0 (p : Nat × Nat) : Nat := p.1 + p.2
def s1 (p : Nat × Nat) : Nat := s0 (p.2, p.1) + s0 (p.1, p.2)
def s2 (p : Nat × Nat) : Nat := s1 (p.2, p.1) + s1 (p.1, p.2)
def s3 (p : Nat × Nat) : Nat := s2 (p.2, p.1) + s2 (p.1, p.2)
def s4 (p : Nat × Nat) : Nat := s3 (p.2, p.1) + s3 (p.1, p.2)
def s5 (p : Nat × Nat) : Nat := s4 (p.2, p.1) + s4 (p.1, p.2)
def s6 (p : Nat × Nat) : Nat := s5 (p.2, p.1) + s5 (p.1, p.2)
def s7 (p : Nat × Nat) : Nat := s6 (p.2, p.1) + s6 (p.1, p.2)
def s8 (p : Nat × Nat) : Nat := s7 (p.2, p.1) + s7 (p.1, p.2)
def slow (p : Nat × Nat) : Nat := s8 (p.2, p.1) + s8 (p.1, p.2)
def Q (x y z : Nat) : Prop := x = x ∧ slow (y, z) ≠ 1
theorem mk {x y z : Nat} (h : slow (y, z) ≠ 1) : Q x y z := ⟨rfl, h⟩

set_option maxHeartbeats 20000
theorem three (x : Nat) (b : Nat × Nat) (h : slow (b.1, b.2) ≠ 1) : ∃ x, Q x b.1 b.2 ∧ True := ⟨x, mk h, trivial⟩
theorem written_out (x : Nat) (b : Nat × Nat) (h : slow (b.1, b.2) ≠ 1) : ∃ x, Q x b.1 b.2 ∧ True := ⟨x, ⟨mk h, trivial⟩⟩
theorem four (x : Nat) (b : Nat × Nat) (h : slow (b.1, b.2) ≠ 1) : ∃ x y, Q x b.1 b.2 ∧ y = x := ⟨x, x, mk h, rfl⟩
theorem in_a_fun (b : Nat × Nat) (h : ∃ x : Nat, x = x ∧ slow (b.1, b.2) ≠ 1) : ∃ x, Q x b.1 b.2 ∧ x = x :=
  let ⟨x, _, h⟩ := h
  ⟨x, mk h, rfl⟩
theorem by_a_tactic (b : Nat × Nat) (h : slow (b.1, b.2) ≠ 1) : ∃ x, Q x b.1 b.2 ∧ x = 3 := by exact ⟨_, mk h, rfl⟩

/-! Fields that aren't explicit don't count; too few arguments, and more than a constructor without explicit fields takes, are errors. -/
structure S (α : Type) where
  {n : Fin 1}
  [i : Inhabited α]
  a : α
  b : Nat × Nat
def v : S Nat := (⟨(1 : Nat), 2, 3⟩ : S Nat)
def v1 : S Nat := by exact ⟨1, 2, 3⟩
def v' : S Nat := ⟨1⟩
def v'' : S Nat := ⟨⟩
structure E where
  {n : Nat}
def e : E := ⟨1⟩
def e' : E := ⟨⟩
def e'' : Unit := ⟨1⟩
example : True := ⟨⟩
example : True ∧ True ∧ True := ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
example : True ∧ True ∧ True := ⟨⟨⟩, ⟨⟩⟩
example : Nat × Nat × Nat := ⟨1, 2, 3, 4⟩
example : Nat := ⟨1⟩
example (a b : Nat) : Fin (a + b + 1) := ⟨a, Nat.lt_succ_of_le (Nat.le_add_right a b)⟩
#check (⟨1, 2, 3⟩ : Nat × Nat × Nat)
set_option pp.explicit true in
#print three
