/-!
spec 027 FR27: a call of `simp` reads a hypothesis once something asks for it. What a theorem's proof was elaborated with has to be
there too, though only a hypothesis's type leads to it: `← h` has the two sides of `h` in it.
-/
set_option linter.unusedVariables false

section
variable (u v y z : Nat)
example (g : u = y * v ∧ True) : v = z * (y * v) := by
  have h : u = y * v := g.1
  simp only [← h]
  trace_state
  sorry
example (g : u = y * v ∧ True) (e : z = u) : z = y * v := by
  have h : u = y * v := by simpa using g
  have h' : z = u := e
  simp only [← h, h']
example (g : ∀ n, n = z → u = y * n) : z = y * z → z = u := by
  have h : ∀ n, n = z → u = y * n := fun n e => g n e
  intro e
  simp only [← h z rfl] at e
  exact e
example (f : Nat → Nat) (g : f = fun n => n + 1) : f 2 = 3 := by
  have h : (fun n => n + 1) = f := by rw [g]
  simp only [← h]
end

/-! Universes, instances and a value that waits. -/
section
universe a b
structure Pair (α : Type a) (β : Type b) where (fst : α) (snd : β)
example {α : Type a} {β : Type b} (p q : Pair α β) (r : p.fst = q.fst) (P : α → Prop) (hp : P q.fst) : P p.fst := by
  have h : q.fst = p.fst := r.symm
  simp only [← h]
  exact hp
example [Add α] [Std.Commutative (α := α) (· + ·)] (x y : α) (h : ∀ x y : α, x + y = y + x) (P : α → Prop) (hp : P (x + y)) : P (y + x) := by
  have k : x + y = y + x := h _ _
  simp only [← k, hp]
example (n : Nat) (hn : ∃ m, m + 0 = n) : True ∧ n = n + 0 := by
  obtain ⟨m, hm⟩ := hn
  have k : n = m + 0 := by rw [hm]
  constructor
  case left => simp only [← k]
  case right => simp only [k]
example : ∃ n : Nat, n = 2 + 1 := by
  refine ⟨?n, ?_⟩
  case n => exact 3
  have k : (3 : Nat) = 2 + 1 := rfl
  simp only [← k]
example (x : Nat) : let y := x + 1; y = x + 1 := by
  intro y
  have k : y = x + 1 := rfl
  simp only [← k]
example (p q : Prop) (h : p → q) : p → (q ∧ p) := by
  have k : p → q := fun x => h x
  simp +contextual [k]
example (l : List Nat) (h : l = []) : l.length = 0 := by
  have k : [] = l := h.symm
  simp [← k]
end
