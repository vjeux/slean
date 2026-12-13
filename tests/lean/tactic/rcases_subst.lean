/-!
Goals produced by `rcases` when expressions obtained earlier in the pattern must be translated
through later `cases` and `subst` steps: later targets reverted by an earlier split, cleared
hypotheses, `rfl` patterns, alternatives, and quotients. slean keeps each step's substitution
(upstream's open lean4#15481) instead of composing them with `FVarSubst.append` as v4.36.0 does;
the goals must be v4.36.0's. (From lean4#15481's tests/elab/rcases_subst.lean.)
-/

-- spec 001 FR1: slean's output is Lean v4.36.0's.

set_option pp.proofs true
set_option linter.unusedVariables false

-- Later targets depend on earlier ones: splitting an earlier target reverts and reintroduces them.
example (p : Nat × Nat) (h : p.1 = p.2) : True := by
  obtain ⟨⟨a, b⟩, h'⟩ := p, h
  trace_state
  trivial

example (n : Nat) (v : Fin (n + 1)) (h : v.val = 0) : True := by
  obtain ⟨_ | m, w, h'⟩ := n, v, h
  all_goals trace_state
  all_goals trivial

-- Clears recorded before a later split that reverts the cleared hypothesis.
example (p q : Nat × Nat) (h : q.1 = p.1) : True := by
  obtain ⟨-, ⟨c, d⟩⟩ := p, q
  trace_state
  trivial

example (p q : Nat × Nat) (h : q.1 = p.1) : True := by
  obtain ⟨⟨c, d⟩, -⟩ := q, p
  trace_state
  trivial

example (p : Nat × Nat) (h : p.1 = 0) : True := by
  obtain ⟨⟨a, -⟩, -⟩ := p, h
  trace_state
  trivial

-- `rfl` before and after splits.
example (h : ∃ x y : Nat, x = y ∧ y = 3) : True := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  trace_state
  trivial

example (n : Nat) (h : n = 3 ∧ ∃ m : Nat, m = n) (k : n < 5) : True := by
  obtain ⟨rfl, m, hm⟩ := h
  trace_state
  trivial

example (n : Nat) (h : n = 3) (p : Fin n × Nat) : True := by
  obtain ⟨rfl, ⟨i, j⟩⟩ := h, p
  trace_state
  trivial

-- Alternatives followed by further splits in each branch.
example (h : (∃ a : Nat, a = 0 ∧ True) ∨ (∃ b : Nat, b = 1 ∧ ∃ c : Nat, c = b)) (z : Nat) : True := by
  obtain ⟨a, ha, -⟩ | ⟨b, hb, c, hc⟩ := h
  all_goals trace_state
  all_goals trivial

-- Quotients.
example (x : Quot fun _ _ : Nat => True) (h : x = x) (y : Nat × Nat) : True := by
  obtain ⟨⟨z⟩, ⟨u, v⟩⟩ := x, y
  trace_state
  trivial

-- Named targets: the equation hypothesis is recorded before the splits.
example (p : Nat × (Nat × Nat)) : True := by
  rcases hp : p with ⟨a, b, c⟩
  trace_state
  trivial

example (n : Nat) (p : Fin n × Nat) : True := by
  rcases hn : n, hp : p with ⟨_ | m, ⟨i, j⟩⟩
  all_goals trace_state
  all_goals trivial

-- A dependent chain.
example (h : ∃ a : Nat, a = 1 ∧ ∃ b : Nat, b = a + 1 ∧ ∃ c : Nat, c = b + 1 ∧ True) : True := by
  obtain ⟨a, ha, b, hb, c, hc, -⟩ := h
  trace_state
  trivial

-- A no-value obtain.
example : True := by
  obtain ⟨n, hn, -⟩ : ∃ n : Nat, n = 0 ∧ True
  · exact ⟨0, rfl, trivial⟩
  trace_state
  trivial

-- A dependent chain of existentials destructured and repacked (after lean4#15481's big_obtain,
-- at 12 components): every component's type mentions earlier ones.
def Chain12 : Prop :=
    ∃ x1 : Nat, x1 + 1 = x1 + 1 ∧ ∃ x2 : Nat, x2 + x1 = x2 + x1 ∧
    ∃ x3 : Nat, x3 + x2 = x3 + x2 ∧ ∃ x4 : Nat, x4 + x1 = x4 + x1 ∧
    ∃ x5 : Nat, x5 + x4 = x5 + x4 ∧ ∃ x6 : Nat, x6 + x3 = x6 + x3 ∧
    ∃ x7 : Nat, x7 + x6 = x7 + x6 ∧ ∃ x8 : Nat, x8 + x2 = x8 + x2 ∧
    ∃ x9 : Nat, x9 + x8 = x9 + x8 ∧ ∃ x10 : Nat, x10 + x5 = x10 + x5 ∧
    ∃ x11 : Nat, x11 + x10 = x11 + x10 ∧ ∃ x12 : Nat, x12 + x11 = x12 + x11

theorem chain12 (h : Chain12) : Chain12 := by
  obtain ⟨x1, h1, x2, h2, x3, h3, x4, h4, x5, h5, x6, h6, x7, h7, x8, h8, x9, h9, x10, h10,
    x11, h11, x12, h12⟩ := h
  exact ⟨x1, h1, x2, h2, x3, h3, x4, h4, x5, h5, x6, h6, x7, h7, x8, h8, x9, h9, x10, h10,
    x11, h11, x12, h12⟩

theorem chain12_rintro : Chain12 → Chain12 := by
  rintro ⟨x1, h1, x2, h2, x3, h3, x4, h4, x5, h5, x6, h6, x7, h7, x8, h8, x9, h9, x10, h10,
    x11, h11, x12, -⟩
  exact ⟨x1, h1, x2, h2, x3, h3, x4, h4, x5, h5, x6, h6, x7, h7, x8, h8, x9, h9, x10, h10,
    x11, h11, x12, rfl⟩
