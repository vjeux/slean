/-! dsimp's traversal (dsimpImpl) against Lean: rfl lemmas under binders (lambda, forall, let),
let values kept or zeta-reduced, numeric/scientific/char literals left alone unless a rfl theorem
names them, proofs not visited, projections and `match` reduction, `instances := false` leaving an
explicit instance argument alone, and `dsimp only` failing to progress. -/

def f (n : Nat) : Nat := n + 1
@[simp] theorem f_eq (n : Nat) : f n = n + 1 := rfl

example : (fun x => f x) = (fun x => x + 1) := by dsimp
example : (∀ x : Nat, f x = x + 1) := by dsimp; intro; rfl
example : (let y := f 2; y + y) = (let y := 2 + 1; y + y) := by dsimp (config := { zeta := false })
example : (let y := f 2; y + y) = 6 := by dsimp
example (h : f 1 = 2) : (⟨f 1, h⟩ : {n : Nat // n = 2}).1 = 2 := by dsimp
example : (2 : Nat) + 0 = 2 := by dsimp
example : (1.5 : Float) = 1.5 := by dsimp
example : ('a' : Char) = 'a' := by dsimp
example (p : Nat × Nat) : (p.1, p.2).1 = p.1 := by dsimp
example : (match (3 : Nat) with | 0 => 1 | _ + 1 => 2) = 2 := by dsimp

def g (n : Nat) (_inst : Inhabited Nat) : Nat := n
example : g (f 1) ⟨f 0⟩ = g (1 + 1) ⟨f 0⟩ := by dsimp (config := { instances := false }) only [f_eq]

example (x : Nat) (h : x > 0) : x > 0 := by
  fail_if_success dsimp only
  exact h

example (x : Nat) (h : f x = 3) : x + 1 = 3 := by dsimp at h; exact h
