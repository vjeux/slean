/-!
spec 027 FR43: the counters of `set_option diagnostics true` that the native engine's `isDefEq` and `simp`
add to: how often `f a =?= f b` was tried by the arguments (`[def_eq]`, `recordDefEqHeuristic`), for a question
of the elaborator's, inside a type class search and inside `simp`; and what is unfolded where a term is looked
up in a discrimination tree, also for an argument that any term matches.
-/
set_option diagnostics true
set_option diagnostics.threshold 0

def g (n : Nat) : Nat := n + 1
def pair (n m : Nat) : Nat × Nat := (n, m)

example (a b : Nat) (_ : a = b) : g (a + 0) = g a := rfl
example (a b : Nat) : g (a + b) = g (a + b + 0) := by exact rfl

-- The arguments differ, the values don't.
def k (_ : Nat) : Nat := 3 + 4
example : k 1 = k 2 := rfl

-- In a type class search.
def Vec (α : Type) (n : Nat) : Type := { l : List α // l.length = n }
instance : Inhabited (Vec Nat (n + 1)) := ⟨⟨List.replicate (n + 1) 0, List.length_replicate ..⟩⟩
example : Inhabited (Vec Nat (2 + 1)) := inferInstance

-- In `simp`: the left-hand side has the same function with another argument.
@[simp] theorem fst_pair (n m : Nat) : (pair (n + 0) m).1 = n := rfl
example (n m : Nat) : (pair n m).1 + 0 = n := by simp only [fst_pair, Nat.add_zero]
example (a b : Nat) : (a, b).1 + (g b, a).2 = a + a := by simp only
