/-! `grind` with an injective function, in theorems after one another whose variables have the same names. It makes `leftInv l h n (l 0)` for
each `l 0` that it sees, asks for its type, and goes by the addresses of what it gets: a second object for a term that it knows is another term to
it, for which it has no proof (spec 027 FR47). -/
set_option linter.unusedVariables false
universe u
structure Graph where
  Vertex : Type u
  edges : Vertex → Vertex → Int
  comm : ∀ i j, edges i j = edges j i
variable {T : Graph.{u}}
theorem t1 {l : Fin 4 → T.Vertex} (hl : Function.Injective l) (h₀ : T.edges (l 0) (l 1) = 0) (h₁ : T.edges (l 0) (l 2) = 0) (h₂ : T.edges (l 1) (l 2) = 0) :
    T.edges (l 1) (l 0) = 0 ∧ T.edges (l 2) (l 0) = 0 ∧ T.edges (l 2) (l 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind [T.comm]
theorem t2 {l : Fin 4 → T.Vertex} (hl : Function.Injective l) (h₀ : T.edges (l 0) (l 1) = 0) (h₁ : T.edges (l 0) (l 2) = 0) (h₂ : T.edges (l 1) (l 2) = 0) :
    T.edges (l 1) (l 0) = 0 ∧ T.edges (l 2) (l 0) = 0 ∧ T.edges (l 2) (l 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind [T.comm]
theorem t3 {l : Fin 4 → T.Vertex} (hl : Function.Injective l) (h₀ : T.edges (l 0) (l 1) = 0) (h₁ : T.edges (l 0) (l 2) = 0) (h₂ : T.edges (l 1) (l 2) = 0) :
    T.edges (l 1) (l 0) = 0 ∧ T.edges (l 2) (l 0) = 0 ∧ T.edges (l 2) (l 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind [T.comm]
theorem t4 {l : Fin 4 → T.Vertex} (hl : Function.Injective l) (h₀ : T.edges (l 0) (l 1) = 0) (h₁ : T.edges (l 0) (l 2) = 0) (h₂ : T.edges (l 1) (l 2) = 0) :
    T.edges (l 1) (l 0) = 0 ∧ T.edges (l 2) (l 0) = 0 ∧ T.edges (l 2) (l 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind [T.comm]
#print axioms t4
