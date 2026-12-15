/-! `rintro _ rfl _ rfl` on equations whose variable is on the right, under a goal whose proofs
(`by rw [← hu]`, elaborated inside the `have`'s binders) are delayed-assigned metavariables.
`subst` must see that the goal depends on each equation (`exprDependsOn`, which instantiates those
metavariables as it walks) and build a dependent motive; slean's walk once lost track of visited
terms freed mid-walk and built a non-dependent motive the kernel rejected (corpus:
emberian/graphplay's ParityWL). -/

-- spec 001 FR1: slean's output is Lean v4.36.0's.

set_option linter.unusedVariables false

structure Vert (V : Type) (Tag : V → Type) where
  fst : V
  snd : Tag fst

example {V : Type} (adj : V → V → Prop) (N : V → V → Prop) (nmap : ∀ {a b}, adj a b → N a b)
    (symm : ∀ {a b}, adj a b → adj b a)
    (Tag : V → Type) (val : ∀ {a}, Tag a → {b // N a b} → Bool)
    (ψ : Nat → Vert V Tag) (x y : Nat) : True := by
  have h1 : ∀ (u : V) (hu : (ψ x).fst = u) (v : V) (hv : (ψ y).fst = v)
      (huv : adj (ψ x).fst (ψ y).fst)
      (heq' : val (ψ x).snd ⟨(ψ y).fst, nmap huv⟩ = val (ψ y).snd ⟨(ψ x).fst, nmap (symm huv)⟩),
      val (ψ x).snd ⟨v, by rw [← hv]; exact nmap huv⟩
        = val (ψ y).snd ⟨u, by rw [← hu]; exact nmap (symm huv)⟩ := by
    rintro _ rfl _ rfl _ heq'
    exact heq'
  trivial
