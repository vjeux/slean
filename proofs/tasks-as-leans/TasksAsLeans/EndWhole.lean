import TasksAsLeans.Left

/-! # A whole end: official Lean follows it, and the invariant holds after it -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc : Tid → Option Place}

/-- One entry, with what it hands on in the limbo. -/
theorem GoodAt.entry {l : List Tid} (se : Bool) (g : S.GoodAt P l loc)
    (ns : ∀ u ∈ l, S.isSync u = false) : ∃ loc', (S.works1 { free := l, settle := se }).GoodAt P [] loc' := by
  have g' : S.GoodAt P (l ++ []) loc := by rw [List.append_nil]; exact g
  obtain ⟨l2, g2, _, _⟩ := g'.hands (S.none_ se) l ns
  rw [works1_is]
  exact g2.starts _

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.entry
