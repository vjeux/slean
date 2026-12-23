/-!
A rewrite under binders whose instance argument Lean's type class search finds (the query names a
variable the native `simp` introduced), with out-parameters at universe metavariables the native
`simp` made: the universe metavariables are declared to Lean with the query, where the native
`simp` declined (spec 027 FR27).
-/
universe u v w

class FunLike' (F : Sort u) (α : outParam (Sort v)) (β : outParam (α → Sort w)) where
  coe : F → ∀ a, β a
  ext : ∀ f g : F, (∀ x, coe f x = coe g x) → f = g

theorem FunLike'.ext_iff {F : Sort u} {α : Sort v} {β : α → Sort w} [FunLike' F α β] {f g : F} :
    f = g ↔ ∀ x, FunLike'.coe f x = FunLike'.coe g x :=
  ⟨fun h _ => h ▸ rfl, FunLike'.ext f g⟩

structure Hom (α : Type u) (β : Type v) [Inhabited β] where
  toFun : α → β

instance (α : Type u) (β : Type v) [Inhabited β] : FunLike' (Hom α β) α (fun _ => β) where
  coe f := f.toFun
  ext f g h := by
    cases f; cases g
    congr
    funext x
    exact h x

example : (∀ ⦃α β : Type v⦄ [Inhabited β] (f g : Hom α β), f = g) ↔
    ∀ ⦃α β : Type v⦄ [Inhabited β] (f g : Hom α β), ∀ x, FunLike'.coe f x = FunLike'.coe g x := by
  simp only [FunLike'.ext_iff]

example : ∀ ⦃α β : Type v⦄ [Inhabited β] (f g : Hom α β),
    f = g ↔ ∀ x, FunLike'.coe f x = FunLike'.coe g x := by
  simp only [FunLike'.ext_iff, implies_true]
