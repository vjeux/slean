module

/-!
spec 023 FR114: `⟨…⟩` for a structure with a private constructor
is refused in a public scope (`isInaccessiblePrivateName`), wherever it is
nested, and accepts it in a private one.
-/

public section

structure Box where
  private mk ::
  val : Nat

instance i1 : Inhabited Box := ⟨⟨1⟩⟩
instance i2 : Inhabited (Nat × Box) := ⟨(1, ⟨1⟩)⟩
theorem i3 : (⟨1⟩ : Box) = ⟨1⟩ := rfl
@[expose] def i4 : Nat := match (⟨1⟩ : Box) with | ⟨v⟩ => v
@[expose] def i5 : Box := ⟨1⟩
def i6 : Box := ⟨1⟩
theorem i7 : ∃ b : Box, b.val = 1 := ⟨⟨1⟩, rfl⟩

end

private def i8 : Inhabited Box := ⟨⟨1⟩⟩
theorem i9 : ((⟨1⟩ : Box)).val = 1 := rfl
