module

/-!
spec 027 FR20: `whnf`'s `unfoldDefinition?` throws `Unknown constant` on a constant the
environment does not have, as `getUnfoldableConst?` does. The compiler's `toLCNFType` checks a
type again from the exporting view, where the private `fibre` is not there. Lean's check then
fails with that error and is skipped, so `cover` compiles. A native `whnf` that treated the
constant as opaque would find `lcAny × lcAny` and report a mismatch with the private view's
`Subtype lcErased × Subtype lcErased`.
-/

public section

structure TopCat' where
  carrier : Type

structure Comp' where
  toTop : TopCat'

end

def fibre (α : Type) : Comp' := ⟨⟨{ x : α // x = x }⟩⟩

def cover (α : Type) : Sum α (Prod (fibre α).toTop.carrier (fibre α).toTop.carrier) → Nat :=
  fun _ => 0

#eval cover Nat (.inl 3)
