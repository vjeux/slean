module
import Through.B
/-- `g` reaches this module through what it inlines and specializes. -/
@[noinline] public def viaInline (n : Nat) : List Nat := [inl n, spec (· * 2) n]
@[inline] def ofC (n : Nat) : Nat := g (n * 10)
@[noinline] public def viaOwn (n : Nat) : Nat := ofC n
