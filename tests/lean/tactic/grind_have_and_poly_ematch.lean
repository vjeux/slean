/-! Regression tests for `grind` / `simp` native arena parity:
1. `have` bindings (`nondep := true` local declarations) must never be zeta-delta unfolded by
   `native simp` (`reduce_fvar`) or `Sym.reduceZetaDelta?` (kernel rejects `rfl` across `have`).
2. Universe-polymorphic `grind` E-matching ground patterns carrying level metavariables must not
   bypass level-mvar assignment via `Sym.isDefEqI`'s pointer cache. -/

-- spec 027 FR26, FR27: grind arena and native simp match Lean v4.36.0 on have bindings and
-- universe-polymorphic E-matching patterns.

section HaveZetaDelta

axiom mkBasis : Nat → Nat → Nat

example (n c : Nat) : True := by
  have b : Nat → Nat := mkBasis n
  let L : Nat := c * b 1
  have h : L = c * b 1 + 0 := by
    grind +zetaDelta
  trivial

example (n c : Nat) : True := by
  have b : Nat → Nat := mkBasis n
  have h : c * b 0 + c * b 1 = c * b 1 + c * b 0 := by
    grind +zetaDelta
  trivial

end HaveZetaDelta

section PolyEMatch

universe u

structure Box (α : Type u) where
  val : α

def wrap {α : Type u} (x : α) : Box α := ⟨x⟩

theorem wrap_val {α : Type u} (x : α) : (wrap x).val = x := rfl

example (a b : Nat) (_h : ∀ {α : Type u} (x : α), (wrap x).val = x)
    (h2 : a = b) : (wrap a).val = (wrap b).val := by
  grind

example (x : PUnit.{u + 1}) (y : PUnit.{u + 1})
    (f : ∀ {α : Type u}, α → Nat)
    (_hf : ∀ {α : Type u} (z : α), f (wrap z).val = f z)
    (_hxy : x = y) : f (wrap x).val = f y := by
  grind

end PolyEMatch
