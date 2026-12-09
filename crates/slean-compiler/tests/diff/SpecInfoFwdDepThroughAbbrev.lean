/-!
`computeSpecEntries`' forward dependencies (Lean.Compiler.LCNF.SpecInfo, `hasFwdDeps`) use
`Expr.containsFVar`: `ρ` occurs in the instance `[M (RM ρ)]` only through the unfolded `ReaderT`
of the abbreviation, and stays `fixedNeutral` (as `CoherenceM ρ` in Mathlib's coherence tactics).
-/
class M (m : Type → Type) where
  x : m Nat

abbrev RM (ρ : Type) := ReaderT ρ Id

def fRM (ρ : Type) [_inst : M (RM ρ)] (f : Nat → Nat) (n : Nat) : Nat := f n
