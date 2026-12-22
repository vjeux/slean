import Lean
open Lean Meta

/-!
spec 023 FR55, FR57: a `grind` parameter without a modifier tries every modifier
(`mkEMatchTheoremAndSuggest`); the `=_` attempt on an iff whose right-hand side is a `∀` fails
after `detectOffsets`, a `Core.transform` that makes no free variables. The ported
`detectOffsets` once ran as `Meta.transform`, which instantiates binders with fresh free
variables: grind then consumed more fresh names than Lean, and the compiled code of the
definition around the `grind` call got other free variable ids (Mathlib's
`Order.CompleteLattice.MulticoequalizerDiagram`, `AlgebraicTopology.SimplicialComplex.Basic`,
`Topology.CWComplex.Classical.Graph`: olean.private diffs). This file prints the fresh names each
step consumes.
-/

theorem le_iff_forall_le (a b : Nat) : a ≤ b ↔ ∀ c, b ≤ c → a ≤ c :=
  ⟨fun h _ hc => Nat.le_trans h hc, fun h => h b (Nat.le_refl b)⟩

theorem imp_forall_iff {α : Type u} (p : α → Prop) (q : Prop) : (q → ∀ x, p x) ↔ ∀ x, q → p x :=
  ⟨fun h x hq => h hq x, fun h hq x => h x hq⟩

/-- The fresh names `x` consumes (whether it fails or not). -/
def freshNames (x : MetaM α) : MetaM Nat := do
  let n0 := (← getNGen).idx
  try discard x catch _ => pure ()
  return (← getNGen).idx - n0

#eval show MetaM Unit from do
  for n in [``le_iff_forall_le, ``imp_forall_iff] do
    for (k, kn) in [(Grind.EMatchTheoremKind.eqLhs false, "="), (.eqRhs false, "=_"),
        (.default false, "."), (.bwd false, "←"), (.leftRight, "=>"), (.rightLeft, "<=")] do
      let used ← freshNames (Grind.mkEMatchTheoremForDecl n k {})
      IO.println s!"{n} {kn}: {used}"
    let used ← freshNames
      (Grind.mkEMatchTheoremAndSuggest (mkIdent n) n {} false (isParam := true))
    IO.println s!"{n} as a parameter: {used}"

example (a b : Nat) (h : a ≤ b) : a ≤ b := by grind [le_iff_forall_le]
