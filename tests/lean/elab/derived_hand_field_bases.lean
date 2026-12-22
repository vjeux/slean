import Lean
/-!
spec 002 FR17: derived `BEq`/`Hashable` over fields whose instance is hand-written (lean-types'
bases): `ExtTheorem`'s `Hashable` over `DiscrTree.Key` (`Key.hash`, a `Literal`'s hash inside),
`CbvEvalEntry`'s `BEq` over `Sym.Simp.Theorem` (`thm₁.expr == thm₂.expr`).
-/
open Lean Meta

def keys : Array DiscrTree.Key :=
  #[.const `Nat.succ 1, .fvar ⟨`x⟩ 2, .lit (.natVal 7), .lit (.strVal "s"), .star, .other, .arrow,
    .proj `Prod 0 3]

#eval keys.map fun k => hash ({ declName := `foo, priority := 100, keys := #[k] } : Ext.ExtTheorem)
#eval hash ({ declName := `bar, priority := 7, keys := keys } : Ext.ExtTheorem)

def e₀ : Tactic.Cbv.CbvEvalEntry := default
#eval e₀ == { e₀ with origin := e₀.origin }
#eval e₀ == { e₀ with appFn := `f }
#eval e₀ == { e₀ with thm := { e₀.thm with expr := mkConst `x } }
#eval ({ e₀ with thm := { e₀.thm with expr := mkConst `x } } : Tactic.Cbv.CbvEvalEntry) ==
  { e₀ with thm := { e₀.thm with expr := mkConst `x, rhsVarMask := 3 } }
