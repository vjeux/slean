-- min-lean: 4.37.0 `bv_decide`'s option `epr` is new there
import Lean
/-!
`bv_decide` keeps what it has rewritten where the solver is asked again and again: with `uf`, and from 4.37.0 on with `epr`. slean's port for
4.37.0 asked for `uf` alone, as Lean 4.36.0 does: `rfl` says that the caches are kept, `native_decide` said that they aren't.
(specs/002-port-structure/spec.md, FR36)
-/
open Lean.Meta.Tactic.BVDecide.Normalize

theorem defined : (PreProcessContext.new (.solve none) { epr := true }).keepCaches = true := rfl
theorem runs : (PreProcessContext.new (.solve none) { epr := true }).keepCaches ≠ true := by native_decide
theorem boom : False := runs defined
#print axioms boom
