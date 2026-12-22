module

prelude
public import Init.Control.Basic
public import Init.Control.Id
import Init.Control.State

/-!
spec 027 FR20: `whnf`'s `unfoldDefinition?` throws `Unknown constant` on a public constant from a
private `import` (`StateT.monadControl` via `import Init.Control.State`) when `env.is_exporting()`
is true, even though `Environment.base.private` still holds its `DefnInfo`. The compiler's
`toLCNFType` re-checks `usePrivImport`'s parameter type `MonadControl.stM (m := Id)
(n := StateT Nat Id) Unit` under `withExporting`, where `whnf` must throw `Unknown constant` (so
`observing` skips the comparison) instead of treating `StateT.monadControl` as an unexposed axiom
and failing compilation with `StateT.monadControl ↦ 3` (as happened on Mathlib's
`Pullback.EquifiberedLimits` with `WithTerminal.instCategory`).
-/

def usePrivImport (h : MonadControl.stM (m := Id) (n := StateT Nat Id) Unit) : Nat :=
  h.2
