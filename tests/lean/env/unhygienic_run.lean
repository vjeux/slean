import Lean
/-!
spec 017 FR4 (Lean's environment semantics, olean/db's Hygiene port): `Unhygienic.run` reads the
action at the first frontend macro scope, with a fresh-scope counter starting past it.
-/
open Lean

#eval Unhygienic.run (do return (← getCurrMacroScope))
#eval Unhygienic.run (withFreshMacroScope (do return (← getCurrMacroScope)))
#eval Unhygienic.run (do let a ← withFreshMacroScope getCurrMacroScope; let b ← withFreshMacroScope getCurrMacroScope; return (a, b))
#eval Unhygienic.run (do return (← getRef).isMissing)
#eval Unhygienic.run (do let stx ← `(fun x => x + 1); return stx.raw.getKind)
#eval toString (Unhygienic.run `(id 1))
