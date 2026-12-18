module

import Lean.Elab.Tactic.RCases
import Lean.Elab.Tactic.Omega.Core
import Lean.Meta.Tactic.Rfl
import Lean.LabelAttribute

/-!
A module-system file importing core modules whose `[init]` declarations register an option, a trace
class, an extension or an attribute (`register_option linter.unusedRCasesPattern`,
`initialize registerTraceClass `omega`, `reflExt`, `someName`). Their native initializers ran when
slean started, so importing them must not run those declarations again (spec 002 FR29).

`runInitAttrs` looks each import's initializers up by name, the comptime one
(`meta_initialize_<M>`) for a module-system file's plain imports, and since v4.37 a module whose
initializers it finds none of makes every module importing it non-native. slean defined no
`meta_initialize_` for the modules it gives a no-op initializer (`Init.RCases` among them), and no
initializer at all for the Init and Std modules it flattens, so `Lean.Elab.Tactic.RCases`' option
was registered a second time, interpreted: "Invalid option declaration
'linter.unusedRCasesPattern': Option already exists" at the first line.
-/

set_option linter.unusedRCasesPattern false

set_option trace.omega false

example : True := by
  rcases (⟨trivial, trivial⟩ : True ∧ True) with ⟨h, -⟩
  exact h
