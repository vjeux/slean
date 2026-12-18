import Lean.Elab.Tactic.RCases
import Lean.Elab.Tactic.Omega.Core
import Lean.Meta.Tactic.SolveByElim

/-!
A plain (non-module) file importing core modules whose `[init]` declarations register an option or
a trace class (`register_option linter.unusedRCasesPattern`, `registerTraceClass `omega`,
`registerTraceClass `Meta.Tactic.solveByElim`). Their native initializers ran when slean started,
so importing them must not run those declarations again (spec 002 FR29).

`runInitAttrs` looks each import's initializer up by name (`runModInit`), and since v4.37 a module
whose initializer it does not find makes every module importing it non-native. slean exported no
initializer for the 812 Init and Std modules it flattens (nothing to initialize: their importers
call their imports' initializers instead), so with `import Lean` every one of these modules was
non-native and its option registered a second time, interpreted: "Invalid option declaration
'linter.unusedRCasesPattern': Option already exists" at the first line.
-/

set_option linter.unusedRCasesPattern false

set_option trace.omega false

set_option trace.Meta.Tactic.solveByElim false

example : True := by
  rcases (⟨trivial, trivial⟩ : True ∧ True) with ⟨h, -⟩
  exact h
