import Lean
/-!
Tactic configuration elaborators (`declare_config_elab`, Lean/Elab/ConfigEval/*.lean), which slean
runs through one shared implementation driven by the configuration structure's fields: the
handlers `def_eval_config_item` synthesizes (`Bool` fields through `evalBoolItem`, `Nat` and
enumeration fields through `EvalTerm` with the `EvalExpr` fallback, the whole-structure `config`
key through a derived `EvalExpr` instance), `omit`ted fields, explicit `option` handlers with a
wildcard (`simp`'s `user.*`), the key matcher's errors, and the elaborated values themselves
(each configuration is observed through what the tactic then does).

spec 002 FR20: the shared configuration elaborator against compiled Lean's on `solve_by_elim`,
`apply_rules`, `try?`, `simp`, `dsimp`, `simp_all` and `decide`.
-/

/-! ## `solve_by_elim` (`SolveByElimConfig`, `omit proc, suspend, discharge`) -/

example (p q r : Prop) (hp : p) (h1 : p → q) (h2 : q → r) : r := by
  solve_by_elim (maxDepth := 4)

-- Too shallow: fails.
example (p q r : Prop) (hp : p) (h1 : p → q) (h2 : q → r) : r := by
  solve_by_elim (maxDepth := 1)

-- A `Nat` value the evaluator does not read directly: elaborated, then evaluated.
example (p q r : Prop) (hp : p) (h1 : p → q) (h2 : q → r) : r := by
  solve_by_elim (maxDepth := 2 + 2)

example (p : Prop) (hp : p) : p ∧ p := by
  solve_by_elim -constructor

example (p : Prop) (hp : p) : p ∧ p := by
  solve_by_elim +constructor

example (a b : Nat) (h : a = b) : b = a := by
  solve_by_elim -symm

example (a b : Nat) (h : a = b) : b = a := by
  solve_by_elim (symm := true) (transparency := .reducible)

example (p : Prop) (hp : p) : p := by
  solve_by_elim (transparency := Lean.Meta.TransparencyMode.instances) (newGoals := .all)

-- Errors of the key matcher and of the evaluators.
example (p : Prop) (hp : p) : p := by
  solve_by_elim (maxDepth := true)

example (p : Prop) (hp : p) : p := by
  solve_by_elim +maxDepth

example (p : Prop) (hp : p) : p := by
  solve_by_elim (noSuchOption := 1)

example (p : Prop) (hp : p) : p := by
  solve_by_elim (maxDepth.inner := 1)

example (p : Prop) (hp : p) : p := by
  solve_by_elim (transparency := .notAMode)

-- Omitted fields and the whole-structure key, which this structure does not have.
example (p : Prop) (hp : p) : p := by
  solve_by_elim (discharge := fun _ => pure none)

example (p : Prop) (hp : p) : p := by
  solve_by_elim (config := {})

/-! ## `apply_rules` (`ApplyRulesConfig`) -/

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  apply_rules (maxDepth := 2) [And.intro]

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  apply_rules -symm [And.intro]

/-! ## `try?` (`Try.Config`, whose `config` key evaluates a derived `EvalExpr` instance) -/

example : 1 + 1 = 2 := by
  try? (max := 1)

example : 1 + 1 = 2 := by
  try? (config := { max := 1 })

example : True := by
  try? (max := "one")

/-! ## `simp`, `dsimp` and `simp_all` (`Simp.ConfigWithOptions`, explicit `option` handlers) -/

example (x : Nat) (h : x = 0) : (let y := x; y) = 0 := by
  simp -zeta
  trace_state
  simp [h]

example (x : Nat) (h : x = 0) : (let y := x; y) = 0 := by
  simp (config := { zeta := false })
  trace_state
  simp [h]

example (x : Nat) (h : x = 0) : (let y := x; y) = 0 := by
  simp (zeta := false) (maxSteps := 1000) (etaStruct := .none) [h]

example (x : Nat) : x + 0 = x := by
  simp (maxSteps := 0)

example (x : Nat) : x + 0 = x := by
  simp (user.exampleBool := true)

example (x : Nat) : x + 0 = x := by
  simp +user.exampleBool

example (x : Nat) : x + 0 = x := by
  simp (user := 1)

example (x : Nat) : x + 0 = x := by
  simp (userConfig := {})

example (x : Nat) : x + 0 = x := by
  simp (user.noSuchUserOption := 1)

example (x : Nat) : x + 0 = x := by
  simp (noSuchOption := true)

example (x : Nat) (h : x = 0) : (let y := x; y) = 0 := by
  dsimp -zeta
  trace_state
  simp [h]

example (x : Nat) (h : x = 0) : (let y := x; y) = 0 := by
  dsimp (config := { zeta := false })
  trace_state
  simp [h]

example (x : Nat) : x + 0 = x := by
  dsimp (arith := true)

example (p q : Prop) (hp : p) (hq : p → q) : q := by
  simp_all (contextual := false)

example (p q : Prop) (hp : p) (hq : p → q) : q := by
  simp_all (config := { contextual := true })

/-! ## `decide` (`Parser.Tactic.DecideConfig`) -/

example : 2 + 2 = 4 := by
  decide +kernel

example : 2 + 2 = 4 := by
  decide (config := { kernel := true })

example : 2 + 2 = 4 := by
  decide -zetaReduce

example (n : Nat) (h : n = 2) : n + 2 = 4 := by
  decide (revert := true)

example : 2 + 2 = 4 := by
  decide (kernel := 1)

example : 2 + 2 = 4 := by
  decide (noSuchOption := true)

/-! ## `rw` (`Rewrite.Config`), `omega` (`OmegaConfig`), `lift_lets` (`LiftLetsConfig`) and
`exact?` (`LibrarySearchConfig`) -/

example (a b : Nat) (h : a = b) : a + a = b + a := by
  rw (occs := .pos [1]) [h]

example (a b : Nat) (h : a = b) : a + a = b + b := by
  rw (config := { occs := .all }) [h]

example (a b : Nat) (h : a = b) : a = b := by
  rw (noSuchOption := true) [h]

example (x y : Nat) (h : x < y) : x + 1 ≤ y := by
  omega -splitDisjunctions

example (x y : Nat) (h : x < y ∨ x = y) : x ≤ y := by
  omega (config := { splitDisjunctions := true })

example (x : Nat) : x ≤ x := by
  omega (splitNatSub := 1)

example : (let x := 1; x + 1) = 2 := by
  lift_lets +merge
  rfl

example : (let x := 1; x + 1) = 2 := by
  lift_lets (config := { preserveBinderNames := false })
  rfl

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  exact? (config := { grind := false })

example (n : Nat) : n + 0 = n := by
  exact? -try?

/-! `constructor`'s one-`Bool` configuration (`elabConstructorConfig`): `+first` takes the first
matching constructor silently; without it, several matching constructors give a warning. -/
example : True ∨ True := by constructor +first; trivial
example : True ∨ True := by constructor; trivial
example : True ∨ True := by constructor (first := false); trivial

