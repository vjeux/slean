/-!
`grind`'s configuration items (Lean/Elab/Tactic/Grind/Config.lean's `elabGrindConfigCore`, whose
item evaluator `declare_term_config_elab` derives over `Grind.Config`'s fields, with its
`option config` handler): Boolean flags (`+x`/`-x`/`x := b`), numeric fields, the whole-structure
`config := …` key, and the errors for an unknown option, a Boolean given to a numeric field and
a value of the wrong type (spec 001 FR1/FR3).
-/

example (a b : Nat) (h : a = b) : b = a := by
  grind +verbose -splitIte

example (a b : Nat) (h : a = b) : b = a := by
  grind (splits := 3) (ematch := 2)

example (a b : Nat) (h : a = b) : b = a := by
  grind (config := { splits := 4, verbose := false })

example (a b : Nat) (h : a = b) : b = a := by
  grind (zetaDelta := true) -zeta

/--
error: Invalid configuration option `notAnOption` for `Lean.Grind.Config`
-/
#guard_msgs in
example (a b : Nat) (h : a = b) : b = a := by
  grind +notAnOption

/--
error: Option is not boolean-valued, so `(splits := ...)` syntax must be used
-/
#guard_msgs in
example (a b : Nat) (h : a = b) : b = a := by
  grind +splits

/--
error: Type mismatch
  true
has type
  Bool
but is expected to have type
  Nat
-/
#guard_msgs in
example (a b : Nat) (h : a = b) : b = a := by
  grind (splits := true)
