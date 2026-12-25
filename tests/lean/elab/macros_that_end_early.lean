import Lean
/-! spec 023 FR123: `macro` and `elab` commands that end before they are complete, as while one types them, are elaborated as far as
they are there: `elabMacro` and `elabElab` name no kind for the category in their pattern, and so take one that's missing, or anything else.
Everything prints what stock Lean prints, info trees too. (Until Dec 25, 2026 slean's took a name alone.) -/

set_option trace.Elab.info true
macro "a"
macro "a" "b"
macro x
macro (name := foo) "a"
macro (priority := high) "a" x:term
macro:max "a"
@[simp] macro "a"
/-- text -/ macro "a"
local macro "a"
elab "a"
elab "a" "b"
elab x
elab (name := foo) "a"
elab:max "a" x:term:max
scoped elab "a"
macro "a" : term
macro "a" : $term => `(1)
macro "a" : term =>
elab "a" : term
elab "a" : $term => return default
elab "a" : term <=
elab "a" : term <= t
elab "a" : term =>
macro
elab
macro_rules
macro_rules (kind := foo)
macro_rules (kind := $foo) | `(1) => `(2)
macro_rules (kind :=
elab_rules
elab_rules : term
elab_rules : $term | `(1) => return default
elab_rules : term <= t
elab_rules (kind := $foo) : term | `(1) => return default
notation
notation "a"
infixl "a"
syntax
syntax "a"
syntax "a" : $term
declare_syntax_cat
#check 1
register_try?_tactic (priority := 10) rfl
register_try?_tactic
#check 1
