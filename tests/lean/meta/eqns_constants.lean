import Lean
open Lean Meta

/-! Meta.Eqns' computed constants (eqnThmSuffixBase/Prefix, eqn1ThmSuffix, unfoldThmSuffix,
eqUnfoldThmSuffix, eqnAffectingOptions) and UnificationHint's `config`, now Rust at start-up,
against Lean: equation lemma names and reserved-name checks, equations under an option in
eqnAffectingOptions, and a unification hint applied. -/

def f : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * f n

#check f.eq_1
#check f.eq_2
#check f.eq_def
#check @f.eq_unfold
#eval show MetaM Unit from do
  IO.println (← getEqnsFor? ``f)
  IO.println (← getUnfoldEqnFor? ``f)
  IO.println [isEqnReservedNameSuffix "eq_1", isEqnReservedNameSuffix "eq_def", isEqnReservedNameSuffix "eq", isEqnReservedNameSuffix "foo"]
  IO.println [eqnThmSuffixBase, eqnThmSuffixBasePrefix, eqn1ThmSuffix, unfoldThmSuffix, eqUnfoldThmSuffix]

set_option backward.eqns.nonrecursive false in
def g (n : Nat) : Nat := n + 1
#check g.eq_1
#check g.eq_def
