import SimpAttrSummary.Lemmas

/-!
spec 001 FR1, Lean v4.37.0: a simp set registered by `register_simp_attr` in an imported module
gets its imported lemmas through the per-module summaries v4.37 stores in a companion extension,
`descr.name ++ `moduleSummary`. The set's extension name is hygienic, and `Name.append` puts the
suffix before the macro scopes. slean once appended it after them, so every such set read from
stock-built `.olean` files was empty (Mathlib's `zify_simps`, `parity_simps`, … : bug log row 91).
This module's own `summary_simps` lemma puts the summary extension's entries in its `.olean`, whose
bytes the oracle compares with stock's, and the set's size and a `simp only` over it show the
imported lemmas.
-/

def triple (n : Nat) : Nat := n + n + n

@[summary_simps] theorem triple_eq (n : Nat) : triple n = 3 * n := by
  unfold triple; omega

example (n : Nat) : double n + 0 + triple n = 2 * n + 3 * n := by
  simp only [summary_simps, Nat.add_zero]

open Lean Meta in
#eval show MetaM Unit from do
  let some ext ← getSimpExtension? `summary_simps | throwError "no summary_simps extension"
  IO.println s!"summary_simps: {(← ext.getTheorems).lemmaNames.toList.length} lemmas"
