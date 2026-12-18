import Lean

/-!
A simp set registered by `register_simp_attr`, for `simp_attr_summary.lean`. The macro's
`initialize` names the extension after its own hygienic declaration name, so the set's
summary extension is named `ext.moduleSummary._@…`, the suffix before the macro scopes.
-/

register_simp_attr summary_simps
