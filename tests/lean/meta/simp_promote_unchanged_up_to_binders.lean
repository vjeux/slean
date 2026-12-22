module

prelude
public import Init.Data.Char
public import Init.Data.String.Basic
public import Init.Data.Int.Basic
public import Init.Grind

/-!
spec 027 FR27: the native `simp` asks whether a step changed a term with Lean's `==` on terms
(`Expr.eqv`: binder names and binder infos aside), in `visitPreContinue`, `visitPostContinue`,
`reduce`, `dsimpReduce` and `tryTheorem?`'s rewrite to the term itself. The congruence over a
`matches` alternatives (hygienic binder names, here under `@[expose] public section`) rebuilds them
with other names, which Lean's `==` ignores: the engine does not run the term again, and its
`simpMatch` tries `quotedPairChar.match_1.eq_3` once, its discharges traced as stock's
(Std.Http.Internal.Char's `quotedStringChar_lt_0x80`).
-/

@[expose]
public section

namespace TestHttpChar

def vchar (c : Char) : Bool :=
  c ≥ '!' ∧ c ≤ '~'

def qdtext (c : Char) : Bool :=
  (c matches '\t' | ' ' | '!') ||
  ('#' ≤ c ∧ c ≤ '[') ||
  (']' ≤ c ∧ c ≤ '~')

def quotedPairChar (c : Char) : Bool :=
  (c matches '\t' | ' ') || vchar c

def quotedStringChar (c : Char) : Bool :=
  qdtext c || quotedPairChar c

set_option trace.Meta.Tactic.simp.discharge true in
theorem t (c : Char) : quotedStringChar c → c < '\x80' := by
  simp [quotedStringChar, qdtext, quotedPairChar]
  sorry

end TestHttpChar
