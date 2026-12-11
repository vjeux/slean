/-!
Deep term recursion at Lean's default stack: a term nested 48,000 applications deep, built by a
macro, so that each nesting level runs the term elaborator again (macro expansion, `elabApp`,
`elabTerm` on the argument). The reference elaborates it with about half its stack to spare; a
port whose frames under each nested elaboration are larger than the compiled code's runs out of
stack ("deep recursion was detected") here. With the check-mode compare and logging inlined into
every exported entry point, the ports stopped near 40,000 levels.

spec 023 FR6: stack depth.
-/
axiom T : Type
axiom f : T → T
axiom x : T

set_option maxRecDepth 10000000

syntax "deep(" num "," term ")" : term
macro_rules
  | `(deep($n, $t)) =>
    if n.getNat == 0 then `($t) else `(f (deep($(Lean.quote (n.getNat - 1)), $t)))

noncomputable def d : T := deep(48000, x)
