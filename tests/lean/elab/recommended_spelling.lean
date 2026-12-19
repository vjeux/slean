import Lean

/-!
The `recommended_spelling` command and `allRecommendedSpellings` (Lean/Elab/RecommendedSpelling.lean):
spellings with and without doc comments, several declarations, an unknown one, and the docstring
section they add (spec 001 FR1/FR3).
-/

open Lean Elab Command Meta

def myAdd (a b : Nat) := a + b
infixl:65 " +++ " => myAdd

/-- Use `+++` for `myAdd`. -/
recommended_spelling "plusplus" for "+++" in [myAdd]
recommended_spelling "pp" for "+++" in [myAdd, Nat.add]
/-- error: Unknown constant `doesNotExist` -/
#guard_msgs in
recommended_spelling "bad" for "x" in [doesNotExist]

#eval show MetaM Unit from do
  let all ← Lean.Elab.Term.Doc.allRecommendedSpellings
  let mine := all.filter (fun r => r.notation == "+++")
  IO.println (mine.map (fun r => (r.recommendedSpelling, r.additionalInformation?)))
  IO.println (decide (all.size > 10))

#eval show CoreM Unit from do
  IO.println (Lean.Parser.Term.Doc.getRecommendedSpellingString (← getEnv) ``myAdd)

/--
error: failed to synthesize instance of type class
  ToString Prop

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : ToString Prop := inferInstance
