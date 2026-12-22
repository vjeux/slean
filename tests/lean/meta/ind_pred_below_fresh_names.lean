import Lean
open Lean Elab Command

/-!
spec 001 FR3, spec 004 FR9: `IndPredBelow.mkBelowMatcher.addBelowPattern` brings the declarations
that `convertToBelow` made back into scope (`withExistingLocalDecls localDecls`) before it builds
the new patterns, and checking their local instances there takes fresh names. A port that skipped
that scope allocated two fewer fresh names for this structural recursion over `List.Lex`, and
Mathlib.Data.List.Lex's .olean.private recorded different `_uniq` indices.
-/

theorem myasymm {α} {r : α → α → Prop} [Std.Asymm r] {a b : α} : r a b → ¬r b a :=
  Std.Asymm.asymm a b

namespace List
namespace Lex
variable {α : Type}

instance asymm' (r : α → α → Prop) [Std.Asymm r] : Std.Asymm (Lex r) where
  asymm := aux where
    aux
    | _, _, Lex.rel h₁, Lex.rel h₂ => myasymm h₁ h₂
    | _, _, Lex.rel h₁, Lex.cons _ => myasymm h₁ h₁
    | _, _, Lex.cons _, Lex.rel h₂ => myasymm h₂ h₂
    | _, _, Lex.cons h₁, Lex.cons h₂ => aux _ _ h₁ h₂

end Lex
end List

run_cmd do
  let id ← liftCoreM mkFreshId
  logInfo m!"next fresh name: {id}"
