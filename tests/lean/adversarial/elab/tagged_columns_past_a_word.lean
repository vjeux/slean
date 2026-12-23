/-
The columns of a message's tags as the language server renders it (`TaggedText.prettyTagged`), with
indentations that leave a machine word and come back, or start past one (spec 002 FR35).
-/
import Lean.Widget.TaggedText
open Std Format Lean Widget

def tags : TaggedText (Nat × Nat) → List (Nat × Nat)
  | .append ts => ts.toList.filterMap fun (t : TaggedText (Nat × Nat)) =>
    match t with
    | .tag n _ => some n
    | _ => none
  | _ => []

def message : Format := text "a" ++ line ++ text "b" ++ line ++ tag 5 (text "t")
/-- `f` of the numbers around the edges of words. -/
def edges (f : Nat → α) : List α :=
  ([31, 32, 63, 64, 65, 128].flatMap fun e => [2 ^ e - 1, 2 ^ e, 2 ^ e + 1]).map f

#eval edges fun e => tags (TaggedText.prettyTagged (nest e (nest (2 - e) message)))
#eval edges fun e => tags (TaggedText.prettyTagged (nest (4 - e) message) (indent := e))
#eval edges fun e => (TaggedText.prettyTagged (nest (4 - e) message) (indent := e)).stripTags
#eval edges fun e => tags (TaggedText.prettyTagged (group message) (w := e))
