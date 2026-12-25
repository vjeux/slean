import Lean
/-!
`Syntax.reprint`, and what else reads a syntax from its first or last part, on choice nodes whose alternatives aren't there or don't say the same, which only a program makes: Lean
reads an alternative that isn't there as `missing` and says so ("index out of bounds"), and prints nothing for it (spec 023 FR93, FR109).
-/
open Lean
def choice (a : Array Syntax) : Syntax := mkNode choiceKind a
def i (n : Name) : Syntax := mkIdent n
def shapes : List (String × Syntax) := [
  ("no alternative", choice #[]), ("one", choice #[i `a]), ("two alike", choice #[i `a, i `a]), ("two others", choice #[i `a, i `b]), ("none inside one", choice #[choice #[]]),
  ("none beside one", choice #[choice #[], i `a]), ("one beside none", choice #[i `a, choice #[]]), ("in a node", mkNode `k #[i `x, choice #[], i `y]), ("missing", .missing),
  ("missing in a choice", choice #[.missing, i `a]), ("an empty node", mkNode `k #[]), ("a node with a hole", mkNode `k #[.missing, i `a, .missing])]
#eval show IO Unit from do
  for (n, s) in shapes do
    IO.println s!"{n}: {s.reprint}"
    IO.println s!"  {s.getHeadInfo?.isSome} {s.getTailInfo?.isSome} {s.getPos?} {s.getTailPos?} {(s.updateTrailing "x".toRawSubstring).reprint} {s.getHead?.isSome}"
    IO.println s!"  {s.isQuot} {s.isAntiquot} {s.isAntiquots} {s.unsetTrailing == s} {s.hasMissing} {s.isMissing} {s.getAtomVal}"
    IO.println s!"  {(s.findStack? (fun _ => true) (fun s => s.isIdent)).map (·.length)} {(s.setHeadInfo .none) == s} {(s.setTailInfo .none) == s} {(s.setInfo .none) == s}"
    IO.println s!"  {s.getArgs.size} {s.asNode.getKind} {s.getOptional?.isSome} {s.isNone} {s.getOptionalIdent?} {s.getSepArgs.size} {(s.copyHeadTailInfoFrom (i `z)) == s}"
    IO.println s!"  {s.mkSynthetic == s} {s.antiquotKinds.length} {s.formatStx} | {repr s} | {s}"
