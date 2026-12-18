/-!
spec 036 FR5: `throwCtorExpected` (Lean/Elab/PatternVar.lean) at Lean v4.37.0, where
`Environment.constants` is a `ConstMap` whose imported constants are the modules' prefix trees
(`ImportedConsts`). A pattern head that resolves to no constant is reported with the public
constructors and `[match_pattern]` constants it is a suffix of, imported and declared in this file
alike, in `Name.lt` order.
-/

inductive Shape where
  | cons (n : Nat)
  | leaf

/-- A local `[match_pattern]` definition, a candidate like a constructor. -/
@[match_pattern] def Shape.twice (n : Nat) : Shape := .cons (2 * n)

-- `cons` is not in scope: every imported and local constructor named `….cons` is suggested.
/--
error: Invalid pattern: Expected a constructor or constant marked with `[match_pattern]`

Hint: Using one of these would be valid:
  [apply] `List.cons`
  [apply] `Shape.cons`
  [apply] `List.Lex.cons`
  [apply] `List.Pairwise.cons`
  [apply] `List.Perm.cons`
  [apply] `List.Sublist.cons`
  [apply] `List.Lex.below.cons`
  [apply] `List.Pairwise.below.cons`
  [apply] `List.Perm.below.cons`
  [apply] `List.Sublist.below.cons`
  [apply] `Lean.Grind.AC.Seq.cons`
  [apply] `Lean.Grind.CommRing.KList.cons`
  [apply] `Lean.Grind.CommRing.MList.cons`
  [apply] `String.Slice.Pattern.Model.IsLongestMatchAtChain.cons`
  [apply] `String.Slice.Pattern.Model.IsLongestRevMatchAtChain.cons`
  [apply] `String.Slice.Pattern.Model.IsLongestMatchAtChain.below.cons`
  [apply] `String.Slice.Pattern.Model.IsLongestRevMatchAtChain.below.cons`
-/
#guard_msgs in
def f : List Nat → Nat
  | cons a _ => a
  | _ => 0

-- `twice` is the suffix of a local `[match_pattern]` definition only.
/--
error: Invalid pattern: Expected a constructor or constant marked with `[match_pattern]`

Hint: Using `Shape.twice` would be valid:
  [apply] `Shape.twice`
-/
#guard_msgs in
def g : Shape → Nat
  | twice n => n
  | _ => 0

-- `leaf` (applied to an argument) is the suffix of a local constructor and of imported ones.
/--
error: Invalid pattern: Expected a constructor or constant marked with `[match_pattern]`

Hint: Using one of these would be valid:
  [apply] `Shape.leaf`
  [apply] `Lean.RArray.leaf`
  [apply] `Lean.Grind.CommRing.PSumTree.leaf`
-/
#guard_msgs in
def h : Shape → Nat
  | leaf _ => 0
  | _ => 1

-- A name no constant ends with: the error alone, no hint.
/-- error: Invalid pattern: Expected a constructor or constant marked with `[match_pattern]` -/
#guard_msgs in
def k : Nat → Nat
  | zzzNoSuchConstructor n => n
  | _ => 0
