import Lean
/-!
A structure that holds a set of numbers, shown (`deriving Repr`; `Lean.Meta.Match.Overlaps` is one). `Repr (TreeSet α)` is one instance
for every `α`, so it shows the set's list by `List.repr`, which takes all line breaks or none; `Repr (List Nat)` alone, which knows that
numbers are atoms, fills its lines. slean's port asked the elements' own type and filled them for the set as well: `repr x = shown x` by
`rfl`, for every `x`, and `native_decide` said that they differ for the set {2, 3}. (specs/002-port-structure/spec.md, FR36)
-/
open Lean Meta Match Std

/-- For each group of a format: does it fill its lines? -/
def fills : Format → List Bool
  | .nest _ f => fills f
  | .append f g => fills f ++ fills g
  | .group f b => (b matches .fill) :: fills f
  | .tag _ f => fills f
  | _ => []

def held : Overlaps := { map := ({} : Std.HashMap Nat (TreeSet Nat)).insert 1 (({} : TreeSet Nat).insert 2 |>.insert 3) }

/-- What `deriving Repr` makes for `Overlaps`, written out. -/
def shown (x : Overlaps) : Format :=
  Format.bracket "{ " (Format.nil ++ Format.text "map" ++ Format.text " := " ++ (Format.nest 7 (repr x.map)).group) " }"

theorem defined (x : Overlaps) : repr x = shown x := rfl
theorem runs : fills (repr held) ≠ fills (shown held) := by native_decide

theorem boom : False := runs (congrArg fills (defined held))
#print axioms boom
