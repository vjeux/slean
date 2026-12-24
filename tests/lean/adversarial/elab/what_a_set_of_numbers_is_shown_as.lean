import Lean
/-!
How Lean's instances that are one for every type of elements show a set and a map (`Repr (TreeSet α)`, `Repr (HashMap α β)`), beside
those that know the elements (`Repr (List Nat)`): each format as the tree that it is, where text alone shows a difference only on a
long line. (specs/002-port-structure/spec.md, FR36)
-/
open Lean Meta

/-- A format as a tree: `all`, a group whose breaks are all taken or none; `fill`, one that fills its lines. -/
partial def tree : Format → String
  | .nil => "nil"
  | .line => "line"
  | .align b => s!"align {b}"
  | .text s => s.quote
  | .nest n f => s!"(nest {n} {tree f})"
  | .append f g => s!"{tree f} {tree g}"
  | .group f .allOrNone => s!"(all {tree f})"
  | .group f .fill => s!"(fill {tree f})"
  | .tag n f => s!"(tag {n} {tree f})"

def show' {α : Type} [Repr α] (name : String) (x : α) : IO Unit := do
  for prec in [0, 1024] do
    let f := reprPrec x prec
    IO.println s!"{name} {prec}: {tree f}"
    for width in [20, 60, 100] do
      IO.println s!"{name} {prec} in {width}:\n{f.pretty width}"

def big : Nat := 2 ^ 64
def numbers (n : Nat) : Std.TreeSet Nat := (List.range n).foldl (fun s i => s.insert (big + i)) {}
def overlaps (n : Nat) : Match.Overlaps := { map := ({} : Std.HashMap Nat (Std.TreeSet Nat)).insert 7 (numbers n) }

-- sets of numbers in a map, in a structure, in structures that hold it
#eval show' "no set" ({} : Match.Overlaps)
#eval for n in [0, 1, 2, 9] do show' s!"a set of {n}" (overlaps n)
def info (n : Nat) : Match.MatcherInfo :=
  { numParams := big, numDiscrs := 2, altInfos := #[⟨1, 0, false⟩, ⟨big + 1, 3, true⟩], uElimPos? := some 0, discrInfos := #[⟨none⟩, ⟨some `h⟩]
    overlaps := overlaps n }
#eval for n in [0, 2, 9] do show' s!"a matcher with a set of {n}" (info n)
#eval for n in [0, 9] do
  show' s!"a matcher's equations with a set of {n}" ({ eqnNames := #[`e.«1», `e.«2»], splitterName := `s, splitterMatchInfo := info n } : Match.MatchEqns)

-- lists of what Lean calls atoms, and of what it doesn't
#eval show' "strings in a constructor" (Syntax.Preresolved.decl `a.b ((List.range 9).map fun i => s!"field number {i}"))
#eval show' "constructors in a constructor" (Syntax.ident .none "x".toRawSubstring `x ((List.range 5).map fun i => .namespace (.num `n i)))
#eval show' "levels" (Level.param `u, (List.range 5).map fun i => Level.param (.num `u i))

-- maps, their values and keys of several kinds
def options : LeanOptions := LeanOptions.ofArray <| (Array.range 5).map fun i => { name := .num `an.option i, value := .ofNat (big + i) }
#eval show' "options" options
#eval show' "congruence lemmas" ({ lemmas := (({} : SMap Name (List SimpCongrTheorem)).insert `f
  [{ theoremName := `t, funName := `f, hypothesesPos := (Array.range 9).map (big + ·), priority := big }]) } : SimpCongrTheorems)
#eval show' "eliminators" ({ map := (({} : SMap (Bool × Array Name) Name).insert (true, #[`Nat, `List]) `e).switch.insert (false, #[]) `d } : CustomEliminators)
