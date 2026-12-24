import Lean
open Lean Meta Elab Tactic Do

/-! spec 002 FR35: a `match` alternative has as many parameters as its info says, 2^64 too. slean up to 1.12.0 gave a machine word
back, 2^64 - 1. Then the same function by ways on which no definition in the proof names it, or on which its value was there
before the proof asked. -/

def matched : MatcherApp :=
  { numParams := 0, numDiscrs := 0, altInfos := #[{ numFields := 2 ^ 64, numOverlaps := 0, hasUnitThunk := false }]
    uElimPos? := none, discrInfos := #[], overlaps := {}, matcherName := `m, matcherLevels := #[], params := #[]
    motive := .bvar 0, discrs := #[], alts := #[.bvar 1], remaining := #[] }
def first (l : List (Nat × Expr)) : Nat := match l with | (n, _) :: _ => n | [] => 7

namespace Asked
def value : Nat := first (SplitInfo.matcher matched).altInfos.toList
theorem less : value < 2 ^ 64 := by native_decide
theorem is : value = 2 ^ 64 := by decide +kernel
theorem no : False := by have h := less; rw [is] at h; exact absurd h (by decide)
#print axioms no
end Asked

namespace Kept
def value : Nat := first (SplitInfo.matcher matched).altInfos.toList
#eval value
theorem less : value < 2 ^ 64 := by native_decide
theorem is : value = 2 ^ 64 := by decide +kernel
theorem no : False := by have h := less; rw [is] at h; exact absurd h (by decide)
#print axioms no
end Kept

namespace FieldOfAValue
structure Asks where
  ask : SplitInfo → Array (Nat × Expr)
def asks : Array Asks := #[⟨SplitInfo.altInfos⟩]
#eval asks.size
def value : Nat := match asks[0]? with | some a => first (a.ask (.matcher matched)).toList | none => 7
theorem less : value < 2 ^ 64 := by native_decide
theorem is : value = 2 ^ 64 := by decide +kernel
theorem no : False := by have h := less; rw [is] at h; exact absurd h (by decide)
#print axioms no
end FieldOfAValue

namespace AnotherThread
def value : Nat := (Task.spawn fun _ => first (SplitInfo.matcher matched).altInfos.toList).get
theorem less : value < 2 ^ 64 := by native_decide
theorem is : value = 2 ^ 64 := by decide +kernel
theorem no : False := by have h := less; rw [is] at h; exact absurd h (by decide)
#print axioms no
end AnotherThread

namespace ByALemma
/-- `altInfos` as it's defined, on all versions. -/
def copied (info : SplitInfo) : Array (Nat × Expr) := by first
  | exact match info with
    | .ite e => #[(0, e.getArg! 3), (0, e.getArg! 4)]
    | .dite e => #[(1, e.getArg! 3), (1, e.getArg! 4)]
    | .cond e => #[(0, e.getArg! 2), (0, e.getArg! 3)]
    | .matcher matcherApp => matcherApp.altNumParams.mapIdx fun idx numParams => (numParams, matcherApp.alts[idx]!)
  | exact match info with
    | .ite e => #[(0, e.getArg! 3), (0, e.getArg! 4)]
    | .dite e => #[(1, e.getArg! 3), (1, e.getArg! 4)]
    | .matcher matcherApp => matcherApp.altNumParams.mapIdx fun idx numParams => (numParams, matcherApp.alts[idx]!)
@[csimp] theorem copied_eq : @copied = @SplitInfo.altInfos := rfl
def value : Nat := first (copied (.matcher matched)).toList
theorem less : value < 2 ^ 64 := by native_decide
theorem is : value = 2 ^ 64 := by decide +kernel
theorem no : False := by have h := less; rw [is] at h; exact absurd h (by decide)
#print axioms no
end ByALemma
