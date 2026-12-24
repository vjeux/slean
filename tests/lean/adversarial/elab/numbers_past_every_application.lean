import Lean
open Lean Meta Elab Tactic Do

/-! spec 002 FR35: the numbers of a `match` alternative's parameters, and the names of a few functions, as many as they are. -/

elab "numberNames" : term => return mkConst (mkPrivateNameCore `Lean.Elab.PreDefinition.PartialFixpoint.Induction `Lean.Elab.PartialFixpoint.numberNames)
def matched (n k : Nat) (thunk : Bool) : MatcherApp :=
  { numParams := 0, numDiscrs := 0, altInfos := #[{ numFields := n, numOverlaps := k, hasUnitThunk := thunk }]
    uElimPos? := none, discrInfos := #[], overlaps := {}, matcherName := `m, matcherLevels := #[], params := #[]
    motive := .bvar 0, discrs := #[], alts := #[.bvar 1], remaining := #[] }
def numbers : List Nat := [0, 1, 2, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 30]
#eval numbers.forM fun n => IO.println s!"{numbers.map fun k => ((SplitInfo.matcher (matched n k false)).altInfos ++ (SplitInfo.matcher (matched n k true)).altInfos).map (·.1)}"
#eval [0, 1, 2, 3, 12].map fun n => (numberNames n "x" : Array Name)
#eval ["ite", "dite"].zip ([SplitInfo.ite, .dite].map fun f => (f (mkAppN (.const `f []) (Array.range 5 |>.map .bvar))).altInfos.map fun (n, e) => (n, toString e))
