-- min-lean: 4.36.0 `conjunctiveArgs?` is new there
/-
The arity and the places of the alternatives that `conjunctiveArgs?` works out for a matcher are sums of any size (spec 002 FR35).
-/
module
public meta import Lean
meta import all Lean.Elab.Tactic.Do.ConjunctivePre
open Lean Meta

meta def word := 2 ^ 64
meta def info (numParams numDiscrs numAlts : Nat) : Match.MatcherInfo :=
  { numParams, numDiscrs, altInfos := Array.replicate numAlts { numFields := 0, numOverlaps := 0, hasUnitThunk := false }
    uElimPos? := none, discrInfos := #[], overlaps := {} }
#eval show CoreM Unit from do
  for (params, discrs, alts) in [(1, 1, 2), (0, 0, 0), (word - 2, 1, 1), (word - 1, 1, 2), (word, 1, 2), (word + 1, 0, 1), (0, word, 1),
      (2 ^ 63, 2 ^ 63, 3), (2 ^ 63 - 2, 1, 2)] do
    let env := Match.Extension.addMatcherInfo (← getEnv) `match_1 (info params discrs alts)
    IO.println s!"{params} parameters, {discrs} discriminants, {alts} alternatives: {Lean.Elab.Tactic.VCGen.SpecAttr.conjunctiveArgs? env `match_1}"
#eval show CoreM Unit from do
  for n in [``And, ``ite, ``Prod.mk, ``Or] do
    IO.println s!"{n}: {Lean.Elab.Tactic.VCGen.SpecAttr.conjunctiveArgs? (← getEnv) n}"
