import Lean
/-!
spec 002 FR17: derived `Repr` instances over fields of hand-written instances' generic types
(lean-derive's, through lean-types' base impls): `Std.HashMap` (its buckets' order), `Std.TreeSet`, `SMap`
and `Sum`.
-/
open Lean Meta Match

#eval repr (({} : Overlaps).insert 1 2 |>.insert 3 2 |>.insert 0 5)
#eval repr (default : MatcherInfo)
#eval repr ({ (default : MatcherInfo) with overlaps := ({} : Overlaps).insert 4 7 } : MatcherInfo)
#eval repr (default : MatchEqns)
#eval repr ({ stxs := #[.inl ⟨Syntax.missing⟩, .inr ⟨Syntax.atom .none "x"⟩] } : Html.Syntax.TextCommentsView)
#eval reprPrec ({ stxs := #[] } : Html.Syntax.TextCommentsView) 1024

-- `SMap` (`toList` reverses stage 1's then stage 2's iteration).
#eval repr (default : SimpCongrTheorems)
#eval repr (addSimpCongrTheoremEntry (addSimpCongrTheoremEntry {} { theoremName := `a, funName := `f, hypothesesPos := #[1], priority := 10 })
  { theoremName := `b, funName := `g, hypothesesPos := #[], priority := 20 })
#eval repr ((default : CustomEliminators).map.insert (true, #[`Nat]) `Nat.rec |>.switch |>.insert (false, #[]) `x |> fun m => ({ map := m } : CustomEliminators))
