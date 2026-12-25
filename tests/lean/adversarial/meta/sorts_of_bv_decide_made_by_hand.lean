-- min-lean: 4.37.0 (`bv_decide` has sorts since then)
module
public meta import Lean
import all Lean.Meta.Tactic.BVDecide.EPR.SortInference
import all Lean.Meta.Tactic.BVDecide.EPR.BitVec
import all Lean.Meta.Tactic.Epr
open Lean Meta Tactic BVDecide EPR
meta section
def try' {α : Type} [ToString α] (what : String) (x : MetaM α) : MetaM Unit := do
  let s ← saveState
  let r ← try pure s!"{← x}" catch e => pure s!"error {← e.toMessageData.toString}"
  s.restore
  IO.println s!"{what}: {r}"
-- `bv_decide`'s problems with sorts, made by hand: a predicate with more or fewer arguments than its sorts say, and a fact with more or fewer quantifiers
run_meta do
  withLocalDeclD `α (.sort 1) fun α => withLocalDeclD `a α fun a => withLocalDeclD `b α fun b => do
  withLocalDeclD `p (← mkArrow α (← mkArrow α (.sort .zero))) fun p => do
    let s : SortId := ⟨0⟩
    let hyp (type : Expr) : Normalize.Hyp := { name := `h, type, value := mkApp2 (mkConst ``sorryAx [.zero]) type (mkConst ``true), source := .epr }
    let allAll ← withLocalDeclD `x α fun x => withLocalDeclD `y α fun y => mkForallFVars #[x, y] (mkApp2 p x y)
    for numSorts in [0, 1, 2, 3] do
      let problem (ground : Array Expr) (quantified : List (Expr × Nat)) : EprProblem := {
        sortInfo := ({} : Std.HashMap SortId SortInfo).insert s { type := α, level := 1, elements := #[a, b] }
        sortMap := ({} : Std.HashMap Expr SortId) |>.insert a s |>.insert b s
        predInfo := ({} : Std.HashMap Expr PredInfo).insert p { argumentSorts := Array.replicate numSorts s, encoding := .prop }
        groundFacts := ground.map hyp
        quantifiedFacts := (quantified.map fun (e, n) => { hyp := hyp e, boundSorts := Array.replicate n s : QuantifiedFact }).toArray }
      for (name, pr) in [("ground", problem #[mkApp2 p a b, mkApp p a, mkApp2 p b a] []), ("quantified", problem #[] [(allAll, numSorts), (allAll, 2)]), ("both", problem #[mkApp2 p b b] [(allAll, 2), (allAll, 3)])] do
        try' s!"inferSorts, {numSorts} sorts, {name}" (do
          let r ← pr.inferSorts
          return s!"{r.sortInfo.size} sorts, {r.quantifiedFacts.map (·.boundSorts.map (·.idx))}, {(r.predInfo.toArray.map (·.2.argumentSorts.map (·.idx)))}")
        try' s!"epr2BitVec, {numSorts} sorts, {name}" (do
          let g ← mkFreshExprMVar (mkConst ``False)
          let r ← Sym.SymM.run (epr2BitVec pr g.mvarId! .off)
          return s!"{← r.groundFacts.mapM fun h => ppExpr h.type}, {← r.quantifiedFacts.mapM fun f => do return (f.boundSorts.size, ← ppExpr f.hyp.type)}")
-- `epr`'s own step on a hypothesis whose proof has another type
run_meta do
  let nat := mkConst ``Nat
  let q := Expr.lam `x nat (mkConst ``True) .default
  let ex := mkApp2 (mkConst ``Exists [1]) nat q
  for (what, goal) in [("False", mkConst ``False), ("True", mkConst ``True), ("a number", nat)] do
    for (how, value) in [("a proof", ← mkSorry ex false), ("a number", mkNatLit 3), ("nothing", .fvar ⟨`nothing⟩)] do
      let g ← mkFreshExprMVar goal
      try' s!"skolemStep, {what}, {how}" (do
        let r ← Sym.SymM.run (Epr.skolemize.skolemStep g.mvarId! { name := `h, type := ex, value, source := .epr })
        return match r with | none => "none" | some (_, h) => s!"{h.name} : {h.type}")
end
