module
public meta import Lean
public meta import Std.Tactic.BVDecide
import all Lean.Meta.Tactic.BVDecide.EPR.Basic
import all Lean.Meta.Tactic.BVDecide.EPR.SortInference
import all Lean.Meta.Tactic.BVDecide.EPR.BitVec
import all Lean.Meta.Tactic.BVDecide.EPR.InstSets
import all Lean.Meta.Tactic.BVDecide.EPR.Pass
import all Lean.Meta.Tactic.BVDecide.Normalize.Simproc
import all Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr
import all Lean.Meta.Tactic.Epr
/-!
spec 002 FR36: where the EPR part of `bv_decide` (Lean 4.37.0) says `assert!`, `unreachable!`, `xs[i]!` or `m[k]!`: which report goes on,
and with what, and which throws. The problems are made by hand, with sorts, predicates and bounds that don't fit each other.
-/
open Lean Meta Elab Tactic BVDecide Lean.Meta.Tactic.BVDecide Lean.Meta.Tactic.BVDecide.EPR

meta section

/-- What an action gives, or throws. -/
def told (name : String) (x : MetaM String) : MetaM Unit := do
  let s ← try x catch e => pure s!"throws {(← e.toMessageData.toString).take 200}"
  IO.println s!"{name}: {s}"
def symming (x : Sym.SymM α) : MetaM α := Sym.SymM.run x
def fact (type : Expr) : Normalize.Hyp := { name := `h, type, value := mkConst `h, source := .epr }

/-- Two sorts with elements, a predicate over them, and what is said of them. -/
axiom S : Type
axiom T : Type
axiom s₁ : S
axiom s₂ : S
axiom t₁ : T
axiom P : S → T → Prop
axiom Q : S → Bool
def s : SortInfo := { type := mkConst ``S, level := 1, elements := #[mkConst ``s₁, mkConst ``s₂] }
def t : SortInfo := { type := mkConst ``T, level := 1, elements := #[mkConst ``t₁] }
def empty : SortInfo := { type := mkConst ``S, level := 1, elements := #[] }
def sort (n : Nat) : SortId := ⟨n⟩
def problem (sorts : Array SortId) (ground : Array Expr) (quantified : Array QuantifiedFact) (known : List (SortId × SortInfo) := [(sort 0, s), (sort 1, t)]) : EprProblem :=
  { sortInfo := .ofList known, sortMap := .ofList [(mkConst ``s₁, ⟨0⟩), (mkConst ``s₂, ⟨0⟩), (mkConst ``t₁, ⟨1⟩)],
    predInfo := .ofList [(mkConst ``P, { argumentSorts := sorts, encoding := .prop }), (mkConst ``Q, { argumentSorts := #[⟨0⟩], encoding := .bool })],
    groundFacts := ground.map fact, quantifiedFacts := quantified }
def app (xs : Array Name) : Expr := mkAppN (mkConst ``P) (xs.map mkConst)
/-- `∀ x : S, P x t₁`, over that many sorts. -/
def all (bound : Array SortId) : QuantifiedFact :=
  { hyp := fact (.forallE `x (mkConst ``S) (mkApp2 (mkConst ``P) (.bvar 0) (mkConst ``t₁)) .default), boundSorts := bound }

def shown (p : EprProblem) : String :=
  let sorts := p.sortInfo.toArray.map (fun (k, i) => s!"{k.idx}: {i.type} {i.elements}") |>.qsort (· < ·)
  let preds := p.predInfo.toArray.map (fun (k, (i : PredInfo)) => s!"{k} {i.argumentSorts.map (fun (s : SortId) => s.idx)}") |>.qsort (· < ·)
  s!"{sorts} {preds} {p.groundFacts.map (·.type)} {p.quantifiedFacts.map (fun (f : QuantifiedFact) => (f.boundSorts.map (fun (s : SortId) => s.idx), f.hyp.type))}"

/-! Sorts told apart. -/
run_meta do
  for (name, sorts) in [("two", #[⟨0⟩, ⟨1⟩]), ("one", #[⟨0⟩]), ("none", #[]), ("three", #[⟨0⟩, ⟨1⟩, ⟨0⟩]), ("another", #[⟨7⟩, ⟨1⟩])] do
    let sorts : Array SortId := sorts
    told s!"inferSorts, a predicate over {name}" (return shown (← (problem sorts #[app #[``s₁, ``t₁]] #[]).inferSorts))
    told s!"inferSorts, a predicate over {name}, quantified" (return shown (← (problem sorts #[] #[all #[⟨0⟩]]).inferSorts))
  told "inferSorts, more sorts than quantifiers" (return shown (← (problem #[⟨0⟩, ⟨1⟩] #[] #[all #[⟨0⟩, ⟨1⟩]]).inferSorts))
  told "inferSorts, a sort without elements" (return shown (← (problem #[⟨0⟩, ⟨1⟩] #[] #[] [(sort 0, empty), (sort 1, t)]).inferSorts))

/-! Written as bit vectors. -/
def shownBv (p : EprBvProblem) : String := s!"{p.groundFacts.size} {p.quantifiedFacts.map (fun (f : QuantifiedFact) => (f.boundSorts.map (fun (s : SortId) => s.idx), (toString f.hyp.type).take 60))}"
run_meta do
  let g ← mkFreshExprMVar (mkConst ``False)
  let as (p : EprProblem) := symming do return shownBv (← epr2BitVec p g.mvarId! .off)
  told "epr2BitVec" (as (problem #[⟨0⟩, ⟨1⟩] #[app #[``s₁, ``t₁]] #[all #[⟨0⟩]]))
  told "epr2BitVec, more sorts than quantifiers" (as (problem #[⟨0⟩, ⟨1⟩] #[] #[all #[⟨0⟩, ⟨1⟩]]))
  told "epr2BitVec, a sort that nobody knows" (as (problem #[⟨7⟩, ⟨1⟩] #[app #[``s₁, ``t₁]] #[]))
  told "epr2BitVec, a sort without elements" (as (problem #[⟨0⟩, ⟨1⟩] #[] #[] [(sort 0, empty), (sort 1, t)]))
  told "epr2BitVec, no sorts" (as (problem #[] #[] #[]))

/-! The smaller ones. -/
run_meta do
  told "SortInfo.default" (return toString empty.default)
  let open_ : QuantifiedFact := { hyp := fact (.forallE `x (mkConst ``S) (mkApp (mkConst ``Q) (.bvar 3)) .default), boundSorts := #[⟨0⟩] }
  told "instantiateParts" (return toString (open_.instantiateParts #[mkConst ``s₁]))
  told "instantiateParts, too many" (return toString ((all #[⟨0⟩]).instantiateParts #[mkConst ``s₁, mkConst ``s₂]))
  told "instantiateParts, too few" (return toString ((all #[⟨0⟩]).instantiateParts #[]))
  let atom (e : Expr) : MetaM String := do
    symming do
      let (r, _) ← Sym.Simp.SimpM.run (methods := {}) (s := {}) do (Normalize.propAtom e).run' {}
      match r with
      | .rfl .. => return "nothing"
      | .step e _ .. => return toString e
  withLocalDeclD `p (mkSort 0) fun p => do
    withLocalDeclD `q p fun q => do told "propAtom" (return s!"{((← atom p).replace (toString p) "p")} {(← atom q)}")
  told "propAtom, no variable" (atom (mkConst ``S))

/-! The loop that refines, with a problem, instantiation sets, a template and a model made by hand. -/
axiom enc : S → BitVec 2
axiom c₁ : S
axiom c₂ : S
def tactic : TacticContext := { exprDef := `e, certDef := `c, reflectionDef := `r, solver := "", lratPath := "", config := { uf := true, epr := true } }
def packed (w v : Nat) : Std.Tactic.BVDecide.BVExpr.PackedBitVec := ⟨BitVec.ofNat w v⟩
def model (values : List (Name × Std.Tactic.BVDecide.BVExpr.PackedBitVec)) : CegarM.CounterExample :=
  { exprCex := .ofList (values.map fun (n, v) => (mkApp (mkConst ``enc) (mkConst n), v)), atomCex := {} }
def refining (sorts : List (SortId × SortInfo)) (sets : InstSets) (quants : Array Cegar.EprTemplate.Quant) (cex : CegarM.CounterExample) : MetaM String := do
  let none : Expr := mkConst `none
  let problem : EprBvProblem :=
    { sortInfo := .ofList (sorts.map fun (k, i) => (k, { i with width := 2, toBv := mkConst ``enc, toSort := none, elemList := none, elemListLt := none, elemListMemProofs := {} })),
      sortMap := {}, predInfo := {}, groundFacts := #[], quantifiedFacts := #[] }
  let g ← mkFreshExprMVar (mkConst ``False)
  Grind.GrindM.run (params := ← Grind.mkDefaultParams {}) do ReifyM.run (hypotheses := #[]) (cfg := tactic.config) (epr := problem) do
    let (r, _) ← LemmaM.run do
      let all : CegarM (Except CounterExample String) := do
        let template : Cegar.EprTemplate := { reifyState := ← getThe BVDecide.State, quants, predAtoms := {} }
        CegarM.modifyTheoryState fun s => { s with eprState.instSets := some sets, eprState.template := some template }
        let b ← Cegar.checkEpr cex
        return .ok s!"{b}{← (← CegarM.drainNewHyps).mapM fun h => return s!" {← ppExpr h.hyp.type} := {← ppExpr h.hyp.value}"}"
      CegarM.run tactic all g.mvarId! { satExpr := ⟨.const true, throwError "no proof", default⟩, unusedHypotheses := {} }
    return match r with | .ok s => s | .error _ => "a counterexample"
/-- `∀ (x : S) …, Q x = true`, over that many sorts, with the constants that stand for what's bound. -/
def quant (bound : Array SortId) (consts : Array Name) (atoms : Nat := 0) : Cegar.EprTemplate.Quant :=
  let body := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp (mkConst ``Q) (.bvar 0)) (mkConst ``Bool.true)
  let type := bound.foldl (init := body) fun b _ => .forallE `x (mkConst ``S) b .default
  { fact := { hyp := fact type, boundSorts := bound }, instConsts := consts.map mkConst, instConstAtoms := (Array.range atoms).map fun i => ⟨2, .const (BitVec.ofNat 2 i)⟩, exprs := #[.const true] }
def cls (sort : SortId) (terms : Array Name) (full := false) (exceptions : List Name := []) (avoid : List Nat := []) : InstClass :=
  { sort, full, terms := terms.map mkConst, termSet := .ofArray (terms.map mkConst), exceptions := .ofList (exceptions.map mkConst), avoid := .ofList avoid }

run_meta do
  let known := [(sort 0, s), (sort 1, { s with elements := #[] })]
  let both := model [(``s₁, packed 2 0), (``s₂, packed 2 1)]
  let of (name : String) (classes : List (Nat × InstClass)) (cex := both) (posRoot : List ((Expr × Nat) × Nat) := []) (varRoots : Array (Array Nat) := #[]) (quants : Array Cegar.EprTemplate.Quant := #[]) :=
    told s!"checkEpr, {name}" (refining known { classes := .ofList classes, varRoots, posRoot := .ofList posRoot } quants cex)
  let at_ (i r : Nat) := ((mkConst ``Q, i), r)
  of "a class" [(0, cls (sort 0) #[``s₁])]
  of "a class without terms" [(0, cls (sort 0) #[])]
  of "a class of a sort without elements" [(0, cls (sort 1) #[])]
  of "a class of no sort" [(0, cls (sort 7) #[``s₁])]
  of "a class of no sort without terms" [(0, cls (sort 7) #[])]
  of "a class of no sort that's full" [(0, cls (sort 7) #[] (full := true))]
  of "a class of a term without a value" [(0, cls (sort 0) #[``c₁, ``s₁])]
  of "a position" [(0, cls (sort 0) #[``s₁] (exceptions := [``s₁]))] (posRoot := [at_ 0 0])
  of "a position without a class" [(0, cls (sort 0) #[``s₁])] (posRoot := [at_ 0 3])
  of "an exception without a value" [(0, cls (sort 0) #[``s₁] (exceptions := [``c₁, ``c₂]) (avoid := [0, 5]))] (posRoot := [at_ 0 0, at_ 1 0])
  let zero := model [(``s₁, packed 2 3), (``s₂, default)]
  for (name, bound, consts) in [("one", #[sort 0], #[``c₁]), ("of no sort", #[sort 7], #[``c₁]), ("two, both of no sort", #[sort 7, sort 8], #[``c₁, ``c₂]), ("two, one of no sort", #[sort 0, sort 8], #[``c₁, ``c₂]),
      ("two, the first of no sort", #[sort 8, sort 0], #[``c₁, ``c₂]), ("more sorts than constants", #[sort 0, sort 7, sort 8], #[``c₁]), ("more constants than sorts", #[sort 0], #[``c₁, ``c₂]), ("none", #[], #[])] do
    of s!"a quantifier over {name}" [] zero (quants := #[quant bound consts])
    of s!"a quantifier over {name}, no value" [] both (quants := #[quant bound consts])
    of s!"a quantifier over {name}, with its class" [(0, cls (sort 0) #[``s₁])] zero (varRoots := #[#[0, 0]]) (quants := #[quant bound consts 1])
    of s!"a quantifier over {name}, in its class" [(0, cls (sort 0) #[``s₂])] zero (varRoots := #[#[0]]) (quants := #[quant bound consts 2])

/-! The template of the quantified facts, where one isn't `lhs = true` below its guards; and where its sorts don't fit. -/
def building (facts : Array QuantifiedFact) (known := [(sort 0, s)]) : MetaM String := do
  let none : Expr := mkConst `none
  let problem : EprBvProblem :=
    { sortInfo := .ofList (known.map fun (k, (i : SortInfo)) => (k, { i with width := 2, toBv := mkConst ``enc, toSort := none, elemList := none, elemListLt := none, elemListMemProofs := {} })),
      sortMap := {}, predInfo := {}, groundFacts := #[], quantifiedFacts := facts }
  Grind.GrindM.run (params := ← Grind.mkDefaultParams {}) do ReifyM.run (hypotheses := #[]) (cfg := tactic.config) (epr := problem) do
    let (r, _) ← LemmaM.run do
      let all : CegarM (Except CounterExample String) := do
        let t ← Cegar.EprTemplate.build
        return .ok s!"{t.quants.map fun q => (q.fact.hyp.type, q.instConsts, q.instConstAtoms.size, q.exprs.size)}"
      CegarM.run tactic all ⟨`g⟩ { satExpr := ⟨.const true, throwError "no proof", default⟩, unusedHypotheses := {} }
    return match r with | .ok s => s | .error _ => "a counterexample"
run_meta do
  let eq (x : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) x (mkConst ``Bool.true)
  let q (body : Expr) (n := 1) : QuantifiedFact :=
    { hyp := fact (.forallE `x (mkConst ``S) body .default), boundSorts := (Array.range n).map sort }
  let isTrue := eq (mkApp (mkConst ``Q) (.bvar 0))
  told "build, in shape" (building #[q isTrue])
  told "build, a body that's no equation" (building #[q (mkApp (mkConst ``Q) (.bvar 0)), q isTrue])
  told "build, an equation with false" (building #[q (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst ``Bool.true) (mkConst ``Bool.false))])
  told "build, more sorts than quantifiers" (building #[q isTrue 2])
  told "build, no sorts" (building #[q isTrue 0])
  told "build, a sort that nobody knows" (building #[q isTrue] [])

/-! `∃` taken away, where the rule's goals or the binders aren't as they should be. -/
run_meta do
  let take (type value : Expr) : MetaM String := do
    let g ← mkFreshExprMVar (mkConst ``False)
    symming do
      let (g, h) ← Epr.skolemize g.mvarId! { name := `h, type := ← Sym.shareCommon type, value, source := .epr }
      g.withContext do return s!"{← ppExpr h.type} := {← ppExpr h.value}, {(← getLCtx).getFVarIds.size} variables"
  let ex (p : Expr) := mkApp2 (mkConst ``Exists [1]) (mkConst ``S) p
  let isTrue := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp (mkConst ``Q) (.bvar 0)) (mkConst ``Bool.true)
  let p := mkLambda `x .default (mkConst ``S) isTrue
  withLocalDeclD `h (ex p) fun h => do
    told "skolemize" (take (ex p) h)
    told "skolemize, twice" (withLocalDeclD `h (ex (mkLambda `y .default (mkConst ``S) (ex p))) fun h => take (ex (mkLambda `y .default (mkConst ``S) (ex p))) h)
    told "skolemize, a predicate that's no function" (take (ex (mkConst ``Q)) h)
    told "skolemize, an ill-typed proof" (take (ex p) (mkConst ``s₁))
    told "skolemize, nothing to take" (take (mkConst ``True) (mkConst ``True.intro))

end
