module
public meta import Lean
public meta import Std.Tactic.BVDecide
import all Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic
import all Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function
import all Lean.Meta.Tactic.BVDecide.Normalize.Enums
import all Lean.Meta.Tactic.Grind.Types
/-!
spec 002 FR36: where `bv_decide` and `grind` say `unreachable!` or `xs[i]!` and Lean goes on: an expression of a counterexample that is no
atom, an argument that can't be reified, a mask that's too short, a function of no arguments, an enumeration that is a definition, and a goal
without any solver's state.
-/
open Lean Meta Elab Tactic BVDecide Lean.Meta.Tactic.BVDecide

meta section

/-- What an action gives, or throws. -/
def told (name : String) (x : MetaM String) : MetaM Unit := do
  let s ← try x catch e => pure s!"throws {(← e.toMessageData.toString).take 160}"
  IO.println s!"{name}: {s}"
def grinding (x : Grind.GrindM α) : MetaM α := do Grind.GrindM.run (params := ← Grind.mkDefaultParams {}) x
def bv (n : Nat) := mkApp (mkConst ``BitVec) (mkNatLit n)
def packed (w v : Nat) : Std.Tactic.BVDecide.BVExpr.PackedBitVec := ⟨BitVec.ofNat w v⟩
def tactic : TacticContext := { exprDef := `e, certDef := `c, reflectionDef := `r, solver := "", lratPath := "", config := { uf := true } }

/-- `x` in the loop that refines, with the applications of functions that it has seen; and the lemmas that it leaves. -/
def refining (atoms : Array FunAtom) (masks : Array (Array Bool)) (patterns : Array Expr) (x : CegarM String) : MetaM String :=
  grinding do ReifyM.run (hypotheses := #[]) (cfg := tactic.config) (epr := default) do
    modifyThe Tactic.BVDecide.State fun s => { s with theoryState.funState := { atoms, masks, patterns } }
    let (r, _) ← LemmaM.run do
      let all : CegarM (Except CounterExample String) := do
        let s ← x
        return .ok s!"{s}{← (← CegarM.drainNewHyps).mapM fun h => return s!" {← ppExpr h.hyp.type} := {← ppExpr h.hyp.value}"}"
      CegarM.run tactic all ⟨`g⟩ { satExpr := ⟨.const true, throwError "no proof", default⟩, unusedHypotheses := {} }
    return match r with | .ok s => s | .error _ => "a counterexample"

run_meta do
  withLocalDeclD `x (bv 8) fun x => withLocalDeclD `y (bv 8) fun y => withLocalDeclD `z (bv 4) fun z => do
    for (name, arr) in [("none", #[]), ("an atom", #[(x, false, packed 8 3)]), ("no atom", #[(y, true, packed 8 4)]),
        ("no atom before an atom", #[(y, false, packed 8 1), (x, false, packed 8 2)]), ("an atom before none", #[(x, false, packed 8 2), (y, false, packed 8 1)]),
        ("each twice", #[(x, false, packed 8 1), (y, false, packed 8 1), (y, false, packed 8 2), (x, false, packed 8 5), (z, true, packed 4 5)])] do
      told s!"ofArray, {name}" (grinding do ReifyM.run (hypotheses := #[]) (cfg := {}) (epr := default) do
        discard <| ReifyM.lookup x 8 false
        discard <| ReifyM.lookup z 4 true
        let c ← CegarM.CounterExample.ofArray arr
        let es ← c.exprCex.toArray.mapM fun (e, v) => return s!"{← ppExpr e} = {v.bv}"
        return s!"{es.qsort (· < ·)} {(c.atomCex.toArray.map fun (e, v) => s!"{e} = {v.bv}").qsort (· < ·)}")

/-! Two applications of one function whose arguments have one value each and that differ themselves: the arguments that the mask names are a
bit vector, a proposition, a number, a type; and the mask is as long as the arguments, shorter, longer. -/

run_meta do
  let types := #[(`x, bv 8), (`y, bv 8), (`p, mkSort 0), (`q, mkSort 0), (`m, mkConst ``Nat), (`n, mkConst ``Nat), (`b, mkConst ``Bool), (`c, mkConst ``Bool)]
  withLocalDeclsD (types.map fun (n, t) => (n, fun _ => pure t)) fun xs => do
    let function (args : Array Expr) (k : Expr → MetaM Unit) : MetaM Unit := do
      let type ← args.foldrM (init := bv 4) fun a t => return .forallE `_a (← inferType a) t .default
      withLocalDeclD `f type k
    let pattern (f : Expr) (args : Array Expr) (mask : Array Bool) : MetaM Expr := do
      let vars := (args.zip mask).filterMap fun (a, m) => if m then some a else none
      mkLambdaFVars vars (mkAppN f args)
    for (name, l, r) in [("a bit vector", #[xs[0]!], #[xs[1]!]), ("a number", #[xs[4]!], #[xs[5]!]), ("a proposition", #[xs[2]!], #[xs[3]!]), ("a Boolean", #[xs[6]!], #[xs[7]!]),
        ("a bit vector and a number", #[xs[0]!, xs[4]!], #[xs[1]!, xs[5]!]), ("a number and a bit vector", #[xs[4]!, xs[0]!], #[xs[5]!, xs[1]!]),
        ("a type", #[bv 8], #[bv 7]), ("a proof", #[mkConst ``True.intro], #[mkConst ``True.intro])] do
      function l fun f => do
        for (which, mask) in [("each", l.map fun _ => true), ("none", l.map fun _ => false), ("the first", l.mapIdx fun i _ => i == 0), ("an empty mask", #[]),
            ("a longer mask", (l.map fun _ => true).push true)] do
          let p ← pattern f l (mask.take l.size)
          let (e₁, e₂) := (mkAppN f l, mkAppN f r)
          for (values, v₁, v₂) in [("the same", packed 4 1, packed 4 1), ("others", packed 4 1, packed 4 2)] do
            let cex : CegarM.CounterExample := { exprCex := ({} : Std.HashMap Expr _) |>.insert e₁ v₁ |>.insert e₂ v₂, atomCex := {} }
            told s!"checkUf, {name}, {which}, {values}" <| refining #[⟨e₁, false⟩, ⟨e₂, false⟩] #[mask, mask] #[p, p] do
              return s!"{← Cegar.checkUf cex}"

/-! The congruence lemma of a function: of two arguments, of one, and of none. -/

run_meta do
  let n := mkConst ``Nat
  let (one, two) := (mkNatLit 1, mkNatLit 2)
  for (name, f) in [("two", Expr.lam `a n (.lam `b n (mkNatAdd (.bvar 1) (.bvar 0)) .default) .default), ("one", .lam `a n (mkNatAdd (.bvar 0) one) .default),
      ("none", mkNatLit 7), ("none, a constant", mkConst ``Nat.add)] do
    for (args, l, r) in [("none", mkConst `f, mkConst `f), ("one", mkApp f one, mkApp f two), ("two", mkApp2 f one two, mkApp2 f two one)] do
      told s!"addFunctionCongruenceLemma, {name}, {args}" <| refining #[] #[] #[] do
        Cegar.addFunctionCongruenceLemma l r #[true, true] f
        return "added"

/-! What a value of `v.enumToBitVec` says of `v`: where the enumeration is one, and where it's a definition, whose function only a program can
add, since the name is reserved. -/

end

inductive Color where | red | green | blue
def Defined := BitVec 3

meta section

run_meta do
  let type := mkForall `x .default (mkConst ``Defined) (bv 3)
  let value := mkLambda `x .default (mkConst ``Defined) (.bvar 0)
  addDecl <| .defnDecl <| mkDefinitionValEx (mkPrivateName (← getEnv) (``Defined ++ `enumToBitVec)) [] type value .abbrev .safe [``Defined]
  for enum in [``Color, ``Defined] do
    withLocalDeclD `v (mkConst enum) fun v => do
      let f ← if enum == ``Color then Normalize.getEnumToBitVecFor enum else pure (mkPrivateName (← getEnv) (enum ++ `enumToBitVec))
      for value in [packed 2 2, packed 3 7] do
        told s!"explainCounterExampleQuality, {enum}, {value.bv}" do
          let g ← mkFreshExprMVar (mkConst ``False)
          let cex : CounterExample := { goal := g.mvarId!, unusedHypotheses := {}, equations := #[(mkApp (mkConst f) v, value), (v, value)], functionAtoms := #[] }
          return s!"{← (← explainCounterExampleQuality cex).toString}"

/-! A goal that no solver has a state in. -/

run_meta do
  let g ← mkFreshExprMVar (mkConst ``False)
  let stateless : Grind.Goal := { (default : Grind.Goal) with mvarId := g.mvarId! }
  told "getState" (grinding do let (_, _) ← Grind.GoalM.run stateless do { discard <| Grind.BVDecide.getCaches }; return "goes on")
  told "bvDecide'" (grinding do discard <| bvDecide' (.grindTarget stateless) tactic; return "done")
  told "bvDecide" (grinding do discard <| Lean.Meta.Tactic.BVDecide.bvDecide (.grindTarget stateless) tactic; return "done")
  told "evalBvTrace" (grinding do discard <| BVTrace.evalBvTrace (.grindTarget stateless) tactic; return "done")
  told "evalBvCheck" (grinding do BVCheck.evalBvCheck (.grindTarget stateless) tactic (pure ()); return "done")
  told "bvDecide', a goal of its own" (grinding do discard <| bvDecide' (.mvarIdTarget g.mvarId!) tactic; return "done")
