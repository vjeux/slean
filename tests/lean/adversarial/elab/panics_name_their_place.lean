module
public meta import Lean
import all Lean.Expr
import all Lean.Compiler.LCNF.ToImpure
import all Lean.Compiler.LCNF.ToImpureType
import all Lean.Elab.PreDefinition.Structural.FindRecArg
import all Lean.Elab.PreDefinition.PartialFixpoint.Induction
import all Lean.Meta.Constructions.CtorElim
import all Lean.Meta.Constructions.NoConfusion
import all Lean.Meta.IndPredBelow
import all Lean.Meta.CongrTheorems
import all Lean.Meta.WrapInstance
import all Lean.Meta.Tactic.Grind.EMatchTheorem
import all Lean.Meta.Tactic.Grind.AC.Inv
import all Lean.Parser.Extension
import all Lean.Meta.Sym.Util
import all Lean.Elab.Tactic.Do.ProofMode.MGoal
import all Lean.Elab.Tactic.Do.ProofMode.Specialize
import all Lean.Elab.Tactic.Do.ProofMode.Focus
import all Lean.Elab.Tactic.Do.ProofMode.Assumption
import all Lean.Elab.InfoTree.Util
import all Lean.Compiler.LCNF.ElimDeadBranches
import all Lean.Elab.Tactic.Induction
import all Lean.Meta.Tactic.Grind.Propagate
/-!
spec 001 FR11, spec 002 FR36: a panic names the function that panics, a private one by its private name, and the line and column where it stands in
Lean's source; and Lean goes on with the type's default. Each function here is called with a value that it doesn't expect.
-/
open Lean Meta Elab

meta section

def T : Expr := .const `T []
def nat : Expr := mkConst ``Nat

-- terms
#eval Expr.updateApp!Impl T T T
#eval ([] : List Nat).head!
#eval show CoreM Unit from do
  let env ← getEnv
  IO.println s!"{(({} : MetavarContext).getLevelDecl ⟨`u⟩).depth} {env.contains ``Nat}"
-- the compiler's types: a function with fewer arguments than said
#eval Compiler.LCNF.lowerResultType nat 2
#eval Compiler.LCNF.lowerResultType (mkConst ``lcErased) 2
-- declarations that no earlier pass of the compiler leaves so
open Compiler LCNF in
#eval show CoreM Unit from do
  let x : FVarId := ⟨`x⟩
  let decl (type : Expr) (params : Array (Param .pure)) (code : Code .pure) : Decl .pure :=
    { name := `made, levelParams := [], type, params, value := .code code, safe := true, inlineAttr? := none }
  let p : Param .pure := { fvarId := x, binderName := `x, type := nat, borrow := false }
  let f : FunDecl .pure := .mk ⟨`f⟩ `f #[] nat (.return x)
  let lets (v : LetValue .pure) : Code .pure := .let { fvarId := ⟨`y⟩, binderName := `y, type := nat, value := v } (.return ⟨`y⟩)
  let arrow := Expr.forallE `x nat nat .default
  for (what, d) in [
      ("a local function", decl arrow #[p] (.fun f (.return x))),
      ("a projection of a number", decl arrow #[p] (lets (.proj ``Nat 0 x))),
      ("a function that isn't there", decl arrow #[p] (lets (.const `nowhere [] #[]))),
      ("a constructor with one parameter too many", decl arrow #[p] (.cases (.mk ``Nat nat x #[.alt ``Nat.zero #[p] (.return x)])))] do
    IO.println s!"{what}:"
    try discard <| (d.toImpure).run (phase := .mono) catch e => logInfo e.toMessageData
#eval show CoreM Unit from do IO.println (repr (Compiler.LCNF.UnreachableBranches.Value.addChoice (← getEnv) [.top] .bot))
#eval Compiler.LCNF.computeImpureType `nowhere
#eval Compiler.LCNF.toImpureType (.app (.bvar 0) nat)
-- structural recursion: more parameters than were looked at
#eval show MetaM Unit from do
  try discard <| Structural.getRecArgInfo `f #[none] #[] 0
  catch e => logInfo e.toMessageData
-- constructions for a type that isn't inductive
#eval show MetaM Unit from do try mkCtorElimType ``Nat.add catch e => logInfo e.toMessageData
#eval show MetaM Unit from do try mkIndCtorElim ``Nat.add catch e => logInfo e.toMessageData
#eval show MetaM Unit from do try mkNoConfusionType ``Nat.add catch e => logInfo e.toMessageData
#eval show MetaM Unit from do try mkNoConfusionCoreImp ``Nat.add catch e => logInfo e.toMessageData
#eval show MetaM Unit from do try mkNoConfusionEnum.mkNoConfusionType ``Nat.add catch e => logInfo e.toMessageData
#eval show MetaM Unit from do try mkNoConfusionEnum.mkNoConfusion ``Nat.add catch e => logInfo e.toMessageData
#eval IndPredBelow.ihTypeToBelowType nat { levelParams := [], largeElim := false, params := #[], motives := #[], motiveToIdx := {}, minors := #[], recNames := #[], belowNames := #[], brecOnNames := #[] }
-- a congruence theorem of a kind that `simp` never asks for
#eval show MetaM Unit from do
  let f := mkConst ``Nat.succ
  let thm ← mkCongrSimpCore? f (← getFunInfo f) #[.heq]
  logInfo m!"{thm.isSome}"
-- `generalizing` of another tactic, hypotheses without their names
example : True := by
  run_tac logInfo m!"{(← Tactic.getUserGeneralizingFVarIds (mkNode `other #[mkNullNode, mkNullNode, mkNullNode, mkNullNode])).size}"
  trivial
#eval (Tactic.Do.ProofMode.focusHyp .zero T T `h).isSome
#eval show MetaM Unit from do logInfo m!"{(← (Tactic.Do.ProofMode.MGoal.assumption { u := .zero, σs := T, hyps := T, target := T }).run).isSome}"
-- a hypothesis without its name, whose text in Lean's source is no interpolated one
#eval (Tactic.Do.ProofMode.MGoal.findHyp? { u := .zero, σs := T, hyps := T, target := T } `h).isSome
example : True := by
  run_tac
    let arg : TSyntax `term := ⟨mkIdent `x⟩
    let a ← (Tactic.Do.ProofMode.mSpecializeImpPure T T arg).run
    let b ← (Tactic.Do.ProofMode.mSpecializeForall T T arg).run
    logInfo m!"{a.isSome} {b.isSome}"
  trivial
-- a token of no characters, and a parser of a category that isn't there
#eval (Parser.ParserExtension.addEntryImpl {} (.token "")).tokens.values.size
#eval (Parser.ParserExtension.addEntryImpl {} (.parser `nowhere `p true Parser.ident 0)).tokens.values.size
-- an assertion that asks the monad first, whose text names the variable that Lean made for that
#eval show MetaM Unit from Sym.SymM.run do Sym.withoutShareCommonChecks do discard <| Sym.preprocessExpr nat
-- `grind`'s theorems of a kind that has its own function
#eval Grind.EMatchTheoremKind.explainFailure .user
#eval Grind.EMatchTheoremKind.explainFailure (.eqBoth false)
#eval show MetaM Unit from do
  try
    let thm ← Grind.mkEMatchTheoremWithKind? (.decl ``Nat.add_comm) #[] (mkConst ``Nat.add_comm) .user {}
    logInfo m!"{thm.isSome}"
  catch e => logInfo e.toMessageData
-- a tree of information without its context
#eval ((InfoTree.node (.ofCompletionInfo (.id .missing `x false {} none)) {}).visitM (m := Id) (postNode := fun _ _ _ (_ : List (Option Nat)) => 1))
end
