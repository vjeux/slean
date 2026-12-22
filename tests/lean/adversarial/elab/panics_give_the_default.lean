import Lean
/-!
spec 023 FR109: where Lean's own code says `panic!`, `assert!` or `unreachable!`, a program that gets there goes on:
the message is printed, and the function gives its type's `default`. In `CoreM`, `MetaM` and the elaborators' monads
that is an exception with nothing in it, in the compiler's and in `MacroM` a value.
-/
open Lean Meta Elab

def ask {α : Type} (n : String) (act : MetaM α) (text : α → String := fun _ => "done") : MetaM Unit := do
  let r ← try return ← logInfo m!"{n}: {text (← act)}" catch e => e.toMessageData.toString
  logInfo m!"{n}: throws {if r.isEmpty || r == "goal ?[anonymous]" then "the default exception" else r}"

def nat := mkConst ``Nat

-- monads whose default is `throw default`
run_meta do
  ask "packLambdas" (PProdN.packLambdas nat #[mkNatLit 1, mkNatLit 2]) toString
  ask "mkCasesOnSameCtor of a definition" (mkCasesOnSameCtor `Nat.same `Nat.add)
  ask "mkCtorElim of a theorem" (mkCtorElim `Nat.add_comm)
  ask "mkNoConfusion of a definition" (mkNoConfusion `Nat.add)
  ask "mkSizeOfInstances of a definition" (mkSizeOfInstances `Nat.add)
  ask "mkSparseCasesOn of a definition" (mkSparseCasesOn `Nat.add #[`Nat.zero]) toString
  ask "getStuckMVar?" (getStuckMVar? nat) fun x => toString x.isSome
  ask "mkCongrFun of no equality" (mkCongrFun nat nat) toString

-- `MacroM`, where it is `pure missing`
open Term.Do in
run_meta do
  let c : ToTerm.Context := { m := .missing, returnType := .missing, uvars := #[], kind := .regular }
  let ask (n : String) (x : MacroM Syntax) := ask n (Term.TermElabM.run' (liftMacroM x)) toString
  ask "breakToTerm" (ToTerm.breakToTerm c)
  ask "continueToTerm" (ToTerm.continueToTerm c)
  ask "breakToTerm, nested" (ToTerm.breakToTerm { c with kind := .nestedPR })
  ask "returnToTerm" (ToTerm.returnToTerm (mkIdent `x) { c with kind := .nestedBC })
  ask "actionTerminalToTerm" (ToTerm.actionTerminalToTerm (mkIdent `x) { c with kind := .nestedBC })
  ask "seqToTerm" (ToTerm.seqToTerm (mkIdent `x) (mkIdent `y) c)
  logInfo m!"{(ToTerm.mkNestedKind false false false).isRegular}"

-- the compiler's code, and its intermediate language
open Compiler.LCNF in
#eval show CoreM Unit from do
  for (n, t) in [("a literal", mkRawNatLit 1), ("a type", nat), ("an unknown name", mkConst `nowhere), ("a function", .forallE `x nat nat .default)] do
    let r ← try toString <$> CompilerM.run (toImpureType t) catch e => pure s!"throws {← e.toMessageData.toString}"
    IO.println s!"toImpureType of {n}: {r}"
#eval toString (IR.Decl.updateBody! (.extern `f #[] .uint8 { entries := [] }) .unreachable)
#eval toString (IR.reshapeAux #[] 1 .unreachable)
#eval toString (IR.reshape #[.del ⟨1⟩ default, .del ⟨2⟩ default] .unreachable)
