import Lean
/-!
Differential test of the safe port of `Lean.Meta.Tactic.Lets` (crates/slean-tactic/src/meta/
tactic/lets.rs). Each `SleanTactic` declaration is a Rust entry point (crates/slean-tactic/src/
selftest.rs) running the port; its counterpart is `Lean.MVarId.extractLets` and friends called by
name, which reach the port through its generated entries. Both run from the same state on fresh goals of the same types, over goal types with
`let`s and `have`s in binders, applications (implicit arguments included), proofs, types and
local hypotheses, and over every configuration flag and given-name lists; their results (new
hypotheses' names and types, remaining names, new goals with their contexts) and exceptions must
agree.
-/
open Lean Meta Elab

namespace SleanTactic
@[extern "l_SleanTactic_extractLets"]
opaque extractLets (g : MVarId) (names : List Name) (cfg : ExtractLetsConfig) :
    MetaM ((Array FVarId × List Name) × MVarId) := pure ((#[], []), g)
@[extern "l_SleanTactic_extractLetsLocalDecl"]
opaque extractLetsLocalDecl (g : MVarId) (fvar : FVarId) (names : List Name)
    (cfg : ExtractLetsConfig) : MetaM ((Array FVarId × List Name) × MVarId) := pure ((#[], []), g)
@[extern "l_SleanTactic_liftLets"]
opaque liftLets (g : MVarId) (cfg : LiftLetsConfig) : MetaM MVarId := pure g
@[extern "l_SleanTactic_liftLetsLocalDecl"]
opaque liftLetsLocalDecl (g : MVarId) (fvar : FVarId) (cfg : LiftLetsConfig) : MetaM MVarId :=
  pure g
@[extern "l_SleanTactic_metaLiftLets"]
opaque metaLiftLets (e : Expr) (cfg : LiftLetsConfig) : MetaM Expr := pure e
@[extern "l_SleanTactic_letToHave"]
opaque letToHave (g : MVarId) (failIfUnchanged : Nat) : MetaM MVarId := pure g
@[extern "l_SleanTactic_letToHaveLocalDecl"]
opaque letToHaveLocalDecl (g : MVarId) (fvar : FVarId) (failIfUnchanged : Nat) : MetaM MVarId :=
  pure g
end SleanTactic

/-- Goal types: `let`s and `have`s at the top, under binders, in arguments (implicit ones too),
in proofs and types, shared and repeated. -/
def targets : List String := [
  "let x := 1; x = 1",
  "have x := 1; x = 1",
  "let x := 1; let y := x + 1; y = 2",
  "∀ n : Nat, let x := n; x = n",
  "∀ n : Nat, (let x := n + 1; x) = n + 1",
  "(let x := 1; x) = (let y := 1; y)",
  "(let x := 1; x) + (let y := 1; y) = 2",
  "Nat.succ (let x := 1; x) = 2",
  "@id Nat (let x := 1; x) = 1",
  "(fun (n : Nat) => let x := n; x) 1 = 1",
  "let f := fun (n : Nat) => n; f 1 = 1",
  "∀ (h : (let x := 1; x) = 1), h = h",
  "List.length (let l := [1, 2]; l) = 2",
  "(let α := Nat; ∀ a : α, a = a)",
  "(1 = 1) ∧ (let x := 2; x = 2)",
  "True"]

/-- Local hypothesis types, introduced first, for the `LocalDecl` variants. -/
def hyps : List String := [
  "let x := 1; x = 1",
  "∀ n : Nat, let x := n; x = n",
  "(let x := 1; x) + (let y := 1; y) = 2",
  "1 = 1"]

def configs : List (String × ExtractLetsConfig) := [
  ("default", {}),
  ("proofs", { proofs := true }),
  ("types := false", { types := false }),
  ("implicits", { implicits := true }),
  ("descend := false", { descend := false }),
  ("underBinder := false", { underBinder := false }),
  ("usedOnly", { usedOnly := true }),
  ("merge := false", { merge := false }),
  ("useContext := false", { useContext := false }),
  ("onlyGivenNames", { onlyGivenNames := true }),
  ("preserveBinderNames", { preserveBinderNames := true }),
  ("lift", { lift := true }),
  ("lift, merge := false", { lift := true, merge := false })]

def nameLists : List (List Name) := [[], [`a], [`a, `_, `b], [`_]]

def parseTerm (s : String) : TermElabM Expr := do
  let stx ← match Parser.runParserCategory (← getEnv) `term s with
    | .ok stx => pure stx
    | .error e => throwError e
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

def showGoal (g : MVarId) : MetaM String := do
  return toString (← ppGoal g)

/-- The new hypotheses' names and types. A macro-scoped name prints as its base name with `✝`:
`Meta.SavedState.restore` keeps `nextMacroScope`, so the second of the two runs gets later
scopes. -/
def showFVars (g : MVarId) (fvars : Array FVarId) : MetaM String := g.withContext do
  return toString (← fvars.toList.mapM fun f => do
    let n := (← f.getDecl).userName
    let n := if n.hasMacroScopes then s!"{n.eraseMacroScopes}✝" else toString n
    return s!"{n} : {← ppExpr (← f.getType)}")

/-- `run true` (the port) and `run false` (Lean's) from the same state: their descriptions and
exceptions must agree. -/
def same (what : String) (run : Bool → MetaM String) : MetaM Bool := do
  let s ← saveState
  let go (port : Bool) : MetaM String := do
    try run port catch e => pure s!"error {← e.toMessageData.toString}"
  let a ← go true
  s.restore
  let b ← go false
  s.restore
  if a == b then return true
  IO.println s!"{what}:\n  port: {a}\n  lean: {b}"
  return false

open SleanTactic in
def tests : TermElabM Bool := do
  let mut ok := true
  for t in targets do
    let ty ← parseTerm t
    let fresh : MetaM MVarId := do return (← mkFreshExprMVar (some ty) .syntheticOpaque `g).mvarId!
    for (cname, cfg) in configs do
      for names in nameLists do
        ok := (← same s!"extractLets {t} / {cname} / {names}" fun port => do
          let g ← fresh
          let ((fvars, rest), g') ← if port then extractLets g names cfg else g.extractLets names cfg
          return s!"{← showFVars g' fvars} | {rest} | {← showGoal g'}") && ok
      ok := (← same s!"liftLets {t} / {cname}" fun port => do
        let g ← fresh
        let g' ← if port then liftLets g { toExtractLetsConfig := cfg } else g.liftLets { toExtractLetsConfig := cfg }
        showGoal g') && ok
      ok := (← same s!"Meta.liftLets {t} / {cname}" fun port => do
        let e ← if port then metaLiftLets ty { toExtractLetsConfig := cfg } else Meta.liftLets ty { toExtractLetsConfig := cfg }
        return toString (← ppExpr e)) && ok
    for fail in [true, false] do
      ok := (← same s!"letToHave {t} / {fail}" fun port => do
        let g ← fresh
        let g' ← if port then letToHave g (if fail then 1 else 0) else g.letToHave fail
        showGoal g') && ok
  for h in hyps do
    let hty ← parseTerm h
    let goalTy := mkForall `h .default hty (mkConst ``True)
    let fresh : MetaM (FVarId × MVarId) := do
      let g := (← mkFreshExprMVar (some goalTy) .syntheticOpaque `g).mvarId!
      g.intro1P
    for (cname, cfg) in configs do
      for names in nameLists do
        ok := (← same s!"extractLetsLocalDecl {h} / {cname} / {names}" fun port => do
          let (f, g) ← fresh
          let ((fvars, rest), g') ← if port then extractLetsLocalDecl g f names cfg
            else g.extractLetsLocalDecl f names cfg
          return s!"{← showFVars g' fvars} | {rest} | {← showGoal g'}") && ok
      ok := (← same s!"liftLetsLocalDecl {h} / {cname}" fun port => do
        let (f, g) ← fresh
        let g' ← if port then liftLetsLocalDecl g f { toExtractLetsConfig := cfg }
          else g.liftLetsLocalDecl f { toExtractLetsConfig := cfg }
        showGoal g') && ok
    for fail in [true, false] do
      ok := (← same s!"letToHaveLocalDecl {h} / {fail}" fun port => do
        let (f, g) ← fresh
        let g' ← if port then letToHaveLocalDecl g f (if fail then 1 else 0)
          else g.letToHaveLocalDecl f fail
        showGoal g') && ok
  return ok

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- Notations such as `=` come from parser extensions, loaded with the initializers.
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean }] {} (loadExts := true)
  let (ok, _) ← (MetaM.run' (Term.TermElabM.run' tests)).toIO
    { fileName := "<tactic-selftest>", fileMap := default } { env }
  IO.println (if ok then "ok" else "FAILED")
  return if ok then 0 else 1
