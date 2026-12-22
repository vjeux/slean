import Lean
/-!
spec 023 FR107: `Lean.Meta.Tactic.Lets`, each function called by its name on fresh goals of the same types:
`extractLets`, `liftLets` and `letToHave` of goals and local hypotheses, and `Meta.liftLets`, over types with `let`s and
`have`s in binders, applications (implicit arguments included), proofs and types, under every configuration flag and
with given names. Each line has the new hypotheses' names and types, the names left, the new goal, or the error.
-/
open Lean Meta Elab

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

def showFVars (g : MVarId) (fvars : Array FVarId) : MetaM String := g.withContext do
  return toString (← fvars.toList.mapM fun f => do
    let n := (← f.getDecl).userName
    let n := if n.hasMacroScopes then s!"{n.eraseMacroScopes}✝" else toString n
    return s!"{n} : {← ppExpr (← f.getType)}")

def case (what : String) (run : MetaM String) : MetaM Unit := do
  let s ← saveState
  let r ← try run catch e => pure s!"error {← e.toMessageData.toString}"
  s.restore
  IO.println s!"{what}: {r}"

set_option maxHeartbeats 0

run_elab
  for t in targets do
    let ty ← parseTerm t
    let fresh : MetaM MVarId := do return (← mkFreshExprMVar (some ty) .syntheticOpaque `g).mvarId!
    for (cname, cfg) in configs do
      for names in nameLists do
        case s!"extractLets {t} / {cname} / {names}" do
          let ((fvars, rest), g') ← (← fresh).extractLets names cfg
          return s!"{← showFVars g' fvars} | {rest} | {← showGoal g'}"
      case s!"liftLets {t} / {cname}" do showGoal (← (← fresh).liftLets { toExtractLetsConfig := cfg })
      case s!"Meta.liftLets {t} / {cname}" do
        return toString (← ppExpr (← Meta.liftLets ty { toExtractLetsConfig := cfg }))
    for fail in [true, false] do
      case s!"letToHave {t} / {fail}" do showGoal (← (← fresh).letToHave fail)

run_elab
  for h in hyps do
    let hty ← parseTerm h
    let goalTy := mkForall `h .default hty (mkConst ``True)
    let fresh : MetaM (FVarId × MVarId) := do
      let g := (← mkFreshExprMVar (some goalTy) .syntheticOpaque `g).mvarId!
      g.intro1P
    for (cname, cfg) in configs do
      for names in nameLists do
        case s!"extractLetsLocalDecl {h} / {cname} / {names}" do
          let (f, g) ← fresh
          let ((fvars, rest), g') ← g.extractLetsLocalDecl f names cfg
          return s!"{← showFVars g' fvars} | {rest} | {← showGoal g'}"
      case s!"liftLetsLocalDecl {h} / {cname}" do
        let (f, g) ← fresh
        showGoal (← g.liftLetsLocalDecl f { toExtractLetsConfig := cfg })
    for fail in [true, false] do
      case s!"letToHaveLocalDecl {h} / {fail}" do
        let (f, g) ← fresh
        showGoal (← g.letToHaveLocalDecl f fail)
