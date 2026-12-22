import Lean
open Lean Elab Command Term Tactic Meta

/-!
spec 023 FR8: the info trees a command leaves are Lean's, whoever reads them and whenever: a tactic, a
term, a command or a linter of the file's, one that the next command adds included. A batch run
decided at the start of a command, from its name and the linters there were then, to leave out the
completion entries and the state before each tactic, or the trees themselves.
-/

/-- What there is of a tree: each node's kind, for a tactic its goals before and after in their own
metavariable context, for a completion its kind and text. -/
partial def describe (t : InfoTree) (depth : Nat := 0) : MetaM (Array String) := do
  let pad := String.ofList (List.replicate (2 * depth) ' ')
  match t with
  | .context _ t => describe t depth
  | .hole _ => return #[pad ++ "hole"]
  | .node i cs =>
    let what ← match i with
      | .ofTacticInfo i =>
        let goals (mctx : MetavarContext) (gs : List MVarId) : MetaM (List String) :=
          withMCtx mctx <| gs.mapM fun g => do
            match (← getMCtx).findDecl? g with
            | none => return "unknown goal"
            | some d => return toString (← withLCtx d.lctx d.localInstances <| ppExpr d.type)
        pure s!"tactic {i.stx.getKind}: {← goals i.mctxBefore i.goalsBefore} to {← goals i.mctxAfter i.goalsAfter}"
      | .ofTermInfo i => pure s!"term {i.elaborator} {i.isBinder}"
      | .ofCompletionInfo (.dot i _) => pure s!"completion dot {i.stx.getKind}"
      | .ofCompletionInfo (.id stx id dangling _ _) => pure s!"completion id {stx.getKind} {id} {dangling}"
      | .ofCompletionInfo (.dotId _ id _ _) => pure s!"completion dotId {id}"
      | .ofCompletionInfo (.fieldId _ id _ s) => pure s!"completion fieldId {id} {s}"
      | .ofCompletionInfo (.namespaceId _) => pure "completion namespaceId"
      | .ofCompletionInfo (.option _) => pure "completion option"
      | .ofCompletionInfo (.errorName ..) => pure "completion errorName"
      | .ofCompletionInfo (.endSection _ id d ns) => pure s!"completion endSection {id} {d} {ns}"
      | .ofCompletionInfo (.tactic _) => pure "completion tactic"
      | .ofMacroExpansionInfo _ => pure "macro"
      | .ofCommandInfo i => pure s!"command {i.elaborator}"
      | .ofOptionInfo i => pure s!"option {i.optionName}"
      | .ofErrorNameInfo i => pure s!"error name {i.errorName}"
      | .ofFieldInfo i => pure s!"field {i.projName}"
      | .ofPartialTermInfo i => pure s!"partial term {i.elaborator}"
      | .ofChoiceInfo _ => pure "choice"
      | .ofCustomInfo i => pure s!"custom {i.value.typeName}"
      | _ => pure "other"
    let mut out := #[pad ++ what]
    for c in cs do out := out ++ (← describe c (depth + 1))
    return out

def report [Monad m] [MonadLiftT IO m] (who : String) (lines : Array String) : m Unit := do
  (IO.println s!"-- {who}: {lines.size} nodes" : IO Unit)
  for l in lines do (IO.println l : IO Unit)

def treesNow : MetaM (Array String) := do
  let st ← getInfoState
  st.trees.toArray.foldlM (fun out t => return out ++ (← describe (t.substitute st.assignment))) #[]

/-- A tactic that reads what the tactics before it left. -/
elab "read_trees" : tactic => do report "a tactic" (← treesNow)
/-- A term that reads what was elaborated before it. -/
elab "read_trees%" t:term : term => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  report "a term" (← treesNow)
  return e
/-- A command that reads the trees of the command it runs. -/
elab "read_trees " "in " c:command : command => do
  elabCommand c
  let st := (← getInfoState).substituteLazy.get
  liftTermElabM do
    report "a command" (← st.trees.toArray.foldlM (fun out t => return out ++ (← describe t)) #[])

structure P where
  (x y : Nat)

theorem byTactic (p : P) (h : p.x = p.y) : p.y = p.x := by
  have := h.symm
  simp only [h]
  read_trees

example (p : P) : p.x + 0 = p.x := by
  constructor <;> skip <;> read_trees

def byTerm (p : P) : Nat := read_trees% (let q := p.x + p.y; q.succ)

read_trees in
theorem byCommand (a b : Nat) (h : a = b) : b = a := by
  first | exact h | (cases h; rfl)

read_trees in
def byCommandDef (xs : List Nat) : Nat := xs.map (· + 1) |>.length

example (a b : Nat) (h : a = b) : b = a := by
  exact h.symm
  run_tac report "run_tac" (← treesNow)

def byElab (p : P) : Nat := p.x + by_elab do
  report "by_elab" (← treesNow)
  return mkNatLit 1

run_elab do
  let e ← elabTerm (← `((1 : Nat).succ + Nat.zero.succ)) none
  synthesizeSyntheticMVarsNoPostponing
  report "run_elab" (← treesNow)
  discard <| instantiateMVars e

run_meta do
  report "run_meta" (← treesNow)

/-- A command in Lean's own namespace. -/
syntax (name := Lean.Parser.Command.mine) "mine " command : command
@[command_elab Lean.Parser.Command.mine] def Lean.Elab.Command.elabMine : CommandElab := fun stx => do
  elabCommand stx[1]
  let st := (← getInfoState).substituteLazy.get
  liftTermElabM do
    report "a command in Lean's namespace"
      (← st.trees.toArray.foldlM (fun out t => return out ++ (← describe t)) #[])

mine example (p : P) : p.x = p.x := by
  show _ = _
  rfl

/-! A replaced elaborator reads the trees too. -/
section
  attribute [-term_elab] Lean.Elab.Term.elabArrow
  @[local term_elab Lean.Parser.Term.arrow] def readingArrow : TermElab := fun stx type? => do
    let e ← elabArrow stx type?
    report "a replaced elaborator" (← treesNow)
    return e
  def arrows : Type := (Nat → Nat) → Nat
end

