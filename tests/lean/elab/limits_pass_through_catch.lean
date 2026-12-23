import Lean

/-!
spec 023 FR95: the exception of a limit (`maxRecDepth`, `maxHeartbeats`) passes through every tactic,
term and command that catches an ordinary failure, as Lean's `catch` lets it (`Core.tryCatch`), and
stops at those that ask for it (`tryCatchRuntimeEx`). Each form is run three times, with a tactic or a
term that fails in one of the three ways.
-/

open Lean Elab Meta

def raiseDepth : CoreM Unit := do throwMaxRecDepthAt (← getRef)
def raiseHeartbeats : CoreM Unit := Core.throwMaxHeartbeat `test `maxHeartbeats 1000
def raiseFailure : CoreM Unit := throwError "an ordinary failure"

elab "BOOM_depth" : tactic => raiseDepth
elab "BOOM_heartbeats" : tactic => raiseHeartbeats
elab "BOOM_failure" : tactic => raiseFailure
elab "BOOM_depth" : conv => raiseDepth
elab "BOOM_heartbeats" : conv => raiseHeartbeats
elab "BOOM_failure" : conv => raiseFailure
elab "BOOM_depth" : term => do raiseDepth; return mkNatLit 0
elab "BOOM_heartbeats" : term => do raiseHeartbeats; return mkNatLit 0
elab "BOOM_failure" : term => do raiseFailure; return mkNatLit 0

/-- Prints the messages of `pre ++ form`, for every form and every way to fail. -/
def check (pre : String) (forms : List String) : CoreM Unit := do
  let env ← getEnv
  for form in forms do
    for kind in ["failure", "depth", "heartbeats"] do
      let text := form.replace "BOOM" s!"BOOM_{kind}"
      IO.println s!"» {text}"
      let (_, log) ← process (pre ++ text ++ "\n") env {} "form"
      for msg in log.toList do
        IO.println (← msg.toString (includeEndPos := true))

def fn (n : Nat) : Nat := n + 1

structure Pt where
  x : Nat
  y : Nat

/-- One goal, with hypotheses of the shapes the forms name. -/
def ctx : String :=
  "set_option linter.unusedVariables false in\n\
   example (a b c : Nat) (h : a = b) (h2 : b = c) (hp : a = b ∧ b = c) : a = b := by\n  "

#eval check ctx [
  "BOOM", "first | BOOM | exact h", "first | skip; BOOM | exact h", "try BOOM", "try (skip; BOOM)",
  "repeat BOOM", "repeat' BOOM", "repeat1' BOOM", "iterate BOOM", "iterate 2 BOOM", "any_goals BOOM",
  "all_goals BOOM", "all_goals try BOOM", "any_goals first | BOOM | exact h", "focus BOOM",
  "case _ => BOOM", "case' _ => BOOM", "next => BOOM", "· BOOM", "{ BOOM }", "( BOOM )",
  "fail_if_success BOOM", "BOOM <;> skip", "skip <;> BOOM", "skip <;> first | BOOM | exact h",
  "with_reducible BOOM", "with_reducible_and_instances BOOM", "with_unfolding_all BOOM", "classical BOOM",
  "set_option maxRecDepth 1000 in BOOM", "open Nat in BOOM", "show_term BOOM", "unhygienic BOOM",
  "stop BOOM", "as_aux_lemma => BOOM", "refine ?_ <;> BOOM", "if hc : a = b then BOOM else BOOM",
  "induction a with | zero => BOOM | succ n ih => BOOM", "cases a with | zero => BOOM | succ n => BOOM",
  "cases a <;> first | BOOM | exact h", "fun_cases fn a with | case1 => BOOM",
  "match a with | 0 => BOOM | n + 1 => BOOM", "rcases hp with ⟨x, y⟩ <;> try BOOM",
  "suffices x : a = b by BOOM", "show a = b by BOOM", "have x : a = b := by BOOM",
  "have x : a = b := by first | BOOM | exact h", "exact (by first | BOOM | exact h)",
  "conv => tactic => BOOM", "conv => tactic' => BOOM", "calc a = b := by BOOM"]

#eval check ctx [
  "simp (disch := BOOM) [h2, h]", "simp (disch := first | BOOM | exact h) [h]",
  "simp (disch := BOOM) only [Nat.sub_add_cancel, h]", "simp_all (disch := BOOM)",
  "rw [Nat.sub_add_cancel (by BOOM)]", "simp [show a = b from BOOM]", "simp [BOOM]", "rw [BOOM]",
  "exact BOOM", "refine BOOM", "apply BOOM", "have := BOOM", "specialize h BOOM", "exists BOOM",
  "first | exact BOOM | exact h", "try exact BOOM", "first | rw [BOOM] | exact h",
  "first | simp [BOOM] | exact h", "first | apply BOOM | exact h", "rcases BOOM with x",
  "obtain x := BOOM", "cases BOOM", "induction BOOM", "generalize BOOM = x", "injection BOOM",
  "exact h ▸ BOOM", "exact BOOM ▸ h", "omega", "solve_by_elim [BOOM]", "apply_rules [BOOM]",
  "exact?  using BOOM", "decide", "nomatch BOOM", "run_tac BOOM",
  "run_tac Lean.throwMaxRecDepthAt .missing",
  "first | run_tac Lean.throwMaxRecDepthAt .missing | exact h",
  "run_tac try Lean.throwMaxRecDepthAt .missing catch _ => pure ()"]

#eval check ctx [
  "attempt_all | BOOM | exact h", "attempt_all_par | BOOM | exact h", "first_par | BOOM | exact h",
  "try_suggestions BOOM", "try_suggestions first | BOOM | exact h",
  "try_suggestions attempt_all | BOOM | exact h", "try_suggestions try BOOM"]

#eval check (ctx ++ "conv => ") [
  "BOOM", "first | BOOM | skip", "try BOOM", "repeat BOOM", "any_goals BOOM", "all_goals BOOM",
  "BOOM <;> skip", "skip <;> BOOM", "focus BOOM", "case _ => BOOM", "next => BOOM", "( BOOM )",
  "fail_if_success BOOM", "conv => BOOM", "lhs; first | BOOM | skip", "simp [BOOM]", "rw [BOOM]",
  "pattern BOOM", "change BOOM", "enter [1]; BOOM", "try simp [BOOM]"]

#eval check (ctx ++ "grind => ") [
  "tactic => BOOM", "try tactic => BOOM", "first ( tactic => BOOM ) ( skip )", "all_goals tactic => BOOM",
  "any_goals tactic => BOOM", "repeat tactic => BOOM", "focus tactic => BOOM", "next => tactic => BOOM",
  "fail_if_success tactic => BOOM", "( tactic => BOOM )", "skip <;> tactic => BOOM", "have := BOOM",
  "have x : a = b := BOOM", "exact BOOM", "try exact BOOM", "first ( exact BOOM ) ( skip )",
  "show_term tactic => BOOM"]

#eval check (ctx ++ "sym => ") [
  "tactic => BOOM", "try tactic => BOOM", "first ( tactic => BOOM ) ( skip )", "apply BOOM",
  "try apply BOOM", "exact BOOM", "first ( exact BOOM ) ( skip )"]

#eval check "" [
  "#check BOOM", "#check_failure BOOM", "#eval BOOM", "#eval (BOOM : Nat)", "#reduce BOOM",
  "#synth Inhabited BOOM", "#print BOOM", "#guard BOOM", "#guard_expr BOOM = 1", "#guard_msgs in #check BOOM",
  "example : True := by first | BOOM | trivial", "example : True := BOOM", "example : BOOM := trivial",
  "theorem foo : BOOM := trivial", "def foo := BOOM", "def foo : Nat → Nat := fun x => BOOM",
  "def foo (x : BOOM) : Nat := 1", "def foo : Nat → Nat | 0 => BOOM | n + 1 => foo n",
  "def foo (n : Nat) : Nat := if n = 0 then 0 else foo (n - 1)\ntermination_by BOOM",
  "def foo (n : Nat) : Nat := if n = 0 then 0 else foo (n - 1)\ndecreasing_by BOOM",
  "def foo (n : Nat) : Nat := if n = 0 then 0 else foo (n - 1)\ndecreasing_by all_goals first | BOOM | omega",
  "structure Foo where\n  x : Nat := BOOM", "inductive Foo where | mk : BOOM → Foo", "variable (x : BOOM)",
  "instance : Inhabited Nat := ⟨BOOM⟩", "axiom foo : BOOM", "opaque foo : Nat := BOOM", "abbrev foo := BOOM",
  "attribute [simp] BOOM", "run_cmd Lean.Elab.Command.liftTermElabM do let _ := BOOM",
  "mutual\ndef foo := BOOM\ndef bar := 1\nend", "example : Nat := Id.run do return BOOM",
  "example : Nat := Id.run do\n  let mut x := BOOM\n  for i in [1, 2] do x := x + i\n  return x",
  "example : IO Nat := do try return BOOM catch _ => return 1"]

/-- A notation with two meanings: the elaborator tries both. -/
notation:65 a " ⊹ " b => Nat.add a b
notation:65 a " ⊹ " b => String.append a b

#eval check "example (a b : Nat) (h : a = b) := " [
  "BOOM ⊹ a", "a ⊹ BOOM", "a + BOOM", "BOOM + a", "(BOOM : Nat)", "Pt.mk BOOM 1", "(.mk BOOM 1 : Pt)",
  "({ x := BOOM, y := 1 } : Pt)", "(⟨BOOM, 1⟩ : Pt)", "match BOOM with | _ => 1",
  "match a with | 0 => BOOM | _ => 1", "if BOOM then 1 else 2", "if a = BOOM then 1 else 2",
  "fun x => x + BOOM", "let x := BOOM; x", "have x := BOOM; x", "show Nat from BOOM", "s!\"{BOOM}\"",
  "BOOM.succ", "BOOM.foo", "Nat.succ BOOM", "id BOOM", "[BOOM]", "#[BOOM, 1]", "(BOOM, 1)", "BOOM ▸ h",
  "h ▸ BOOM", "(· + BOOM)", "∀ x : BOOM, x = x", "∃ x, x = BOOM", "{ x // x = BOOM }", "‹BOOM›", "a = BOOM",
  "BOOM = a", "BOOM == a", "¬BOOM", "BOOM ∧ True", "BOOM < a", "nomatch BOOM", "(by exact BOOM)",
  "(by first | exact BOOM | exact 1)", "a |> BOOM", "BOOM <| a", "type_of% BOOM", "calc a = BOOM := h",
  "calc a = b := BOOM", "Function.const _ BOOM", "(↑BOOM : Int)", "(BOOM : Int)", "if let 0 := BOOM then 1 else 2",
  "BOOM[0]", "a[BOOM]", "#[a][BOOM]!", "do_not_exist BOOM", "haveI := BOOM; 1", "BOOM matches 0",
  "Id.run <| do let x ← BOOM; pure x", "unsafe BOOM", "default_or_ofNonempty% BOOM"]

unsafe def apis : List (String × (CoreM Unit → TermElabM Unit)) := [
  ("try", fun x => try x catch _ => logInfo "caught"),
  ("<|>", fun x => ((x : MetaM Unit) <|> (logInfo "caught" : MetaM Unit) : MetaM Unit)),
  ("Core.tryCatchRuntimeEx", fun x => tryCatchRuntimeEx (x : TermElabM Unit) fun _ => logInfo "caught"),
  ("observing?", fun x => do let r ← observing? (x : MetaM Unit); logInfo m!"caught {r.isNone}"),
  ("commitIfNoEx", fun x => do try commitIfNoEx (x : MetaM Unit) catch _ => logInfo "caught"),
  ("commitWhen", fun x => do let r ← commitWhen (do (x : MetaM Unit); pure true); logInfo m!"{r}"),
  ("commitWhenSome?", fun x => do
    let r ← commitWhenSome? (do (x : MetaM Unit); pure (some 1)); logInfo m!"{r}"),
  ("commitWhenSomeNoEx?", fun x => do
    let r ← commitWhenSomeNoEx? (do (x : MetaM Unit); pure (some 1)); logInfo m!"{r}"),
  ("checkpointDefEq", fun x => do let r ← checkpointDefEq (do (x : MetaM Unit); pure true); logInfo m!"{r}"),
  ("Term.observing", fun x => do
    match ← Term.observing (x : TermElabM Unit) with
    | .ok .. => logInfo "ok" | .error .. => logInfo "caught"),
  ("Term.commitIfNoErrors?", fun x => do
    let r ← Term.commitIfNoErrors? (x : TermElabM Unit); logInfo m!"caught {r.isNone}"),
  ("Term.commitIfDidNotPostpone", fun x => Term.commitIfDidNotPostpone (x : TermElabM Unit)),
  ("Tactic.tryTactic?", fun x => do
    let g ← mkFreshExprMVar (mkConst ``True)
    let _ ← Tactic.run g.mvarId! do
      logInfo m!"caught {(← Tactic.tryTactic? (x : Tactic.TacticM Unit)).isNone}"),
  ("Tactic.run", fun x => do
    let g ← mkFreshExprMVar (mkConst ``True)
    let r ← Tactic.run g.mvarId! (x : Tactic.TacticM Unit); logInfo m!"{r.length}"),
  ("Tactic.tryTactic", fun x => do
    let g ← mkFreshExprMVar (mkConst ``True)
    let _ ← Tactic.run g.mvarId! do logInfo m!"{← Tactic.tryTactic (x : Tactic.TacticM Unit)}"),
  ("Tactic.orElse", fun x => do
    let g ← mkFreshExprMVar (mkConst ``True)
    let _ ← Tactic.run g.mvarId! ((x : Tactic.TacticM Unit) <|> logInfo "caught")),
  ("Tactic.closeUsingOrAdmit", fun x => do
    let g ← mkFreshExprMVar (mkConst ``True)
    let r ← Tactic.run g.mvarId! (Tactic.closeUsingOrAdmit (x : Tactic.TacticM Unit)); logInfo m!"{r.length}"),
  ("MVarId.withContext, try", fun x => do
    let g ← mkFreshExprMVar (mkConst ``True)
    g.mvarId!.withContext do try (x : MetaM Unit) catch _ => logInfo "caught"),
  ("withSynthesize", fun x => Term.withSynthesize (x : TermElabM Unit)),
  ("withoutModifyingState, try", fun x => do
    try withoutModifyingState (x : MetaM Unit) catch _ => logInfo "caught"),
  ("simp's discharger", fun x => do
    let some ext ← getSimpExtension? `simp | return
    let ctx ← Simp.mkContext (simpTheorems := #[← ext.getTheorems])
    let e ← Term.elabTerm (← `(∀ a b : Nat, b ≤ a → a - b + b = a)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let (r, _) ← Meta.simp (← instantiateMVars e) ctx (discharge? := some fun _ => do (x : MetaM Unit); return none)
    logInfo m!"{r.expr}"),
  ("a simproc", fun x => do
    let ctx ← Simp.mkContext
    let e ← Term.elabTerm (← `(1 + 1 = 2)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let m : Simp.Methods := { pre := fun _ => do (x : MetaM Unit); return .continue }
    let (r, _) ← Simp.main (← instantiateMVars e) ctx (methods := m)
    logInfo m!"{r.expr}")]

unsafe def runApisImpl : CoreM Unit := do
  for (name, f) in apis do
    for (kind, x) in [("failure", raiseFailure), ("depth", raiseDepth), ("heartbeats", raiseHeartbeats)] do
      let act : TermElabM Unit := do
        try f x catch ex => logInfo m!"threw {ex.toMessageData}"
      try
        tryCatchRuntimeEx (act.run' {} |>.run' {}) fun ex => do logInfo m!"limit {ex.toMessageData}"
      catch ex => logInfo m!"outside {ex.toMessageData}"
      let log := (← get).messages.toList
      modify fun s => { s with messages := {} }
      IO.println s!"{name}, {kind}: {" / ".intercalate (← log.mapM fun m => do return (← m.data.toString).replace "\n" " ")}"

@[implemented_by runApisImpl] opaque runApis : CoreM Unit

#eval runApis

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

def walk : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => walk k x

def P (n : Nat) (_ : Vec Nat (walk 400 n)) : Prop := True

/-- The messages `text` gives under one `maxHeartbeats` or another, every timeout as one: where each
runs out is the engine's own. -/
def outcomes (text : String) : CoreM Unit := do
  let mut seen : Array String := #[]
  let mut limit := 1
  let mut last := 0
  for _ in [0:70] do
    let (_, log) ← process (text ++ "\n") (← getEnv) (maxHeartbeats.set {} limit) "form"
    last := log.toList.length
    for msg in log.toList do
      let s ← msg.data.toString
      let s := if s.startsWith "(deterministic) timeout" then "a timeout" else s
      unless seen.contains s do seen := seen.push s
    limit := limit + limit / 12 + 1
  IO.println s!"{seen.qsort (· < ·)}, {last} messages under maxHeartbeats {limit}"

-- The type of the `match` is generalized over `n` when `.nil`'s type does not fit. That it does not is
-- no answer when generalizing runs out of heartbeats.
#eval outcomes "example (n : Nat) (v : Vec Nat n) : @P n v := match v with | .nil => trivial | .cons _ _ => trivial"
