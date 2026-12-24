import Lean
/-!
spec 027 FR27: a call of `simp` reads a hypothesis once something asks for it. Code of Lean's that the call ran before that (a simproc,
a discharger) can have given a metavariable in it a value. It's the hypothesis's from there on, until Lean takes it back.
-/
open Lean Meta Elab Tactic
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option warn.sorry false

opaque f : Nat → Nat
opaque g : Nat → Nat
axiom g_three : g 3 = 7
axiom f_zero (n : Nat) : f n = 0
opaque size (α : Sort u) : Nat
axiom size_one : size PUnit.{1} = 7

/-- Gives the metavariables in the type of `h`, or in its value, the value 3, and the universe ones the value 1. -/
def giveValues : MetaM Unit := do
  let some d := (← getLCtx).findFromUserName? `h | return
  let e := if let some v := d.value? then mkApp v d.type else d.type
  let e ← instantiateMVars e
  for m in (e.collectMVars {}).result do
    unless ← m.isAssigned do m.assign (mkNatLit 3)
  for m in (collectLevelMVars {} e).result do
    unless ← isLevelMVarAssigned m do assignLevelMVar m (.succ .zero)

simproc_decl assigns (f _) := fun e => do
  giveValues
  return .done { expr := mkNatLit 0, proof? := mkApp (mkConst ``f_zero) e.appArg! }

/-- Gives the first metavariable in the type of `h` the one in the type of `k`. -/
simproc_decl assignsOther (f _) := fun e => do
  let some h := (← getLCtx).findFromUserName? `h | return .continue
  let some k := (← getLCtx).findFromUserName? `k | return .continue
  let (some m, some n) := ((h.type.collectMVars {}).result[0]?, (k.type.collectMVars {}).result[0]?) | return .continue
  unless ← m.isAssigned do m.assign (← mkAdd (.mvar n) (mkNatLit 0))
  return .done { expr := mkNatLit 0, proof? := mkApp (mkConst ``f_zero) e.appArg! }

elab "gives_values" : tactic => giveValues
elab "gives_values_and_fails" : tactic => do giveValues; throwError "no"

/-- `have x : t`, then `tac`, with the metavariables of `t` open. -/
elab "with_open " t:term " as " x:ident "; " tac:tactic : tactic => withMainContext do
  let ty ← Term.withoutErrToSorry <| Term.elabTerm t (some (mkSort .zero))
  let g' ← (← getMainGoal).assert x.getId ty (← mkSorry ty true)
  let (_, g') ← g'.intro1P
  replaceMainGoal [g']
  evalTactic tac

/-- `let x : Nat := t`, then `tac`, with the metavariables of `t` open. -/
elab "with_let " t:term " as " x:ident "; " tac:tactic : tactic => withMainContext do
  let v ← Term.withoutErrToSorry <| Term.elabTerm t (some (mkConst ``Nat))
  let g' ← (← getMainGoal).define x.getId (mkConst ``Nat) v
  let (_, g') ← g'.intro1P
  replaceMainGoal [g']
  evalTactic tac

/-- As `with_open`, the metavariable of `t` given one more metavariable as its value first. -/
elab "with_chain " t:term " as " x:ident "; " tac:tactic : tactic => withMainContext do
  let ty ← Term.withoutErrToSorry <| Term.elabTerm t (some (mkSort .zero))
  let ty ← instantiateMVars ty
  for m in (ty.collectMVars {}).result do m.assign (← mkAdd (← mkFreshExprMVar (mkConst ``Nat)) (mkNatLit 0))
  let g' ← (← getMainGoal).assert x.getId ty (← mkSorry ty true)
  let (_, g') ← g'.intro1P
  replaceMainGoal [g']
  evalTactic tac

/-! A simproc gives the value before the hypothesis is asked for, or after. -/
example (x : Nat) : f 1 + x = 7 := by
  with_open (x = g ?_) as h; simp only [assigns, h, g_three]
  trace_state
  all_goals sorry
example (x : Nat) : x + f 1 = 7 := by
  with_open (x = g ?_) as h; simp only [assigns, h, g_three]
  trace_state
  all_goals sorry
example (x : Nat) : f 1 + x = 7 := by
  with_open (x = g (?_ + 0)) as h; simp only [assigns, h, g_three, Nat.add_zero]
  trace_state
  all_goals sorry
example (x : Nat) : f 1 + g 3 = 7 + 0 * x := by
  with_open (x = g ?_) as h; simp only [assigns, ← h]
  trace_state
  all_goals sorry
example (x : Nat) : f 1 + x = 7 := by
  with_chain (x = g ?_) as h; simp only [assigns, h, g_three, Nat.add_zero]
  trace_state
  all_goals sorry
example (x : Nat) (P : Nat → Prop) (hp : P 7) : f 1 = 0 ∧ P x := by
  with_open (x = g ?_) as h; simp only [assigns, h, g_three, true_and]
  exact hp

/-! A universe metavariable, and the value of a `let` variable. -/
example (x : Nat) : f 1 + x = 7 := by
  with_open (x = size PUnit.{_}) as h; simp only [assigns, h, size_one]
  trace_state
  all_goals sorry
example : f 1 = 0 → True := by
  with_let (g ?_) as h; intro _
  have k : f 1 + h = 7 := by
    simp only [assigns, h, g_three]
    trace_state
    all_goals sorry
  trivial

/-! Under a binder, and as another hypothesis's. -/
example (x : Nat) : ∀ n, f n + x = 7 := by
  with_open (x = g ?_) as h; simp only [assigns, h, g_three]
  trace_state
  all_goals sorry
example (x y : Nat) : f 1 + x + y = 7 := by
  with_open (x = g ?_) as h; with_open (y = g ?_) as k; simp only [assignsOther, h, k, Nat.add_zero]
  trace_state
  all_goals sorry

/-! What a discharger gives is there for the rest of its theorem only: the metavariables are an outer depth's. -/
axiom f_zero' (n : Nat) (h : n = n + 0) : f n = 0
example (x : Nat) : f 1 + x = 7 := by
  with_open (x = g ?_) as h; simp (disch := (gives_values; rfl)) only [f_zero', h, g_three]
  trace_state
  all_goals sorry
example (x : Nat) : f 1 + x = 7 := by
  with_open (x = g ?_) as h; simp (disch := gives_values_and_fails) only [f_zero', h, g_three]
  trace_state
  all_goals sorry
example (x : Nat) : f x + x = 7 := by
  with_open (x = g ?_) as h; simp (disch := (gives_values; rfl)) only [f_zero', h, g_three]
  trace_state
  all_goals sorry
