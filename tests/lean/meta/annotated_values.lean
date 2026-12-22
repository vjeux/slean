import Lean
/-!
spec 023 FR100: definitions whose value is a function under metadata, and matches whose alternatives are. `unfoldDefinition?`, `delta?`,
`whnf`, `simp`, `dsimp`, `unfold` and `split` see through it as Lean's `betaRev`, `headBeta` and `consumeMData` do. slean left
`(mdata fun x => b) a` where Lean gives `b[a]`, kept metadata around a match that `dsimp` had reduced, and `split` left an
alternative unreduced. A value that is an application itself, `(fun x y => x + y) 1`, isn't reduced by unfolding it.
-/
open Lean Meta Elab
def tag (e : Expr) : Expr := .mdata (KVMap.empty.insert `tag (.ofBool true)) e
/-- Metadata around every function, and with `heads` around the head of every application of a constant. -/
partial def annotate (e : Expr) (heads := true) : Expr := match e with
  | .app (.const c us) a => .app (if heads then tag (.const c us) else .const c us) (annotate a heads)
  | .app f a => .app (annotate f heads) (annotate a heads)
  | .lam n d b bi => tag (.lam n d (annotate b heads) bi)
  | .letE n t v b nd => .letE n t (annotate v heads) (annotate b heads) nd
  | e => e
def reduct (x y : Nat) : Nat := x * y + 1
def second (x : Nat × Nat) : Nat := match x with | (_, b) => b + 0
def pick (b : Bool) (x y : Nat) : Nat := match b with | true => x | false => (fun z => z + y) x
def inst : Inhabited Nat := ⟨5⟩
def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)
def redex : Nat → Nat := (fun x y => x + y) 1
/-- `f` as `f'`, its value annotated: what the reductions of `f' x₁ … xₙ` give. -/
def show1 (n : Name) : MetaM Unit := do
  let .defnInfo ci ← getConstInfo n | throwError "{n}"
  for (red, v) in [(false, annotate ci.value), (true, annotate ci.value), (true, tag (tag ci.value))] do
  withoutModifyingEnv do
  let n' := n.str "annotated"
  addDecl <| .defnDecl { ci with name := n', value := v, hints := .abbrev }
  enableRealizationsForConst n'
  if red then setReducibleAttribute n'
  forallTelescope ci.type fun xs _ => do
    let ask (what : String) (x : MetaM MessageData) : MetaM Unit := do
      let m ← try x catch ex => pure m!"fails: {ex.toMessageData}"
      IO.println s!"  {what}: {← (← addMessageContext m).toString}"
    for e in [mkAppN (.const n' []) xs, mkAppN (.const n' []) xs.pop] do
      IO.println s!"{← ppExpr e}{if red then ", reducible" else ""}"
      ask "unfoldDefinition?" do return toMessageData (← unfoldDefinition? e)
      ask "delta?" do return toMessageData (← delta? e)
      ask "whnfCore" do return toMessageData (← whnfCore e)
      ask "whnfR" do return toMessageData (← whnfR e)
      ask "whnf" do return toMessageData (← whnf e)
      ask "unfold" do return toMessageData (← Meta.unfold e n').expr
      let ctx ← Simp.mkContext (simpTheorems := #[← ({} : SimpTheorems).addDeclToUnfold n']) (congrTheorems := ← getSimpCongrTheorems)
      ask "simp" do return toMessageData (← simp e ctx).1.expr
      ask "dsimp" do return toMessageData (← dsimp e ctx).1
set_option pp.mdata true
run_meta for n in [``reduct, ``second, ``pick, ``inst, ``twice, ``redex] do show1 n

/-- The goal with metadata around every function. -/
elab "annotate" : tactic => do
  let g ← Tactic.getMainGoal
  Tactic.replaceMainGoal [← g.replaceTargetDefEq (annotate (heads := false) (← instantiateMVars (← g.getType)))]
example (l : List Nat) (n : Nat) : (match l with | [] => n | x :: _ => x + n) = n := by annotate; split <;> trace_state <;> sorry
example (b : Bool) (n : Nat) : (match b, n with | true, 0 => 1 | _, m => m) = n := by annotate; split <;> trace_state <;> sorry
example (n : Nat) : (match (true, n) with | (true, m) => m + 0 | (false, _) => 7) = n := by annotate; dsimp only; trace_state; rfl
example (n : Nat) : (match (true, n) with | (true, m) => m + 0 | (false, _) => 7) = n := by annotate; simp only; trace_state; rfl
example (n : Nat) (h : n = 3) : (if n = 3 then n else 0) = 3 := by annotate; split <;> trace_state <;> omega
run_meta do
  let e ← Term.TermElabM.run' <| Term.elabTermAndSynthesize (← `(fun (n : Nat) => match (true, n) with | (true, m) => m + 0 | (false, _) => 7)) none
  lambdaTelescope e fun _ b => do
    for b in [b, tag b, annotate b, annotate (heads := false) b, tag (annotate (heads := false) b)] do
      match ← reduceMatcher? b with
      | .reduced r => logInfo m!"reduced {r}"
      | .stuck r => logInfo m!"stuck {r}"
      | .notMatcher => logInfo "not a matcher"
      | .partialApp => logInfo "partial"
      logInfo m!"{← reduceRecMatcher? b}"
