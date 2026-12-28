import Lean
/-!
spec 027 FR75: a program sets the generator of names back, as one does that begins several runs of `CoreM` from the same state. Its
next names are then ones that an earlier `grind` made as it went through its hypotheses. Here `grind` is called on a goal, all of that is
put back, the numbers too, 400 variables are made for another goal, so that some have the names of that `grind`'s variables, and
`grind` is called on the first goal again, whose hypotheses are the same. What `Meta` says then of the type of each of the 400
variables applied to an argument has to be its own, not that of a variable that's gone.
-/
open Lean Meta Elab Tactic
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 20000

opaque z : Nat
opaque w : Nat
opaque F : ((Nat → Nat) → Nat) → Nat
opaque G : (Nat → Nat) → Prop

/-- `g` on the goal `a`, with `Meta`'s and `Core`'s caches empty, as they are after a declaration was added. What it reports is left out. -/
def onGoal (g : Syntax) (a : MVarId) : TacticM Unit := do
  setGoals [a]
  let s ← saveState
  modifyThe Meta.State ({ · with cache := {} })
  modifyThe Core.State ({ · with cache := {} })
  let n := (← getNGen).idx
  tryCatchRuntimeEx (evalTactic g) fun _ => s.restore
  logInfo m!"{(← getNGen).idx - n} names"

/-- For each function among the hypotheses, whether its value is said to be a `Bool`. -/
def types : TacticM Unit := withMainContext do
  let mut others : Array MessageData := #[]
  let mut n : Nat := 0
  for d in ← getLCtx do
    if d.type.isArrow then
      n := n + 1
      let t ← inferType (mkApp d.toExpr (mkConst ``z))
      unless t.isConstOf ``Bool do others := others.push m!"{d.userName}: {t}"
  logInfo m!"{n} functions; with another value than a `Bool`: {others}"

/-- `g` on the first goal; all as before; the variables of the goal that comes next; `g` on the first goal; the variables' types. (In a loop
over both: slean keeps a start only while there are goals to come.) -/
elab "again " g:tactic : tactic => do
  let a ← getMainGoal
  let some b := (← getMCtx).findUserName? `refine_2 | throwError "a second goal"
  let s ← saveState
  let ngen ← getNGen
  onGoal g a
  s.restore
  setNGen ngen
  setGoals [b]
  evalTactic (← `(tactic| intros))
  let goals ← getGoals
  onGoal g a
  setGoals goals
  types
  for g in a :: goals do unless ← g.isAssigned do admitGoal g
  setGoals []

/-- `Nat → Bool → … → True`, with `n` functions. -/
macro "many " n:num : term => do
  let mut r ← `(True)
  for i in [0:n.getNat] do
    let x := mkIdent (.mkSimple s!"g{n.getNat - i}")
    r ← `(∀ $x : Nat → Bool, $r)
  return r

theorem t1 (p : Prop) (h : F (fun f : Nat → Nat => f z) = z) : p ∧ many 400 := by
  refine ⟨?_, ?_⟩; all_goals again grind
theorem t2 (p : Prop) (h : F (fun f : Nat → Nat => f (f z)) = w) (h2 : ∃ f : Nat → Nat, f z = w) : p ∧ many 400 := by
  refine ⟨?_, ?_⟩; all_goals again grind
theorem t3 (p : Prop) (h : ∀ f : Nat → Nat, f z = f w → G f) : p ∧ many 400 := by
  refine ⟨?_, ?_⟩; all_goals again grind
theorem t4 (p : Prop) (h : ∀ f : Nat → Nat, f z = f w → G f) (h2 : F (fun f => f w) = z) (h3 : ∃ f : Nat → Nat, G f ∧ f z = w) :
    p ∧ many 400 := by
  refine ⟨?_, ?_⟩; all_goals again grind

/-! The generator set back in front of a `grind`: by some names, onto a metavariable that has a value already, below the hypotheses' own names or
below the first metavariable's. What the `grind`s after that make has names that are somebody else's. -/
def number : Name → Nat
  | .num _ n => n
  | _ => 0

/-- `g` on the first goal, and before it, where it's one of the goals `is`, the generator set to `to`: how it ended, how many names it took,
and its proof. -/
def from' (to : TacticM Nat) (is : Array (TSyntax `num)) (g : Syntax) : TacticM Unit := withMainContext do
  let a ← getMainGoal
  let i := ((← a.getTag).toString.splitOn "_").getLast!.toNat! - 1
  let s ← saveState
  if (is.map (·.getNat)).contains i then
    let to ← to
    modifyThe Core.State fun s => { s with ngen := { s.ngen with idx := to } }
  modifyThe Meta.State ({ · with cache := {} })
  modifyThe Core.State ({ · with cache := {} })
  let before := (← getNGen).idx
  let how ← tryCatchRuntimeEx (do evalTactic g; return "proved") fun ex => do
    s.restore
    return s!"{((← ex.toMessageData.toString).splitOn "\n").head!}"
  let v ← instantiateMVars (.mvar a)
  logInfo m!"goal {i}: {how}, {(← getNGen).idx - before} names, {v.approxDepth}, {v.hasMVar}"
  unless ← a.isAssigned do admitGoal a
  setGoals []
/-- `n` names back. -/
elab "back " n:num " at " is:num,* " : " g:tactic : tactic => from' (return (← getNGen).idx - n.getNat) is.getElems g
/-- `n` names before that of `x`, a hypothesis or a metavariable. -/
elab "back " n:num " before " x:ident " at " is:num,* " : " g:tactic : tactic => do
  let its : TacticM Nat := do
    if let some d := (← getLCtx).findFromUserName? x.getId then return number d.fvarId.name - n.getNat
    let some m := (← getMCtx).findUserName? x.getId | throwError "whose name?"
    return number m.name - n.getNat
  from' its is.getElems g
/-- `n` names before a level variable's in a pattern that an import has for `grind`: it was made with a name of the generator's, too. -/
elab "back " n:num " before " &"imported" " at " is:num,* " : " g:tactic : tactic => do
  let its : TacticM Nat := do
    let theorems := (Grind.grindExt.getState (← getEnv)).ematch
    let patterns := theorems.getOrigins.toArray.flatMap fun o => (theorems.find o).toArray.flatMap (·.patterns.toArray)
    let all := patterns.flatMap fun p => ((collectLevelMVars {} p).result.map (number ·.name))
    let some last := all.max? | throwError "no pattern with a level variable"
    return last - n.getNat
  from' its is.getElems g
/-- As many metavariables as `n`, each with a value. -/
elab "assigned " n:num : tactic => withMainContext do
  for _ in [0:n.getNat] do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    m.mvarId!.assign (mkConst ``z)
/-- Some names that nobody gets, and then as many metavariables as `n`, without a value; the first is `first`. -/
elab "declared " n:num : tactic => withMainContext do
  for _ in [0:40] do discard mkFreshId
  for i in [0:n.getNat] do discard <| mkFreshExprMVar (mkConst ``Nat) (userName := if i == 0 then `first else .anonymous)

-- The first goal's `grind` makes names that the hypotheses have, and what it takes isn't what the next ones take.
theorem b1 (a b c : Int) (h1 : a ≤ b) (h2 : 2 * b ≤ c) (h3 : c ≤ 2 * a) : a = b ∧ a = b ∧ a = b ∧ a = b := by
  refine ⟨?_, ?_, ?_, ?_⟩; all_goals back 32 at 0, 2 : grind
theorem b2 (a b c : Nat) (p : Prop) (h : a = b) (h2 : b = c) (h3 : p) : a = c ∧ p ∧ c = a ∧ p ∧ b = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩; all_goals back 12 at 2 : grind
-- The next names are metavariables' that have a value.
theorem b3 (a b c : Nat) (p : Prop) (h : ∃ n, n = a ∧ F (fun f => f n) = z) (h2 : b = c) (h3 : p) : b = c ∧ p ∧ c = b ∧ p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  assigned 300
  all_goals back 290 at 2 : grind
theorem b4 (a b c : Nat) (p : Prop) (h : ∃ n, n = a ∧ F (fun f => f n) = z) (h2 : b = c) (h3 : p) : b = c ∧ p ∧ c = b ∧ p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  assigned 300
  all_goals back 290 at 0, 1, 2, 3 : grind
-- The first name of all comes next.
theorem b5 (a b c : Nat) (p : Prop) (h : ∃ n, n = a ∧ G (fun x => x + n)) (h2 : b = c) (h3 : p) : b = c ∧ p ∧ c = b ∧ p ∧ b = c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩; all_goals back 100000 at 1, 3 : grind
-- Some of the next names are the hypotheses', others nobody has.
theorem b6 (a b c : Nat) (p : Prop) (h : a = b) (h2 : b = c) (h3 : p) : a = c ∧ p ∧ c = a ∧ p := by
  refine ⟨?_, ?_, ?_, ?_⟩; all_goals back 10 before h at 1 : grind
theorem b7 (a b c : Nat) (p : Prop) (h : a = b) (h2 : b = c) (h3 : p) : a = c ∧ p ∧ c = a ∧ p ∧ b = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩; all_goals back 10 before h at 2 : grind
-- Some are metavariables' without a value.
theorem b8 (a b c : Nat) (p : Prop) (h : ∃ n, n = a ∧ F (fun f => f n) = z) (h2 : b = c) (h3 : p) : b = c ∧ p ∧ c = b ∧ p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  declared 100
  all_goals back 20 before first at 2 : grind
theorem b9 (a b c : Nat) (p : Prop) (h : ∃ n, n = a ∧ F (fun f => f n) = z) (h2 : b = c) (h3 : p) : b = c ∧ p ∧ c = b ∧ p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  declared 100
  all_goals back 20 before first at 0, 1, 2, 3 : grind
-- One of the next names is in what an import has.
theorem b10 (a b c : Nat) (p : Prop) (h : ∃ n, n = a ∧ F (fun f => f n) = z) (h2 : b = c) (h3 : p) : b = c ∧ p ∧ c = b ∧ p ∧ b = c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩; all_goals back 20 before imported at 2, 4 : grind
theorem b11 (a b c : Nat) (p : Prop) (h : ∃ n, n = a ∧ F (fun f => f n) = z) (h2 : b = c) (h3 : p) : b = c ∧ p ∧ c = b ∧ p := by
  refine ⟨?_, ?_, ?_, ?_⟩; all_goals back 20 before imported at 0, 1, 2, 3 : grind
