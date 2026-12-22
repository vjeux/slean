import Lean
/-! spec 027 FR27: an exception that leaves `simp` (a simproc's, the step limit's) puts nothing back,
as in Lean, where `MetaM`'s state keeps what was written before it: the messages a simproc logged,
the `congr_simp` theorems the call made. The native engine used to undo them. -/
open Lean Meta Simp Elab Tactic

def mark (n : Nat) : Nat := n
def boom (n : Nat) : Nat := n
def f (a : Array Nat) (i : Nat) (h : i < a.size) : Nat := a[i]
def g (a : Array Nat) (i : Nat) (h : i < a.size) : Nat := a[i] + 1
def k (a : Array Nat) (i : Nat) (h : i < a.size) : Nat := a[i] + 2

simproc_decl noisy (mark _) := fun e => do
  logInfo m!"simproc ran on {e}"
  return .continue
simproc_decl thrower (boom _) := fun e => do
  logInfo m!"about to throw on {e}"
  throwError "boom"

/-- Uncaught: the messages before the exception are shown. -/
example (p : Nat → Prop) (a : Array Nat) (i j : Nat) (hij : i = j) (h : i < a.size) :
    p (mark i + f a i h + boom i) := by
  simp only [noisy, hij, thrower]

/-- `simp` with the hypothesis `hij` and the two simprocs, its exception caught in `MetaM`, which
backtracks nothing. -/
def caught (e : Expr) (fn : Name) (max : Nat := Simp.defaultMaxSteps) : MetaM MessageData := do
  let hij := (← getLCtx).findFromUserName? `hij |>.get!
  let mut s : SimpTheorems := {}
  s ← s.add (.fvar hij.fvarId) #[] hij.toExpr
  let ctx ← Simp.mkContext (config := { maxSteps := max }) (simpTheorems := #[s])
    (congrTheorems := ← getSimpCongrTheorems)
  let ps ← Simprocs.add {} ``noisy true
  let ps ← ps.add ``thrower true
  let made := return (← getEnv).containsOnBranch (fn.str "congr_simp")
  let before ← made
  let r ← try
      discard <| Meta.simp e ctx (simprocs := #[ps])
      pure m!"no exception"
    catch ex => pure ex.toMessageData
  return m!"{r}\n{fn.str "congr_simp"} there before: {before}, after: {← made}"

/-- A simproc's exception after a theorem was made. -/
example (p : Nat → Prop) (a : Array Nat) (i j : Nat) (hij : i = j) (h : i < a.size) :
    p (mark i + g a i h + boom i) := by
  run_tac withMainContext do logInfo (← caught (← getMainTarget) ``g)
  sorry

/-- The step limit after a theorem was made. -/
example (p : Nat → Prop) (a : Array Nat) (i j : Nat) (hij : i = j) (h : i < a.size) :
    p (mark i + k a i h + i + i + i + i + i + i + i + i) := by
  run_tac withMainContext do logInfo (← caught (← getMainTarget) ``k 24)
  sorry

/-- Tactics that backtrack do put it back: no message is shown. -/
example (p : Nat → Prop) (a : Array Nat) (i j : Nat) (hij : i = j) (h : i < a.size)
    (hp : p (mark i + f a i h + boom i)) : p (mark i + f a i h + boom i) := by
  try simp only [noisy, hij, thrower]
  first
  | simp only [noisy, hij, thrower]
  | exact hp

/-! ## A tactic's own simproc that throws: the references it filled, the metavariables it made and
the messages it logged stay, whatever it throws (a runtime exception and an interrupt too). -/

/-- Notes each term in a reference, makes a metavariable, logs at every second term, and throws at
the `limit`-th: an error, `maxRecDepth`, or an interrupt. -/
def noting (r : IO.Ref (Array Expr)) (limit how : Nat) : Simproc := fun e => do
  let m ← mkFreshExprMVar (← inferType e) (userName := `noted)
  r.modify (·.push m)
  m.mvarId!.assign e
  let k := (← r.get).size
  if k % 2 == 0 then logInfo m!"logged at {k}"
  if k == limit then
    match how with
    | 0 => throwError "stopped at {k}: {e}"
    | 1 => throwMaxRecDepthAt (← getRef)
    | _ => throwInterruptException
  return .continue

elab "note " limit:num how:num : tactic => withMainContext do
  let r ← IO.mkRef #[]
  let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let e ← instantiateMVars (← getMainTarget)
  let run : MetaM String := tryCatchRuntimeEx
    (do
      let (res, _) ← Simp.main e ctx (methods := { pre := noting r limit.getNat how.getNat })
      return s!"{← ppExpr res.expr}")
    fun ex => return s!"threw {← ex.toMessageData.toString}"
  let out ← run
  let seen ← (← r.get).mapM fun m => do
    return if ← m.mvarId!.isAssigned then m!"{m}" else m!"gone"
  logInfo m!"{out}; seen {seen.size}: {seen.toList}"

example (a b : Nat) : boom (boom a + b) = boom b + boom (boom 3) := by
  note 1 0
  note 3 0
  note 5 1
  note 1000 0
  sorry

def pick (c x : Nat) : Nat := if c = 0 then 0 else x

@[congr] theorem pick_congr {c c' x x' : Nat} (hc : c = c') (hx : x = x') : pick c x = pick c' x' := by
  rw [hc, hx]

/-- `simp` tries a `@[congr]` theorem under `withNewMCtxDepth`: the metavariables the simproc makes
in its hypotheses are gone after it, thrown there (at the 4th term or after) or not. An error there
fails the hypothesis, and the call goes on with the messages and the reference as the simproc left
them (a reference that was put back would make it throw again); the recursion limit ends the call. -/
example (a b : Nat) : pick (boom a) (boom b) = pick (boom b) a := by
  note 4 0
  note 6 0
  note 1000 0
  note 6 1
  sorry

/-- An interrupt ends the elaboration, the messages before it shown. -/
example (a b : Nat) : boom (boom a + b) = boom b + boom (boom 3) := by
  note 9 2
  sorry
