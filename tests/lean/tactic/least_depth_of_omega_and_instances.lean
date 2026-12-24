import Lean

/-!
spec 027 FR49: the least `maxRecDepth` under which `omega` closes a goal, and under which a type class question is answered that was
asked before at other universe levels, or whose function's arguments were asked for before. The output is reference Lean's.
-/

open Lean Elab Tactic Meta

set_option linter.unusedVariables false
set_option Elab.async false

/-- The least limit, counted from where it's asked, under which `runs` succeeds. -/
def leastDepth {m : Type → Type} [Monad m] [MonadLiftT CoreM m] (runs : Nat → m Bool) : m Nat := do
  let base := (← (readThe Core.Context : CoreM _)).currRecDepth
  let mut lo := base
  let mut hi := 1024
  while lo + 1 < hi do
    let mid := (lo + hi) / 2
    if ← runs mid then hi := mid else lo := mid
  return hi - base

/-- The least limit with which `t` closes the goal, each time from the same state and with Meta's caches empty. -/
elab "least " t:tacticSeq : tactic => do
  let s ← Tactic.saveState
  let n ← leastDepth fun d => do
    s.restore
    modifyThe Meta.State ({ · with cache := {} })
    tryCatchRuntimeEx
      (do withOptions (maxRecDepth.set · d) (evalTactic t); return (← getUnsolvedGoals).isEmpty)
      (fun _ => return false)
  s.restore
  logInfo m!"least {n}"
  evalTactic t

example (x y : Nat) (h : x < y) (h' : y < x + 1) : False := by least omega
example (a b c : Int) (h1 : a + 2 * b ≤ c) (h2 : -(b - c) < a) (h3 : 0 ≤ b) : False := by least omega
example (x y : Int) (h : 3 * x + 5 * y = 1) (h2 : 0 ≤ x) (h3 : x ≤ 1) : False := by least omega
example (x : Int) (h : x / 4096 > 3) (h2 : x < 4096) : False := by least omega
example (x k : Nat) (h : x % 2 ^ k ≥ 2 ^ k) : False := by least omega
example (x y z : Nat) (h : x = y ∨ x = z) (hy : y < 3) (hz : z < 3) : x < 3 := by least omega
example (a b : Nat) (h : ¬ (a ≤ b ∧ b ≤ a)) (h' : a - b = 0) : a < b := by least omega
example (i n : Nat) (h : i < n) : n - 1 - i < n := by least omega
example (x y : Nat) : min x y ≤ x ∧ x ≤ max x y := by least omega

/-- The least limit for `x` with the caches that `before` leaves. -/
def leastAfter (before x : MetaM Unit) : MetaM Nat := do
  let s ← saveState
  modifyThe Meta.State ({ · with cache := {} })
  before
  let c := (← getThe Meta.State).cache
  let n ← leastDepth fun d => do
    modifyThe Meta.State ({ · with cache := c })
    tryCatchRuntimeEx (withOptions (maxRecDepth.set · d) (withNewMCtxDepth do x; return true)) (fun _ => return false)
  s.restore
  return n

/-- An instance of `c` asked for, or what's known of its arguments: at `l` as each of its universe levels, or at levels left open. -/
def askAt (c : Name) (l : Option Nat) (inst : Bool) : MetaM Unit := do
  let info ← getConstInfo c
  let us ← info.levelParams.mapM fun _ =>
    match l with
    | some l => pure (Level.ofNat l)
    | none => mkFreshLevelMVar
  let (xs, _, _) ← forallMetaTelescope (← inferType (mkConst c us))
  if inst then discard <| trySynthInstance (mkAppN (mkConst c us) xs)
  else discard <| getFunInfoNArgs (mkConst c us) xs.size

run_meta do
  for c in [``HMul, ``HAdd, ``GetElem, ``Membership, ``Monad, ``MonadExceptOf, ``Inhabited, ``ForIn, ``Functor, ``LawfulFunctor,
      ``DecidableEq, ``HAppend, ``HPow] do
    let mut out := #[]
    for inst in [true, false] do
      for b in [none, some 0, some 1] do
        for x in [none, some 0, some 1, some 2] do
          out := out.push (← leastAfter (askAt c b inst) (askAt c x inst))
    logInfo m!"{c}: {out}"
