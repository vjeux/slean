import Lean

/-! What Meta answers without its engine, and the limits (spec 027 FR57): 42 questions with 0 to 4 steps
of recursion left, with the heartbeats used up and after a cancellation; loops that ask nothing but
such a question, which `maxHeartbeats` has to end; and `isDefEq` of sorts whose levels have
metavariables, with what it assigns and postpones. -/

open Lean Meta

def answer {α} [ToString α] (x : MetaM α) : MetaM String := return toString (← x)

/-- `x`'s answer or what it threw, limits and a cancellation too (not `CoreM.run`, which sets the
limits from the options again) -/
def caught (x : MetaM String) : MetaM String := fun mctx mref cctx cref => do
  match ← (x mctx mref cctx cref).toBaseIO with
  | .ok s => return s
  | .error e =>
    if e.isInterrupt then return "interrupted"
    let s ← e.toMessageData.toString
    return "throws " ++ ((s.replace "\n" " ").take 70).toString

/-- what the shortcuts answer, each as a question of Meta's -/
def questions (n : Name) : MetaM (Array (String × (Unit → MetaM String))) := do
  let nat := mkConst ``Nat
  let u := Level.param `u
  let f := mkApp (mkConst ``List [0]) nat
  let g := mkLambda `x .default nat (mkBVar 0)
  let x ← mkFreshExprMVar nat
  let _ := n
  return #[
    ("isDefEq Nat Nat", fun _ => answer (isDefEq nat nat)),
    ("isDefEq (List Nat) (List Nat)", fun _ => answer (isDefEq f (mkApp (mkConst ``List [0]) (mkConst ``Nat)))),
    ("isDefEq fun fun", fun _ => answer (isDefEq g g)),
    ("isDefEq Type Type", fun _ => answer (isDefEq (.sort 1) (.sort 1))),
    ("isDefEq Type Prop", fun _ => answer (isDefEq (.sort 1) (.sort 0))),
    ("isDefEq 1 1", fun _ => answer (isDefEq (mkRawNatLit 1) (mkRawNatLit 1))),
    ("isDefEq 1 2", fun _ => answer (isDefEq (mkRawNatLit 1) (mkRawNatLit 2))),
    ("isLevelDefEq 1 1", fun _ => answer (isLevelDefEq 1 1)),
    ("isLevelDefEq 1 u", fun _ => answer (isLevelDefEq 1 u)),
    ("inferType Nat", fun _ => answer (inferType nat)),
    ("inferType (List Nat)", fun _ => answer (inferType f)),
    ("inferType ?x", fun _ => answer (inferType x)),
    ("inferType 1", fun _ => answer (inferType (mkRawNatLit 1))),
    ("inferType Type", fun _ => answer (inferType (.sort 1))),
    ("getLevel Nat", fun _ => answer (getLevel nat)),
    ("getLevel Type", fun _ => answer (getLevel (.sort 1))),
    ("isProp Nat", fun _ => answer (isProp nat)),
    ("isProp True", fun _ => answer (isProp (mkConst ``True))),
    ("isProof trivial", fun _ => answer (isProof (mkConst ``trivial))),
    ("isType Nat", fun _ => answer (isType nat)),
    ("isType (List Nat)", fun _ => answer (isType f)),
    ("isTypeFormer List", fun _ => answer (isTypeFormer (mkConst ``List [0]))),
    ("isTypeFormerType Type", fun _ => answer (isTypeFormerType (.sort 1))),
    ("typeFormerTypeLevel Type", fun _ => answer (typeFormerTypeLevel (.sort 1))),
    ("whnf Nat", fun _ => answer (whnf nat)),
    ("whnf 1", fun _ => answer (whnf (mkRawNatLit 1))),
    ("whnf fun", fun _ => answer (whnf g)),
    ("whnf (List Nat)", fun _ => answer (whnf f)),
    ("whnfCore Nat", fun _ => answer (whnfCore nat)),
    ("whnfCore (List Nat)", fun _ => answer (whnfCore f)),
    ("unfoldDefinition? Nat", fun _ => answer (unfoldDefinition? nat)),
    ("instantiateMVars ?x", fun _ => answer (instantiateMVars x)),
    ("isTypeCorrect Nat", fun _ => answer (isTypeCorrect nat)),
    ("check Nat", fun _ => answer (do check nat; return "ok")),
    ("synthInstance? Inhabited Nat", fun _ => answer (do return (← synthInstance? (mkApp (mkConst ``Inhabited [1]) nat)).isSome)),
    ("isClass? Nat", fun _ => answer (isClass? nat)),
    ("getFunInfo List", fun _ => answer (do return (← getFunInfo (mkConst ``List [0])).paramInfo.size)),
    ("mkEq Nat Nat", fun _ => answer (mkEq nat nat)),
    ("DiscrTree.reduce Nat", fun _ => answer (DiscrTree.reduce nat)),
    ("reduceNat? 1", fun _ => answer (reduceNat? (mkRawNatLit 1))),
    ("kabstract", fun _ => answer (kabstract f nat)),
    ("forallMetaTelescope", fun _ => answer (do return (← forallMetaTelescope nat).1.size))]

/-- each question where the recursion depth is `left` steps below its limit -/
def atDepth (left : Nat) : MetaM Unit := do
  for (n, q) in ← questions `d do
    let s ← withTheReader Core.Context (fun c => { c with maxRecDepth := c.currRecDepth + left }) (caught (q ()))
    IO.println s!"depth {left}: {n}: {s}"

run_meta do
  for i in [0, 1, 2, 3, 4] do atDepth i

example : True := trivial

/- each question when the heartbeats are used up -/
run_meta do
  for (n, q) in ← questions `h do
    let s ← withTheReader Core.Context (fun c => { c with initHeartbeats := 0, maxHeartbeats := 1 }) (caught (q ()))
    IO.println s!"heartbeats used up: {n}: {s}"

example : True := trivial

/- each question after the elaboration was cancelled -/
run_meta do
  for (n, q) in ← questions `c do
    let tk ← IO.CancelToken.new
    tk.set
    let s ← withTheReader Core.Context (fun c => { c with cancelTk? := some tk }) (caught (q ()))
    IO.println s!"cancelled: {n}: {s}"

set_option maxHeartbeats 400

/-- a loop whose only question of Meta's has a quick answer -/
partial def spin (x : MetaM Unit) (n : Nat) : MetaM Nat := do
  if n == 3000000 then return n
  x
  spin x (n + 1)

def f := mkApp (mkConst ``List [0]) (mkConst ``Nat)
def g := mkApp (mkConst ``List [0]) (mkConst ``Nat)
run_meta logInfo m!"isDefEq of equal terms: {← spin (discard <| isDefEq f g) 0} times"
run_meta logInfo m!"isDefEq of sorts: {← spin (discard <| isDefEq (.sort 1) (.sort 0)) 0} times"
run_meta logInfo m!"isDefEq of literals: {← spin (discard <| isDefEq (mkRawNatLit 1) (mkRawNatLit 2)) 0} times"
run_meta logInfo m!"whnf Nat: {← spin (discard <| whnf (mkConst ``Nat)) 0} times"
run_meta logInfo m!"whnf (List Nat): {← spin (discard <| whnf f) 0} times"
run_meta logInfo m!"inferType: {← spin (discard <| inferType f) 0} times"

set_option maxHeartbeats 200000

/-! `isDefEq` of two sorts, both ways round. -/

def askSorts (what : String) (sides : Array Level → Level × Level) : MetaM Unit := do
  for swap in [false, true] do
    withoutModifyingState do
      let us ← (Array.range 3).mapM fun _ => mkFreshLevelMVar
      let (a, b) := sides us
      let (a, b) := if swap then (b, a) else (a, b)
      let before := (← getPostponed).size
      let answer ← try toString <$> isDefEq (.sort a) (.sort b) catch e => pure s!"throws {← e.toMessageData.toString}"
      let given ← us.mapM fun u => do
        let v ← instantiateLevelMVars u
        return if v == u then "?" else if v.hasMVar then "a level with metavariables" else toString v.normalize
      let postponed := (← getPostponed).size - before
      IO.println s!"{what}{if swap then ", turned" else ""}: {answer}, assigned {given}, {postponed} postponed"

run_meta do
  let p := Level.param `p
  askSorts "0 =?= max ?u 1" fun u => (0, .max u[0]! 1)
  askSorts "0 =?= imax ?u ?v" fun u => (0, .imax u[0]! u[1]!)
  askSorts "0 =?= max ?u ?v" fun u => (0, .max u[0]! u[1]!)
  askSorts "0 =?= max ?u p" fun u => (0, .max u[0]! p)
  askSorts "?u =?= ?u + 1" fun u => (u[0]!, .succ u[0]!)
  askSorts "?u =?= max ?u ?v" fun u => (u[0]!, .max u[0]! u[1]!)
  askSorts "max ?u ?v =?= max ?v ?u" fun u => (.max u[0]! u[1]!, .max u[1]! u[0]!)
  askSorts "max ?u 1 =?= max p 1" fun u => (.max u[0]! 1, .max p 1)
  askSorts "max ?u ?v =?= p + 1" fun u => (.max u[0]! u[1]!, .succ p)
  askSorts "?u + 1 =?= max ?v 2" fun u => (.succ u[0]!, .max u[1]! 2)
  askSorts "?u + 1 =?= 0" fun u => (.succ u[0]!, 0)
  askSorts "imax ?u ?v =?= p" fun u => (.imax u[0]! u[1]!, p)
  askSorts "max (?u+1) (?v+1) =?= max ?w 1" fun u => (.max (.succ u[0]!) (.succ u[1]!), .max u[2]! 1)
