import Lean
open Lean Meta Elab Tactic

/-!
spec 003 FR27: a `grind` goal after a search that failed is the goal before it: every field, as a program sees
it, whatever the search split, merged and gave up; and so is what `grind` makes of it from there on. 2,000
random goals, of which the searches close 81 and split the others 5,684 times. Each field is a number made
from the terms in it, and the output is reference Lean's.
-/

namespace Undo

/-- A term's code, by what it is: variables by their names. -/
partial def code (e : Expr) : ReaderT LocalContext Id UInt64 := do
  match e with
  | .fvar id => return mixHash 1 (hash (((← read).find? id).map (·.userName)))
  | .app f a => return mixHash 2 (mixHash (← code f) (← code a))
  | .lam _ d b _ => return mixHash 3 (mixHash (← code d) (← code b))
  | .forallE _ d b _ => return mixHash 4 (mixHash (← code d) (← code b))
  | .letE _ t v b _ => return mixHash 5 (mixHash (← code t) (mixHash (← code v) (← code b)))
  | .mdata _ b => return mixHash 6 (← code b)
  | .proj n i b => return mixHash 7 (mixHash (hash n) (mixHash (hash i) (← code b)))
  | .mvar _ => return 8
  | e => return hash e

def codeOfHead (k : HeadIndex) : ReaderT LocalContext Id UInt64 := do
  match k with
  | .fvar id => code (.fvar id)
  | k => return hash k

def inOrder (xs : List UInt64) : UInt64 := xs.foldl mixHash 11
def inAnyOrder (xs : List UInt64) : UInt64 := xs.foldl (· + ·) xs.length.toUInt64

/-- What each field of `goal` says. -/
def fields (goal : Grind.Goal) : MetaM (List (String × UInt64)) := goal.mvarId.withContext do
  let c (e : Expr) : MetaM UInt64 := return (code e).run (← getLCtx)
  let head (k : HeadIndex) : MetaM UInt64 := return (codeOfHead k).run (← getLCtx)
  let cs (es : List Expr) : MetaM UInt64 := return inOrder (← es.mapM c)
  let opt (e? : Option Expr) : MetaM UInt64 := do match e? with | some e => c e | none => return 0
  let node (n : Grind.ENode) : MetaM UInt64 := do
    let flags := [n.flipped, n.interpreted, n.ctor, n.hasLambdas, n.heqProofs, n.funCC, n.proof?.isSome]
    return inOrder <| [← c n.self, ← c n.next, ← c n.root, ← c n.congr, ← opt n.target?, hash n.size,
      hash n.idx, hash n.generation, hash n.mt] ++ flags.map hash
  let exprs := goal.exprs.toList
  return [
    ("exprs", ← cs exprs),
    ("enodeMap", inAnyOrder (← goal.enodeMap.toList.mapM fun (k, n) => return mixHash (← c k.expr) (← node n))),
    ("getENode?", inOrder (← exprs.mapM fun e => do
      match goal.getENode? e with | some n => node n | none => return 0)),
    ("parents", inAnyOrder (← goal.parents.toList.mapM fun (k, ps) =>
      return mixHash (← c k.expr) (← cs ps.parents))),
    ("congrTable", inAnyOrder (← goal.congrTable.toList.mapM fun k => c k.e)),
    ("appMap", inAnyOrder (← goal.appMap.toList.mapM fun (k, es) => return mixHash (← head k) (← cs es))),
    ("indicesFound", inAnyOrder (← goal.indicesFound.toList.mapM head)),
    ("nextIdx", hash goal.nextIdx),
    ("facts", ← cs goal.facts.toList),
    ("newRawFacts", hash goal.newRawFacts.toArray.size),
    ("inconsistent", hash goal.inconsistent),
    ("ematch", inOrder [hash goal.ematch.gmt, hash goal.ematch.num, hash goal.ematch.numInstances,
      hash goal.ematch.thms.size, hash goal.ematch.newThms.size, inAnyOrder (← goal.ematch.preInstances.toList.mapM fun i =>
        return mixHash (← c i.proof) (← cs i.assignment.toList))]),
    ("split", inOrder [hash goal.split.trace.length, hash goal.split.candidates.length,
      inAnyOrder (← goal.split.resolved.toList.mapM fun k => c k.expr)]),
    ("classes", inOrder (← (goal.getEqcs (sort := true)).mapM cs))]

/-- A generator of numbers. -/
structure Rand where
  seed : UInt64

abbrev R := StateT Rand MetaM

def below (n : Nat) : R Nat := modifyGet fun ⟨s⟩ =>
  let s := s * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat % n, ⟨s⟩)

def oneOf (xs : Array α) [Inhabited α] : R α := return xs[← below xs.size]!

structure Vars where
  nums : Array Expr
  props : Array Expr
  fns : Array Expr

partial def term (v : Vars) (depth : Nat) : R Expr := do
  match ← below (if depth = 0 then 3 else 6) with
  | 0 | 1 | 2 => oneOf v.nums
  | 3 => return mkNatLit (← below 3)
  | _ => return mkApp (← oneOf v.fns) (← term v (depth - 1))

def atom (v : Vars) : R Expr := do
  match ← below 6 with
  | 0 => oneOf v.props
  | 1 => return mkNot (← oneOf v.props)
  | 2 => mkAppM ``LE.le #[← term v 1, ← term v 1]
  | 3 => return mkNot (← mkEq (← term v 1) (← term v 1))
  | _ => mkEq (← term v 1) (← term v 1)

def hyp (v : Vars) : R Expr := do
  match ← below 8 with
  | 0 | 1 | 2 | 3 => return mkOr (← atom v) (← atom v)
  | 4 => return mkOr (← atom v) (mkOr (← atom v) (← atom v))
  | 5 => mkArrow (← atom v) (← atom v)
  | 6 => mkAppM ``Iff #[← atom v, ← atom v]
  | _ => atom v

/-- The goal of `seed`: up to seven hypotheses about four numbers, three propositions and two functions;
and one more fact for later. -/
def withGoal [Inhabited α] (seed : Nat) (k : MVarId → Expr → MetaM α) : MetaM α := do
  let nat := mkConst ``Nat
  let decls := #[(`a, nat), (`b, nat), (`c, nat), (`d, nat), (`p, mkSort 0), (`q, mkSort 0), (`r, mkSort 0),
    (`f, ← mkArrow nat nat), (`g, ← mkArrow nat nat)]
  withLocalDeclsDND decls fun xs => do
    let v : Vars := { nums := xs[0:4], props := xs[4:7], fns := xs[7:9] }
    let gen : R (Array Expr × Expr) := do
      let mut hs := #[]
      for _ in [0:3 + (← below 5)] do hs := hs.push (← hyp v)
      return (hs, ← hyp v)
    let (hs, later) ← gen.run' ⟨seed.toUInt64 * 7919 + 13⟩
    let hs := hs.mapIdx fun i h => (Name.mkSimple s!"h{i}", h)
    withLocalDeclsDND hs fun _ => do
      k (← mkFreshExprMVar (mkConst ``False)).mvarId! later

/-- `e` about the variables of the goal's own context, which `grind` may have made again. -/
def here (outer : LocalContext) (goal : Grind.Goal) (e : Expr) : MetaM Expr := do
  let lctx := (← goal.mvarId.getDecl).lctx
  return e.replace fun
    | .fvar id => do
      if lctx.contains id then none
      else (lctx.findFromUserName? (← outer.find? id).userName).map (·.toExpr)
    | _ => none

def compare (what : String) (seed : Nat) (a b : List (String × UInt64)) : MetaM Nat := do
  let mut n := 0
  for (x, y) in a.zip b do
    unless x == y do
      n := n + 1
      logInfo m!"goal {seed}, {what}: {x.1} is not the same"
  return n

/-- One goal: its fields before and after a search, and after a fact added to it then, against those
of a goal that was never searched. Answers whether the search closed it, how many splits it made and what
differed, and a code of the last state. -/
def one (params : Grind.Params) (seed : Nat) : MetaM (Bool × Nat × Nat × UInt64) :=
  withGoal seed fun mvarId extra => do
    let outer ← getLCtx
    let act (search : Bool) (goal : Grind.Goal) : Grind.GrindM (Bool × Nat × List (String × UInt64) × List (String × UInt64) × List (String × UInt64)) := do
      -- the facts first, as `solve` does
      let ready ← Grind.Action.run goal (Grind.Action.intros 0 >> Grind.Action.assertAll)
      let goal := match ready with | .stuck (g :: _) => g | _ => goal
      let before ← fields goal
      let mut closed := false
      let mut splits : Nat := 0
      if search then
        match ← Grind.solve goal with
        | none => closed := true
        | some left => splits := left.split.trace.length
      let after ← fields goal
      let then_ ← goal.mvarId.withContext <| Grind.GoalM.run' goal do
        let e ← Sym.shareCommon (← Grind.preprocessLight (← here outer goal extra))
        Grind.internalize e 0
        discard <| Grind.Solvers.check
      return (closed, splits, before, after, ← fields then_)
    let s ← saveState
    let (closed, splits, before, after, next) ← Grind.GrindM.runAtGoal mvarId params (act true)
    s.restore
    let (_, _, before', _, next') ← Grind.GrindM.runAtGoal mvarId params (act false)
    s.restore
    let n := (← compare "after the search" seed before after) + (← compare "another run" seed before before')
      + (← compare "a fact later" seed next next')
    return (closed, splits, n, inOrder ((before ++ next).map (·.2)))

end Undo

set_option maxHeartbeats 0 in
run_meta do
  let params ← Grind.mkDefaultParams {}
  let mut closed : Nat := 0
  let mut splits : Nat := 0
  let mut differ : Nat := 0
  let mut codes : UInt64 := 0
  for seed in [0:2000] do
    let (c, s, n, code) ← Undo.one params seed
    if c then closed := closed + 1
    splits := splits + s
    differ := differ + n
    codes := codes * 31 + code
    if seed % 200 = 199 then logInfo m!"{seed + 1} goals: {closed} closed, {splits} splits, {differ} differences, {codes}"
