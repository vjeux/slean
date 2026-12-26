module
public meta import Lean
meta import all Lean.Meta.Tactic.Grind.Core
meta import all Lean.Meta.Tactic.Grind.EMatch
meta import all Lean.Meta.Tactic.Grind.Proof
meta import all Lean.Meta.Tactic.Grind.Beta

/-!
spec 027 FR26: a `grind` goal that a program made, where a node names a term that has none: as the next of its class, as its root, as the one it
is congruent to, on the way to the root of its proofs, or among the applications by head. Whoever goes on from the node to that term throws in Lean
("term has not been internalized"), and what was done before stays. Eighteen such goals, each asked by 32 functions; what changed in the goal is
below the answer. The output is official Lean's. (slean's walks went on with what they had, and around such a ring they never came back.)
-/

open Lean Meta Grind

opaque f : Nat → Nat
opaque g : Nat → Nat → Nat
axiom fg (x y : Nat) : g (f x) y = y
axiom off (x : Nat) : f (x + 2) = x
axiom two (x y : Nat) : f x = g y x
grind_pattern two => f x, g y x
axiom bwd (x y : Nat) (h : g x y = 0) : f x = f y

meta section
/-- What a node says, by names, on one line. -/
def said (e : Expr) : GoalM String := do
  let name (e : Expr) : MetaM String := return (← ppExpr e).pretty (width := 1000)
  let some n := (← get).getENode? e | return s!"{← name e}: no node"
  let target ← match n.target? with | some t => pure s!"{← name t}, flipped {n.flipped}" | none => pure "none"
  return s!"{← name e}: next {← name n.next}, root {← name n.root}, congr {← name n.congr}, target {target}, size {n.size}, mt {n.mt}"

/-- The terms of a goal by hand. -/
structure Terms where
  a : Expr
  b : Expr
  c : Expr
  /-- without a node -/
  d : Expr
  fa : Expr
  fb : Expr
  gfa : Expr
  gfb : Expr
  f3 : Expr
  ne : Expr
  lam : Expr
  all : List Expr

/-- What `k` says in a goal with nodes for all but `d`, once `change` has changed some of them. -/
def inGoal (change : Terms → GoalM Unit) (k : Terms → GoalM MessageData) : MetaM MessageData := do
  let nat := mkConst ``Nat
  withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => withLocalDeclD `c nat fun c => withLocalDeclD `d nat fun d => do
    let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
    let act : GrindM MessageData := do
      let (r, _) ← GoalM.run (← mkGoalCore goal.mvarId!) do
        let s (e : Expr) : GoalM Expr := shareCommon e
        let (a, b, c, d) := (← s a, ← s b, ← s c, ← s d)
        let fa ← s (mkApp (mkConst ``f) a)
        let fb ← s (mkApp (mkConst ``f) b)
        let gfa ← s (mkApp2 (mkConst ``g) fa c)
        let gfb ← s (mkApp2 (mkConst ``g) c fb)
        let f3 ← s (mkApp (mkConst ``f) (← mkAppM ``HAdd.hAdd #[a, mkNatLit 3]))
        let ne ← s (← mkEq fa fb)
        let lam ← s (mkLambda `x .default nat (mkBVar 0))
        let all := [a, b, c, d, fa, fb, gfa, gfb, f3, f3.appArg!, ne, lam]
        for e in all do unless e == d do internalize e 0
        let no ← getFalseExpr
        setENode ne { (← getENode ne) with root := no, next := no }
        setENode no { (← getENode no) with next := ne, size := 2 }
        let t : Terms := { a, b, c, d, fa, fb, gfa, gfb, f3, ne, lam, all := all ++ [no] }
        change t
        let look : GoalM (List String) := do
          let s ← get
          return (← t.all.mapM said) ++ [s!"waiting {s.toProcess.size}", s!"facts {s.facts.size}", s!"inconsistent {s.inconsistent}"]
        let before ← look
        let r ← try k t catch e => pure m!"throws {e.toMessageData}"
        let after := (← look).filter (!before.contains ·)
        return m!"{r}{"\n    ".intercalate (if after.isEmpty then [] else "" :: after)}"
      return r
    let m ← act.run (← mkDefaultParams {})
    addMessageContextFull m

def set (e : Expr) (change : ENode → ENode) : GoalM Unit := do
  if let some n := (← get).getENode? e then setENode e (change n)

/-- The ways in which a node can name the term without one. -/
def ways : List (String × (Terms → GoalM Unit)) := [
  ("as it is", fun _ => pure ()),
  ("a's next", fun t => set t.a ({ · with next := t.d })),
  ("a's next is b, whose next it is", fun t => do set t.a ({ · with next := t.b }); set t.b ({ · with next := t.d })),
  ("a's root", fun t => set t.a ({ · with root := t.d })),
  ("a's congr", fun t => set t.a ({ · with congr := t.d })),
  ("a's congr is b, whose congr it is", fun t => do set t.a ({ · with congr := t.b }); set t.b ({ · with congr := t.d })),
  ("a's target", fun t => set t.a ({ · with target? := t.d, proof? := mkConst ``True.intro })),
  ("a's target is b, whose target it is", fun t => do
    set t.a ({ · with target? := t.b, proof? := mkConst ``True.intro, root := t.c }); set t.b ({ · with target? := t.d, proof? := mkConst ``True.intro, root := t.c })),
  ("f a's next", fun t => set t.fa ({ · with next := t.d })),
  ("f b's next is f a, whose next it is", fun t => do set t.fb ({ · with next := t.fa }); set t.fa ({ · with next := t.d })),
  ("the lambda's next", fun t => set t.lam ({ · with next := t.d, hasLambdas := true })),
  ("c's next, a class with lambdas", fun t => set t.c ({ · with next := t.d, hasLambdas := true })),
  ("the next of an equation known false", fun t => set t.ne ({ · with next := t.d })),
  ("the next of False", fun t => do set (← getFalseExpr) ({ · with next := t.d })),
  ("the next of a + 3", fun t => set t.f3.appArg! ({ · with next := t.d })),
  ("the next of c, which g (f x) y asks", fun t => do set t.c ({ · with next := t.fa, root := t.c }); set t.fa ({ · with next := t.d, root := t.c })),
  ("in the list of f's applications", fun t => do
    let e ← shareCommon (mkApp (mkConst ``f) t.d)
    modify fun s => { s with appMap := s.appMap.insert (.const ``f) (e :: (s.appMap.find? (.const ``f)).getD []) }),
  ("at the end of the list of f's applications", fun t => do
    let e ← shareCommon (mkApp (mkConst ``f) t.d)
    modify fun s => { s with appMap := s.appMap.insert (.const ``f) ((s.appMap.find? (.const ``f)).getD [] ++ [e]) })]

/-- An E-matching round with the theorem `thm`, and how many instances it adds. -/
def matching (thm : Name) (kind : EMatchTheoremKind := .eqLhs false) (_ : Terms) : GoalM MessageData := do
  let thm ← mkEMatchTheoremForDecl thm kind {}
  let n := (← get).ematch.numInstances
  let r ← try discard <| ematchOnly #[thm]; pure m!"done" catch e => pure m!"throws {e.toMessageData}"
  return m!"{r}, {(← get).ematch.numInstances - n} instances"

def asked : List (String × (Terms → GoalM MessageData)) := [
  ("getEqc", fun t => return m!"{← getEqc t.a} {← getEqc t.fb} {← getEqc t.d}"),
  ("getEqcs", fun _ => return m!"{(← get).getEqcs.length}"),
  ("getRoot", fun t => return m!"{← getRoot t.a}"),
  ("getRootENode", fun t => return m!"{(← getRootENode t.a).self}"),
  ("getRootENode?", fun t => return m!"{(← getRootENode? t.a).map (·.self)}"),
  ("getCongrRoot", fun t => return m!"{← getCongrRoot t.a}"),
  ("isEqTrue", fun t => return m!"{← isEqTrue t.a}"),
  ("traverseEqc", fun t => do
    let seen ← IO.mkRef (#[] : Array Expr)
    let r ← try
        traverseEqc t.a fun n => seen.modify (·.push n.self)
        pure m!"done"
      catch e => pure e.toMessageData
    return m!"{← seen.get} {r}"),
  ("getEqcLambdas", fun t => return m!"{← getEqcLambdas (← getENode t.lam)} {← getEqcLambdas (← getENode t.c)}"),
  ("getFnRoots", fun t => return m!"{← getFnRoots t.fb}"),
  ("invertTrans", fun t => do invertTrans t.a; return "done"),
  ("updateMT", fun t => do modify (fun s => { s with ematch.gmt := 5 }); updateMT t.a; return "done"),
  ("removeParents", fun t => return m!"{(← removeParents t.a).elems}"),
  ("addNewEq a c", fun t => do addNewEq t.a t.c (mkConst ``True.intro) 0; return "done"),
  ("addNewEq c a", fun t => do addNewEq t.c t.a (mkConst ``True.intro) 0; return "done"),
  ("addNewEq fa fb", fun t => do addNewEq t.fa t.fb (mkConst ``True.intro) 0; return "done"),
  ("addNewEq lam lam", fun t => do addNewEq t.lam t.lam (mkConst ``True.intro) 0; return "done"),
  ("mkEqProof a b", fun t => return m!"{← mkEqProof t.a t.b}"),
  ("mkEqProof b a", fun t => return m!"{← mkEqProof t.b t.a}"),
  ("mkHEqProof a b", fun t => return m!"{← mkHEqProof t.a t.b}"),
  ("mkHEqProof b a", fun t => return m!"{← mkHEqProof t.b t.a}"),
  ("propagateEqUp", fun t => do propagateUp t.ne; return "done"),
  ("propagateEqDown", fun t => do propagateDown t.ne; return "done"),
  ("internalize f a again", fun t => do internalize (← shareCommon (mkApp (mkConst ``f) t.fa)) 0; processToDo; return "done"),
  ("registerParent", fun t => do registerParent t.gfb t.a; return m!"{(← getParents t.a).elems} {(← getParents t.d).elems}"),
  ("checkInvariants", fun _ => do Grind.checkInvariants; return "done"),
  ("ppState", fun _ => return m!"{(← (← get).ppState)}"),
  ("hasSameRoot", fun t => return m!"{(← get).hasSameRoot t.a t.b} {(← get).hasSameRoot t.a t.d}"),
  ("g (f x) y", matching ``fg),
  ("f (x + 2)", matching ``off),
  ("f x and g y x", fun t => do
    let thms := (grindExt.getState (← getEnv)).ematch.find (.decl ``two)
    let r ← try discard <| ematchOnly thms.toArray; pure m!"done" catch e => pure m!"throws {e.toMessageData}"
    return m!"{r}, {(← get).ematch.numInstances} instances"),
  ("f x ≠ f y", matching ``bwd (kind := .eqBwd))]

run_meta
  for (way, change) in ways do
    for (what, k) in asked do
      let m ← try inGoal change k catch e => pure m!"outside: {e.toMessageData}"
      logInfo m!"{way}, {what}: {m}"
end
