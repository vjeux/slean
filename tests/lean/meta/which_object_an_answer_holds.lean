import Lean

/-!
spec 027 FR47. Two equal terms can be two objects, and `Sym`, `grind` and `bv_decide` go by a term's address. So it matters which
object an answer of `Meta`'s holds: the question's own, also where an equal one was met before it, in it or after it.

Each term in question is `f a = f b`, made anew four times.
-/

open Lean Meta

set_option Elab.async false

unsafe def sameImpl (a b : Expr) : Bool := ptrEq a b
@[implemented_by sameImpl] opaque same (a b : Expr) : Bool

def nat := mkConst ``Nat
def prop := mkSort 0
def imp (a b : Expr) : Expr := .forallE `h a b .default
def and (a b : Expr) := mkApp2 (mkConst ``And) a b
def beta (x : Expr) := Expr.app (.lam `x prop (.bvar 0) .default) x

/-- `f a = f b`, another object at each call. -/
@[noinline] def fresh (f a b : Expr) (i : Nat) : Expr :=
  if i > 9 then a else mkApp3 (mkConst ``Eq [1]) nat (.app f a) (.app f b)

@[reducible] def wrap (p : Prop) : Prop := p
theorem use_it (p q : Prop) (h : p → q) (hp : p) : q := h hp
theorem swap (a b : Prop) : (a ∧ b) = (b ∧ a) := propext And.comm

def value (m : Expr) : MetaM Expr := do
  let some v ← getExprMVarAssignment? m.mvarId! | return mkConst `none
  return v

def mprop := mkFreshExprMVar prop

/-- Which of `vs` the object `x` is, where `vs[i]` stands in the question. -/
def which (vs : List Expr) (i : Nat) (x : Expr) : MetaM String := do
  match vs.zipIdx.find? fun (v, _) => same v x with
  | some (_, j) => return if j == i then "own" else "another's"
  | none =>
    let text ← ppExpr x
    return if x == vs[i]! then "new" else s!"({text})"

def variables (k : (f a b P Q G : Expr) → MetaM Unit) : MetaM Unit :=
  withLocalDeclsDND #[(`f, .forallE `x nat nat .default), (`a, nat), (`b, nat), (`P, prop), (`Q, prop),
      (`G, .forallE `x prop (.forallE `x prop (.forallE `x prop prop .default) .default) .default)] fun xs => do
    let #[f, a, b, P, Q, G] := xs | unreachable!
    k f a b P Q G

/-! One of the four in each question. (`inferType` answers from its cache: with the first one that it met.) -/

structure Case where
  what : String
  /-- the term that holds it -/
  around : Expr → Expr
  /-- asks about that, and gives the object of the answer to look at -/
  ask : Expr → MetaM Expr

run_meta variables fun f a b P Q G => do
  let G := .app G Q
  let andTrue ← ({} : SimpTheorems).addConst ``and_true
  let cases : List Case := [
    ⟨"isDefEq, a domain", (imp · P), fun k => do let m ← mprop; discard <| isDefEq (imp m P) k; value m⟩,
    ⟨"isDefEq, on the left", (imp P ·), fun k => do let m ← mprop; discard <| isDefEq k (imp P m); value m⟩,
    ⟨"isDefEq, inside of a domain", fun v => imp (imp Q v) P, fun k => do let m ← mprop; discard <| isDefEq (imp (imp Q m) P) k; value m⟩,
    ⟨"isDefEq, an argument", (mkApp2 G P ·), fun k => do let m ← mprop; discard <| isDefEq (mkApp2 G P m) k; value m⟩,
    ⟨"isDefEq, a function applied", fun v => mkApp2 G v P, fun k => do let m ← mkFreshExprMVar (Expr.forallE `x prop prop .default); discard <| isDefEq (.app m P) k; return (← value m).appArg!⟩,
    ⟨"isDefEq, a function of the binder's", fun v => .forallE `x nat (imp P v) .default, fun k => do let m ← mkFreshExprMVar (Expr.forallE `x nat prop .default); discard <| isDefEq (.forallE `x nat (imp P (.app m (.bvar 1))) .default) k; let v ← value m; return if v.isLambda then v.bindingBody! else v⟩,
    ⟨"isDefEq, behind a reducible definition", fun v => imp P (.app (mkConst ``wrap) v), fun k => do let m ← mprop; discard <| isDefEq (imp P (mkApp (mkConst ``wrap) m)) k; value m⟩,
    ⟨"whnf, an identity", beta, whnf⟩,
    ⟨"inferType, a proof's", fun v => .lam `h v (mkConst ``trivial) .default, fun k => return (← inferType k).bindingDomain!⟩,
    ⟨"inferType, of an application", fun v => mkApp3 (mkConst ``use_it) P v (.lam `h P (mkConst ``trivial) .default), fun k => return (← inferType k).bindingBody!⟩,
    ⟨"simp", fun v => mkApp2 G v (and P (mkConst ``True)), fun k => do let c ← Simp.mkContext {} (simpTheorems := #[andTrue]); return (← simp k c).1.expr.appFn!.appArg!⟩,
    ⟨"rw", fun v => mkApp2 G v (and P (mkConst ``True)), fun k => do let r ← (← mkFreshExprMVar k).mvarId!.rewrite k (← mkAppM ``and_true #[P]); return (← instantiateMVars r.eNew).appFn!.appArg!⟩,
    ⟨"kabstract", fun v => mkApp2 G v P, fun k => return (← kabstract k P).appFn!.appArg!⟩]
  for c in cases do
    let vs := [0, 1, 2, 3].map (fresh f a b)
    let ks := vs.map c.around
    let mut got := #[]
    -- each one, then backwards, then where one of the others was met by itself just before
    for i in [0, 1, 2, 3, 2, 1, 0, 3, 1] do
      got := got.push (← which vs i (← withNewMCtxDepth (allowLevelAssignments := true) <| c.ask ks[i]!))
    for i in [0, 1, 2] do
      discard <| inferType vs[3]!
      discard <| isDefEq (← mprop) vs[3]!
      got := got.push (← which vs i (← withNewMCtxDepth (allowLevelAssignments := true) <| c.ask ks[i]!))
    IO.println s!"{c.what}: {got.toList}"

/-! Two of them in one question: which one does each metavariable get, and which one stands where in an answer? -/

run_meta variables fun f a b P Q G => do
  let G := .app G Q
  let andTrue ← ({} : SimpTheorems).addConst ``and_true
  let vs := [0, 1, 2].map (fresh f a b)
  let (v, w) := (vs[0]!, vs[1]!)
  let is (x : Expr) : MetaM String := do
    let text ← ppExpr x
    return if same x v then "first" else if same x w then "second" else s!"another ({text})"
  let ask (what : String) (l : Expr → Expr → Expr) (r : Expr) : MetaM Unit := do
    let mut out := #[]
    for _ in [0, 1] do
      let (m, n) := (← mprop, ← mprop)
      let ok ← isDefEq (l m n) r
      out := out.push s!"{ok} {← is (← value m)} {← is (← value n)}"
    IO.println s!"{what}: {out.toList}"
  ask "G ?m ?n =?= G v w" (mkApp2 G) (mkApp2 G v w)
  ask "G ?m ?n =?= G w v" (mkApp2 G) (mkApp2 G w v)
  ask "?m → ?n =?= v → w" imp (imp v w)
  ask "?m ∧ ?n ∧ P =?= v ∧ w ∧ P" (fun m n => and m (and n P)) (and v (and w P))
  ask "(?m → P) → ?n =?= (v → P) → w" (fun m n => imp (imp m P) n) (imp (imp v P) w)
  ask "(?m → P) → ?n =?= (w → P) → v" (fun m n => imp (imp m P) n) (imp (imp w P) v)
  let parts (x : Expr) : MetaM String := do
    let as := x.getAppArgs
    return s!"{← is as[as.size - 3]!}, {← is as[as.size - 2]!}"
  let G := G.appFn!
  let pt := and P (mkConst ``True)
  let simpIt (e : Expr) (cfg : Simp.Config) := return (← simp e (← Simp.mkContext cfg (simpTheorems := #[andTrue]))).1.expr
  for (what, x, y) in [("v w", v, w), ("w v", w, v), ("v v", v, v)] do
    -- (an equal one was met before, by itself)
    discard <| isDefEq (← mprop) vs[2]!
    IO.println s!"{what}, simp: {← parts (← simpIt (mkApp3 G x y pt) {})}"
    IO.println s!"{what}, simp without memoize: {← parts (← simpIt (mkApp3 G x y pt) { memoize := false })}"
    let r ← (← mkFreshExprMVar (mkApp3 G x y pt)).mvarId!.rewrite (mkApp3 G x y pt) (← mkAppM ``and_true #[P])
    IO.println s!"{what}, rw: {← parts (← instantiateMVars r.eNew)}"
    IO.println s!"{what}, kabstract: {← parts (← kabstract (mkApp3 G x y P) P)}"
    IO.println s!"{what}, kabstract with a pattern: {← parts (← kabstract (mkApp3 G x y pt) pt)}"
    IO.println s!"{what}, whnfCore: {← parts (← whnfCore (beta (mkApp3 G x y P)))}"

/-! One that isn't in the question's terms, but in a variable's or a metavariable's type, or in a metavariable's value. -/

def typeOf (x : Expr) : MetaM Expr := do
  if x.isFVar then return (← x.fvarId!.getDecl).type else return (← x.mvarId!.getDecl).type

run_meta variables fun f a b P _ G => do
  let cases : List Case := [
    ⟨"inferType x", id, fun x => inferType x⟩,
    ⟨"inferType (x ?p)", (imp P ·), fun x => do inferType (.app x (← mkFreshExprMVar P))⟩,
    ⟨"?T of (?p : ?T) := x", id, fun x => do let t ← mprop; let p ← mkFreshExprMVar t; discard <| isDefEq p x; value t⟩,
    ⟨"?A of (?p : ?A → P) := x", (imp · P), fun x => do let t ← mprop; let p ← mkFreshExprMVar (imp t P); discard <| isDefEq p x; value t⟩,
    ⟨"?A → P =?= the type of x", (imp · P), fun x => do let t ← mprop; discard <| isDefEq (imp t P) (← typeOf x); value t⟩,
    ⟨"apply x", (imp · P), fun x => do let g ← mkFreshExprMVar P; let gs ← g.mvarId!.apply x; gs[0]!.getType⟩]
  for c in cases do
    let vs := [0, 1, 2, 3].map (fresh f a b)
    withLocalDeclsDND (vs.map fun v => (`x, c.around v)).toArray fun ys => do
      for metas in [false, true] do
        let ys ← if metas then vs.toArray.mapM (fun v => mkFreshExprMVar (c.around v) .syntheticOpaque) else pure ys
        let mut got := #[]
        for i in [0, 1, 2, 3, 2, 1, 0, 3, 1] do
          got := got.push (← which vs i (← withNewMCtxDepth <| c.ask ys[i]!))
        IO.println s!"{c.what}, x a {if metas then "metavariable" else "variable"}: {got.toList}"
  let G := .app G P
  let vs := [0, 1, 2, 3].map (fresh f a b)
  let ms ← vs.toArray.mapM fun v => do let m ← mprop; m.mvarId!.assign (mkApp2 G P v); return m
  let mut got := #[]
  for i in [0, 1, 2, 3, 2, 1, 0, 3, 1] do
    got := got.push (← which vs i (← withNewMCtxDepth do let m ← mprop; discard <| isDefEq (mkApp2 G P m) ms[i]!; value m))
  IO.println s!"G P P ?m =?= ?x, where ?x := G P P v: {got.toList}"
