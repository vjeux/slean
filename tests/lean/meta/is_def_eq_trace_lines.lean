import Lean
/-!
spec 023 FR79: lines and nodes that `isDefEq` traces and no slean until 1.12.0 had: the refusals of `checkAssignment`, eta for
structures, the cache, the arguments that an instance's output determines, what `trace.diagnostics` says of an assignment, and the
mark of a node that an exception ends.
-/
open Lean Meta

set_option warn.classDefReducibility false

/-- What `k` answers, and what it traced in these classes. Nothing that it assigns stays. -/
def shown (classes : List Name) (what : String) (k : MetaM Bool) (more : Options → Options := id) : MetaM Unit :=
  withoutModifyingState do
    resetTraceState
    let r ← withOptions (fun o => more <| classes.foldl (fun o c => o.setBool (`trace ++ c) true) o) do
      try toString <$> k catch e => return s!"error: {← e.toMessageData.toString}"
    IO.println s!"{what}: {r}"
    for t in ← getTraces do
      IO.println (← t.msg.toString)
    resetTraceState

abbrev refusals : List Name :=
  [`Meta.isDefEq.assign, `Meta.isDefEq.assign.outOfScopeFVar, `Meta.isDefEq.assign.occursCheck,
    `Meta.isDefEq.assign.readOnlyMVarWithBiggerLCtx]

/-! ## The refusals of `checkAssignment` -/

run_meta do
  let nat := mkConst ``Nat
  let f := mkConst ``Nat.add
  let arrow ← mkArrow nat nat
  let m ← mkFreshExprMVar nat (userName := `m)
  let mf ← mkFreshExprMVar arrow (userName := `mf)
  withLocalDeclD `x nat fun x => do
    let n ← mkFreshExprMVar nat (userName := `n)
    let nf ← mkFreshExprMVar arrow (userName := `nf)
    withLetDecl `y nat (mkNatAdd x x) fun y => do
      let k ← mkFreshExprMVar nat (userName := `k)
      let ask (what : String) (t s : Expr) (cfg : Meta.Config → Meta.Config := id) :=
        shown refusals what (withConfig cfg (isDefEq t s))
      let approx (c : Meta.Config) := { c with foApprox := true, ctxApprox := true }
      -- A variable that isn't in the metavariable's context
      ask "a variable" m x
      ask "a variable in a term" m (mkApp2 f x (mkNatLit 1))
      ask "a variable in a term, ctxApprox" m (mkApp2 f x (mkNatLit 1)) approx
      ask "under a binder" mf (mkLambda `z .default nat (mkApp2 f (mkBVar 0) x))
      ask "in a binder's type" m (mkLambda `z .default (mkApp (mkConst ``Fin) x) (mkNatLit 0))
      ask "one with a value" n y
      ask "one with a value, in a term" n (mkApp2 f y y)
      ask "beside a pattern" (mkApp mf x) (mkApp2 f x y)
      ask "beside a pattern, ctxApprox" (mkApp mf x) (mkApp2 f x y) approx
      -- The occurs check
      ask "itself" m (mkApp2 f m (mkNatLit 1))
      ask "itself, applied" mf (mkApp2 (mkConst ``Function.comp [1, 1, 1]) mf mf)
      ask "itself in a type" n (mkApp nf (mkApp2 f n x))
      ask "itself under a binder" mf (mkLambda `z .default nat (mkApp mf (mkBVar 0)))
      -- A metavariable that may be assigned, with a bigger context
      ask "one with a bigger context" m (mkApp2 f n (mkNatLit 1))
      ask "one with a bigger context, ctxApprox" m (mkApp2 f n (mkNatLit 1)) approx
      ask "one with a bigger context, applied" m (mkApp nf (mkNatLit 1))
      -- and one that may not
      let m0 ← mkFreshExprMVarAt {} {} nat (userName := `m0)
      withNewMCtxDepth do
        let m' ← mkFreshExprMVarAt (← m.mvarId!.getDecl).lctx {} nat (userName := `m')
        ask "one of an outer depth" m' (mkApp2 f n (mkNatLit 1))
        ask "one of an outer depth, whose context has a value" m' (mkApp2 f k k)
        ask "one of an outer depth, applied" m' (mkApp nf (mkNatLit 1))
        ask "one of an outer depth, with a smaller context" m' (mkApp2 f m0 m0)

/-! ## Structures' eta -/

structure Two where
  a : Nat
  b : Nat

structure Bounded where
  a : Nat
  h : a < 10

inductive Tree where
  | node (l : List Tree)

run_meta do
  let nat := mkConst ``Nat
  let two := mkConst ``Two
  withLocalDeclsDND #[(`p, two), (`q, mkConst ``Bounded), (`t, mkConst ``Tree), (`l, mkApp (mkConst ``List [0]) (mkConst ``Tree)), (`n, nat)] fun xs => do
    let #[p, q, t, l, n] := xs | unreachable!
    let ask (what : String) (t s : Expr) := shown [`Meta.isDefEq.eta.struct] what (isDefEq t s)
    let mk (a b : Expr) := mkApp2 (mkConst ``Two.mk) a b
    let a (e : Expr) := mkApp (mkConst ``Two.a) e
    let b (e : Expr) := mkApp (mkConst ``Two.b) e
    let m ← mkFreshExprMVar nat (userName := `m)
    let two' ← mkFreshExprMVar two (userName := `two)
    ask "its own fields" p (mk (a p) (b p))
    ask "the other way" (mk (a p) (b p)) p
    ask "another first" p (mk n (b p))
    ask "another second" p (mk (a p) n)
    ask "a metavariable" p (mk (a p) m)
    ask "one for all" (mk (a p) (b p)) two'
    ask "a proof" q (mkApp2 (mkConst ``Bounded.mk) (mkApp (mkConst ``Bounded.a) q) (mkApp (mkConst ``Bounded.h) q))
    let hole ← mkFreshExprMVar (mkApp4 (mkConst ``LT.lt [0]) nat (mkConst ``instLTNat) (mkApp (mkConst ``Bounded.a) q) (mkNatLit 10))
    ask "a proof with a hole" q (mkApp2 (mkConst ``Bounded.mk) (mkApp (mkConst ``Bounded.a) q) hole)
    ask "too few" (mkLambda `x .default nat p) (mkApp (mkConst ``Two.mk) n)
    ask "too few, by a variable" (← mkFreshExprMVar (← mkArrow nat two)) (mkApp (mkConst ``Two.mk) n)
    ask "no structure" t (mkApp (mkConst ``Tree.node) l)
    withLocalDeclD `f (← mkArrow nat two) fun f =>
      ask "a function" f (mkApp (mkConst ``Two.mk) n)

/-! ## The cache -/

run_meta do
  let nat := mkConst ``Nat
  withLocalDeclsDND #[(`f, ← mkArrow nat nat), (`x, nat), (`y, nat)] fun xs => do
    let #[f, x, y] := xs | unreachable!
    let ask (what : String) (t s : Expr) := shown [`Meta.isDefEq.cache] what (isDefEq t s)
    let m ← mkFreshExprMVar nat (userName := `m)
    let e (a b : Expr) := mkNatAdd (mkApp f a) (mkApp f b)
    ask "different" (e x y) (e y x)
    ask "twice the same" (mkNatAdd (e x y) (e x y)) (mkNatAdd (e y x) (e y x))
    ask "with a metavariable" (e x m) (e x y)
    ask "with one, twice" (mkNatAdd (e x m) (e m x)) (mkNatAdd (e x y) (e y x))
    ask "unfolded" (mkNatAdd (mkApp (mkConst ``Nat.succ) x) y) (mkNatAdd (mkNatAdd x (mkNatLit 1)) y)

/-! ## An argument that an instance's higher-order output determines -/

section
variable {C : Type} {valid : C → Nat → Prop} [GetElem C Nat Nat valid] (xs : C) (i j : Nat) (h : valid xs i) (h' : valid xs j)
def first (_ : valid xs j) : Nat := xs[i]
def second (_ : valid xs i) : Nat := xs[j]
def again (_ : valid xs j) : Nat := xs[id i]
end

run_meta do
  let body (n : Name) := return (← getConstInfoDefn n).value
  for (a, b) in [(``first, ``second), (``first, ``again)] do
    shown [`Meta.isDefEq] s!"{a}, {b}" (return ← withReducible (isDefEq (← body a) (← body b)))

/-! ## An assignment that `diagnostics` speaks of -/

def MyNat := Nat
def single : Nat := 1
def oneOf (n : Nat) : Nat := n - n + 1
class C (n : Nat) where
  x : Nat
class D (n : Nat) where
  x : Nat
instance one : C 1 := ⟨1⟩
def two : C 2 := ⟨2⟩
def other : C 1 := ⟨3⟩
def same : C 1 := one
def late : C single := one
def lateOther : C single := ⟨3⟩

run_meta do
  let more (o : Options) := o.setBool `diagnostics true
  let ask (what : String) (ty v : Expr) (inst := false) := do
    let m ← mkFreshExprMVar ty (userName := `m)
    if inst then m.mvarId!.markInstanceTyped
    shown [`diagnostics, `Meta.isDefEq.assign.checkTypes] what (isDefEq m v) more
  let c (n : Expr) := mkApp (mkConst ``C) n
  let lit (n : Nat) := mkRawNatLit n
  withLocalDeclsDND #[(`x, mkConst ``Nat), (`y, mkConst ``MyNat), (`c, c (mkConst ``single))] fun xs => do
    let #[x, y, l] := xs | unreachable!
    ask "a definition for its value" (mkConst ``MyNat) x
    ask "a value for its definition" (mkConst ``Nat) y
    ask "another type" (mkConst ``MyNat) (mkConst ``True)
    ask "the same type" (mkConst ``Nat) x
    ask "a class at a definition" (c (lit 1)) l
    withReducible do
      ask "a definition for its value, reducible" (mkConst ``MyNat) x
      ask "another type, reducible" (mkConst ``MyNat) (mkConst ``True)
      ask "a class at a definition, reducible" (c (lit 1)) l
      ask "a term of a definition, reducible" (c (mkApp (mkConst ``oneOf) x)) l
    ask "an instance" (c (lit 1)) (mkConst ``one) true
    ask "an instance of another type" (c (lit 1)) (mkConst ``two) true
    ask "another instance" (c (lit 1)) (mkConst ``other) true
    ask "the same by definition" (c (lit 1)) (mkConst ``same) true
    ask "one at a definition" (c (lit 1)) (mkConst ``late) true
    ask "another at a definition" (c (lit 1)) (mkConst ``lateOther) true
    ask "a variable at a definition" (c (lit 1)) l true
    ask "no instance" (mkApp (mkConst ``D) (lit 1)) l true
    ask "no instance, at a definition" (c (mkApp (mkConst ``oneOf) x)) l true

/-! ## An exception on the way -/

def hinted (n : Nat) : Nat := n + 1
def target : Nat := 2
unif_hint oneHint (n : Nat) where
  n =?= 1
  |- hinted n =?= target
attribute [irreducible] hinted target

run_meta do
  -- (a constant with a universe that it doesn't have: whoever asks for its type gets an exception)
  let bad := mkConst ``single [.zero]
  let hint (t : Expr) := isDefEq (mkApp (mkConst ``hinted) t) (mkConst ``target)
  shown [`Meta.isDefEq.hint] "a hint" (hint (mkRawNatLit 1))
  shown [`Meta.isDefEq.hint] "a hint that doesn't fit" (hint (mkRawNatLit 2))
  shown [`Meta.isDefEq.hint] "a hint that ends with an exception" (hint bad)
  withLocalDeclD `c (mkApp (mkConst ``C) bad) fun c => do
    let k ← mkFreshExprMVar (mkConst ``Nat) (userName := `k)
    let m ← mkFreshExprMVar (mkApp (mkConst ``C) k) (userName := `m)
    shown [`Meta.isDefEq.assign, `Meta.isDefEq.assign.checkTypes] "types that end with an exception" (isDefEq m c)
    shown [`Meta.isDefEq] "types that end with an exception" (isDefEq m c)
