import Lean

/-!
spec 027 FR47. Where `Meta` makes a term that its question doesn't hold, the type of `k a` for one, it makes it of the question's
parts: Lean instantiates `k`'s type, whose `0` stays the one object that it is there. An equal type or a part of it can have been met
before, with a `0` of its own, and is no answer then: `Sym` and `grind` go by a term's address, and `sym => … simp [h]` doesn't
close `f 0 = f 0` where the two sides hold two of them.
-/

open Lean Meta

set_option Elab.async false

unsafe def sameImpl (a b : Expr) : Bool := ptrEq a b
@[implemented_by sameImpl] opaque same (a b : Expr) : Bool

def nat := mkConst ``Nat
def prop := mkSort 0
def eq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
def arrow (a b : Expr) : Expr := .forallE `h a b .default

/-- `0`, another object at each call. -/
@[noinline] def aZero (n : Nat) : Expr :=
  if n > 999 then mkNatLit 1 else mkApp3 (mkConst ``OfNat.ofNat [0]) nat (.lit (.natVal 0)) (.app (mkConst ``instOfNatNat) (.lit (.natVal 0)))

/-- `e` built again, each part another object. -/
partial def again : Expr → Expr
  | .app f a => .app (again f) (again a)
  | .forallE n d b i => .forallE n (again d) (again b) i
  | .const n us => .const n (us.map id)
  | .lit (.natVal n) => .lit (.natVal n)
  | .fvar x => .fvar ⟨x.name⟩
  | e => e

/-- `∀ n, (n = z → f n = f z) → P`, and `(a = z → f a = f z) → P` -/
def typeOf (f P z : Expr) := Expr.forallE `n nat (arrow (arrow (eq (.bvar 0) z) (eq (.app f (.bvar 1)) (.app f z))) P) .default
def typeAt (a f P z : Expr) := arrow (arrow (eq a z) (eq (.app f a) (.app f z))) P
/-- Where these two have `z`. -/
def zeros (t : Expr) : Expr × Expr := (t.bindingDomain!.bindingDomain!.appArg!, t.bindingDomain!.bindingBody!.appArg!.appArg!)

/-- `before` meets terms; then `ask` asks about `k a` for a new `k`. -/
def one (what : String) (n : Nat) (before : (a f P z : Expr) → MetaM Unit) (ask : (k a : Expr) → MetaM Expr) : MetaM Unit :=
  withLocalDeclsDND #[(`a, nat), (`f, .forallE `x nat nat .default), (`P, prop)] fun xs => do
    let #[a, f, P] := xs | unreachable!
    let z := aZero n
    withLocalDeclD `k (typeOf f P z) fun k => do
      before a f P z
      let (x, y) := zeros (← ask k a)
      IO.println s!"{what}: the hypothesis's `0` {same x z} {same y z}, one object {same x y}"

def meet (e : Expr) : MetaM Unit := do discard <| isDefEq (← mkFreshExprMVar prop) e

/-- as `exact k a` does: the type of a metavariable against that of `k a` -/
def unify (k a : Expr) : MetaM Expr := do
  let (m, n, p) := (← mkFreshExprMVar prop, ← mkFreshExprMVar prop, ← mkFreshExprMVar prop)
  discard <| isDefEq (← mkFreshExprMVar (arrow (arrow m n) p)) (.app k a)
  return arrow (arrow (← instantiateMVars m) (← instantiateMVars n)) p
/-- as the elaborator does, which instantiates the type itself -/
def byHand (k a : Expr) : MetaM Expr := do
  let (m, n, p) := (← mkFreshExprMVar prop, ← mkFreshExprMVar prop, ← mkFreshExprMVar prop)
  discard <| isDefEq (arrow (arrow m n) p) (← instantiateForall (← inferType k) #[a])
  return arrow (arrow (← instantiateMVars m) (← instantiateMVars n)) p
/-- behind a `fun` that is applied -/
def reduced (k a : Expr) : MetaM Expr := do
  whnfCore (.app (.lam `x nat (← instantiateForall (← inferType k) #[.bvar 0]) .default) a)

run_meta do
  let mut i := 0
  for (nm, ask) in [("inferType (k a)", fun k a => inferType (.app k a)), ("?g := k a", unify), ("the type instantiated", byHand),
      ("whnfCore", reduced)] do
    i := i + 10
    one s!"{nm}, nothing before" i (fun _ _ _ _ => pure ()) ask
    one s!"{nm}, an equal type before" (i + 1) (fun a f P z => meet (again (typeAt a f P z))) ask
    one s!"{nm}, `f a = f 0` before" (i + 2) (fun a f _ z => meet (again (eq (.app f a) (.app f z)))) ask
    one s!"{nm}, `a = 0` before" (i + 3) (fun a _ _ z => meet (again (eq a z))) ask
    one s!"{nm}, `f 0` before" (i + 4) (fun _ f _ z => meet (again (eq (.app f z) (.app f z)))) ask
    one s!"{nm}, asked before for an equal `k`" (i + 5) (fun a f P z => withLocalDeclD `k (again (typeOf f P z)) fun k => do
      discard <| ask k a) ask

/-! A closed term that the engine made itself, before anybody had an object of it: `simp` turns `G (60 + 40)` into `G 100`. -/

axiom G : Nat → Prop

/-- the number `n`, another object at each call -/
@[noinline] def aNumber (n i : Nat) : Expr :=
  if i > 999 then nat else mkApp3 (mkConst ``OfNat.ofNat [0]) nat (.lit (.natVal n)) (.app (mkConst ``instOfNatNat) (.lit (.natVal n)))
def plus (a b : Expr) := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat (mkApp2 (mkConst ``instHAdd [0]) nat (mkConst ``instAddNat)) a b

run_meta do
  for n in [100, 101, 102] do
    let times := n - 100
    for i in [0:times] do
      let e := .app (mkConst ``G) (plus (aNumber 60 (n + i)) (aNumber (n - 60) i))
      let r := (← simp e (← Simp.Context.mkDefault) (simprocs := #[← Simp.getSimprocs])).1.expr
      unless r == .app (mkConst ``G) (aNumber n 0) do IO.println s!"simp gave {← ppExpr r}"
    let z := aNumber n 7
    let t ← withLocalDeclD `k (.forallE `x nat (.app (mkConst ``G) (.bvar 0)) .default) fun k => inferType (.app k z)
    let u ← whnfCore (.app (.lam `x nat (.app (mkConst ``G) (.bvar 0)) .default) z)
    IO.println s!"{times} times made before: the number of the question in inferType {same t.appArg! z}, in whnfCore {same u.appArg! z}"

/-! And one of which no part was ever met as two objects: `inferType` makes the `Sort 11` of `N → Sort 11` itself. -/

axiom N : Type
def level : Nat → Level
  | 0 => .zero
  | n + 1 => .succ (level n)
@[noinline] def aSort (n i : Nat) : Expr :=
  if i > 99 then .bvar 0 else .sort (level n)

run_meta do
  let n := mkConst ``N
  for (times, u) in [(0, 10), (1, 20), (2, 30)] do
    for _ in [0:times] do
      let r ← inferType (.lam `x n (aSort u 1) .default)
      unless r == .forallE `x n (aSort (u + 1) 2) .default do IO.println s!"inferType gave {← ppExpr r}"
    let z := aSort (u + 1) 3
    let t ← whnfCore (.app (.lam `y (aSort (u + 2) 4) (.forallE `x n (.bvar 1) .default) .default) z)
    let v ← withLocalDeclD `k (.forallE `y (aSort (u + 2) 5) (.forallE `x n (.bvar 1) .default) .default) fun k => inferType (.app k z)
    IO.println s!"{times} times made before: the `Sort` of the question in whnfCore {same t.bindingBody! z}, in inferType {same v.bindingBody! z}"
