import Lean
/-!
spec 027 FR41: the types of a `∀`, a `fun`, a `let`, a `have` and a projection, and `typeFormerTypeLevel`, worked out on Lean's
own objects: what each is, to the last binder's name, how many names it takes, which objects of the question's own it holds, and
what `Meta`'s cache of types has after it.
-/
open Lean Meta
set_option linter.all false

structure Pair (α : Type u) (β : α → Type v) where
  first : α
  second : β first
  both : α × β first := (first, second)
class Named (α : Type u) where
  text : outParam String
  of : α → String
structure Wide where
  a : Nat
  b : optParam Nat 3
  c : Fin a → Fin b
  d : ∀ i, (c i).val < b
def Arrows (n : Nat) : Type := match n with
  | 0 => Nat
  | n + 1 => Nat → Arrows n
def Family : Nat → Type 1 | 0 => Type | n + 1 => Nat → Family n
@[irreducible] def Hidden : Type 1 := Nat → Type
inductive Two | a | b
inductive Indexed : Nat → Type | mk : (n : Nat) → Indexed n

/-- Everything that `e` says. -/
partial def text (e : Expr) : String := match e with
  | .bvar i => s!"#{i}"
  | .fvar x => s!"fvar"
  | .mvar _ => "?"
  | .sort u => s!"Sort {u}"
  | .const c us => if us.isEmpty then toString c else s!"{c}.{us}"
  | .app f a => s!"({text f} {text a})"
  | .lam n t b i => s!"(fun {n}{repr i} : {text t} => {text b})"
  | .forallE n t b i => s!"(∀ {n}{repr i} : {text t}, {text b})"
  | .letE n t v b d => s!"({if d then "have" else "let"} {n} : {text t} := {text v}; {text b})"
  | .lit (.natVal n) => toString n
  | .lit (.strVal s) => s!"{repr s}"
  | .mdata _ b => s!"[{text b}]"
  | .proj c i b => s!"{text b}.{c}.{i}"

unsafe def sharesU (e t : Expr) : Nat := Id.run do
  let mut own : Std.HashSet USize := {}
  let mut todo := [e]
  while true do
    let x :: rest := todo | break
    todo := rest
    if own.contains (ptrAddrUnsafe x) then continue
    own := own.insert (ptrAddrUnsafe x)
    todo := parts x ++ todo
  let mut seen : Std.HashSet USize := {}
  let mut n := 0
  todo := [t]
  while true do
    let x :: rest := todo | break
    todo := rest
    if seen.contains (ptrAddrUnsafe x) then continue
    seen := seen.insert (ptrAddrUnsafe x)
    if own.contains (ptrAddrUnsafe x) then n := n + 1
    else todo := parts x ++ todo
  return n
where
  parts : Expr → List Expr
    | .app f a => [f, a]
    | .lam _ t b _ | .forallE _ t b _ => [t, b]
    | .letE _ t v b _ => [t, v, b]
    | .mdata _ b | .proj _ _ b => [b]
    | _ => []
/-- How many of the question's objects the answer has. -/
@[implemented_by sharesU] opaque shares (e t : Expr) : Nat

def told {α : Type} (k : MetaM α) (say : α → MetaM String) : MetaM String := do
  let before := (← getNGen).idx
  let made ← getMCtx
  let r ← try say (← k) catch ex => pure s!"throws {(← ex.toMessageData.toString).replace "\n" " "}"
  let after ← getMCtx
  let now := (← getNGen).idx
  return s!"{r} ({now - before} names, ?m +{after.mvarCounter - made.mvarCounter}, ?u +{after.lmvarCounter - made.lmvarCounter})"

/-- The types that the cache holds. (It's a map alone, one that can be asked for its entries or, since `BudgetedCache`, not.) -/
unsafe def keptU : MetaM (List (ExprConfigCacheKey × Expr)) := do
  let cache : PersistentHashMap ExprConfigCacheKey Expr := unsafeCast (← get).cache.inferType
  return cache.toList
@[implemented_by keptU] opaque keptTypes : MetaM (List (ExprConfigCacheKey × Expr))

/-- The type of `e` and what's asked of it, with empty caches and once more, then how many types are kept. -/
def about (what : String) (e : Expr) : MetaM Unit := do
  IO.println what
  modifyThe Meta.State fun s => { s with cache := {} }
  for _ in [0:2] do
    IO.println s!"  {← told (inferType e) fun t => do return s!"{text t}, {shares e t} shared"}"
  -- (A constant's type takes no name to work out, and slean may know it from before the cache was emptied.)
  let kept := (← keptTypes).filter (!·.1.expr.isConst) |>.map fun (k, t) => text k.expr ++ " ↦ " ++ text t
  for k in kept.toArray.qsort (· < ·) do IO.println s!"    kept {k}"
  modifyThe Meta.State fun s => { s with cache := {} }
  IO.println s!"  former {← told (typeFormerTypeLevel e) fun u => return toString u}, kept {(← keptTypes).length} types, {(← get).cache.whnf.toList.length} normal forms"
  IO.println s!"  level {← told (getLevel e) fun u => return toString u}; type {← told (isType e) fun b => return toString b}; prop {
    ← told (isProp e) fun b => return toString b}; proof {← told (isProof e) fun b => return toString b}"

run_meta
  let nat := mkConst ``Nat
  let zero := mkRawNatLit 0
  let fin (n : Expr) := mkApp (mkConst ``Fin) n
  let v (i : Nat) := Expr.bvar i
  let u := Level.param `u
  let w := Level.param `w
  let all (n : Name) (t b : Expr) (i := BinderInfo.default) := Expr.forallE n t b i
  let lam (n : Name) (t b : Expr) (i := BinderInfo.default) := Expr.lam n t b i
  -- a ∀
  about "∀, no dependency" (all `x nat nat)
  about "∀ into Prop" (all `α (.sort u) (all `x (v 0) (mkConst ``True)))
  about "∀ over universes" (all `α (.sort u) (all `β (.sort w) (all `f (all `a (v 1) (v 1)) (v 2))))
  about "∀ with an instance" (all `α (.sort 1) (all `inst (mkApp (mkConst ``Named [0]) (v 0)) (all `x (v 1) (v 2)) .instImplicit))
  about "∀ with a let between" (all `x nat (.letE `y nat (v 0) (all `z (fin (v 0)) (fin (v 1))) false))
  about "∀ whose domain is a redex" (all `x (.app (lam `t (.sort 1) (v 0)) nat) (fin (v 0)))
  about "∀ of what is no type" (all `x nat (v 0))
  about "∀ over what is no type" (all `x zero nat)
  about "∀ with metadata" (all `x (.mdata {} nat) (.mdata {} (fin (v 0))))
  -- a fun
  about "fun" (lam `x nat (v 0))
  about "fun, dependent" (lam `α (.sort u) (lam `x (v 0) (v 0) .implicit) .strictImplicit)
  about "fun, whose type's binder is a redex" (lam `x (.app (lam `t (.sort 1) (v 0)) nat) (v 0))
  about "fun over an instance" (lam `α (.sort 1) (lam `inst (mkApp (mkConst ``Named [0]) (v 0)) (lam `x (v 1) (v 0)) .instImplicit))
  about "fun of an application" (lam `n nat (mkApp2 (mkConst ``Nat.add) (v 0) (v 0)))
  about "fun of a proof" (lam `p (.sort 0) (lam `h (v 0) (v 0)))
  -- let and have
  for nd in [false, true] do
    about s!"let, unused ({nd})" (.letE `x nat zero zero nd)
    about s!"let, used in the type ({nd})" (.letE `x nat zero (lam `i (fin (v 0)) (v 0)) nd)
    about s!"let, two, one used ({nd})" (.letE `x nat zero (.letE `y nat (v 0) (lam `i (fin (v 0)) (v 0)) nd) nd)
    about s!"let of a type ({nd})" (.letE `t (.sort 1) nat (.letE `y (v 0) zero (v 0) nd) nd)
    about s!"let under a fun ({nd})" (lam `n nat (.letE `m nat (v 0) (lam `i (fin (v 0)) (v 0)) nd))
    about s!"let, applied ({nd})" (.app (.letE `t (.sort 1) nat (lam `y (v 0) (v 0)) nd) zero)
  -- a projection
  let family := lam `n nat (fin (mkApp (mkConst ``Nat.succ) (v 0)))
  withLocalDeclD `p (mkApp2 (mkConst ``Pair [0, 0]) nat family) fun p => do
    for i in [0, 1, 2, 3] do about s!"p.{i}" (.proj ``Pair i p)
    about "p.1 of another structure's name" (.proj ``Wide 1 p)
    about "p.0.0" (.proj ``Pair 0 (.proj ``Pair 0 p))
    about "p.2.1" (.proj ``Prod 1 (.proj ``Pair 2 p))
    about "a fun over p.1" (lam `x (← inferType (.proj ``Pair 1 p)) (.proj ``Pair 1 p))
  withLocalDeclD `w (mkConst ``Wide) fun w => do
    for i in [0, 1, 2, 3, 4] do about s!"w.{i}" (.proj ``Wide i w)
    about "w.2 applied" (.app (.proj ``Wide 2 w) zero)
  withLocalDeclD `n (mkApp (mkConst ``Named [0]) nat) fun n => do
    for i in [0, 1] do about s!"n.{i}" (.proj ``Named i n)
  withLocalDeclD `t (mkConst ``Two) fun t => about "of a type with two constructors" (.proj ``Two 0 t)
  withLocalDeclD `i (mkApp (mkConst ``Indexed) zero) fun i => about "of a type with an index" (.proj ``Indexed 0 i)
  about "of a function" (.proj ``Pair 0 (mkConst ``Nat.succ))
  about "of a structure as it stands" (.proj ``Prod 0 (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat zero zero))
  -- what has to be reduced first
  for n in [0, 1, 3] do
    let n := mkRawNatLit n
    about s!"Arrows" (mkApp (mkConst ``Arrows) n)
    about s!"Family" (mkApp (mkConst ``Family) n)
    about s!"∀ into Family" (all `x nat (mkApp (mkConst ``Family) n))
    about s!"∀ into Family, dependent" (all `x nat (all `y (fin (v 0)) (mkApp (mkConst ``Family) (.lit (.natVal 1)))))
  about "Hidden" (mkConst ``Hidden)
  withLocalDeclD `f (mkApp (mkConst ``Arrows) (mkRawNatLit 2)) fun f => do
    about "applied, its type a definition" (mkApp2 f zero zero)
    about "applied too often" (mkApp3 f zero zero zero)
    about "a fun of it" (lam `x nat (mkApp2 f (v 0) (v 0)))
  -- with metavariables
  about "∀ into a metavariable" (all `x nat (← mkFreshExprMVar (some (.sort 1))))
  let t ← mkFreshExprMVar none
  about "∀ into a term of unknown type" (all `x nat t)
  about "the same, its type known by now" (all `x nat t)
  about "∀ into an opaque one's" (all `x nat (← mkFreshExprMVar (← mkFreshExprMVar none .syntheticOpaque)))
  about "fun of a metavariable" (lam `x nat (← mkFreshExprMVar nat))
  let m ← mkFreshExprMVar (some (.sort 1))
  about "fun over one, before" (lam `x m (v 0))
  discard (isDefEq m nat)
  about "fun over one, assigned" (lam `x m (v 0))
  let s ← mkFreshLevelMVar
  about "∀ over an unknown universe" (all `α (.sort s) (v 0))
  withLocalDeclD `n nat fun n => do
    let hole ← mkFreshExprMVar nat
    let g ← mkFreshExprMVar (some nat)
    g.mvarId!.withContext do about "fun with a hole that knows the variables" (lam `x (fin hole) (v 0))
    about "a let with a hole" (.letE `x nat hole (lam `i (fin (v 0)) n) false)

/-! With the type wrong inside of the binders: the exception's context has them. -/
run_meta
  let nat := mkConst ``Nat
  let bad (k : MetaM Unit) := do
    try k catch ex => IO.println s!"{← ex.toMessageData.toString}"
  bad do discard <| inferType (.lam `x nat (.app (.bvar 0) (.bvar 0)) .default)
  bad do discard <| inferType (.forallE `x nat (.forallE `y nat (.app (.bvar 1) (.bvar 0)) .default) .default)
  bad do discard <| inferType (.letE `x nat (mkRawNatLit 1) (.proj ``Prod 0 (.bvar 0)) false)
  bad do discard <| inferType (.lam `x nat (.const ``Nat [1]) .default)
  bad do discard <| inferType (.lam `x nat (.const `nothing []) .default)
  bad do discard <| typeFormerTypeLevel (.forallE `x nat (.app (.const `nothing []) (.bvar 0)) .default)
