import Lean
/-!
spec 027 FR74: while `reduceMatcher?` reduces a `match`, the variables of its alternatives are in the local context, and those whose types are classes are local instances. A reduction can look for one: `K` asks whether two terms are equal,
and a unification hint has an instance argument. So a `match` reduces by an instance that an alternative of its own gives, or an alternative of a `match` around it.
-/
open Lean Meta

class C (n : Nat) where
  x : Nat

def f (n : Nat) : Nat := n
unif_hint (n : Nat) [C n] where ⊢ f n =?= n
attribute [irreducible] f

-- each of them goes by `h : a = f a`: `K` needs `f a =?= a`, which the hint alone gives. (None of an instance is compiled: slean works one out where it's needed, spec 023 FR127.)
/-- No alternative is an instance. -/
@[reducible] def plain (a b : Nat) (h : a = b) (x : Nat) : Nat := match b, h with | _, rfl => x
/-- One for every number. -/
@[reducible] noncomputable def each (a b : Nat) (h : a = b) (x : (k : Nat) → C k) : C a := match a, b, h with | k, _, rfl => x k
/-- One for this number alone: `x`. (`y`'s type is no class.) -/
@[reducible] noncomputable def this (a b : Nat) (h : a = b) (x : C a) : C a := match b, h with | _, rfl => x
/-- The type says by its value alone that it's a class. -/
def Hidden (n : Nat) := C n
@[reducible] noncomputable def hidden (a b : Nat) (h : a = b) (x : (k : Nat) → Hidden k) : Hidden a := match a, b, h with | k, _, rfl => x k
/-- Of the two `match`es the inner one goes by `h`, and the outer one's alternatives are the instances. -/
@[reducible] noncomputable def outer (a b : Nat) (h : a = b) (x y : (k : Nat) → C k) : C a :=
  match (match b, h with | _, rfl => 0 : Nat) with | 0 => x a | _ => y a
/-- And here only one that's no instance is around it. -/
@[reducible] def outerPlain (a b : Nat) (h : a = b) (x y : Nat) : Nat :=
  match (match b, h with | _, rfl => 0 : Nat) with | 0 => x | _ => y

def names (x : MetaM α) : MetaM (α × Nat) := do
  let first := (← getNGen).idx
  let r ← x
  return (r, (← getNGen).idx - first)

def asked (e : Expr) : MetaM MessageData := do
  let (r, n) ← names (reduceMatcher? e)
  let r := match r with
    | .reduced e => m!"reduced {e}"
    | .stuck e => m!"stuck {e.getAppFn}"
    | .notMatcher => m!"no matcher"
    | .partialApp => m!"partial"
  return m!"{r} ({n} names)"

/-- `g` of `n`, `f n`, a proof that they're the same, and variables. `k` gets its value. -/
def value (g : Name) (k : Expr → MetaM Unit) : MetaM Unit :=
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let fn := mkApp (mkConst ``f) n
    withLocalDeclD `h (← mkEq n fn) fun h => do
      let g := mkAppN (mkConst g) #[n, fn, h]
      forallTelescope (← inferType g) fun xs _ => do
        let some e ← withTransparency .all (delta? (mkAppN g xs)) | throwError "no value"
        -- (none of `xs` is an instance here)
        withLCtx (← getLCtx) #[] do k e.headBeta

run_meta
  for g in [``plain, ``each, ``this, ``hidden, ``outer, ``outerPlain] do
    value g fun e => do
      for t in [TransparencyMode.reducible, .instances, .default, .all] do
        withTransparency t do
          let mut m := m!"{g} {repr t}: {← asked e}; again {← asked e}"
          for (what, w) in [("whnfCore", fun e => whnfCore e), ("whnf", whnf)] do
            let (r, n) ← names (w e)
            m := m ++ m!"\n  {what}: {r == e} {r.getAppFn} ({n} names)"
          let (b, n) ← names (isDefEq e (← whnf e))
          logInfo (m ++ m!"\n  isDefEq: {b} ({n} names)")

-- with the steps of it shown
run_meta
  for g in [``plain, ``each, ``this, ``outer] do
    value g fun e => do
      for (what, act) in [("reduceMatcher?", discard <| reduceMatcher? e), ("whnfCore", discard <| whnfCore e)] do
        resetTraceState
        withOptions (fun o => ((o.setBool `trace.Meta.isDefEq true).setBool `trace.Meta.synthInstance true).setBool `trace.Meta.isDefEq.hint true) act
        let ts := (← getTraces).toArray
        resetTraceState
        logInfo m!"{g}, {what}: {ts.size} steps"
        for t in ts do logInfo t.msg
