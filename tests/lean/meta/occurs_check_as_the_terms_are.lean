import Lean
/-!
spec 027 FR61: whether a metavariable occurs in a term is asked of the terms as they are. `occursCheck` goes into the value
of each assigned metavariable, and into the pending one of a delayed assignment even where that isn't known; an argument
that a `fun` drops counts, and so does the type of its binder. slean instantiated the term first: `?f a` with
`?f := fun (_ : ?α) => Nat` lost `?α`, and `?d 3` hid what is in a pending metavariable that isn't known yet. The theorem
at the end is from a proof of the collection Left to Solve (`perf-kernel`), which slean refused.
-/
open Lean Meta

opaque I : Type → Type
opaque G : {α : Type} → I α → Type
opaque T : Type → Nat → Type → Type
def nat := Lean.mkConst ``Nat
def type := mkSort 1

/-- `e` as it is, `:=` after an assigned metavariable. -/
def shown (names : List (MVarId × String)) (e : Expr) : MetaM String := do
  let e ← Meta.transform e (pre := fun
    | .mvar id => return .done (.const (.mkSimple s!"{(names.lookup id).getD "?new"}{if ← id.isAssigned then ":=" else ""}") [])
    | .fvar _ => return .done (.const `x [])
    | _ => return .continue)
  return toString e

/-- `?α =?= G ?i` with `?i : I s`: Lean looks for `?α` in the types of the value's metavariables, which aren't
instantiated. Then `?i =?= ?j` with `?j : I ?α`, where the types are compared. -/
def ask (what : String) (part : Expr → List (MVarId × String) → MetaM (Expr × List (MVarId × String))) : MetaM Unit := do
  for q in [0, 1, 2, 3] do
    let α ← mkFreshExprMVar type
    let (s, names) ← part α [(α.mvarId!, "?α")]
    let i ← mkFreshExprMVar (mkApp (mkConst ``I) s)
    let j ← mkFreshExprMVar (mkApp (mkConst ``I) α)
    let names := (i.mvarId!, "?i") :: (j.mvarId!, "?j") :: names
    let (t, u) := match q with
      | 0 => (α, mkApp2 (mkConst ``G) s i)
      | 1 => (mkApp2 (mkConst ``G) s i, α)
      | 2 => (α, s)
      | _ => (j, i)
    let r ← try pure s!"{← isDefEq t u}" catch ex => pure s!"throws {(← ex.toMessageData.toString).takeWhile (· != '\n')}"
    let vs ← names.filterMapM fun (id, n) => do
      let some v ← getExprMVarAssignment? id | return none
      return some s!"{n} := {← shown names v}"
    logInfo m!"{what}, {q}: {r}; {vs}"

run_meta do
  ask "nothing hidden" fun _ ms => return (nat, ms)
  ask "as it is" fun α ms => return (mkApp3 (mkConst ``T) α (mkRawNatLit 1) nat, ms)
  ask "through values" fun α ms => do
    let a ← mkFreshExprMVar type
    let b ← mkFreshExprMVar type
    a.mvarId!.assign b
    b.mvarId!.assign (mkApp3 (mkConst ``T) α (mkRawNatLit 1) nat)
    return (a, (a.mvarId!, "?a") :: (b.mvarId!, "?b") :: ms)
  ask "the type of a binder" fun α ms => do
    let f ← mkFreshExprMVar (Expr.forallE `x α type .default)
    f.mvarId!.assign (.lam `x α nat .default)
    let a ← mkFreshExprMVar α
    return (mkApp f a, (f.mvarId!, "?f") :: (a.mvarId!, "?a") :: ms)
  ask "an argument that is dropped" fun α ms => do
    let f ← mkFreshExprMVar (← mkArrow type type)
    f.mvarId!.assign (.lam `x type nat .default)
    return (mkApp f α, (f.mvarId!, "?f") :: ms)
  ask "an argument of a redex" fun α ms => return (mkApp (.lam `x type nat .default) α, ms)
  ask "the value of a let" fun α ms => return (.letE `x type α nat false, ms)
  for (known, late) in [(false, false), (false, true), (true, false), (true, true)] do
    ask s!"a delayed assignment, known {known}, late {late}" fun α ms => do
      -- `?d 3`, `?d` delayed until `?p`, which has `x` in its context
      let k ← mkFreshExprMVar type
      let (e, p) ← withLocalDeclD `x nat fun x => do
        let p ← mkFreshExprSyntheticOpaqueMVar type
        let v := mkApp3 (mkConst ``T) α x (if known then nat else k)
        unless late do p.mvarId!.assign v
        let e ← mkLambdaFVars #[x] p
        if late then p.mvarId!.assign v
        return (e.beta #[mkRawNatLit 3], p)
      let d := if let .mvar d := e.getAppFn then [(d, "?d")] else []
      return (e, d ++ (p.mvarId!, "?p") :: (k.mvarId!, "?k") :: ms)
  ask "a metavariable nobody declared" fun _ ms => return (mkApp3 (mkConst ``T) (.mvar ⟨`nobody⟩) (mkRawNatLit 1) nat, (⟨`nobody⟩, "?nobody") :: ms)

/-! `apply` with a term whose argument types aren't known yet: `?α := Idl ?S` waits until the goal has said that `α` is
`Spec S`. -/
universe u
class Semi (α : Type u) where
  one : α
structure Idl (R : Type u) [Semi R] where
  has : R → Prop
instance {R : Type u} [Semi R] : LE (Idl R) := ⟨fun I J => ∀ x, I.has x → J.has x⟩
def Idl.comap {R S : Type u} [Semi R] [Semi S] (f : R → S) (K : Idl S) : Idl R := ⟨fun x => K.has (f x)⟩
theorem Idl.comap_mono {R S : Type u} [Semi R] [Semi S] {f : R → S} {K L : Idl S} (h : K ≤ L) :
    K.comap f ≤ L.comap f := fun x hx => h (f x) hx
structure Spec (R : Type u) [Semi R] where
  asIdl : Idl R
instance {R : Type u} [Semi R] : LE (Spec R) := ⟨fun p q => p.asIdl ≤ q.asIdl⟩
def Spec.comap {R S : Type u} [Semi R] [Semi S] (f : R → S) (p : Spec S) : Spec R := ⟨p.asIdl.comap f⟩
def Mono {α β : Type u} [LE α] [LE β] (f : α → β) : Prop := ∀ ⦃a b⦄, a ≤ b → f a ≤ f b
def Mono' {α β : Type u} [LE α] [LE β] (f : α → β) : Prop := ∀ a b, a ≤ b → f a ≤ f b
theorem Mono.all {α β : Type u} [LE α] [LE β] {f : α → β} (h : Mono f) : Mono' f := fun _ _ g => h g
theorem t {R S : Type u} [Semi R] [Semi S] (g : R → S) : Mono' (Spec.comap g) := by
  apply Mono.all (fun _ _ h => Idl.comap_mono h)
#print axioms t
