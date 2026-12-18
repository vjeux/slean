import Lean

/-!
spec 020 FR10: native type class resolution files and finds a pending instance's answer in Meta's
cache under the key Lean's `synthPending` uses, whose local instances are the metavariable's
(`withLCtx mvarDecl.lctx mvarDecl.localInstances`), not the question's. `?a : Bar α` is made
before `h : Bar α` enters the context: resolving it pending fails, under the key without `h`.
`?b : Bar α`, made under `h`, resolves pending to `h` (a search, taking the generator's names),
not to the failure resolving `?a` filed.
-/

open Lean Meta

class Bar (α : Type) where
  val : Nat

/-- `n` wrapped in `id`s, deep enough for the native engine to answer the question. -/
def deep (n : Lean.Expr) : Lean.Expr :=
  (List.range 8).foldl (fun e _ => Lean.mkApp2 (Lean.mkConst ``id [Lean.Level.one]) (Lean.mkConst ``Nat) e) n

#eval show MetaM Unit from do
  withLocalDeclD `α (mkSort Level.one) fun α => do
    let barα := mkApp (mkConst ``Bar) α
    let a ← mkFreshExprMVar barα
    withLocalDeclD `h barα fun _ => do
      let ra ← isDefEq (deep (mkApp2 (mkConst ``Bar.val) α a)) (deep (mkNatLit 5))
      let b ← mkFreshExprMVar barα
      let before ← mkFreshId
      let rb ← isDefEq (deep (mkApp2 (mkConst ``Bar.val) α b)) (deep (mkNatLit 5))
      let after ← mkFreshId
      let taken := match before, after with
        | .num _ x, .num _ y => y - x - 1
        | _, _ => 0
      IO.println s!"isDefEq ?a: {ra}, isDefEq ?b: {rb}, names taken: {taken}"
