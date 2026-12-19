import Lean.Elab.Tactic
/-!
spec 001 FR3, spec 023 FR54: E-matching a universe-polymorphic ground pattern argument runs
`isDefEq` under `withoutModifyingMCtx`, which puts back both the metavariable context and
`Meta.Cache`. The port put back only the metavariable context: what `isDefEq` cached there was
found later where Lean computes it again, so `grind` took 21 fewer fresh names than the reference
here, and ISTA-PLV/Coinductive's `ITree/InterpM.lean` wrote a different `.olean.private`. This
file counts the fresh names of such a `grind` call.
-/

open Lean Elab Tactic in
elab "count_grind " t:tactic : tactic => do
  let i0 := (← getNGen).idx
  evalTactic t
  let i1 := (← getNGen).idx
  logInfo m!"fresh names: {i1 - i0}"

class MonadIter (m : Type u → Type u) where
  iter : {α β : Type u} → (f : α → m (α ⊕ β)) → (init : α) → m β

class LawfulMonadIter (m : Type u → Type u) [Monad m] [MonadIter m] : Prop where
  iter_eq : ∀ {α β : Type u} (f : α → m (α ⊕ β)) (init : α),
    MonadIter.iter f init =
      f init >>= fun
        | .inl a => MonadIter.iter f a
        | .inr b => return b

section State
variable {σ : Type u} {m : Type u → Type u} [Monad m] [MonadIter m]

instance : MonadIter (StateT σ m) where
  iter f a s :=
    MonadIter.iter (init := (a, s)) <| fun (a, s) =>
      (fun (ba, s) => ba.map (·, s) (·, s)) <$> (f a).run s

@[simp, grind =] theorem StateT.run_iter' {f : α → StateT σ m (α ⊕ β)} :
    StateT.run (MonadIter.iter (m := StateT σ m) f a) s
    = MonadIter.iter (fun (a, s) => (fun (ba, s) => ba.map (·, s) (·, s)) <$> (f a).run s) (a, s) := by
  rfl

example [LawfulMonad m] [LawfulMonadIter m] (f : α → StateT σ m (α ⊕ β)) (a : α) :
    MonadIter.iter f a = f a >>= fun
        | .inl a => MonadIter.iter f a
        | .inr b => return b := by
  count_grind grind [LawfulMonadIter.iter_eq, bind_assoc, =_ bind_pure_comp]

end State
