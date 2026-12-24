import Lean
open Lean Meta
/-! spec 023 FR83: how many names of the generator a query takes and how many keys it leaves in Meta's cache, for types
under binders, with and without metavariables, the first time and again. (Meta keeps no type of a term with
metavariables, so it opens its telescopes each time.) Only the questions where slean takes as many as stock Lean. -/
class C (α : Type) where
  x : α
instance : C Nat := ⟨0⟩
instance [C α] [C β] : C (α × β) := ⟨(C.x, C.x)⟩
instance (α β : Type) [C β] : C (α → β) := ⟨fun _ => C.x⟩
class D (α : Type) (n : Nat) where
instance : D α 0 := {}
instance [D α n] : D α (n + 1) := {}
class O (α : Type) (β : outParam Type) where
instance : O Nat Bool := {}
instance [O α β] : O (List α) (List β) := {}
abbrev O' (α β : Type) := O α β
class F (F : Type u) (α : outParam (Type v)) (β : outParam (Type w)) where
structure H (α β : Type u) where
  f : α → β
instance {α β : Type u} : F (H α β) α β := {}
/-- Asked once, so that Meta's cache has it. -/
def first (x : MetaM (Option Expr)) : MetaM Unit := discard <| observing? x
def names (what : String) (x : MetaM (Option Expr)) : MetaM Unit := do
  let n ← getNGen
  let k := (← get).cache.synthInstance.raw.toList.length
  let r ← try (do let r ← x; pure m!"{r}") catch ex => pure ex.toMessageData
  let n' ← getNGen
  logInfo m!"{what}: {r}: {n'.idx - n.idx} names, {(← get).cache.synthInstance.raw.toList.length - k} keys"
run_meta do
  let nat := mkConst ``Nat
  let c (t : Expr) := mkApp (mkConst ``C) t
  let two := mkApp2 (mkConst ``Prod [0, 0]) nat nat
  let ty ← mkArrow nat (c nat)
  names "plain" (synthInstance? (c nat))
  names "plain again" (synthInstance? (c nat))
  names "under one" (synthInstance? ty)
  names "under one again" (synthInstance? ty)
  names "under two" (synthInstance? (← mkArrow nat ty))
  names "under one, two" (synthInstance? (← mkArrow nat (c two)))
  first (synthInstance? (.forallE `n nat (mkApp2 (mkConst ``D) nat (mkApp (mkConst ``Nat.succ) (.bvar 0))) .default))
  names "used and found" (synthInstance? (.forallE `n nat (mkApp2 (mkConst ``D) nat (mkRawNatLit 0)) .default))
  names "type" (synthInstance? (.forallE `n (mkSort 1) (mkApp2 (mkConst ``D) (.bvar 0) (mkRawNatLit 1)) .default))
  first (synthInstance? (.forallE `n (mkSort 1) (mkApp2 (mkConst ``O) (mkApp (mkConst ``List [0]) nat) (.bvar 0)) .default))
  names "output found" (synthInstance? (.forallE `n (mkSort 1) (mkApp2 (mkConst ``O) nat (mkConst ``Bool)) .default))
  withLocalDeclD `α (mkSort 1) fun α => withLocalDecl `i .instImplicit (c α) fun _ => do
    names "local" (synthInstance? (c α))
    names "local under one" (synthInstance? (← mkArrow nat (c α)))
    names "local under its own" (synthInstance? (.forallE `β (mkSort 1) (.forallE `j (c (.bvar 0)) (c (mkApp2 (mkConst ``Prod [0, 0]) (.bvar 1) α)) .instImplicit) .default))
    let m ← mkFreshExprMVar (mkSort 1)
    names "open" (synthInstance? (← mkArrow nat (c m)))
    let l ← mkFreshLevelMVar
    first (synthInstance? (← mkArrow nat (mkApp (mkConst ``Inhabited [l]) (mkSort l))))
  let ι ← mkFreshExprMVar (mkSort 1)
  first (synthInstance? (← mkArrow ι (c nat)))
  names "unknown domain again" (synthInstance? (← mkArrow ι (c nat)))
  first (synthInstance? (← mkArrow ι (← mkArrow nat (c two))))
  first (synthInstance? (← mkArrow ι (mkApp2 (mkConst ``O) nat (mkConst ``Bool))))
  names "unknown domain, output again" (synthInstance? (← mkArrow ι (mkApp2 (mkConst ``O) nat (mkConst ``Bool))))
  first (synthInstance? (← mkArrow ι (← mkArrow ι (mkApp2 (mkConst ``O) nat (mkConst ``Bool)))))
  names "unknown domain, another output" (synthInstance? (← mkArrow ι (mkApp2 (mkConst ``O) nat nat)))
  names "unknown domain, abbreviation" (synthInstance? (← mkArrow ι (← mkArrow ι (mkApp2 (mkConst ``O') nat (mkConst ``Bool)))))
  names "outParam" (synthInstance? (mkApp (mkConst ``outParam [2]) (← mkArrow ι (← mkArrow ι (mkApp2 (mkConst ``O') nat (mkConst ``Bool))))))
  let u ← mkFreshLevelMVar
  first (synthInstance? (.forallE `X (mkSort (.succ u)) (.forallE `Y (mkSort (.succ u)) (mkApp3 (mkConst ``F [u, u, u]) (mkApp2 (mkConst ``H [u]) (.bvar 1) (.bvar 0)) (.bvar 1) (.bvar 0)) .default) .default))
  names "unknown universe again" (synthInstance? (.forallE `X (mkSort (.succ u)) (.forallE `Y (mkSort (.succ u)) (mkApp3 (mkConst ``F [u, u, u]) (mkApp2 (mkConst ``H [u]) (.bvar 1) (.bvar 0)) (.bvar 1) (.bvar 0)) .default) .default))
  names "let" (synthInstance? (.letE `x nat (mkRawNatLit 0) (c nat) false))
  names "let under" (synthInstance? (.forallE `n nat (.letE `x nat (mkRawNatLit 0) (c nat) false) .default))
  names "function type" (synthInstance? (c (← mkArrow nat nat)))
