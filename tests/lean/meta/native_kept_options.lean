import Lean

/-!
spec 027 FR43: Meta's caches keep an answer whatever happens to the options that decided it, or to a
custom `canUnfold?` predicate. Every question after every other in one Meta state that starts empty,
each under one of the settings, for the question's own term and for a part of the other's: where the
second's answer is not the one it has alone, it is the one the first left. The output is reference
Lean's.
-/

open Lean Meta

def F : Nat → Type
  | 0 => Nat
  | n + 1 => Nat → F n
axiom h : F 1
class R (α : Type) where
  rel : α → α → Prop
instance instRNat : R Nat := ⟨fun a b => a = b⟩
@[reducible] def same (α : Sort u) : Sort u := α
@[reducible] def sameNat (n : Nat) : Nat := n
@[irreducible] def Fun : Type := Nat → Bool
axiom g : Fun

/-- The settings: each option that decides a reduction, and two predicates. -/
def settings : List (String × (∀ {α}, MetaM α → MetaM α)) :=
  let opt (f : Options → Options) : ∀ {α}, MetaM α → MetaM α := withOptions f
  [("default", id), ("no smart unfolding", opt (·.set `smartUnfolding false)),
   ("no class fields", opt (·.set `backward.whnf.reducibleClassField false)),
   ("exponents to 8", opt (·.set `exponentiation.threshold 8)),
   ("F and Fun unfold", withCanUnfoldPred fun _ i => return i.name == ``F || i.name == ``Fun),
   ("nothing unfolds", withCanUnfoldPred fun _ _ => return false)]

def questions (t : Expr) : List (String × MetaM MessageData) :=
  let nat := mkConst ``Nat
  let at0 (f : Expr) := mkApp f (mkNatLit 0)
  let fn (e : Expr) := mkLambda `x .default nat e
  let rel := mkApp4 (mkConst ``R.rel) nat (mkConst ``instRNat) (mkNatLit 2) (mkNatLit 2)
  let pow := mkApp2 (mkConst ``Nat.pow) (mkNatLit 2) (mkNatLit 9)
  let type (e : Expr) := do return m!"{← inferType e}"
  let red (e : Expr) := withReducible do return m!"{← whnf e}"
  [("type of h 0", type (at0 (mkConst ``h))), ("type of fun x => h 0", type (fn (at0 (mkConst ``h)))),
   ("type of (fun x => h 0) 0", type (at0 (fn (at0 (mkConst ``h))))),
   ("type of g 0", type (at0 (mkConst ``g))), ("type of fun x => g 0", type (fn (at0 (mkConst ``g)))),
   ("F 1", do return m!"{← whnf (at0 (fn (mkApp (mkConst ``F) (mkNatLit 1))))}"),
   ("R.rel", red rel), ("same R.rel", red (mkApp (mkConst ``same [1]) rel)),
   ("2 ^ 9", red pow), ("sameNat (2 ^ 9)", red (mkApp (mkConst ``sameNat) pow)),
   ("type of ?m := h 0", do
     let m ← mkFreshExprMVar none
     return m!"{← isDefEq m (at0 (mkConst ``h))}, {← instantiateMVars (← inferType m)}"),
   ("arguments of t", do return m!"{(← getFunInfo t).getArity}, {(← getFunInfoNArgs t 1).getArity}")]

run_meta do
  withLocalDeclD `t (mkApp (mkConst ``F) (mkNatLit 1)) fun t => do
    let qs := questions t
    let ask (first : MetaM Unit) (set : ∀ {α}, MetaM α → MetaM α) (q : MetaM MessageData) : MetaM String := do
      let s ← saveState
      resetCache
      first
      let r ← try set q catch ex => pure m!"throws {ex.toMessageData}"
      let r ← (← addMessageContext r).toString
      s.restore
      return r
    let mut alone := #[]
    for (what, q) in qs do
      let rs ← settings.toArray.mapM fun (_, set) => ask (pure ()) set q
      alone := alone.push rs
      let mut out := m!"{what}:"
      for ((s, _), r) in settings.zip rs.toList do out := out ++ m!"\n  {s}: {r}"
      logInfo out
    for (s₁, set₁) in settings do
      for ((s₂, set₂), i) in settings.zipIdx do
        if s₁ == s₂ then continue
        let mut out := m!"{s₂}, after {s₁}:"
        for ((what₂, q₂), rs) in qs.toArray.zip alone do
          let mut by₁ : Array (String × String) := #[]
          for (what₁, q₁) in qs do
            let r ← ask (discard <| observing? (set₁ q₁)) set₂ q₂
            unless r == rs[i]! do by₁ := by₁.push (what₁, r)
          unless by₁.isEmpty do
            let same := by₁.all (·.2 == by₁[0]!.2)
            out := out ++ m!"\n  {what₂}, after {by₁.map (·.1)}: {if same then by₁[0]!.2 else toString (by₁.map (·.2))}"
        logInfo out
