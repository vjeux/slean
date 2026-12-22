import Lean
/-! spec 023 FR108: a variable of a binder that Meta goes under has a name of Meta's own name generator
where the file's code or a message sees it, so that it is no other variable, whatever name that has. -/
open Lean Meta

opaque f : Nat → Nat → Nat

def see (what : String) (e : Expr) : SimpM Unit := do
  let ids := (collectFVars {} e).fvarIds.map (·.name)
  let known ← ids.mapM fun n => return (← getLCtx).contains ⟨n⟩
  let prefixes := ids.map (·.getPrefix)
  let distinct := ids.toList.eraseDups.length == ids.size
  logInfo m!"{what} {e}: {prefixes}, known {known}, distinct {distinct}"

dsimproc_decl seen (f _ _) := fun e => do see "dsimproc" e; return .continue
simproc_decl seenS (f _ _) := fun e => do see "simproc" e; return .continue

example (g : (Nat → Nat → Nat) → Prop) (h : g fun a b => f b a) : g fun x y => f (id y) x := by
  dsimp only [seen, id]
  exact h
example (g : (Nat → Nat → Nat) → Prop) (h : g fun a b => f b a) : g fun x y => f (id y) x := by
  simp only [seen, seenS, id]
  exact h
example (g : (Nat → Nat) → Prop) (h : g fun a => f a a) :
    g fun x => (let y := id x; f y x) := by
  dsimp (config := { zeta := false }) only [seen, id]
  exact h
example (p : Nat → Prop) (h : ∀ x, p (f x x)) : ∀ x, p (f (id x) x) := by
  simp only [seen, seenS, id]
  exact h

/-! A variable the program names itself, as slean once named its own. -/

run_meta do
  for n in [`_slean, `_simp_local] do
    for i in [0, 1, 2] do
      let id : FVarId := ⟨.num n i⟩
      let lctx := (← getLCtx).mkLocalDecl id `mine (mkConst ``Nat)
      withLCtx lctx (← getLocalInstances) do
        let e := .lam `x (mkConst ``Nat) (mkApp2 (mkConst ``f) (.fvar id) (.bvar 0)) .default
        let keys := (← Simp.getSimprocDeclKeys? ``seen).get!
        let s := ({} : Simp.Simprocs).addCore keys ``seen true (.inr seen)
        let (r, _) ← dsimp e (← Simp.mkContext) #[s]
        logInfo m!"{r}: {r.bindingBody!.appFn!.appArg! == .fvar id}"
        try discard <| inferType (mkApp (.lam `y (mkConst ``Nat) (mkApp (.bvar 0) (.fvar id)) .default) (.fvar id))
        catch e => logInfo e.toMessageData
        try check (.lam `y (mkConst ``Nat) (mkApp (.bvar 0) (.fvar id)) .default)
        catch e => logInfo e.toMessageData
