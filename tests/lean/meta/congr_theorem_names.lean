import Lean
open Lean Meta
/-! spec 027 FR68: how many names the makers of congruence theorems take from the generator: the goals of each `subst`, which nobody
sees, among them, and the binders that `inferType` opens for a motive, each time for one that Lean doesn't keep. A program sees
these numbers in the names after them, and what goes by such a name's hash changes with them. -/
set_option Elab.async false

def count (what : String) (k : MetaM α) : MetaM Unit := do
  let before := (← getNGen).idx
  let ok ← try discard k; pure "" catch _ => pure " (throws)"
  IO.println s!"{what}: {(← getNGen).idx - before}{ok}"

axiom e0 : Nat → Nat
axiom e2 : Nat → Nat → Nat
axiom c1 (n : Nat) (h : n = n) : Nat
axiom c2 (n m : Nat) (h : n = m) : Nat
axiom c11 (n : Nat) (h : n = n) (k : h = h) : Nat
axiom c22 (n m : Nat) (h : n = m) (k : h = h) : Nat
axiom i1 (p : Prop) [Decidable p] : Nat
axiom i2 (p : Prop) [Decidable p] (h : decide p = true) : Nat
axiom i3 (p : Prop) [Decidable p] (b : Bool) [Decidable (decide p = b)] (h : decide (decide p = b) = true) : Nat
axiom fx (n : Nat) (v : Fin n) : Fin n

/-! Each twice, as Lean keeps some of the types that it worked out; once with the universes as they're declared, once with
metavariables for them. -/
run_meta do
  for n in [``e0, ``e2, ``c1, ``c2, ``c11, ``c22, ``i1, ``i2, ``i3, ``fx, ``ite, ``dite, ``List.get, ``HAdd.hAdd, ``Fin.mk] do
    let some c := (← getEnv).find? n | continue
    for (how, f) in [("", mkConst n (c.levelParams.map mkLevelParam)), (", open universes", ← mkConstWithFreshMVarLevels n)] do
      for again in ["", ", again"] do
        count s!"mkCongrSimp? {n}{how}{again}" (mkCongrSimp? f)
        count s!"mkHCongr {n}{how}{again}" (mkHCongr f)

/-! In a call of `simp`. -/
run_meta withLocalDeclsDND #[(`a, mkConst ``Nat), (`b, mkConst ``Nat), (`p, mkSort 0), (`q, mkSort 0)] fun xs => do
  let (ab, pq) := (← mkEq xs[0]! xs[1]!, ← mkEq xs[2]! xs[3]!)
  withLocalDeclsDND #[(`h, ab), (`k, pq)] fun hs => do
    let mut thms : SimpTheorems := {}
    for h in hs do thms ← thms.add (.fvar h.fvarId!) #[] h
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let refl ← mkEqRefl xs[0]!
    let inst ← mkFreshExprMVar (mkApp (mkConst ``Decidable) xs[2]!)
    for (what, e) in [("e0", mkApp (mkConst ``e0) xs[0]!), ("c1", mkApp2 (mkConst ``c1) xs[0]! refl),
        ("c11", mkApp3 (mkConst ``c11) xs[0]! refl (← mkEqRefl refl)), ("i1", mkApp2 (mkConst ``i1) xs[2]! inst)] do
      for again in ["", ", again"] do
        count s!"simp {what}{again}" (simp e ctx)
