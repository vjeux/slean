import Lean
open Lean Meta
/-! spec 027 FR68: the congruence theorems of functions whose arguments' types name others: a proof or an instance is cast
along the equations of those (`mkCast`, by `subst`), also where variables that depend on one of its sides stand between them
in the local context. Printed whole, with their proofs, which the kernel checks. -/

axiom two (p : Prop) [inst : Decidable p] (b : Bool) [inst2 : Decidable (decide p = b)]
  (h : if decide p = b then True else True) : Nat
axiom three (p : Prop) [i1 : Decidable p] [i2 : Decidable (decide p = true)] [i3 : Decidable (@decide _ i2 = true)]
  (h : @ite Prop _ i3 (decide p = true) True ∨ True) : Nat
/-- A type that names a proof. -/
axiom proofs (n : Nat) (h : n = n) (k : h = h → n < 3) (v : Fin n) (hv : v.val < n ∧ n = n) : Fin n
axiom vector (n m : Nat) (h : n = m) (v : Vector Nat n) (hv : v.size = m) (w : v.toArray.size = n) : Prop
axiom dep (α : Type) [d : DecidableEq α] (a b : α) (h : if a = b then a = a else True) (g : (x : α) → x = a → Nat) : Nat
axiom sub (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] (h : (if p then q else p) → (if p ∧ q then True else q)) : Nat

set_option pp.explicit true
set_option pp.proofs true
set_option maxHeartbeats 1000000

def said (t : CongrTheorem) : MessageData := m!"{repr t.argKinds}\n{t.type}\n{t.proof}"

run_meta do
  for n in [``two, ``three, ``proofs, ``vector, ``dep, ``sub, ``dite, ``ite, ``Fin.mk, ``Subtype.mk, ``List.get] do
    let some c := (← getEnv).find? n | continue
    let f := mkConst n (c.levelParams.map mkLevelParam)
    for implicit in [true, false] do
      let some t ← mkCongrSimp? f implicit | logInfo m!"{n}: none"; continue
      logInfo m!"{n}: {said t}"
      check t.proof
      unless ← isDefEq (← inferType t.proof) t.type do throwError "another type"
    let t ← mkHCongr f
    logInfo m!"{n}: {said t}"
    check t.proof

/-! The function is a variable, or has metavariables in it, which get their values later: until then a cast is a metavariable
too, whose assignment waits. -/
run_meta do
  let ty := (← getConstInfo ``two).type
  withLocalDeclD `two ty fun f => do
    let some t ← mkCongrSimp? f | throwError "none"
    logInfo m!"{said t}"
  let p ← mkFreshExprMVar (mkSort 0) (userName := `p)
  let i ← mkFreshExprMVar (mkApp (mkConst ``Decidable) p) (userName := `i)
  let some two ← mkCongrSimp? (mkApp2 (mkConst ``two) p i) | throwError "none"
  let some ite ← mkCongrSimp? (mkApp (mkConst ``ite [1]) p) | throwError "none"
  let some proofs ← mkCongrSimp? (mkConst ``proofs) | throwError "none"
  for t in [two, ite, proofs] do logInfo m!"{said t}"
  p.mvarId!.assign (mkConst ``True)
  i.mvarId!.assign (mkConst ``instDecidableTrue)
  for t in [two, ite] do
    logInfo m!"{said { t with type := ← instantiateMVars t.type, proof := ← instantiateMVars t.proof }}"

/-! What's no function, and a number of arguments that no type has. -/
run_meta do
  let e := mkConst ``Nat.zero
  let text (k : MetaM (Option CongrTheorem)) : MetaM String :=
    try return match ← k with | some t => s!"{t.type}" | none => "none" catch ex => ex.toMessageData.toString
  for f in [e, mkApp e e, mkSort 0, .bvar 0, .fvar ⟨`x⟩, .mvar ⟨`m⟩, mkConst `none.such, .proj ``Prod 5 e,
      .lam `x (mkConst ``Nat) (.bvar 0) .implicit, .mdata {} (mkConst ``two)] do
    IO.println (← text (mkCongrSimp? f))
    IO.println (← text (some <$> mkHCongr f))
  for n in [2, 2 ^ 32, 2 ^ 64 - 1, 2 ^ 64, 10 ^ 30] do
    IO.println (← text (some <$> mkHCongrWithArity (mkConst ``Nat.succ) n))

/-! What the caller says of the function isn't true, or isn't what these functions make. -/
run_meta do
  let f := mkConst ``two
  let info ← getFunInfo f
  let ks ← getCongrSimpKinds f info
  let text (ks : Array CongrArgKind) (info : FunInfo) : MetaM String := do
    return match ← mkCongrSimpCore? f info ks with | some t => s!"{repr t.argKinds} {t.type}" | none => "none"
  IO.println (← text ks info)
  IO.println (← text (ks.push .eq) info)
  IO.println (← text ks.pop info)
  IO.println (← text (ks.set! 0 .fixed) info)
  IO.println (← text (ks.map fun _ => .eq) info)
  IO.println (← text (ks.map fun _ => .fixed) info)
  IO.println (← text (ks.map fun _ => .cast) info)
  for k in [CongrArgKind.heq, .fixedNoParam] do
    IO.println (← text (ks.set! 2 k) info)
  let far := { info with paramInfo := info.paramInfo.map fun p => { p with backDeps := p.backDeps.push 50 } }
  IO.println (← text ks far)
  IO.println (repr (← getCongrSimpKinds f far))
  IO.println (← text ks { info with paramInfo := info.paramInfo.pop })
  IO.println (repr (← getCongrSimpKinds f { info with paramInfo := info.paramInfo.pop, resultDeps := #[2, 2 ^ 70] }))

/-! The macro scopes a call takes: one for each equation of two instances. -/
run_meta do
  for n in [``two, ``three, ``proofs, ``vector, ``dep, ``sub, ``ite, ``List.map, ``Fin.mk] do
    let some c := (← getEnv).find? n | continue
    let f := mkConst n (c.levelParams.map mkLevelParam)
    let mut taken := #[]
    for k in [discard <| mkCongrSimp? f, discard <| mkCongrSimp? f, discard <| mkHCongr f] do
      let before := (← getThe Core.State).nextMacroScope
      k
      taken := taken.push ((← getThe Core.State).nextMacroScope - before)
    IO.println s!"{n}: {taken}"
