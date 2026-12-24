import Lean
open Lean Meta
/-! spec 027 FR68: congruence theorems of functions with holes in them, which get their values afterwards. Until then a cast is a
metavariable whose assignment waits, and what depends on that argument names it: with the values each theorem has to be one for
the kernel. -/
set_option Elab.async false
set_option pp.proofs true
set_option maxHeartbeats 1000000

axiom one (α : Type) (P : α → Prop) (x : α) (h : P x) (w : h = h) : Nat
axiom chain (α : Type) (P : α → Prop) (x : α) (h : P x) (w : h = h) (v : w = w) (u : v = v ∧ w = w) : Nat
axiom pair (α : Type) (R : α → α → Prop) (x y : α) (h : R x y) (k : R y x) (w : h = h ∧ k = k) (z : (w = w) = (w = w)) : Nat
axiom inst (α : Type) (P : α → Prop) (x : α) [i : Decidable (P x)] (h : decide (P x) = true) (w : h = h) : Nat
axiom insts (α : Type) (P : α → Prop) (x : α) [i : Decidable (P x)] [j : Decidable (@decide _ i = true)] (h : @decide _ j = true)
  (w : h = h) (v : w = w) : Nat
axiom subs (α : Type) (P : α → Prop) (s : Subtype P) (h : P s.1) (w : h = s.2) (t : { x : { y // P y } // x = ⟨s.1, h⟩ }) : Nat

/-- What a hole gets. -/
def values : List Expr :=
  let nat := mkConst ``Nat
  let refl := .lam `n nat (mkApp3 (mkConst ``Eq [1]) nat (.bvar 0) (.bvar 0)) .default
  [nat, refl, .lam `n nat (.lam `m nat (mkApp3 (mkConst ``Eq [1]) nat (.bvar 0) (.bvar 0)) .default) .default, mkNatLit 7,
    mkApp4 (mkConst ``Subtype.mk [1]) nat refl (mkNatLit 7) (mkApp2 (mkConst ``rfl [1]) nat (mkNatLit 7))]

/-- The metavariables of `e` get the first value that has their type. -/
partial def fill (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let some m := e.findMVar? fun _ => true | return e
  for v in values do
    if ← isDefEq (.mvar m) v then return ← fill e
  throwError "no value for {Expr.mvar m} : {← m.getType}"

/-- `type`, proved by `proof`, for the kernel. -/
def told (n : Name) (type proof : Expr) : MetaM Unit := do
  try addDecl (.thmDecl { name := n, levelParams := [], type, value := proof }) catch ex => logInfo m!"{n}: {ex.toMessageData}"

run_meta do
  let mut k := 0
  for f in [``one, ``chain, ``pair, ``inst, ``insts, ``subs] do
    for holes in [1, 2, 3] do
      let (hs, _, _) ← forallMetaTelescope (← getConstInfo f).type
      let e := mkAppN (mkConst f) (hs.extract 0 holes)
      k := k + 1
      let some t ← mkCongrSimp? e | logInfo m!"{f}, {holes} holes: none"
      let before := m!"{repr t.argKinds}\n{t.type}"
      let type ← fill t.type
      let proof ← fill t.proof
      logInfo m!"{f}, {holes} holes: {before}\n{type}\n{proof}"
      told (.num `theorem k) type proof
      let t ← mkHCongr e
      told (.num `hcongr k) (← fill t.type) (← fill t.proof)

/-! What a theorem leads to while its holes are open: each metavariable that it names, by the order in which they're met, what the
assignment of one that stands for a cast waits for, and the local contexts of both. -/
abbrev Met := StateT (Array MVarId) MetaM

/-- `e` with the metavariables' numbers. -/
def numbered (e : Expr) : Met Expr :=
  Core.transform e (pre := fun e => do
    let .mvar m := e | return .continue
    let met ← get
    let i := met.idxOf m
    if i == met.size then set (met.push m)
    return .done (mkConst (.mkSimple s!"m{i}")))

def said (m : MVarId) (e : Expr) : Met String := do
  let e ← numbered e
  return toString (← (m.withContext (ppExpr e) : MetaM Format))

def context (m : MVarId) : MetaM String := do
  let names := (← m.getDecl).lctx.foldl (init := #[]) fun names d => names.push d.userName.eraseMacroScopes
  let kind := match (← m.getDecl).kind with | .natural => "natural" | .synthetic => "synthetic" | .syntheticOpaque => "opaque"
  return s!"{kind} in {names} with {(← m.getDecl).localInstances.size} instances"

run_meta do
  for f in [``one, ``chain, ``pair, ``inst, ``insts, ``subs] do
    for holes in [1, 2, 3] do
      let (hs, _, _) ← forallMetaTelescope (← getConstInfo f).type
      let some t ← mkCongrSimp? (mkAppN (mkConst f) (hs.extract 0 holes)) | throwError "none"
      let all : Met Unit := do
        discard <| numbered t.type
        discard <| numbered t.proof
        let mut i := 0
        while i < (← get).size do
          let m := (← get)[i]!
          let ty ← said m (← (m.getType : MetaM Expr))
          let mut line := s!"  m{i}, {← context m} : {ty}"
          if let some d ← getDelayedMVarAssignment? m then
            let p := d.mvarIdPending
            line := line ++ s!"\n    waits with {d.fvars.size} variables for one {← context p} : {← said p (← (p.getType : MetaM Expr))}"
            if let some v ← getExprMVarAssignment? p then line := line ++ s!"\n    := {← said p v}"
          else if let some v ← getExprMVarAssignment? m then
            line := line ++ s!"\n    := {← said m v}"
          IO.println line
          i := i + 1
      IO.println s!"{f}, {holes} holes"
      discard <| all.run #[]

/-! `simp` with a function that is a variable and has a hole in its type, and an equation of one of its arguments. -/
run_meta do
  let mut k := 0
  for f in [``one, ``chain, ``pair, ``inst, ``insts, ``subs] do
    let hole ← mkFreshExprMVar (mkSort 1)
    let type ← instantiateForall (← getConstInfo f).type #[hole]
    let r ← withLocalDeclD `f type fun f => forallTelescope type fun xs _ => do
      let (x, before) := (xs[1]!, xs[:2])
      withLocalDeclD `y (← inferType x) fun y => do
        withLocalDeclD `e (← mkEq x y) fun eq => do
          let lhs ← mkEq (mkAppN f xs) (mkNatLit 3)
          let thms ← ({} : SimpTheorems).add (.fvar eq.fvarId!) #[] eq
          let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
          let (r, _) ← simp lhs ctx
          let vars := #[f] ++ before.toArray ++ #[y, eq] ++ xs[2:].toArray
          return (← mkForallFVars vars (← mkEq lhs r.expr), ← mkLambdaFVars vars (← r.getProof))
    hole.mvarId!.assign (mkConst ``Nat)
    let (type, proof) := (← instantiateMVars r.1, ← instantiateMVars r.2)
    k := k + 1
    logInfo m!"{type}\n{proof}"
    told (.num `simp k) type proof
