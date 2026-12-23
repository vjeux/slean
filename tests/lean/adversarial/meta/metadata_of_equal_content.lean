import Lean
/-!
Adversarial meta test (spec 040 FR92, spec 014 FR46): Lean's `simp`, `isDefEq` and type class resolution find
again what they found for a term by `Expr.eqv`, which looks past the names of binders and takes two metadata maps
of one content for one. The maps here come from two sides: a definition's, as the environment holds it, and one
built by hand. For slean they were two: `simp` rewrote the second term anew, so that a `simproc` was called again,
and the result had the second term's names. Each line is a result with its binders, or a call of the `simproc`.
-/
open Lean Meta

axiom on : (Nat → Nat) → Nat → Nat
axiom two : Nat → Nat → Nat
/-- `on (fun x => two (no_index (Nat.succ x)) 3) 0`: metadata in a loaded constant. -/
noncomputable def viaDef : Nat := on (fun x => two (no_index (Nat.succ x)) 3) 0
noncomputable abbrev viaAbbrev : Nat := on (fun x => two (no_index (Nat.succ x)) 3) 0
class K (p : Nat) where
  size : Nat
instance : K (on (fun y => two (no_index (Nat.succ y)) 3) 0) := ⟨1⟩

/-- `e` with the names of its binders and its metadata. -/
partial def raw : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar _ => "fvar"
  | .mvar _ => "?"
  | .sort _ => "Sort"
  | .const c _ => c.getString!
  | .lit (.natVal n) => s!"{n}"
  | .lit (.strVal n) => s!"{n}"
  | .app f a => s!"({raw f} {raw a})"
  | .lam x t b _ => s!"(λ {x} {raw t}, {raw b})"
  | .forallE x t b _ => s!"(∀ {x} {raw t}, {raw b})"
  | .letE x _ v b k => s!"({if k then "have" else "let"} {x} := {raw v}; {raw b})"
  | .mdata m b => s!"[{m} {raw b}]"
  | .proj _ i b => s!"{raw b}.{i}"

/-- `goal` simplified by the definition `d`, with every call of a `simproc` for `on _ _` and `two _ _`. -/
def simplify (goal : Expr) (d : Name) (dsimp : Bool) : MetaM Unit := do
  -- (for the names drawn before this is compiled: which of two equal programs stock Lean v4.33.1 makes of it
  -- follows from those, spec 001 DEC-9)
  let _drawn : Nat := 0
  let calls ← IO.mkRef (#[] : Array String)
  let thms ← ({} : SimpTheorems).addDeclToUnfold d
  let ctx ← Simp.mkContext { zeta := false, failIfUnchanged := false } (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let count (e : Expr) : Simp.SimpM Unit := do
    if e.isAppOfArity ``on 2 || e.isAppOfArity ``two 2 then calls.modify (·.push (raw e))
  let methods : Simp.Methods := {
    pre := fun e => do count e; Simp.preDefault #[] e
    post := Simp.postDefault #[]
    dpre := fun e => do count e; return .continue
    dpost := fun e => do Simp.dpostDefault #[] e }
  let result ← if dsimp then pure (← Simp.dsimpMain goal ctx {} methods).1
    else pure (← Simp.main goal ctx {} methods).1.expr
  IO.println s!"{if dsimp then "dsimp" else "simp"}: {raw result}"
  for c in ← calls.get do IO.println s!"  {c}"

run_meta do
  let nat := mkConst ``Nat
  let noindex := KVMap.empty.insert `noindex (.ofBool true)
  -- The value's last argument is the environment's object, so that only the metadata is another.
  let zero := (← getConstInfo ``viaDef).value!.appArg!
  let byHand (x : Name) :=
    let body := mkApp2 (mkConst ``two) (.mdata noindex (mkApp (mkConst ``Nat.succ) (.bvar 0))) (mkRawNatLit 3)
    mkApp2 (mkConst ``on) (.lam x nat body .default) zero
  let pair (a b : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat a b
  for d in [``viaDef, ``viaAbbrev] do
    for dsimp in [false, true] do
      simplify (pair (mkConst d) (byHand `z)) d dsimp
      simplify (pair (byHand `z) (mkConst d)) d dsimp
  for d in [``viaDef, ``viaAbbrev] do
    let r ← withReducible <| isDefEq (mkApp2 (mkConst ``two) (mkConst d) (byHand `z))
      (mkApp2 (mkConst ``two) (byHand `w) (mkConst d))
    let i ← synthInstance? (mkApp (mkConst ``K) (mkConst d))
    IO.println s!"{r} {i.map raw}"
