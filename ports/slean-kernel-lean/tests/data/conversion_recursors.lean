import Lean
open Lean
set_option linter.defProp false

/-! spec 014 FR83: definitional equality on a recursor whose major premise is a proof that reduces on
one side and is a variable on the other: which of the two forms are compared before they unfold is
Lean's kernel's. Each line is one declaration given to the kernel alone. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
/-- The same proof as a definition, for its constructor term: a recursor takes a proof as it
stands since v4.37, so only a constructor written out still reduces there. -/
def Qd : Acc R () := Acc.intro () (fun _ h => False.elim h)
def g1 (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
def g2 (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
abbrev ga (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
structure S where
  a : Nat
  b : Nat
def s1 (p : Acc R ()) : S := Acc.rec (motive := fun _ _ => S) (fun _ _ _ => ⟨0, 0⟩) p
def s2 (p : Acc R ()) : S := Acc.rec (motive := fun _ _ => S) (fun _ _ _ => ⟨0, 0⟩) p
abbrev sa (p : Acc R ()) : S := Acc.rec (motive := fun _ _ => S) (fun _ _ _ => ⟨0, 0⟩) p
end


def probe (env : Environment) (label : String) (type value : Expr) : CoreM Unit := do
  let decl : Declaration := .thmDecl
    { name := (`Probe).str label, levelParams := [], type, value }
  match env.addDeclCore 200000000 10000 decl none with
  | .ok _ => IO.println s!"{label}: accept"
  | .error _ => IO.println s!"{label}: reject"

run_meta do
  let env0 ← getEnv
  let pTy ← Meta.inferType (mkConst ``Q)
  let nat := mkConst ``Nat
  let eq (l r : Expr) : Expr × Expr :=
    (mkForall `p .default pTy (mkApp3 (mkConst ``Eq [1]) nat l r),
     mkLambda `p .default pTy (mkApp2 (mkConst ``Eq.refl [1]) nat l))
  let p := Expr.bvar 0
  let q := mkConst ``Q
  let recOf (n : Name) (m : Expr) : CoreM Expr := do
    return ((← getConstInfo n).value!).beta #[m]
  let some g1v := (← getConstInfo ``g1).value? | throwError "g1"
  let goDecl : Declaration := .defnDecl
    { name := `go, levelParams := [], type := (← getConstInfo ``g1).type, value := g1v,
      hints := .opaque, safety := .safe }
  let env ← match env0.addDeclCore 200000000 10000 goDecl none with
    | .ok e => pure e
    | .error e => throwError "go: {e.toMessageData {}}"
  let run (label : String) (l r : Expr) := do
    let (t, v) := eq l r
    probe env label t v
  let app (n : Name) (m : Expr) := mkApp (mkConst n) m
  let fst (e : Expr) := Expr.proj ``S 0 e
  -- controls
  run "control_same_term" (app ``g1 p) (app ``g1 p)
  run "control_false" (app ``g1 q) (mkNatLit 1)
  run "control_reduces" (app ``g1 q) (mkNatLit 0)
  -- a recursor on a proof variable against the same recursor on a proof that reduces
  run "same_regular_def" (app ``g1 p) (app ``g1 q)
  run "two_regular_defs" (app ``g1 p) (app ``g2 q)
  run "two_regular_defs_sym" (app ``g2 q) (app ``g1 p)
  run "same_abbrev" (app ``ga p) (app ``ga q)
  run "same_opaque_hints" (app `go p) (app `go q)
  -- the same with the constructor written out, which reduces in every version: since v4.37 a
  -- recursor takes a proof as it stands, so `Q` above is stuck on both sides and tells nothing
  let c := (← getConstInfo ``Qd).value!
  run "same_regular_ctor" (app ``g1 p) (app ``g1 c)
  run "same_opaque_ctor" (app `go p) (app `go c)
  run "same_abbrev_ctor" (app ``ga p) (app ``ga c)
  run "direct_ctor" (← recOf ``g1 p) (← recOf ``g1 c)
  run "direct_recursors" (← recOf ``g1 p) (← recOf ``g1 q)
  run "direct_recursors_sym" (← recOf ``g1 q) (← recOf ``g1 p)
  run "def_against_recursor" (app ``g1 p) (← recOf ``g1 q)
  run "abbrev_against_def" (app ``ga p) (app ``g1 q)
  -- the same under a projection
  run "proj_same_def" (fst (app ``s1 p)) (fst (app ``s1 q))
  run "proj_two_defs" (fst (app ``s1 p)) (fst (app ``s2 q))
  run "proj_same_abbrev" (fst (app ``sa p)) (fst (app ``sa q))
  run "proj_direct" (fst (← recOf ``s1 p)) (fst (← recOf ``s1 q))
  -- the same as an argument of a stuck head
  run "under_succ_two_defs" (mkApp (mkConst ``Nat.succ) (app ``g1 p))
    (mkApp (mkConst ``Nat.succ) (app ``g2 q))
