import Lean
open Lean

/-! spec 014 FR85: Lean's kernel makes a new free variable each time it goes under a binder, so nothing
it found about the body under the last one answers for the new one. Each line is one declaration given
to the kernel alone: equations between functions of a proof `p`, one after the other. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
structure S where
  a : Nat
  b : Nat
def two (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p
/-- A structure whose field is a recursion on `p`, written in place. -/
def s3 (p : Acc R ()) : S := ⟨Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p, 0⟩
end

def probe (env : Environment) (label : String) (type value : Expr) : CoreM Unit := do
  match env.addDeclCore 200000000 10000 (.thmDecl
      { name := (`Probe).str label, levelParams := [], type, value }) none with
  | .ok _ => IO.println s!"{label}: accept"
  | .error _ => IO.println s!"{label}: reject"

run_meta do
  let env ← getEnv
  let pTy ← Meta.inferType (mkConst ``Q)
  let nat := mkConst ``Nat
  let q := mkConst ``Q
  let f3 (m : Expr) := Expr.proj ``S 0 (mkApp (mkConst ``s3) m)
  let some (.defnInfo d) := env.find? ``s3 | throwError "no s3"
  -- the recursion itself, as `s3 m` holds it
  let rec3 (m : Expr) := (d.value.bindingBody!.appFn!.appArg!).instantiate1 m
  let arrow := mkForall `p .default pTy nat
  let lam (b : Expr) := mkLambda `p .default pTy b
  let p := Expr.bvar 0
  let eqAt (ty l r : Expr) := mkApp3 (mkConst ``Eq [1]) ty l r
  let refl (ty l : Expr) := mkApp2 (mkConst ``Eq.refl [1]) ty l
  -- the equations `l = r` of `eqs` between functions, each by reflexivity, one after the other
  let seq (label : String) (eqs : List (Expr × Expr)) := do
    let rec go : List (Expr × Expr) → Expr × Expr
      | [] => (mkConst ``True, mkConst ``True.intro)
      | [(l, r)] => (eqAt arrow l r, refl arrow l)
      | (l, r) :: rest =>
        let (t, v) := go rest
        (mkApp2 (mkConst ``And) (eqAt arrow l r) t,
          mkApp4 (mkConst ``And.intro) (eqAt arrow l r) t (refl arrow l) v)
    let (t, v) := go eqs
    probe env label t v
  -- reduces `(s3 p).a` in full, under a binder
  let reduced := (lam (f3 p), lam (rec3 p))
  -- holds by comparing `s3 p` with `s3 Q`, neither unfolded
  let goal := (lam (f3 p), lam (f3 q))
  let sym := (lam (f3 q), lam (f3 p))
  seq "alone" [goal]
  seq "alone_sym" [sym]
  seq "reduced_alone" [reduced]
  seq "after_reduced" [reduced, goal]
  seq "after_reduced_sym" [reduced, sym]
  seq "before_reduced" [goal, reduced]
  seq "between" [goal, reduced, goal]
  seq "between_other_body" [goal, reduced, (lam (mkNatSucc (f3 p)), lam (mkNatSucc (f3 q)))]
  -- one side reduced in full in between, which a comparison made again meets reduced
  let closed := (lam (f3 q), lam (mkRawNatLit 2))
  let under (x : Expr × Expr) := (lam (mkNatSucc x.1.bindingBody!), lam (mkNatSucc x.2.bindingBody!))
  seq "closed_side_reduced" [goal, closed, goal]
  seq "closed_side_reduced_first" [closed, goal]
  seq "closed_side_reduced_other_body" [goal, closed, under goal]
  seq "closed_side_reduced_other_body_sym" [sym, closed, under sym]
  seq "other_body_first" [under goal, closed, goal]
  seq "two_bodies" [goal, under goal, closed, under goal]
  -- a pair found different under one binder, equal under the next
  seq "both_bodies_reduced" [(lam (rec3 p), lam (rec3 p)), reduced, under goal]
