import Lean
open Lean

/-! spec 014 FR86: Lean's kernel infers an argument's whole type before it compares it with its
function's domain, so what the argument's body reduced decides that comparison. Each line is one
declaration given to the kernel alone. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
structure S where
  a : Nat
  b : Nat
/-- A structure whose field is a recursion on `p`, written in place. -/
def s3 (p : Acc R ()) : S := ⟨Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p, 0⟩
axiom P : Nat → Prop
axiom f : ∀ (A B : Prop), (A → B) → True
axiom g : ∀ (A : Prop), (Nat → A) → True
axiom mk : ∀ n, P n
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
  let p (i : Nat) := Expr.bvar i
  let pp (n : Expr) := mkApp (mkConst ``P) n
  let tr := mkConst ``True
  let eqAt (l r : Expr) := mkApp3 (mkConst ``Eq [1]) nat l r
  let refl (l : Expr) := mkApp2 (mkConst ``Eq.refl [1]) nat l
  -- the proof `v`, checked after the closed `(s3 Q).a` has been reduced in full
  let reducing (v : Expr) :=
    mkApp (mkLambda `h .default (eqAt (f3 q) (mkRawNatLit 2)) (v.liftLooseBVars 0 1)) (refl (f3 q))
  let thm (label : String) (v : Expr) :=
    probe env label (mkForall `p .default pTy tr) (mkLambda `p .default pTy v)
  -- `f A B (fun (h : A') => body)`, `A = P (s3 p).a`, `A' = P (s3 Q).a`
  let app (dom arg cod body : Expr) := mkApp3 (mkConst ``f) dom cod (mkLambda `h .default arg body)
  let tt := mkConst ``True.intro
  thm "domain" (app (pp (f3 (p 0))) (pp (f3 q)) tr tt)
  thm "domain_sym" (app (pp (f3 q)) (pp (f3 (p 0))) tr tt)
  thm "domain_after_the_body_reduced" (app (pp (f3 (p 0))) (pp (f3 q)) tr (reducing tt))
  thm "domain_after_the_body_reduced_sym" (app (pp (f3 q)) (pp (f3 (p 0))) tr (reducing tt))
  -- the codomain: `g (P (s3 p).a) (fun _ => mk (s3 Q).a)`
  let gapp (cod body : Expr) := mkApp2 (mkConst ``g) cod (mkLambda `n .default nat body)
  let mk (n : Expr) := mkApp (mkConst ``mk) n
  thm "codomain" (gapp (pp (f3 (p 0))) (mk (f3 q)))
  thm "codomain_after_the_body_reduced" (gapp (pp (f3 (p 0))) (reducing (mk (f3 q))))
  thm "codomain_open_side" (gapp (pp (f3 q)) (mk (f3 (p 1))))
  thm "codomain_open_side_reduced" (gapp (pp (f3 q)) (reducing (mk (f3 (p 1)))))
