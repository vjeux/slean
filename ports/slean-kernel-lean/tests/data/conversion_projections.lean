import Lean
open Lean
set_option linter.defProp false

/-! spec 014 FR83: definitional equality on projections (Lean's `cheap_proj` compares two structures
before it unfolds either), and what a comparison proved before answers under `eagerReduce`. Each line
is one declaration given to the kernel alone. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
def Qd : Acc R () := Acc.intro () (fun _ h => False.elim h)
def g1 (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
structure S where
  a : Nat
  b : Nat
def s1 (p : Acc R ()) : S := Acc.rec (motive := fun _ _ => S) (fun _ _ _ => ⟨0, 0⟩) p
def f1 (p : Acc R ()) : Nat := (s1 p).a
def f2 (p : Acc R ()) : Nat := (s1 p).a
abbrev fa (p : Acc R ()) : Nat := (s1 p).a
structure F where
  fn : Nat → Nat
def h1 (p : Acc R ()) : F := Acc.rec (motive := fun _ _ => F) (fun _ _ _ => ⟨fun n => n⟩) p
structure Outer where
  inner : S
def o1 (p : Acc R ()) : Outer := Acc.rec (motive := fun _ _ => Outer) (fun _ _ _ => ⟨⟨0, 0⟩⟩) p
def pair : Nat × Nat := (3, 4)
def ofPair (_ : Nat) : Nat := pair.1
end

def probe (env : Environment) (label : String) (type value : Expr) : CoreM Unit := do
  let decl : Declaration := .thmDecl
    { name := (`Probe).str label, levelParams := [], type, value }
  match env.addDeclCore 200000000 10000 decl none with
  | .ok _ => IO.println s!"{label}: accept"
  | .error _ => IO.println s!"{label}: reject"

run_meta do
  let env ← getEnv
  let pTy ← Meta.inferType (mkConst ``Q)
  let nat := mkConst ``Nat
  let p := Expr.bvar 0
  let q := mkConst ``Q
  let eqTy (l r : Expr) := mkApp3 (mkConst ``Eq [1]) nat l r
  let refl (l : Expr) := mkApp2 (mkConst ``Eq.refl [1]) nat l
  let run (label : String) (l r : Expr) :=
    probe env label (mkForall `p .default pTy (eqTy l r)) (mkLambda `p .default pTy (refl l))
  let app (n : Name) (m : Expr) := mkApp (mkConst n) m
  let fst (e : Expr) := Expr.proj ``S 0 e
  run "proj_same_def" (fst (app ``s1 p)) (fst (app ``s1 q))
  run "proj_same_def_sym" (fst (app ``s1 q)) (fst (app ``s1 p))
  run "proj_second_field" (.proj ``S 1 (app ``s1 p)) (.proj ``S 1 (app ``s1 q))
  run "proj_function_same_def" (mkApp (mkConst ``S.a) (app ``s1 p)) (mkApp (mkConst ``S.a) (app ``s1 q))
  run "proj_inside_two_defs" (app ``f1 p) (app ``f2 q)
  run "proj_inside_def_and_abbrev" (app ``f1 p) (app ``fa q)
  run "proj_applied" (mkApp (.proj ``F 0 (app ``h1 p)) (mkNatLit 3))
    (mkApp (.proj ``F 0 (app ``h1 q)) (mkNatLit 3))
  run "proj_nested" (fst (.proj ``Outer 0 (app ``o1 p))) (fst (.proj ``Outer 0 (app ``o1 q)))
  run "proj_under_succ" (mkApp (mkConst ``Nat.succ) (fst (app ``s1 p)))
    (mkApp (mkConst ``Nat.succ) (fst (app ``s1 q)))
  run "proj_different_fields" (.proj ``S 0 (app ``s1 p)) (.proj ``S 1 (app ``s1 q))
  -- `t =?= s` under `eagerReduce`, alone and after the same pair was proved equal without it
  let t := mkApp2 (mkConst ``Nat.add) (app ``g1 p) (mkNatLit 0)
  let s := mkApp2 (mkConst ``Nat.add) (app ``g1 q) (mkNatLit 0)
  let eager (ty v : Expr) := mkApp2 (mkConst ``eagerReduce [0]) ty v
  let both (label : String) (v1 v2 : Expr) :=
    let c := eqTy t s
    probe env label (mkForall `p .default pTy (mkApp2 (mkConst ``And) c c))
      (mkLambda `p .default pTy (mkApp4 (mkConst ``And.intro) c c v1 v2))
  both "plain_then_plain" (refl t) (refl t)
  both "eager_then_eager" (eager (eqTy t t) (refl t)) (eager (eqTy t t) (refl t))
  both "plain_then_eager" (refl t) (eager (eqTy t t) (refl t))
  both "eager_then_plain" (eager (eqTy t t) (refl t)) (refl t)
  let c := (← getConstInfo ``Qd).value!
  let u := mkApp2 (mkConst ``Nat.add) (app ``g1 c) (mkNatLit 0)
  let bothC (label : String) (v1 v2 : Expr) :=
    let e := eqTy t u
    probe env label (mkForall `p .default pTy (mkApp2 (mkConst ``And) e e))
      (mkLambda `p .default pTy (mkApp4 (mkConst ``And.intro) e e v1 v2))
  bothC "plain_then_plain_ctor" (refl t) (refl t)
  bothC "eager_then_eager_ctor" (eager (eqTy t t) (refl t)) (eager (eqTy t t) (refl t))
  bothC "plain_then_eager_ctor" (refl t) (eager (eqTy t t) (refl t))
  bothC "eager_then_plain_ctor" (eager (eqTy t t) (refl t)) (refl t)
  -- what a recursor or an unfolding leads to, `(fun _ => pair.1) 0`, has one form where `pair` isn't unfolded, `pair.1`, and another in full, 3:
  -- the first comparison finds that one, and the second needs this one
  let passed (label : String) (v : Expr) :=
    let pred := mkApp4 (mkConst ``Nat.rec [1]) (mkLambda `x .default nat nat) (mkNatLit 0)
      (mkLambda `x .default nat (mkLambda `y .default nat (mkNatLit 1))) v
    let (one, two) := (eqTy v (mkNatLit 3), eqTy pred (mkNatLit 1))
    probe env label (mkApp2 (mkConst ``And) one two) (mkApp4 (mkConst ``And.intro) one two (refl (mkNatLit 3)) (refl (mkNatLit 1)))
  let field := mkLambda `x .default nat (.proj ``Prod 0 (mkConst ``pair))
  passed "passed_by_a_recursor" (mkApp4 (mkConst ``Bool.rec [1]) (mkLambda `x .default (mkConst ``Bool) nat)
    (mkApp field (mkNatLit 0)) (mkNatLit 5) (mkConst ``false))
  passed "passed_by_an_unfolding" (mkApp (mkConst ``ofPair) (mkNatLit 0))
