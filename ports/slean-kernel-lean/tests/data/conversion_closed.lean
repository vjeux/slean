import Lean
open Lean

/-! spec 014 FR83: definitional equality with a stuck proof on one side, an axiom (`_closed`) or a
variable (`_open`): every kind of head, `Nat` operations, `eagerReduce` with and without metadata, and
declarations that fail twice. Each line is one declaration given to the kernel alone. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
axiom ax : Acc R ()
def g1 (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
def g2 (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
@[irreducible] def gi (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
abbrev ga (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
def wrap (n : Nat) : Nat := n
def wrap2 (n : Nat) : Nat := wrap n
def drop1 (_ : Nat) (m : Nat) : Nat := m
def onBool (b : Bool) (n : Nat) : Nat := cond b n 0
def isZ (p : Acc R ()) : Bool := Acc.rec (motive := fun _ _ => Bool) (fun _ _ _ => true) p
structure Unitish where
structure PairS where
  a : Nat
  b : Nat
def u1 (p : Acc R ()) : Unitish := Acc.rec (motive := fun _ _ => Unitish) (fun _ _ _ => ⟨⟩) p
def pr (p : Acc R ()) : PairS := Acc.rec (motive := fun _ _ => PairS) (fun _ _ _ => ⟨0, 0⟩) p
def fn1 (p : Acc R ()) : Nat → Nat := Acc.rec (motive := fun _ _ => Nat → Nat) (fun _ _ _ => fun n => n) p
def st1 (p : Acc R ()) : String := Acc.rec (motive := fun _ _ => String) (fun _ _ _ => "a") p
end

def report (label : String) (r : Except Kernel.Exception Environment) : CoreM Unit := do
  match r with
  | .ok _ => IO.println s!"{label}: accept"
  | .error _ => IO.println s!"{label}: reject"

def probe (env : Environment) (label : String) (type value : Expr) : CoreM Unit :=
  report label <| env.addDeclCore 200000000 10000 (.thmDecl
    { name := (`Probe).str label, levelParams := [], type, value }) none

run_meta do
  let env ← getEnv
  let pTy ← Meta.inferType (mkConst ``Q)
  let nat := mkConst ``Nat
  let boolT := mkConst ``Bool
  let eqAt (ty l r : Expr) := mkApp3 (mkConst ``Eq [1]) ty l r
  let reflAt (ty l : Expr) := mkApp2 (mkConst ``Eq.refl [1]) ty l
  let p := mkConst ``ax
  let q := mkConst ``Q
  let v := Expr.bvar 0
  let c1 (n : Name) (m : Expr) := mkApp (mkConst n) m
  let c2 (n : Name) (a b : Expr) := mkApp2 (mkConst n) a b
  let lit := mkNatLit
  -- `l =?= r`, closed, and with a proof variable in place of the axiom
  let closed (label : String) (ty l r : Expr) := probe env (label ++ "_closed") (eqAt ty l r) (reflAt ty l)
  let opened (label : String) (ty l r : Expr) :=
    let sub (e : Expr) := e.replace fun x => if x.isConstOf ``ax then some v else none
    probe env (label ++ "_open") (mkForall `p .default pTy (eqAt ty (sub l) (sub r)))
      (mkLambda `p .default pTy (reflAt ty (sub l)))
  let both (label : String) (ty l r : Expr) := do
    closed label ty l r
    opened label ty l r
  let nats (label : String) (l r : Expr) := do
    both label nat l r
    both (label ++ "_sym") nat r l
  nats "same_def" (c1 ``g1 p) (c1 ``g1 q)
  nats "same_irreducible" (c1 ``gi p) (c1 ``gi q)
  nats "same_abbrev" (c1 ``ga p) (c1 ``ga q)
  nats "two_defs" (c1 ``g1 p) (c1 ``g2 q)
  nats "nat_add" (c2 ``Nat.add (c1 ``g1 p) (lit 0)) (c2 ``Nat.add (c1 ``g1 q) (lit 0))
  nats "nat_add_ground" (c2 ``Nat.add (c1 ``g1 q) (lit 0)) (c2 ``Nat.add (lit 0) (c1 ``g1 q))
  nats "nat_mul" (c2 ``Nat.mul (c1 ``g1 p) (lit 2)) (c2 ``Nat.mul (c1 ``g1 q) (lit 2))
  nats "nat_succ" (c1 ``Nat.succ (c1 ``g1 p)) (c1 ``Nat.succ (c1 ``g1 q))
  nats "nat_add_lit" (c2 ``Nat.add (c1 ``g1 p) (lit 3)) (c1 ``Nat.succ (c2 ``Nat.add (c1 ``g1 q) (lit 2)))
  nats "nat_add_two_defs" (c2 ``Nat.add (c1 ``g1 p) (lit 3)) (c2 ``Nat.add (c1 ``g2 q) (lit 3))
  nats "nat_against_literal" (c2 ``Nat.add (c1 ``g1 p) (lit 0)) (lit 0)
  nats "wrapped" (c1 ``wrap (c1 ``g1 p)) (c1 ``wrap (c1 ``g1 q))
  nats "wrapped_twice_against_once" (c1 ``wrap2 (c1 ``g1 p)) (c1 ``wrap (c1 ``g1 q))
  nats "wrapped_against_bare" (c1 ``wrap2 (c1 ``g1 p)) (c1 ``g1 q)
  nats "dropped_argument" (c2 ``drop1 (lit 1) (lit 5)) (c2 ``drop1 (lit 2) (lit 5))
  nats "dropped_argument_stuck" (c2 ``drop1 (lit 1) (c1 ``g1 p)) (c2 ``drop1 (lit 2) (c1 ``g1 q))
  nats "case_on_stuck" (c2 ``onBool (c1 ``isZ p) (lit 1)) (c2 ``onBool (c1 ``isZ q) (lit 1))
  nats "case_on_constructor" (c2 ``onBool (mkConst ``Bool.false) (c1 ``g1 p))
    (c2 ``onBool (mkConst ``Bool.false) (c1 ``g2 q))
  both "bool_true" boolT (c1 ``isZ p) (mkConst ``Bool.true)
  both "bool_true_ground" boolT (c1 ``isZ q) (mkConst ``Bool.true)
  both "bool_same" boolT (c1 ``isZ p) (c1 ``isZ q)
  both "unit_like" (mkConst ``Unitish) (c1 ``u1 p) (c1 ``u1 q)
  both "unit_like_mk" (mkConst ``Unitish) (c1 ``u1 p) (mkConst ``Unitish.mk)
  both "struct_same" (mkConst ``PairS) (c1 ``pr p) (c1 ``pr q)
  both "struct_mk" (mkConst ``PairS) (c1 ``pr p) (c2 ``PairS.mk (lit 0) (lit 0))
  both "struct_eta" (mkConst ``PairS) (c1 ``pr p)
    (c2 ``PairS.mk (.proj ``PairS 0 (c1 ``pr p)) (.proj ``PairS 1 (c1 ``pr p)))
  both "struct_eta_other" (mkConst ``PairS) (c1 ``pr p)
    (c2 ``PairS.mk (.proj ``PairS 0 (c1 ``pr q)) (.proj ``PairS 1 (c1 ``pr q)))
  let natFn ← mkArrow nat nat
  both "fn_same" natFn (c1 ``fn1 p) (c1 ``fn1 q)
  both "fn_eta" natFn (c1 ``fn1 p) (mkLambda `n .default nat (mkApp (c1 ``fn1 p) (.bvar 0)))
  both "fn_lambda" natFn (c1 ``fn1 p) (mkLambda `n .default nat (.bvar 0))
  nats "fn_applied" (mkApp (c1 ``fn1 p) (lit 3)) (mkApp (c1 ``fn1 q) (lit 3))
  both "string_same" (mkConst ``String) (c1 ``st1 p) (c1 ``st1 q)
  both "string_lit" (mkConst ``String) (c1 ``st1 p) (mkStrLit "a")
  -- projections
  let fst (e : Expr) := Expr.proj ``PairS 0 e
  nats "proj" (fst (c1 ``pr p)) (fst (c1 ``pr q))
  nats "proj_against_field" (fst (c1 ``pr p)) (lit 0)
  nats "proj_fn" (c1 ``PairS.a (c1 ``pr p)) (c1 ``PairS.a (c1 ``pr q))
  nats "proj_fn_against_proj" (c1 ``PairS.a (c1 ``pr p)) (fst (c1 ``pr q))
  -- `eagerReduce` as it is written, and under metadata
  let t := c2 ``Nat.add (c1 ``g1 v) (lit 0)
  let s := c2 ``Nat.add (c1 ``g1 q) (lit 0)
  let eager (ty x : Expr) := mkApp2 (mkConst ``eagerReduce [0]) ty x
  let md (e : Expr) := Expr.mdata (KVMap.empty.insert `k (.ofBool true)) e
  let under (label : String) (w : Expr) :=
    probe env label (mkForall `p .default pTy (eqAt nat t s)) (mkLambda `p .default pTy w)
  let pTo (w : Expr) := mkApp2 (mkConst ``id [0]) (eqAt nat t s) w
  under "eager_argument" (pTo (eager (eqAt nat t t) (reflAt nat t)))
  under "eager_argument_mdata" (pTo (md (eager (eqAt nat t t) (reflAt nat t))))
  under "eager_head_mdata"
    (pTo (mkApp2 (md (mkConst ``eagerReduce [0])) (eqAt nat t t) (reflAt nat t)))
  under "eager_at_top" (eager (eqAt nat t t) (reflAt nat t))
  under "eager_absent" (pTo (reflAt nat t))
  -- two failures in one declaration: which is reported
  let bad := mkApp (lit 1) (lit 2)
  probe env "lambda_domain_then_body" (mkConst ``True)
    (mkApp (mkLambda `f .default natFn (mkConst ``True.intro)) (mkLambda `x .default boolT bad))
  probe env "argument_then_function" (mkConst ``True) (mkApp (mkApp (lit 1) (lit 2)) bad)
  probe env "let_type_then_value" (mkConst ``True) (mkLet `x (lit 1) bad (mkConst ``True.intro))
  probe env "let_value_mismatch_then_body" (mkConst ``True) (mkLet `x boolT (lit 1) bad)
