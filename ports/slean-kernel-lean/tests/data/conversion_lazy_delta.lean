import Lean
open Lean

/-! spec 014 FR83: lazy delta reduction with a stuck proof on one side: definitions that case on an
argument, wrappers that unfold to the other side's form, sums of a literal, projections of instances.
Each line is one declaration given to the kernel alone. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
axiom ax : Acc R ()
def g1 (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
def g2 (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
abbrev ga (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
-- a case split whose branch computes on the proof
def caseRec (b : Bool) (p : Acc R ()) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0 (Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p) b
def caseAbbrev (b : Bool) (p : Acc R ()) : Nat := Bool.rec (motive := fun _ => Nat) 0 (ga p) b
def caseDef (b : Bool) (p : Acc R ()) : Nat := Bool.rec (motive := fun _ => Nat) 0 (g1 p) b
def caseOnly (b : Bool) (p : Acc R ()) : Nat := cond b (ga p) 0
def caseNat (n : Nat) (p : Acc R ()) : Nat := Nat.rec (motive := fun _ => Nat) (ga p) (fun _ _ => 1) n
-- the same without a case split
def plainRec (_ : Bool) (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
-- wrappers of growing height
def w1 (n : Nat) : Nat := n
def w2 (n : Nat) : Nat := w1 n
def w3 (n : Nat) : Nat := w2 n
def w4 (n : Nat) : Nat := w3 n
def w5 (n : Nat) : Nat := w4 n
def w6 (n : Nat) : Nat := w5 n
def deep (p : Acc R ()) : Nat := w6 (ga p)
def deep' (p : Acc R ()) : Nat := w5 (ga p)
structure S where
  a : Nat
  b : Nat
def s1 (p : Acc R ()) : S := Acc.rec (motive := fun _ _ => S) (fun _ _ _ => ⟨0, 0⟩) p
instance : Add S := ⟨fun x _ => x⟩
def addA (p : Acc R ()) (x y : S) : Nat := (Add.add (Add.add x y) (s1 p)).a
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
  let eqAt (ty l r : Expr) := mkApp3 (mkConst ``Eq [1]) ty l r
  let reflAt (ty l : Expr) := mkApp2 (mkConst ``Eq.refl [1]) ty l
  let p := mkConst ``ax
  let q := mkConst ``Q
  let v := Expr.bvar 0
  let c1 (n : Name) (m : Expr) := mkApp (mkConst n) m
  let c2 (n : Name) (a b : Expr) := mkApp2 (mkConst n) a b
  let lit := mkNatLit
  let tt := mkConst ``Bool.true
  let both (label : String) (ty l r : Expr) := do
    let sub (e : Expr) := e.replace fun x => if x.isConstOf ``ax then some v else none
    let at_ (label : String) (l r : Expr) := do
      probe env (label ++ "_closed") (eqAt ty l r) (reflAt ty l)
      probe env (label ++ "_open") (mkForall `p .default pTy (eqAt ty (sub l) (sub r)))
        (mkLambda `p .default pTy (reflAt ty (sub l)))
    at_ label l r
    at_ (label ++ "_sym") r l
  let nats (label : String) (l r : Expr) := both label nat l r
  -- a common definition that cases on a constructor (its arguments agree)
  nats "case_rec" (c2 ``caseRec tt p) (c2 ``caseRec tt q)
  nats "case_abbrev" (c2 ``caseAbbrev tt p) (c2 ``caseAbbrev tt q)
  nats "case_def" (c2 ``caseDef tt p) (c2 ``caseDef tt q)
  nats "case_cond" (c2 ``caseOnly tt p) (c2 ``caseOnly tt q)
  nats "case_nat_literal" (c2 ``caseNat (lit 0) p) (c2 ``caseNat (lit 0) q)
  nats "plain_rec" (c2 ``plainRec tt p) (c2 ``plainRec tt q)
  nats "case_other_branch" (c2 ``caseRec (mkConst ``Bool.false) p) (c2 ``caseRec (mkConst ``Bool.false) q)
  -- a wrapper that unfolds to a form the other side started from
  nats "deep_same" (c1 ``deep p) (c1 ``deep q)
  nats "deep_two" (c1 ``deep p) (c1 ``deep' q)
  nats "wrapper_against_inner" (c1 ``w6 (c1 ``ga p)) (c1 ``w3 (c1 ``ga q))
  nats "wrapper_against_abbrev" (c1 ``w6 (c1 ``ga p)) (c1 ``ga q)
  nats "wrapper_against_def" (c1 ``w6 (c1 ``g1 p)) (c1 ``g1 q)
  nats "abbrev_against_wrapped_def" (c1 ``ga p) (c1 ``w2 (c1 ``g1 q))
  -- sums of a literal
  let add (a b : Expr) := c2 ``Nat.add a b
  let hadd (a b : Expr) := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat
    (mkApp2 (mkConst ``instHAdd [0]) nat (mkConst ``instAddNat)) a b
  let succ (a : Expr) := c1 ``Nat.succ a
  nats "sum_nested" (add (add (c1 ``g1 p) (lit 2)) (lit 3)) (add (c1 ``g1 q) (lit 5))
  nats "sum_nested_abbrev" (add (add (c1 ``ga p) (lit 2)) (lit 3)) (add (c1 ``ga q) (lit 5))
  nats "sum_same_abbrev" (add (c1 ``ga p) (lit 5)) (add (c1 ``ga q) (lit 5))
  nats "sum_against_succ" (add (c1 ``g1 p) (lit 2)) (succ (succ (c1 ``g1 q)))
  nats "sum_against_literal" (add (c1 ``g1 p) (lit 2)) (lit 2)
  nats "hadd_against_add" (hadd (c1 ``g1 p) (lit 2)) (add (c1 ``g1 q) (lit 2))
  nats "hadd_same" (hadd (c1 ``g1 p) (lit 2)) (hadd (c1 ``g1 q) (lit 2))
  nats "hadd_same_abbrev" (hadd (c1 ``ga p) (lit 2)) (hadd (c1 ``ga q) (lit 2))
  nats "sum_two_defs" (add (add (c1 ``g1 p) (lit 2)) (lit 3)) (add (c1 ``g2 q) (lit 5))
  nats "mul_same_abbrev" (c2 ``Nat.mul (c1 ``ga p) (lit 2)) (c2 ``Nat.mul (c1 ``ga q) (lit 2))
  nats "beq_stuck" (mkApp4 (mkConst ``cond [1]) nat (c2 ``Nat.beq (c1 ``g1 p) (lit 0)) (lit 1) (lit 2))
    (mkApp4 (mkConst ``cond [1]) nat (c2 ``Nat.beq (c1 ``g1 q) (lit 0)) (lit 1) (lit 2))
  -- projections of instances
  let addS (x y : Expr) := mkApp4 (mkConst ``Add.add [0]) (mkConst ``S) (mkConst ``instAddS) x y
  nats "instance_projection" (.proj ``S 0 (addS (c1 ``s1 p) (c1 ``s1 p)))
    (.proj ``S 0 (addS (c1 ``s1 q) (c1 ``s1 q)))
  nats "instance_argument" (mkApp3 (mkConst ``addA) p (c1 ``s1 p) (c1 ``s1 p))
    (mkApp3 (mkConst ``addA) q (c1 ``s1 q) (c1 ``s1 q))
  nats "instance_projection_fn" (c1 ``S.a (addS (c1 ``s1 p) (c1 ``s1 p)))
    (c1 ``S.a (addS (c1 ``s1 q) (c1 ``s1 q)))
