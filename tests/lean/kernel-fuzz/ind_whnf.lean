import Lean
open Lean

/-! Differential probes: what Lean's kernel reduces while it checks an inductive declaration. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
def QD : Acc R () := Acc.intro () (fun _ h => False.elim h)
/-- `X`, by a recursion on a proof. -/
def F (p : Acc R ()) (X : Type) : Type := Acc.rec (motive := fun _ _ => Type) (fun _ _ _ => X) p
/-- `Type`, by a recursion on a proof. -/
def K (p : Acc R ()) : Type 1 := Acc.rec (motive := fun _ _ => Type 1) (fun _ _ _ => Type) p
structure S where
  a : Nat
  b : Nat
def s3 (p : Acc R ()) : S := ⟨Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p, 0⟩
def Drop (_ : Type) : Type := Nat
end

def ind (label : String) (type : Expr) (ctors : List (Name × Expr)) (nparams := 0) (us : List Name := []) : CoreM Unit := do
  let n := `T
  let env ← getEnv
  let d := Declaration.inductDecl us nparams [{ name := n, type, ctors := ctors.map fun (c, t) => { name := n ++ c, type := t } }] false
  match env.addDeclCore 200000000 10000 d none with
  | .ok env' => do
    let some (.recInfo r) := env'.find? `T.rec | throwError "no recursor"
    IO.println s!"{label}: accept {r.numMinors} {hash r.type} {r.rules.map (hash ·.rhs)}"
  | .error e => do
    IO.println s!"{label}: reject"
    if (← IO.getEnv "KP_WHY").isSome then IO.println s!"  {← (e.toMessageData {}).toString}"

run_meta do
  let ty := mkSort 1
  let T := mkConst `T
  let q := mkConst ``Q
  let arrow (a b : Expr) := mkForall `x .default a b
  let mk (fields : List Expr) := [(`mk, fields.foldr arrow T)]
  let F (p x : Expr) := mkApp2 (mkConst ``F) p x
  ind "plain" ty (mk [T])
  ind "field_through_a_theorem" ty (mk [F q T])
  ind "field_through_a_definition" ty (mk [F (mkConst ``QD) T])
  ind "field_function_through_a_theorem" ty (mk [arrow (mkConst ``Nat) (F q T)])
  ind "field_dropped_through_a_theorem" ty (mk [F q (mkApp (mkConst ``Drop) T)])
  ind "negative_through_a_theorem" ty (mk [arrow (F q T) (mkConst ``Nat)])
  ind "type_through_a_theorem" (mkApp (mkConst ``K) q) (mk [T])
  ind "type_through_a_definition" (mkApp (mkConst ``K) (mkConst ``QD)) (mk [T])
