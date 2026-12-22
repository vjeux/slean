import Lean
open Lean

/-! spec 014 FR86: steps of Lean's kernel that change nothing by themselves, and are seen by a
comparison after them. `A` and `C` are equal compared as they are written, and not once `C` has been
reduced in full, unless the two were found equal before. Each line is one declaration given to the
kernel alone: statements about a proof `p`, one after the other. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
structure S where
  a : Nat
  b : Nat
/-- A structure whose field is a recursion on `p`, written in place. -/
def s3 (p : Acc R ()) : S := ⟨Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p, 0⟩
/-- One definition, applied to two or three arguments at the same type. -/
def at' (α : Type) (x : α) : α := x
/-- Ignores its first argument. -/
def second (_x y : Nat) : Nat := y
structure H where
  fn : (α : Type) → α → α
axiom r : Nat → H
axiom P : Nat → Prop
axiom hp : ∀ n, P n
structure Ex where
  n : Nat
  h : P n
/-- A type that computes on its argument, and a type family over it. -/
def Ty (n : Nat) : Type 1 := Nat.rec (motive := fun _ => Type 1) Type (fun _ _ => Type) n
axiom D : (n : Nat) → Ty n
structure B where
  ty : Type
end

def probe (env : Environment) (label : String) (type value : Expr) : CoreM Unit := do
  match env.addDeclCore 200000000 10000 (.thmDecl
      { name := (`Probe).str label, levelParams := [], type, value }) none with
  | .ok _ => IO.println s!"{label}: accept"
  | .error _ => IO.println s!"{label}: reject"

/-- The theorem of the statements `ps` with their proofs, one after the other, for every proof `p`. -/
def seq (label : String) (ps : List (Expr × Expr)) : MetaM Unit := do
  let rec conj : List (Expr × Expr) → Expr × Expr
    | [] => (mkConst ``True, mkConst ``True.intro)
    | [x] => x
    | (t, v) :: rest =>
      let (t', v') := conj rest
      (mkApp2 (mkConst ``And) t t', mkApp4 (mkConst ``And.intro) t t' v v')
  let (t, v) := conj ps
  let pTy ← Meta.inferType (mkConst ``Q)
  probe (← getEnv) label (mkForall `p .default pTy t) (mkLambda `p .default pTy v)

run_meta do
  let nat := mkConst ``Nat
  let f3 (m : Expr) := Expr.proj ``S 0 (mkApp (mkConst ``s3) m)
  let A := f3 (.bvar 0)
  let C := f3 (mkConst ``Q)
  let eqIn (ty l r : Expr) := (mkApp3 (mkConst ``Eq [1]) ty l r, mkApp2 (mkConst ``Eq.refl [1]) ty l)
  let eq (l r : Expr) := eqIn nat l r
  let goal := eq A C
  let reduce := eq C (mkRawNatLit 2)
  seq "goal" [goal]
  seq "goal_after_reducing" [reduce, goal]
  seq "goal_between" [goal, reduce, goal]
  -- one definition on two and on three arguments: the last ones are compared, then their number
  let nn := mkForall `n .default nat nat
  let at2 (x : Expr) := mkApp2 (mkConst ``at') nat x
  let at3 (x : Expr) := mkApp3 (mkConst ``at') nn (mkLambda `n .default nat (.bvar 0)) x
  seq "other_argument_count" [eq (at2 A) (at3 C)]
  seq "other_argument_count_then_goal" [eq (at2 A) (at3 C), reduce, goal]
  seq "other_argument_count_sym_then_goal" [eq (at3 C) (at2 A), reduce, goal]
  -- stuck applications on two and on three arguments: the heads are compared, then their number
  let fn (x : Expr) := Expr.proj ``H 0 (mkApp (mkConst ``r) x)
  let zero := mkRawNatLit 0
  let h2 (x : Expr) := mkApp2 (fn x) nat zero
  let h3 (x : Expr) := mkApp3 (fn x) nn (mkConst ``Nat.succ) zero
  let unread (x : Expr) := mkApp2 (mkConst ``second) x (mkRawNatLit 7)
  seq "stuck_heads" [eq (unread (h2 A)) (unread (h3 C))]
  seq "stuck_heads_then_goal" [eq (unread (h2 A)) (unread (h3 C)), reduce, goal]
  -- the type of a field that depends on another names the projection as it is written
  let ex (n : Expr) := mkApp2 (mkConst ``Ex.mk) n (mkApp (mkConst ``hp) n)
  let field (n m : Expr) := (mkApp (mkConst ``P) m, Expr.proj ``Ex 1 (ex n))
  seq "dependent_field" [field A C]
  seq "dependent_field_then_goal" [field A C, reduce, goal]
  seq "dependent_field_sym_then_goal" [field C A, reduce, goal]
  -- a lambda against a value of a function type that is none: the pair found equal is the lambda and
  -- the value's expansion (`Eq.rec`, whose major premise is missing, reduces on any proof)
  let same := mkApp3 (mkConst ``Eq [1]) nat zero zero
  let recC := mkAppN (mkConst ``Eq.rec [1, 1]) #[nat, zero,
    mkLambda `x .default nat (mkLambda `h .default (mkApp3 (mkConst ``Eq [1]) nat zero (.bvar 0)) nat),
    mkApp (mkConst ``Nat.succ) C, zero]
  let lamA := mkLambda `h .default same (mkApp (mkConst ``Nat.succ) (f3 (.bvar 1)))
  let fnTy := mkForall `h .default same nat
  let wrapped := mkApp (mkLambda `f .default fnTy (.bvar 0)) lamA
  seq "expansion" [eqIn fnTy wrapped recC]
  seq "expansion_after_reducing" [reduce, eqIn fnTy lamA recC]
  seq "expansion_again_after_reducing" [eqIn fnTy wrapped recC, reduce, eqIn fnTy lamA recC]
  -- a function type met by unfolding: whether it is a proof is asked of its type, which reduces `C`
  let add (n : Name) (type value : Expr) :=
    addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .regular 1, safety := .safe })
  let pi := mkForall `x .default (mkApp (mkConst ``D) C) nat
  add `Tpi (mkSort 1) pi
  add `b1 (mkConst ``B) (mkApp (mkConst ``B.mk) pi)
  add `b2 (mkConst ``B) (mkApp (mkConst ``B.mk) (mkConst `Tpi))
  let ty (n : Name) := Expr.proj ``B 0 (mkConst n)
  let eqT (l r : Expr) :=
    (mkApp3 (mkConst ``Eq [2]) (mkSort 1) l r, mkApp2 (mkConst ``Eq.refl [2]) (mkSort 1) l)
  seq "function_type" [eqT (ty `b1) (ty `b2)]
  seq "function_type_then_goal" [eqT (ty `b1) (ty `b2), goal]
  seq "function_type_sym_then_goal" [eqT (ty `b2) (ty `b1), goal]
  seq "function_type_goal_first" [goal, eqT (ty `b1) (ty `b2)]
