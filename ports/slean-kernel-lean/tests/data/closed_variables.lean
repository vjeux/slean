import Lean
open Lean

/-! spec 014 FR85: a binder's variable is no other binder's, whatever was closed before that one was
opened. Issue #30: slean's kernel closed the variable of a `∀` before it had reduced the type of the body,
and gave it again to a binder it met on the way: `fun _ => x` was then `fun z => z`, and `False` had a proof.

Each line goes through one place of slean's kernel that closes a variable and goes on, and gets another
answer if the variable is given again there. Lean 4.33.1 to 4.37.0 print the same. -/

noncomputable section
def idFn : Nat → Nat := fun z => z
def constFn (x : Nat) : Nat → Nat := fun _ => x
/-- `Type`, where `a` and `b` are equal by definition. -/
def castT {α : Type} {a b : α} (h : a = b) : Type 1 := Eq.rec (motive := fun _ _ => Type 1) Type h
def famT {α : Type} {a b : α} (h : a = b) : castT h := Eq.rec (motive := fun _ h => castT h) Nat h
/-- `0`, whatever its argument: two of these are compared by their arguments first. -/
def zero {α : Type} (_ : α) : Nat := 0
theorem drop {α : Type} (_ : α) : True := True.intro
def holds {p : Prop} (_ : p) : Prop := p

def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
axiom ax : Acc R ()
structure S where
  a : Nat
  b : Nat
/-- A structure whose field is a recursion on `p`, written in place: `(s3 p).a` and `(s3 Q).a` are equal
until one of them has been reduced in full. -/
def s3 (p : Acc R ()) : S := ⟨Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p, 0⟩
axiom two : Nat → Acc R () → Nat
/-- A type that is a function's only once `n` is known. -/
def TyF (n : Nat) : Type 1 := Nat.rec (motive := fun _ => Type 1) (Nat → Type) (fun _ _ => Nat → Type) n
axiom D : (n : Nat) → TyF n
axiom any : (α : Type) → α
end

def nat := mkConst ``Nat
def fn := mkForall `x .default nat nat
def pi (n : Name) (d b : Expr) := mkForall n .default d b
def lam (n : Name) (d b : Expr) := mkLambda n .default d b
def eqn (ty a b : Expr) := mkApp3 (mkConst ``Eq [1]) ty a b
def refl (ty a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) ty a
def var (i : Nat) := Expr.bvar i
/-- `l = r` by reflexivity, compared where it stands. -/
def byRefl (l r : Expr) := mkApp2 (mkConst ``id [0]) (eqn nat l r) (refl nat l)

def add (d : Declaration) : CoreM String :=
  return if (← getEnv).addDeclCore 200000000 10000 d none matches .ok _ then "accepted" else "refused"
def verdict (label : String) (type value : Expr) : CoreM Unit := do
  IO.println s!"{label}: {← add (.thmDecl { name := (`Verdict).str label, levelParams := [], type, value })}"
/-- Two proofs in one declaration, one after the other. -/
def both (label : String) (a b : Expr × Expr) : CoreM Unit :=
  verdict label (mkApp2 (mkConst ``And) a.1 b.1) (mkApp4 (mkConst ``And.intro) a.1 b.1 a.2 b.2)

/-! `famT (h x)` is a type only if `fun z => z` is `fun _ => x`. The false statement is that they are the
same for every `x`, by reflexivity, after a term that makes the kernel ask. -/
run_meta do
  let H := pi `x nat (eqn fn (mkConst ``idFn) (mkApp (mkConst ``constFn) (var 0)))
  -- in the scope of `x` and `h : H`
  let type (x h : Expr) := mkApp4 (mkConst ``famT) fn (mkConst ``idFn) (mkApp (mkConst ``constFn) x) (mkApp h x)
  let all (h : Expr) := pi `x nat (type (var 0) h)
  let claim := lam `x nat (refl fn (mkConst ``idFn))
  let after (label : String) (type value : Expr) := verdict s!"false, after {label}" H (.letE `p (pi `h H type) (lam `h H value) claim false)
  verdict "false" H claim
  after "a ∀" (mkSort 1) (all (var 1))
  after "a ∀ in a ∀" (mkSort 1) (pi `y nat (all (var 2)))
  after "a function" (pi `x nat (mkSort 1)) (lam `x nat (type (var 0) (var 1)))
  after "a `let` in a function" (pi `x nat nat) (lam `x nat (.letE `t (mkSort 1) (type (var 0) (var 1)) (mkRawNatLit 0) false))
  let I (f : Expr) : Declaration := .inductDecl [] 1
    [{ name := `I, type := pi `h H (mkSort 1), ctors := [{ name := `I.mk, type := pi `h H (pi `f f (mkApp (mkConst `I) (var 1))) }] }] false
  IO.println s!"an inductive type with the ∀ for a field: {← add (I (all (var 1)))}"
  IO.println s!"an inductive type with the statement for a field: {← add (I H)}"
  let lctx := LocalContext.empty.mkLocalDecl ⟨`h⟩ `h H
  let h := Expr.fvar ⟨`h⟩
  for (l, e) in [("the ∀", all h), ("the function", lam `x nat (type (var 0) h))] do
    IO.println s!"Kernel.check of {l}: {match Kernel.check (← getEnv) lctx e with | .ok t => toString t | .error _ => "refused"}"
  let same := Kernel.isDefEq (← getEnv) lctx (mkConst ``constFn) (lam `x nat (mkConst ``idFn))
  IO.println s!"Kernel.isDefEq of the two: {match same with | .ok b => toString b | .error _ => "refused"}"

/-! The type of a function, as it is made and as it is used. -/
run_meta do
  let two (hyp concl : Expr) := pi `x nat <| pi `y nat <| pi `h hyp concl
  -- `(fun (α : Type) (x y : α) (h : x = y) => h) Nat`: the argument goes into the type of two variables
  let f := mkApp (lam `α (mkSort 1) <| lam `x (var 0) <| lam `y (var 1) <| lam `h (eqn (var 2) (var 1) (var 0)) (var 0)) nat
  verdict "two variables of a type put in" (two (eqn nat (var 1) (var 0)) (eqn nat (var 2) (var 1))) f
  verdict "the second for both" (two (eqn nat (var 0) (var 0)) (eqn nat (var 1) (var 1))) f
  verdict "the first for both" (two (eqn nat (var 1) (var 1)) (eqn nat (var 2) (var 2))) f
  -- `⟨g, fun a b => g b⟩`, `g := fun x y (h : x = y) => h`: the type of `g` is made before `a` and `b` are met
  let g := lam `x nat <| lam `y nat <| lam `h (eqn nat (var 1) (var 0)) (var 0)
  let gT := two (eqn nat (var 1) (var 0)) (eqn nat (var 2) (var 1))
  let after (hyp concl : Expr) := (pi `a nat <| pi `b nat <| pi `y nat <| pi `h hyp concl, lam `a nat <| lam `b nat <| mkApp g (var 0))
  both "a type made before" (gT, g) (after (eqn nat (var 1) (var 0)) (eqn nat (var 2) (var 1)))
  both "its variable for the argument" (gT, g) (after (eqn nat (var 0) (var 0)) (eqn nat (var 1) (var 1)))
  both "the argument for its variable" (gT, g) (after (eqn nat (var 1) (var 1)) (eqn nat (var 2) (var 2)))

/-! What was found about one variable is not known of the next: `(s3 p).a` was reduced in full under the
first, and is equal to `(s3 Q).a` under the second. -/
run_meta do
  let q := mkConst ``Q
  let ax := mkConst ``ax
  let acc ← Meta.inferType q
  let some (.defnInfo d) := (← getEnv).find? ``s3 | throwError "no s3"
  let field (m : Expr) := Expr.proj ``S 0 (mkApp (mkConst ``s3) m)
  let written (m : Expr) := (d.value.bindingBody!.appFn!.appArg!).instantiate1 m
  let p := var 0
  let (reduce, goal) := ((field p, written p), (field p, field q))
  -- in the body of a `let`
  let inLet (e : Expr × Expr) := (Expr.letE `p acc ax (eqn nat e.1 e.2) false, Expr.letE `p acc ax (byRefl e.1 e.2) false)
  both "a `let` after a `let`" (inLet reduce) (inLet goal)
  -- in the body of a `∀`
  let inPi (e : Expr × Expr) :=
    (mkConst ``True, mkApp2 (mkConst ``drop) (mkSort 0) (pi `p acc (mkApp2 (mkConst ``holds) (eqn nat e.1 e.2) (byRefl e.1 e.2))))
  both "a `∀` after a `∀`" (inPi reduce) (inPi goal)
  -- in two functions compared
  let ty := pi `p acc nat
  let inFun (e : Expr × Expr) := (eqn ty (lam `p acc e.1) (lam `p acc e.2), refl ty (lam `p acc e.1))
  both "a function after a function" (inFun reduce) (inFun goal)
  -- in a function and one that is no `fun`, compared as `fun p => two n p`
  let f := lam `p acc (mkApp2 (mkConst ``two) (field p) p)
  let zero (e : Expr) := mkApp2 (mkConst ``zero) ty e
  let g (n : Expr) := mkApp (mkConst ``two) n
  both "an eta expansion after an eta expansion" (eqn nat (zero f) (zero (g (mkRawNatLit 7))), refl nat (zero f))
    (eqn ty f (g (field q)), refl ty f)
  -- in the type of a type with a `let`: `D (s3 p).a.succ` is a function once `(s3 p).a.succ` is reduced
  let D (n : Expr) := mkApp2 (mkConst ``D) (mkNatSucc n) (mkRawNatLit 0)
  let ty := pi `x nat (D (field ax))
  let f := lam `x nat (.letE `p acc ax (mkApp (mkConst ``any) (D (field p))) false)
  let zero (e : Expr) := mkApp2 (mkConst ``zero) ty e
  both "a `let` after the type of a type" (eqn nat (zero f) (zero (mkApp (mkConst ``any) ty)), refl nat (zero f)) (inLet goal)
