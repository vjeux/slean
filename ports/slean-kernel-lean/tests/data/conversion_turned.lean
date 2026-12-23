import Lean
open Lean

/-! spec 014 FR83: two terms compared one way round, and then turned. Each side is a function of a proof
of an equation, and the variable of the comparison has the type the right one's binder has: `t` computes
for a proof that `g Q = 0`, not for one that `g ax = 0`, so that `t` is found different from `s`, and `s`
equal to `t`. Each line is one declaration given to the kernel alone. The last ones ask again of two terms
found different, once a part of them was found equal the other way round: Lean's kernel compares them again. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
axiom ax : Acc R ()
/-- `0` by a recursion on a proof: `g Q` computes, `g ax` does not. -/
def g (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
def second (_ y : Nat → Nat) : Nat → Nat := y
def skip (_ : g Q = 0 → Nat) (n : Nat) : Nat := n
def skipNat (_ : Nat) (n : Nat) : Nat := n
axiom F : (g Q = 0 → Nat) → Nat
axiom G : Nat → Nat
end

def nat := mkConst ``Nat
def zero := mkRawNatLit 0
def eqn (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
def refl (a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) nat a
def gQ := mkApp (mkConst ``g) (mkConst ``Q)
def gx := mkApp (mkConst ``g) (mkConst ``ax)
/-- `(x : g Q = 0) → Nat` -/
def funs := mkForall `x .default (eqn gQ zero) nat
/-- `fun (x : g Q = 0) => x ▸ 0`: it computes for a variable of that type (`Eq.rec` on any proof of an
equation whose sides are found equal), not for one of `g ax = 0`. -/
def t := mkLambda `x .default (eqn gQ zero) (mkAppN (mkConst ``Eq.rec [1, 1])
  #[nat, gQ, mkLambda `y .default nat (mkLambda `h .default (eqn gQ (.bvar 0)) nat), zero, zero, .bvar 0])
/-- `fun (x : g ax = 0) => 0` -/
def s := mkLambda `x .default (eqn gx zero) zero

def feq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) funs a b
def frefl (a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) funs a
def skipped (f : Expr) := mkApp2 (mkConst ``skip) f zero
def both (x y : Expr × Expr) : Expr × Expr :=
  (mkApp2 (mkConst ``And) x.1 y.1, mkApp4 (mkConst ``And.intro) x.1 y.1 x.2 y.2)

def check (label : String) (d : Expr × Expr) : CoreM Unit := do
  let thm : TheoremVal := { name := `thm, levelParams := [], type := d.1, value := d.2 }
  let r := match (← getEnv).addDeclCore 200000000 10000 (.thmDecl thm) none with | .ok _ => "accept" | .error _ => "reject"
  IO.println s!"{label}: {r}"

run_meta do
  check "computes_on_the_left" (feq t s, frefl t)
  check "computes_on_the_right" (feq s t, frefl s)
  -- an argument nothing reads, compared first
  let unread (a b : Expr) := (eqn (skipped a) (skipped b), refl (skipped a))
  check "found_different_and_turned" (both (unread t s) (feq s t, frefl s))
  check "found_equal_and_turned" (both (unread s t) (feq t s, frefl t))
  check "found_different_and_asked_again" (both (unread t s) (feq t s, frefl t))
  let F (x : Expr) := mkApp (mkConst ``F) x
  let G (x : Expr) := mkApp (mkConst ``G) x
  let skipped (x : Expr) := mkApp2 (mkConst ``skipNat) x zero
  let unread (a b : Expr) := (eqn (skipped a) (skipped b), refl (skipped a))
  let equal (a b : Expr) := (eqn a b, refl a)
  check "under_a_function" (equal (F t) (F s))
  check "under_a_function_turned" (equal (F s) (F t))
  check "a_part_found_equal_before" (both (feq s t, frefl s) (equal (F t) (F s)))
  check "found_different_then_a_part_equal" (both (unread (F t) (F s)) (both (feq s t, frefl s) (equal (F t) (F s))))
  check "found_different_then_a_part_s_part_equal" (both (unread (G (F t)) (G (F s))) (both (feq s t, frefl s) (equal (G (F t)) (G (F s)))))
  check "found_different_then_a_larger_part_equal" (both (unread (G (F t)) (G (F s))) (both (equal (F s) (F t)) (equal (G (F t)) (G (F s)))))
