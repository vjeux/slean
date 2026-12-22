-- check-output
-- #30: the variable of a `∀` closed before its body's sort was reduced, and given again to a
-- binder met on the way: `fun z => z` and `fun _ => x` were one function, and `False` had a proof
import Lean
open Lean
def idFn : Nat → Nat := fun z => z
def constFn (x : Nat) : Nat → Nat := fun _ => x
theorem ne (x : Nat) (h : idFn = constFn x) : False :=
  absurd (congrFun h (x + 1)) (Nat.succ_ne_self x)
theorem falseOf (h : ∀ x : Nat, idFn = constFn x) : False := ne 0 (h 0)
def sortAt (x : Nat) (h : idFn = constFn x) : Type 1 :=
  Eq.rec (motive := fun _ _ => Type 1) Type h
def fam (x : Nat) (h : idFn = constFn x) : sortAt x h := (ne x h).elim
run_elab do
  let nat := mkConst ``Nat
  let fn := mkForall `x .default nat nat
  let eqn (b : Expr) := mkApp3 (mkConst ``Eq [1]) fn (mkConst ``idFn) (mkApp (mkConst ``constFn) b)
  let H := mkForall `x .default nat (eqn (.bvar 0))
  -- `fun h : H => ∀ x : Nat, fam x (h x)`: ill-typed, its codomain has no sort
  let pi := mkLambda `h .default H <| mkForall `x .default nat <|
    mkApp2 (mkConst ``fam) (.bvar 0) (mkApp (.bvar 1) (.bvar 0))
  let refl := mkApp2 (mkConst ``Eq.refl [1]) fn (mkConst ``idFn)
  let val := mkLet `p (mkForall `h .default H (mkSort 1)) pi <|
    mkApp (mkConst ``falseOf) (mkLambda `x .default nat refl)
  addDecl <| .thmDecl { name := `bad, levelParams := [], type := mkConst ``False, value := val }
#check (bad : False)
#print axioms bad
