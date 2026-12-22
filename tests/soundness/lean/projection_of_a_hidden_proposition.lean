import Lean
open Lean

/-! No field that is not itself a proof may be taken out of a proof: two proofs of one proposition are
equal, their fields need not be. So the kernel asks whether the structure is a proposition, and here it
cannot tell. `I p e` is one, by a type that computes to `Prop` once `A = (s3 p).a` and `C = (s3 Q).a` are
found equal: they are when compared as they are written, and not after `C` was computed to `2`, which
`get` has it do first. Lean's kernel then rejects `get` (`type expected`). A kernel that took "cannot tell"
for "no" would accept it, and `False` with it, from no axiom. -/

def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
structure S where
  a : Nat
  b : Nat
/-- A structure whose field is a recursion on `p`. -/
noncomputable def s3 (p : Acc R ()) : S := ⟨Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p, 0⟩

run_meta do
  let nat := mkConst ``Nat
  let q := mkConst ``Q
  let pTy ← Meta.inferType q
  let a (p : Expr) := Expr.proj ``S 0 (mkApp (mkConst ``s3) p)
  let eqNat (l r : Expr) := mkApp3 (mkConst ``Eq [1]) nat l r
  -- `(p : Acc R ()) → (e : (s3 p).a = (s3 Q).a) → …`
  let pis (b : Expr) := mkForall `p .default pTy (mkForall `e .default (eqNat (a (.bvar 0)) (a q)) b)
  let lams (b : Expr) := mkLambda `p .default pTy (mkLambda `e .default (eqNat (a (.bvar 0)) (a q)) b)
  let iAt (p e : Expr) := mkApp2 (mkConst `I) p e
  -- `inductive I (p) (e) : Eq.rec (motive := fun _ _ => Type) Prop e | mk (n : Nat)`
  let motive := mkLambda `x .default nat (mkLambda `h .default (eqNat (a (.bvar 2)) (.bvar 0)) (mkSort 1))
  let sort := mkAppN (mkConst ``Eq.rec [2, 1]) #[nat, a (.bvar 1), motive, mkSort 0, a q, .bvar 0]
  let mk := pis (mkForall `n .default nat (iAt (.bvar 2) (.bvar 1)))
  addDecl (.inductDecl [] 2 [{ name := `I, type := pis sort, ctors := [{ name := `I.mk, type := mk }] }] false)
  -- `structure Box (p) (e) : Type | mk (val : I p e)`: a type whatever `I p e` is, so that taking `x : Box p e` does
  -- not ask it
  let box (p e : Expr) := mkApp2 (mkConst `Box) p e
  let boxMk := pis (mkForall `val .default (iAt (.bvar 1) (.bvar 0)) (box (.bvar 2) (.bvar 1)))
  addDecl (.inductDecl [] 2 [{ name := `Box, type := pis (mkSort 1), ctors := [{ name := `Box.mk, type := boxMk }] }] false)
  -- `def get (p) (e) (x : Box p e) : (s3 Q).a = 2 ×' Nat := ⟨rfl, x.val.1⟩`
  let two := eqNat (a q) (mkRawNatLit 2)
  let refl := mkApp2 (mkConst ``Eq.refl [1]) nat (a q)
  let type := pis (mkForall `x .default (box (.bvar 1) (.bvar 0)) (mkApp2 (mkConst ``PProd [0, 1]) two nat))
  let value := lams (mkLambda `x .default (box (.bvar 1) (.bvar 0))
    (mkApp4 (mkConst ``PProd.mk [0, 1]) two nat refl (.proj `I 0 (.proj `Box 0 (.bvar 0)))))
  addDecl (.defnDecl { name := `get, levelParams := [], type, value, hints := .abbrev, safety := .safe })

/-- Two proofs of `I Q rfl` are equal, and their numbers are `0` and `1`. -/
theorem boom : False :=
  have h : (0 : Nat) = 1 :=
    show (get Q rfl (.mk Q rfl (I.mk Q rfl 0))).2 = (get Q rfl (.mk Q rfl (I.mk Q rfl 1))).2 from
      congrArg (fun x => (get Q rfl (.mk Q rfl x)).2) (rfl : I.mk Q rfl 0 = I.mk Q rfl 1)
  absurd h (by decide)

#print axioms boom
