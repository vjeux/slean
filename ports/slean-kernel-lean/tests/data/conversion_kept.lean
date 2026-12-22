import Lean
open Lean

/-! spec 014 FR85: one theorem, given to the kernel six times after a constant's value was reached
eight times, gets one verdict. `c`'s value takes thousands of steps to reach; the theorem holds by
comparing a field of `c` as it is written, which its value kept from an earlier check would not show. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
structure S where
  a : Nat
  b : Nat
def two (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p
def loop (n : Nat) (s : S) : S := Nat.rec (motive := fun _ => S → S) (fun s => s) (fun _ ih s => ih s) n s
def c : S := loop 5000 ⟨two Q, 7⟩
end

def probe (env : Environment) (label : String) (type value : Expr) : CoreM Unit := do
  match env.addDeclCore 200000000 100000 (.thmDecl
      { name := (`Probe).str label, levelParams := [], type, value }) none with
  | .ok _ => IO.println s!"{label}: accept"
  | .error _ => IO.println s!"{label}: reject"

run_meta do
  let env ← getEnv
  let pTy ← Meta.inferType (mkConst ``Q)
  let eq (l r : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) l r
  let refl (l : Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) l
  let field (i : Nat) := Expr.proj ``S i (mkConst ``c)
  let two (p : Expr) := mkApp (mkConst ``two) p
  let ask (label : String) :=
    probe env label (mkForall `p .default pTy (eq (field 0) (two (.bvar 0)))) (mkLambda `p .default pTy (refl (field 0)))
  for i in [0:8] do
    probe env s!"value_{i}" (eq (field 1) (mkRawNatLit 7)) (refl (field 1))
  for i in [0:6] do
    ask s!"same_theorem_{i}"
