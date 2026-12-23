import Lean
/-! How many names a question draws that ends in an exception which somebody catches. -/
open Lean Meta
def drawn (what : String) (x : MetaM α) : MetaM Unit := do
  let a := (← getNGen).idx
  let how ← try discard x; pure "answers" catch e => pure s!"throws {(← e.toMessageData.toString).takeWhile (· != '\n')}"
  let b := (← getNGen).idx
  logInfo m!"{what}: {b - a} names, {how}"
def nat := mkConst ``Nat
def bad := mkApp (mkNatLit 1) (mkNatLit 2)
def lam (b : Expr) (n := `x) (t := nat) := mkLambda n .default t b
def pi (b : Expr) (n := `x) (t := nat) := mkForall n .default t b
run_meta do
  drawn "inferType fun x => 1 2" (inferType (lam bad))
  drawn "inferType fun x y => 1 2" (inferType (lam (lam bad)))
  drawn "inferType fun x y => x y" (inferType (lam (lam (mkApp (mkBVar 1) (mkBVar 0)))))
  drawn "inferType ∀ x, 1 2" (inferType (pi bad))
  drawn "inferType ∀ x y, 1 2" (inferType (pi (pi bad)))
  drawn "check fun x => 1 2" (check (lam bad))
  drawn "check fun x y => succ x y" (check (lam (lam (mkApp2 (mkConst ``Nat.succ) (mkBVar 1) (mkBVar 0)))))
  drawn "check fun x (y : x) => y" (check (lam (lam (mkBVar 0) `y (mkBVar 0))))
  drawn "check let x := 1; fun y => x y" (check (mkLet `x nat (mkNatLit 1) (lam (mkApp (mkBVar 1) (mkBVar 0)))))
  drawn "check let x : Nat := Nat; x" (check (mkLet `x nat nat (mkBVar 0)))
  drawn "check fun x => let y : Nat := Nat; y" (check (lam (mkLet `y nat nat (mkBVar 0))))
  drawn "isDefEq fun x => 1 2, fun x => 2 1" (isDefEq (lam bad) (lam (mkApp (mkNatLit 2) (mkNatLit 1))))
  drawn "isDefEq ∀ x y, 1 2, ∀ x y, 2 1" (isDefEq (pi (pi bad)) (pi (pi (mkApp (mkNatLit 2) (mkNatLit 1)))))
  drawn "whnf (fun x => x) (1 2)" (whnf (mkApp (lam (mkBVar 0)) bad))
  drawn "isProp ∀ x, 1 2" (isProp (pi bad))
  drawn "isProof fun x => 1 2" (isProof (lam bad))
  drawn "isTypeCorrect fun x => 1 2" (isTypeCorrect (lam bad))
  drawn "isTypeCorrect fun x y => 1 2" (isTypeCorrect (lam (lam bad)))
  drawn "getLevel ∀ x, 1" (getLevel (pi (mkNatLit 1)))
  drawn "abstractProof fun x => 1 2" (mkAuxTheorem (pi (mkConst ``True)) (lam bad))
  let m ← mkFreshExprMVar nat
  drawn "isDefEq ?m (fun x => 1 2)" (isDefEq m (mkApp (lam (mkBVar 0)) bad))
  let f ← mkFreshExprMVar (← mkArrow nat nat)
  drawn "isDefEq (fun x => ?f x) (fun x => 1 2)" (isDefEq (lam (mkApp f (mkBVar 0))) (lam bad))
  withLocalDeclD `h (pi (mkApp (mkConst ``Nat.succ) nat)) fun h => do
    drawn "inferType (h 1)" (inferType (mkApp h (mkNatLit 1)))
    drawn "check (h 1)" (check (mkApp h (mkNatLit 1)))
  drawn "simp fun x => 1 2" do
    let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
    simp (lam bad) ctx
  drawn "simp ∀ x, 1 2 = 0" do
    let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
    simp (pi (mkApp3 (mkConst ``Eq [1]) nat bad (mkNatLit 0))) ctx
  drawn "dsimp fun x => (fun y => y) (1 2)" do
    let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
    dsimp (lam (mkApp (lam (mkBVar 0)) bad)) ctx
  drawn "synthInstance ∀ x, 1 2" (synthInstance (pi bad))
  drawn "isClass? ∀ x, unknown" (isClass? (pi (mkConst `unknown)))
  drawn "transform" (Meta.transform (lam (lam bad)) (pre := fun e => do discard <| inferType e; return .continue))
  drawn "kabstract" do let g ← mkFreshExprMVar (pi (mkApp3 (mkConst ``Eq [1]) nat bad (mkNatLit 0))); g.mvarId!.rewrite (← g.mvarId!.getType) (mkConst ``Nat.add_comm)
