import Lean
open Lean Meta

/-! mkNoConfusion against Lean: distinct constructors (ctorIdx and noConfusion_of_Nat), the same
constructor with fields, a nullary constructor, an indexed family whose constructor's index
equalities become reflexivity proofs, Nat literals via constructorApp'?, and the error cases. -/

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

def showE (x : MetaM Expr) : MetaM Unit := do
  try
    let e ← x
    let t ← inferType e
    IO.println s!"{← ppExpr e} : {← ppExpr t}"
    check e
  catch ex => IO.println s!"error: {← ex.toMessageData.toString}"

def withHyp (lhs rhs : MetaM Expr) (k : Expr → MetaM Expr) : MetaM Expr := do
  let a ← lhs
  let b ← rhs
  let eq ← mkEq a b
  withLocalDeclD `h eq fun h => do
    let r ← k h
    mkLambdaFVars #[h] r

#eval show MetaM Unit from do
  -- distinct constructors
  showE <| withLocalDeclD `n (mkConst ``Nat) fun n => do
    let r ← withHyp (pure (mkConst ``Nat.zero)) (pure (mkApp (mkConst ``Nat.succ) n)) fun h => mkNoConfusion (mkConst ``False) h
    mkLambdaFVars #[n] r
  -- Nat literals
  showE <| withHyp (pure (mkNatLit 3)) (pure (mkNatLit 0)) fun h => mkNoConfusion (mkConst ``False) h
  showE <| withHyp (pure (mkNatLit 3)) (pure (mkNatLit 5)) fun h => mkNoConfusion (mkConst ``True) h
  -- same constructor with fields
  showE <| withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `b (mkConst ``Nat) fun b => do
    let l := mkApp (mkConst ``List.nil [0]) (mkConst ``Nat)
    let r ← withHyp (pure (mkAppN (mkConst ``List.cons [0]) #[mkConst ``Nat, a, l])) (pure (mkAppN (mkConst ``List.cons [0]) #[mkConst ``Nat, b, l])) fun h => mkNoConfusion (mkConst ``True) h
    mkLambdaFVars #[a, b] r
  -- nullary constructor
  showE <| withHyp (pure (mkConst ``Bool.true)) (pure (mkConst ``Bool.true)) fun h => mkNoConfusion (mkConst ``True) h
  -- indexed family
  showE <| withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
    let nil := mkApp (mkConst ``Vec.nil) (mkConst ``Nat)
    let cx := mkAppN (mkConst ``Vec.cons) #[mkConst ``Nat, mkNatLit 0, x, nil]
    let cy := mkAppN (mkConst ``Vec.cons) #[mkConst ``Nat, mkNatLit 0, y, nil]
    let r ← withHyp (pure cx) (pure cy) fun h => mkNoConfusion (mkConst ``True) h
    mkLambdaFVars #[x, y] r
  -- errors
  showE <| withLocalDeclD `p (mkConst ``True) fun p => mkNoConfusion (mkConst ``False) p
  showE <| withLocalDeclD `f (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) fun f => do
    let r ← withHyp (pure f) (pure f) fun h => mkNoConfusion (mkConst ``False) h
    mkLambdaFVars #[f] r
  showE <| withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `b (mkConst ``Nat) fun b => do
    let r ← withHyp (pure a) (pure b) fun h => mkNoConfusion (mkConst ``False) h
    mkLambdaFVars #[a, b] r
