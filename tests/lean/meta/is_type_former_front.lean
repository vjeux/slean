import Lean
open Lean Meta

/-!
spec 027 FR45: `isTypeFormer e` keeps `inferType e` on Meta's front door where it asks nothing of
the engine, and `typeFormerTypeLevelQuick` Lean-side: the answers, the inference cache and the
names drawn after are Lean's for a free variable, a constant with and without universe levels,
a sort, a literal, an application Meta's cache holds and one it does not, a `fun` whose type is
`∀ x, Sort u`, a type that reduces to a sort only under `whnfD`, and a metavariable.
-/

def MyType := Type

def Fam (_ : Nat) : Type := Nat

#eval show MetaM Unit from do
  -- The names each case draws, counted from a name drawn first (the elaboration before this
  -- command draws its own count).
  let idx (n : Name) : Nat := match n with | .num _ k => k | _ => 0
  let base ← mkFreshId
  let tf (e : Expr) : MetaM String := do
    let b ← isTypeFormer e
    let n ← mkFreshId
    return s!"{b} {idx n - idx base}"
  withLocalDeclD `α (mkSort Level.one) fun α => do
  withLocalDeclD `t (mkConst ``MyType) fun t => do
    IO.println (← tf α)
    IO.println (← tf t)
    IO.println (← tf (mkConst ``Nat))
    IO.println (← tf (mkConst ``List [Level.zero]))
    IO.println (← tf (mkSort Level.zero))
    IO.println (← tf (mkNatLit 3))
    let app := mkApp (mkConst ``Fam) (mkNatLit 1)
    IO.println (← tf app)
    let _ ← inferType app
    IO.println (← tf app)
    IO.println (← tf (.lam `n (mkConst ``Nat) (mkApp (mkConst ``Fam) (.bvar 0)) .default))
    IO.println (← tf (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)))
    let m ← mkFreshExprMVar (mkSort Level.one)
    IO.println (← tf m)
    let m2 ← mkFreshExprMVar (mkConst ``MyType)
    IO.println (← tf m2)
