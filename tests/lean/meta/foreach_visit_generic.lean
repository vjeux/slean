import Lean
open Lean

/-! ForEachExpr.visit at a generic monad (through `evalConst`, so the compiled generic entry runs)
against Lean: the visit order, a pruned subterm, shared subterms visited once (up to `Expr.eqv`),
binders, `let`s, metadata and projections, at IO. -/

abbrev VisitRaw := Unit → Unit → Unit → NonScalar → NonScalar → NonScalar → Expr → NonScalar → NonScalar

unsafe def visitG (f : VisitRaw) (g : Expr → IO Bool) (e : Expr) : IO Unit := do
  let ref ← IO.mkRef ({} : Std.HashMap Expr Unit)
  let act : IO Unit := unsafeCast (f () () () (unsafeCast (inferInstance : MonadLiftT (ST IO.RealWorld) IO))
    (unsafeCast (inferInstance : Monad IO)) (unsafeCast g) e (unsafeCast ref))
  act

unsafe def test : CoreM Unit := do
  let f ← IO.ofExcept <| (← getEnv).evalConst VisitRaw (← getOptions) ``ForEachExpr.visit
  let seen ← IO.mkRef (#[] : Array String)
  let log (prune : Expr → Bool) : Expr → IO Bool := fun e => do
    seen.modify (·.push (toString e))
    return !prune e
  let x := mkConst ``Nat.zero
  let shared := mkApp2 (mkConst ``Nat.add) x x
  let e := mkLet `y (mkConst ``Nat) shared
    (mkApp2 (mkConst ``Nat.mul) (.bvar 0) (mkMData {} (.proj ``Prod 0 shared)))
  visitG f (log fun _ => false) e
  IO.println (← seen.get)
  seen.set #[]
  visitG f (log fun e => e.isAppOf ``Nat.add) e
  IO.println (← seen.get)
  seen.set #[]
  visitG f (log fun _ => false) (mkForall `a .default (mkConst ``Nat) (mkLambda `b .implicit (.bvar 0) (.bvar 1)))
  IO.println (← seen.get)

#eval test
