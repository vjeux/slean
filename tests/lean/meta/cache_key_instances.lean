import Lean
open Lean Meta

/-! Meta.Basic's hand-written cache-key instances against Lean: `BEq ExprConfigCacheKey`
(structural `Expr.equal` and the config key) and the `Hashable` instances of
ExprConfigCacheKey, InfoCacheKey (with and without `nargs?`, a big `nargs?` included) and
DefEqCacheKey. The keys (private constructors) are built from structures of the same layout. -/

structure FakeExprKey where
  expr : Expr
  configKey : UInt64

structure FakeInfoKey where
  configKey : UInt64
  expr : Expr
  nargs? : Option Nat

structure FakeDefEqKey where
  lhs : Expr
  rhs : Expr
  configKey : UInt64

def e1 : Expr := mkApp (mkConst ``Nat.succ) (mkNatLit 3)
def e2 : Expr := mkLambda `x .default (mkConst ``Nat) (mkBVar 0)
def e3 : Expr := mkLambda `y .default (mkConst ``Nat) (mkBVar 0)

def exprKey (e : Expr) (k : UInt64) : ExprConfigCacheKey := unsafe unsafeCast ({ expr := e, configKey := k } : FakeExprKey)
def infoKey (e : Expr) (k : UInt64) (n : Option Nat) : InfoCacheKey := unsafe unsafeCast ({ expr := e, configKey := k, nargs? := n } : FakeInfoKey)
def defEqKey (a b : Expr) (k : UInt64) : DefEqCacheKey := unsafe unsafeCast ({ lhs := a, rhs := b, configKey := k } : FakeDefEqKey)

#eval do
  IO.println s!"{exprKey e1 7 == exprKey e1 7} {exprKey e1 7 == exprKey e1 8} {exprKey e2 7 == exprKey e3 7} {exprKey e2 7 == exprKey e2 7}"
  IO.println s!"{hash (exprKey e1 7)} {hash (exprKey e2 0)} {hash (exprKey e3 12345678901234)}"
  IO.println s!"{hash (infoKey e1 7 none)} {hash (infoKey e1 7 (some 3))} {hash (infoKey e2 0 (some (2^70 + 5)))}"
  IO.println s!"{hash (defEqKey e1 e2 7)} {hash (defEqKey e2 e1 7)} {hash (defEqKey e3 e3 0)}"
