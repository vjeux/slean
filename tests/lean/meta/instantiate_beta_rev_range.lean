import Lean
/-!
spec 002 FR36: `Expr.instantiateBetaRevRange e start stop args` past the end of `args` reports the assertion that Lean's code makes and
goes on with `Expr`'s default; numbers of any size are compared as they are. In range: `instantiateRevRange`, and a variable that
stands before arguments and becomes a lambda is applied.
-/
open Lean

def big : List Nat := [0, 1, 2, 3, 4, 2^31, 2^32, 2^63 - 1, 2^63, 2^64 - 1, 2^64, 2^64 + 1]
def nat := mkConst ``Nat
def terms : List Expr := [
  .bvar 0, .bvar 1, .bvar 5, nat, mkNatLit 3,
  mkApp2 (.bvar 0) (.bvar 1) (.bvar 2),
  mkApp (.lam `x nat (mkApp (.bvar 1) (.bvar 0)) .default) (.bvar 0),
  .mdata {} (mkApp (.mdata {} (.bvar 1)) (.bvar 0)),
  .forallE `y (.bvar 0) (mkApp2 (.bvar 1) (.bvar 0) (.bvar 3)) .implicit,
  .letE `z (.bvar 2) (mkApp (.bvar 0) (.bvar 0)) (mkApp (.bvar 1) (.bvar 0)) true,
  .proj ``Prod 1 (mkApp (.bvar 0) (.bvar 1))]
def argss : List (Array Expr) := [
  #[], #[mkNatLit 7], #[mkConst ``Nat.succ, .bvar 0, .bvar 3],
  #[.lam `a nat (mkApp2 (mkConst ``Nat.add) (.bvar 0) (.bvar 1)) .default, mkNatLit 1, .mdata {} (.lam `b nat (.bvar 0) .default)],
  #[.lam `f nat (.lam `g nat (mkApp (.bvar 1) (.bvar 0)) .default) .default, .bvar 1, .lam `h nat (.bvar 2) .default, mkNatLit 2]]

#eval show IO Unit from do
  let mut n := 0
  for e in terms do for args in argss do for start in big do for stop in big do
    -- what stands past the end reports: once for each kind of end is enough
    let past := e.hasLooseBVars && start < stop && args.size < stop
    if past && !(args.size == 1 && start < 2) then continue
    n := n + 1
    let r := e.instantiateBetaRevRange start stop args
    if past || r != e then IO.println s!"{e} {args} [{start}, {stop}): {r}"
  IO.println s!"{n} calls"
