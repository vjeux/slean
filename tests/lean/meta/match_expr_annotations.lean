import Lean
open Lean Meta Grind Arith

/-!
spec 027 FR5: ported code that Lean writes with `match_expr`/`let_expr` matches as Lean's compiled
form does: `Expr.cleanupAnnotations` on the discriminant and on every function prefix of its
application spine, the arguments as they are. Annotated discriminants (`mdata`, `optParam`,
`outParam`) and an annotated function prefix match; an annotation on an argument is kept. The
recognizers below are ported (crates/slean-grind/ports.txt), so their results print slean's
matching.
-/

def nat : Expr := mkConst ``Nat
def lit (n : Nat) : Expr := mkRawNatLit n
def two : Expr := mkApp3 (mkConst ``OfNat.ofNat [0]) nat (lit 2) (mkApp (mkConst ``instOfNatNat) (lit 2))
def md (e : Expr) : Expr := mkMData {} e
def instAdd : Expr := mkApp2 (mkConst ``instHAdd [0]) nat (mkConst ``instAddNat)
def add (a b : Expr) : Expr := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat instAdd a b

-- An `mdata` discriminant.
#eval isNatNum two
#eval isNatNum (md two)
#eval isNatNum? (md (md two))
-- `optParam α v` is `α`; `outParam α` is `α`.
#eval isNatNum (mkApp2 (mkConst ``optParam [1]) (md two) nat)
#eval isNatNum? (mkApp (mkConst ``outParam [1]) two)
-- An annotated function prefix: `(mdata (HAdd.hAdd Nat Nat Nat inst a)) b`.
#eval isNatAdd (mkApp (md (mkApp5 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat instAdd two)) two)
-- An annotated instance argument is matched through its own `let_expr`.
#eval isNatAdd (add two two)
#eval isNatAdd (mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat (md instAdd) two two)
-- Arguments keep their annotations.
#eval (isNatAdd? (add (md two) two)).map fun (a, _) => a.isMData
-- `isNatType` is `Expr.isConstOf`, which does not look through annotations.
#eval isNatType (md nat)
#eval isArithTerm (md (add two two))
