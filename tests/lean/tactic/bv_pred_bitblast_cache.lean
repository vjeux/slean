import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Pred
/-!
spec 028 FR9: `BVPred.bitblast` (CEGAR's incremental `bitblastWithCache` path) extends Lean's own
AIG and `BVExpr.Cache` as stock Lean's compiled circuits do: predicates bitblasted one after
another through the cache they extend (hits on shared subterms within one predicate and from
earlier ones), every operator's circuit, `getLsbD` in and out of range. Each step's reference and
cache size, and the final AIG's nodes, must be stock Lean's.
-/
open Std.Sat Std.Tactic.BVDecide

def v8 (i : Nat) : BVExpr 8 := .var i
def v4 (i : Nat) : BVExpr 4 := .var i

def preds : List BVPred := [
  .bin (.bin (v8 0) .add (v8 1)) .eq (v8 2),
  .bin (.bin (v8 0) .add (v8 1)) .ult (.bin (v8 2) .mul (.const 3#8)),
  .getLsbD (.un (.rotateLeft 3) (v8 1)) 5,
  .getLsbD (v8 1) 9,
  .bin (.bin (v8 0) .udiv (v8 1)) .eq (.bin (v8 0) .umod (v8 3)),
  .bin (.shiftLeft (v8 0) (v4 1)) .ult (.arithShiftRight (v8 2) (v4 1)),
  .bin (.shiftRight (v8 3) (v4 2)) .eq (.un (.arithShiftRightConst 2) (v8 3)),
  .bin (.un .clz (v8 0)) .eq (.un .cpop (v8 1)),
  .bin (.un .reverse (v8 0)) .ult (.un (.rotateRight 5) (v8 2)),
  .bin (.extract 4 4 (.append (v4 0) (v4 1) rfl)) .eq (v4 2),
  .bin (.replicate 2 (v4 3) rfl) .eq (.bin (v8 0) .xor (.un .not (v8 1))),
  .bin (.bin (v8 0) .and (.const 0#8)) .eq (.bin (v8 1) .or (.const 255#8)),
  .bin (.bin (v8 0) .add (v8 1)) .eq (v8 2)
]

def showDecls (aig : AIG BVBit) : String :=
  " ".intercalate (aig.decls.toList.map fun
    | .false => "F"
    | .atom b => s!"A{b.var}.{b.w}.{b.idx.val}"
    | .gate l r => s!"G{l.val}:{r.val}")

def run : (aig : AIG BVBit) → BVExpr.Cache aig → List BVPred → List String →
    AIG BVBit × List String
  | aig, _, [], acc => (aig, acc.reverse)
  | aig, cache, p :: ps, acc =>
    let res := BVPred.bitblast aig ⟨p, cache⟩
    let ref := res.result.val.ref
    run res.result.val.aig res.cache ps
      (s!"{ref.gate}:{ref.invert} cache {res.cache.map.size}" :: acc)

#eval
  let (aig, steps) := run AIG.empty BVExpr.Cache.empty preds []
  (steps, aig.decls.size, showDecls aig)
