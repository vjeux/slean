import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Substructure
import Std.Tactic.BVDecide.Reflect
/-!
spec 028 FR9: `BVLogicalExpr.bitblastWithCache` (CEGAR's incremental bitblasting) extends Lean's own AIG and, since
v4.37, two caches: of expressions, and of formulas. A formula met again, in the same formula or by a later call, is
bitblasted once. Each step's reference, what the cache of formulas says for the formula, both caches' sizes and the order in
which the one of formulas lists its references, and the final AIG's nodes, must be stock Lean's.

A formula that has the one below it twice, 60 deep, takes 2^60 steps without the cache: by the caches of the calls, by
`BVLogicalExpr.bitblast`, and by `verifyBVExpr`, which `bv_decide`'s proofs evaluate.
-/
open Std.Sat Std.Tactic.BVDecide

def v8 (i : Nat) : BVExpr 8 := .var i
def eq (a b : BVExpr 8) : BVLogicalExpr := .literal (.bin a .eq b)
def ult (a b : BVExpr 8) : BVLogicalExpr := .literal (.bin a .ult b)
def bit (i j : Nat) : BVLogicalExpr := .literal (.getLsbD (v8 i) j)

def a : BVLogicalExpr := eq (.bin (v8 0) .add (v8 1)) (v8 2)
/-- Equal to `a`, another object. -/
def a' : BVLogicalExpr := eq (.bin (v8 0) .add (v8 1)) (v8 (Nat.succ 1))
def b : BVLogicalExpr := ult (v8 0) (v8 1)

def deep (e : BVLogicalExpr) : Nat → BVLogicalExpr
  | 0 => e
  | n + 1 =>
    let e := deep e n
    match n % 4 with
    | 0 => .gate .and (.not e) (.gate .or e (bit n 3))
    | 1 => .gate .xor (.gate .beq e (bit n 2)) (.not e)
    | 2 => .ite e (bit n 1) (.not e)
    | _ => .gate .or (.ite (bit n 0) e (.not e)) (.gate .and (bit n 7) e)

/-- (One object for each place it is at: Lean compares two of them step by step, without end.) -/
def deepest : BVLogicalExpr := deep b 60

def formulas : List BVLogicalExpr := [
  .const true, .const false, a, a', .not a, .not (.not a'),
  .gate .and a b, .gate .and b a', .gate .or (.not a) (.gate .xor b a), .gate .beq (.gate .and a b) (.gate .and b a),
  .ite a b (.not b), .ite (.const false) a b, .ite b (.gate .xor a a') (.const true), .gate .xor (bit 1 9) (bit 1 7),
  deepest, .not deepest, .gate .and deepest b, deep a 5, eq (.bin (v8 0) .add (v8 1)) (.bin (v8 0) .mul (v8 1))]

def ref {aig : AIG BVBit} (r : AIG.Ref aig) : String := s!"{r.gate}:{r.invert}"

def step {aig : AIG BVBit} (e : BVLogicalExpr) (r : BVLogicalExpr.Return aig) : String :=
  let of := match r.cache.get? e with | some r => ref r | none => "none"
  let known := r.cache.map.toList.map (·.2.val)
  let some := if known.length ≤ 12 then s!"{known}" else s!"{known.length} of sum {known.foldl (· * 31 + · % 1000003) 7 % 1000003}"
  s!"{ref r.result.val.ref} known as {of}, expressions {r.cache.exprs.map.size}, formulas {some}"

def showDecls (aig : AIG BVBit) : String :=
  " ".intercalate (aig.decls.toList.map fun
    | .false => "F"
    | .atom b => s!"A{b.var}.{b.w}.{b.idx.val}"
    | .gate l r => s!"G{l.val}:{r.val}")

/-- `goCache` for each, or `go` where `alone`, which neither looks the formula up nor keeps it. -/
def run (alone : Bool) (aig : AIG BVBit) (cache : BVLogicalExpr.Cache aig) (es : List BVLogicalExpr)
    (said : List String) : AIG BVBit × List String :=
  match es with
  | [] => (aig, said.reverse)
  | e :: es =>
    let r := if alone then BVLogicalExpr.bitblastWithCache.go aig e cache else e.bitblastWithCache aig cache
    run alone r.result.val.aig r.cache es (step e r :: said)

def tell (alone : Bool) (es : List BVLogicalExpr) : IO Unit := do
  let (aig, steps) := run alone AIG.empty .empty es []
  for s in steps do IO.println s
  IO.println s!"{aig.decls.size} nodes: {showDecls aig}"

#eval tell false formulas
#eval tell true formulas
#eval tell true formulas.reverse
#eval
  let e := (deep a 60).bitblast
  (e.aig.decls.size, e.ref.gate, e.ref.invert)
#eval (Reflect.verifyBVExpr (deep a 60) "", Reflect.verifyBVExpr (deep b 60) "1 0 0\n")
