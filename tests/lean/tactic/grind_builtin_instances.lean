import Lean
/-!
spec 027 FR27: `grind`'s normalizer writes core's instance of an arithmetic operation of `Nat` or `Int`, whatever instance a user gave a
higher priority: `Sym.synthInstanceMeta?` asks its table of built-in instances first. slean's asked the instances alone, and normalized
`(IntCast.intCast (-5) : Int)` to `-5` with the user's `Neg Int`. Each simproc by itself, then all of them, then `grind`, which some of
these instances stop in Lean too.
-/
open Lean Meta

instance (priority := 5000) uNatAdd : Add Nat := ⟨Nat.add⟩
instance (priority := 5000) uNatMul : Mul Nat := ⟨Nat.mul⟩
instance (priority := 5000) uNatSub : Sub Nat := ⟨Nat.sub⟩
instance (priority := 5000) uNatDiv : Div Nat := ⟨Nat.div⟩
instance (priority := 5000) uNatMod : Mod Nat := ⟨Nat.mod⟩
instance (priority := 5000) uNatPow : Pow Nat Nat := ⟨Nat.pow⟩
instance (priority := 5000) uNatNatPow : NatPow Nat := ⟨Nat.pow⟩
instance (priority := 5000) uNatHAdd : HAdd Nat Nat Nat := ⟨Nat.add⟩
instance (priority := 5000) uNatHMul : HMul Nat Nat Nat := ⟨Nat.mul⟩
instance (priority := 5000) uNatHSub : HSub Nat Nat Nat := ⟨Nat.sub⟩
instance (priority := 5000) uNatHDiv : HDiv Nat Nat Nat := ⟨Nat.div⟩
instance (priority := 5000) uNatHMod : HMod Nat Nat Nat := ⟨Nat.mod⟩
instance (priority := 5000) uNatHPow : HPow Nat Nat Nat := ⟨Nat.pow⟩
instance (priority := 5000) uNatLT : LT Nat := ⟨Nat.lt⟩
instance (priority := 5000) uNatLE : LE Nat := ⟨Nat.le⟩
instance (priority := 5000) uNatOfNat (n : Nat) : OfNat Nat n := ⟨n⟩
instance (priority := 5000) uIntAdd : Add Int := ⟨Int.add⟩
instance (priority := 5000) uIntMul : Mul Int := ⟨Int.mul⟩
instance (priority := 5000) uIntSub : Sub Int := ⟨Int.sub⟩
instance (priority := 5000) uIntDiv : Div Int := ⟨Int.ediv⟩
instance (priority := 5000) uIntMod : Mod Int := ⟨Int.emod⟩
instance (priority := 5000) uIntNeg : Neg Int := ⟨Int.neg⟩
instance (priority := 5000) uIntPow : Pow Int Nat := ⟨Int.pow⟩
instance (priority := 5000) uIntNatPow : NatPow Int := ⟨Int.pow⟩
instance (priority := 5000) uIntHAdd : HAdd Int Int Int := ⟨Int.add⟩
instance (priority := 5000) uIntHMul : HMul Int Int Int := ⟨Int.mul⟩
instance (priority := 5000) uIntHSub : HSub Int Int Int := ⟨Int.sub⟩
instance (priority := 5000) uIntHDiv : HDiv Int Int Int := ⟨Int.ediv⟩
instance (priority := 5000) uIntHMod : HMod Int Int Int := ⟨Int.emod⟩
instance (priority := 5000) uIntHPow : HPow Int Nat Int := ⟨Int.pow⟩
instance (priority := 5000) uIntLT : LT Int := ⟨Int.lt⟩
instance (priority := 5000) uIntLE : LE Int := ⟨Int.le⟩
instance (priority := 5000) uIntOfNat (n : Nat) : OfNat Int n := ⟨Int.ofNat n⟩
instance (priority := 5000) uNatCast : NatCast Int := ⟨Int.ofNat⟩
instance (priority := 5000) uIntCast : IntCast Int := ⟨fun x => x⟩

/-- What each of `grind`'s arithmetic simprocs makes of `e`, and what its normalizer makes. -/
def show_ (e : Expr) : MetaM Unit := do
  let simprocs := #[`Lean.Meta.Grind.Arith.expandPow01, `Lean.Meta.Grind.Arith.expandDiv,
    `Lean.Meta.Grind.Arith.normNatAddInst, `Lean.Meta.Grind.Arith.normNatMulInst, `Lean.Meta.Grind.Arith.normNatSubInst,
    `Lean.Meta.Grind.Arith.normNatDivInst, `Lean.Meta.Grind.Arith.normNatModInst, `Lean.Meta.Grind.Arith.normNatPowInst,
    `Lean.Meta.Grind.Arith.normNatOfNatInst, `Lean.Meta.Grind.Arith.normIntNegInst, `Lean.Meta.Grind.Arith.normIntAddInst,
    `Lean.Meta.Grind.Arith.normIntMulInst, `Lean.Meta.Grind.Arith.normIntSubInst, `Lean.Meta.Grind.Arith.normIntDivInst,
    `Lean.Meta.Grind.Arith.normIntModInst, `Lean.Meta.Grind.Arith.normIntPowInst, `Lean.Meta.Grind.Arith.normNatCastInst,
    `Lean.Meta.Grind.Arith.normIntOfNatInst, `Lean.Meta.Grind.Arith.normNatCastNum, `Lean.Meta.Grind.Arith.normIntCastNum,
    `Lean.Meta.Grind.Arith.normPowRatInt, `Lean.Meta.Grind.Arith.normFieldInv]
  let ctx ← Simp.mkContext
  for p in simprocs do
    let s ← ({} : Simprocs).add p (post := false)
    let (r, _) ← simp e ctx (simprocs := #[s])
    if r.expr != e then
      IO.println s!"{p.getString!}: {← withOptions (·.setBool `pp.explicit true) <| ppExpr r.expr}"
  let s ← Grind.Arith.addSimproc {}
  let (r, _) ← simp e ctx (simprocs := #[s])
  IO.println s!"all: {← withOptions (·.setBool `pp.explicit true) <| ppExpr r.expr}"

run_meta do
  let nat := mkConst ``Nat
  let int := mkConst ``Int
  withLocalDeclD `n nat fun n => withLocalDeclD `x int fun x => do
    let z := Level.zero
    let bin (h op : Name) (α β γ i a b : Expr) := mkAppN (mkConst (h ++ op) [z, z, z]) #[α, β, γ, i, a, b]
    let inst (u : Name) := mkConst u
    let k (α : Expr) (u : Name) (n : Nat) := mkApp3 (mkConst ``OfNat.ofNat [z]) α (mkRawNatLit n) (mkApp (mkConst u) (mkRawNatLit n))
    let three := k nat `uNatOfNat 3
    let five := k int `uIntOfNat 5
    let neg5 := mkApp3 (mkConst ``Neg.neg [z]) int (inst `uIntNeg) five
    let std5 := mkIntLit (-5)
    for e in #[bin `HAdd `hAdd nat nat nat (inst `uNatHAdd) n three, bin `HMul `hMul nat nat nat (inst `uNatHMul) n three,
        bin `HSub `hSub nat nat nat (inst `uNatHSub) n three, bin `HDiv `hDiv nat nat nat (inst `uNatHDiv) n three,
        bin `HMod `hMod nat nat nat (inst `uNatHMod) n three, bin `HPow `hPow nat nat nat (inst `uNatHPow) n three,
        bin `HAdd `hAdd int int int (inst `uIntHAdd) x five, bin `HMul `hMul int int int (inst `uIntHMul) x neg5,
        bin `HSub `hSub int int int (inst `uIntHSub) x std5, bin `HDiv `hDiv int int int (inst `uIntHDiv) x five,
        bin `HMod `hMod int int int (inst `uIntHMod) x five, bin `HPow `hPow int nat int (inst `uIntHPow) x three,
        bin `HPow `hPow int nat int (inst `uIntHPow) x (k nat `uNatOfNat 0), bin `HPow `hPow int nat int (inst `uIntHPow) x (k nat `uNatOfNat 1),
        three, five, neg5, std5,
        mkApp3 (mkConst ``NatCast.natCast [z]) int (inst `uNatCast) n, mkApp3 (mkConst ``NatCast.natCast [z]) int (inst `uNatCast) three,
        mkApp3 (mkConst ``NatCast.natCast [z]) nat (mkConst ``instNatCastNat) (mkNatLit 7),
        mkApp3 (mkConst ``IntCast.intCast [z]) int (inst `uIntCast) five, mkApp3 (mkConst ``IntCast.intCast [z]) int (inst `uIntCast) neg5,
        mkApp3 (mkConst ``IntCast.intCast [z]) int (mkConst ``instIntCastInt) std5,
        mkApp3 (mkConst ``IntCast.intCast [z]) (mkConst ``Rat) (mkConst ``Rat.instIntCast) std5] do
      IO.println s!"-- {← ppExpr e}"
      show_ e

example (x y : Int) (h : 2 * x + 3 * y = 7) (h1 : 0 < x) (h2 : 0 < y) : x = 2 := by grind
example (x y : Int) (h : x = -5) (h' : y = x - 3) : y + 8 = 0 := by grind
example (n m : Nat) (h : n = m + 3) : n - 3 = m := by grind
example (n m : Nat) (h : n = 2 ^ 3) : n % 3 = 2 := by grind
example (x : Int) (h : x ^ 2 = 4) : x * x * x = 4 * x := by grind
set_option pp.explicit true in
set_option trace.grind.assert true in
example (x : Int) (h : ((-5 : Int) : Int) = x) : x + 5 = 0 := by grind

/-! The other normalizer. -/
set_option backward.grind.normalizer false
example (x y : Int) (h : 2 * x + 3 * y = 7) (h1 : 0 < x) (h2 : 0 < y) : x = 2 := by grind
example (x y : Int) (h : x = -5) (h' : y = x - 3) : y + 8 = 0 := by grind
example (x : Int) (h : x ^ 2 = 4) : x * x * x = 4 * x := by grind
set_option pp.explicit true in
set_option trace.grind.assert true in
example (x : Int) (h : ((-5 : Int) : Int) = x) : x + 5 = 0 := by grind
