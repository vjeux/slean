import Lean

/-! spec 027 FR72: Lean 4.37 has a table of the algebraic structures of `Int`, `Nat` and `Prop`, and `grind`'s simprocs go by it, whatever
instance a file gives a higher priority, and whether or not a search would find one. -/

open Lean Meta Grind.Arith

@[instance_reducible] def mySemiring : Lean.Grind.Semiring Int := inferInstance
attribute [instance 10000] mySemiring
@[instance_reducible] def myRing : Lean.Grind.Ring Int := inferInstance
attribute [instance 10000] myRing
@[instance_reducible] def myNats : Lean.Grind.Semiring Nat := inferInstance
attribute [instance 10000] myNats

-- `Prop` has none, even where a file says so
axiom propositions : Lean.Grind.Semiring Prop
attribute [instance 10000] propositions
instance : HPow Prop Nat Prop := ⟨fun p _ => p⟩

-- (a type of the file's own is in no table)
structure Own where
  val : Int
axiom own : Lean.Grind.Field Own
attribute [instance] own
axiom ofNats : NatCast Own
attribute [instance] ofNats
axiom ofInts : IntCast Own
attribute [instance] ofInts

/-- What the simproc `decl` alone makes of `e`, and by which proof. -/
def says (decl : Name) (e : MetaM Expr) : MetaM Unit := do
  let e ← e
  let procs ← ({} : Simprocs).add decl (post := true)
  let (r, _) ← simp e (← Simp.mkContext {} (simpTheorems := #[{}])) (simprocs := #[procs])
  logInfo m!"{e} ==> {r.expr}\n{(r.proof?.map toString).getD "no proof"}"

run_meta for ty in [``Int, ``Nat, ``Own] do
  says ``normNatCastNum do mkAppOptM ``NatCast.natCast #[mkConst ty, none, mkNatLit 3]
run_meta for ty in [``Int, ``Own] do
  for k in [(3 : Int), -3, 0] do
    says ``normIntCastNum do mkAppOptM ``IntCast.intCast #[mkConst ty, none, toExpr k]
run_meta for k in [0, 1, 2] do
  for (ty, x) in [(mkConst ``Int, toExpr (5 : Int)), (mkConst ``Nat, mkNatLit 5), (mkSort 0, mkConst ``True)] do
    says ``expandPow01 do mkAppOptM ``HPow.hPow #[ty, mkConst ``Nat, ty, none, x, mkNatLit k]

#synth Lean.Grind.Semiring Int
run_meta for cls in [``Lean.Grind.Semiring, ``Lean.Grind.Ring, ``Lean.Grind.Field, ``Lean.Grind.CommRing] do
  for ty in [mkConst ``Int, mkConst ``Nat, mkSort 0] do
    logInfo m!"{cls} {ty}: {← Sym.synthInstanceMeta? (mkApp (mkConst cls [0]) ty)}"

example (x y : Int) (h : ((3 : Nat) : Int) + x = y) : y - x = 3 := by grind

-- no search may have an answer here, and `grind` goes on by the tables
example (x y : BitVec 64) (c : BitVec 1) :
    let s := Int.ofNat x.toNat + Int.ofNat y.toNat + Int.ofNat c.toNat
    let l := BitVec.ofInt 64 s
    let h := BitVec.ofInt 1 (s >>> 64)
    s = Int.ofNat l.toNat + 2^64 * Int.ofNat h.toNat := by
  set_option synthInstance.maxSize 0 in
  grind

example (x : BitVec 16) (n : Nat) : Int.ofNat (x <<< n).toNat = Int.ofNat x.toNat * 2 ^ n % 2 ^ 16 := by
  set_option synthInstance.maxSize 0 in
  grind
