import Lean
open Lean

/-! spec 014 FR43: Lean v4.34.1's kernel evaluates `Lean.reduceBool c` and `Lean.reduceNat c` by
running `c`'s compiled code: on `addDecl`, and in `Kernel.isDefEq` and `Kernel.whnf`. -/

def f (n : Nat) : Bool := n == 3
def c : Bool := f 3
def d : Bool := f 4
def n : Nat := 6 * 7

/-- `ofReduceBool b true (Eq.refl true) : b = true`, which the kernel checks by running `b`'s code. -/
def byNative (thm b : Name) : CoreM Unit := do
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst b) (mkConst ``Bool.true)
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let pf := mkApp3 (mkConst ``Lean.ofReduceBool) (mkConst b) (mkConst ``Bool.true) refl
  addDecl (.thmDecl { name := thm, levelParams := [], type := ty, value := pf })

-- `c`'s code computes `true`: accepted (`d`'s computes `false`: `Kernel.isDefEq` below).
#eval byNative `c_true ``c
#print axioms c_true

#eval show CoreM Unit from do
  let env ← getEnv
  let b := mkApp (mkConst ``Lean.reduceBool) (mkConst ``c)
  IO.println (← ofExceptKernelException (Kernel.isDefEq env {} b (mkConst ``Bool.true)))
  let b := mkApp (mkConst ``Lean.reduceBool) (mkConst ``d)
  IO.println (← ofExceptKernelException (Kernel.isDefEq env {} b (mkConst ``Bool.true)))
  let m := mkApp (mkConst ``Lean.reduceNat) (mkConst ``n)
  IO.println (← ofExceptKernelException (Kernel.whnf env {} m))
