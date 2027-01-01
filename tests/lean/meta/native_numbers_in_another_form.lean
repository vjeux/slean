import Lean
open Lean Meta

/-!
`unsafe` code can make an object of a number that Lean has as a scalar, which is another number to Lean then. The kernel of v4.34.1 and older takes the answer of compiled code for
`Lean.reduceNat c`, and so does `Meta`: the number that the digits say isn't what they get.
-/

set_option linter.deprecated false

unsafe def asNatImpl (i : Int) : Nat := unsafeCast i
@[implemented_by asNatImpl] def asNat (i : Int) : Nat := i.toNat

def odd : Nat := asNat (2 ^ 31 + 5)
def below : Nat := asNat (-(2 ^ 64 + 5))
def usual : Nat := 2 ^ 70 + 1

def asks (c : Name) (v : Nat) : MetaM Unit := do
  let n := mkApp (mkConst ``Lean.reduceNat) (mkConst c)
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) n (mkRawNatLit v)
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit v)
  let isIt ← match (← getEnv).toKernelEnv.addDeclCore 0 1000 (.thmDecl { name := `t, levelParams := [], type, value }) none with
    | .ok _ => pure "yes"
    | .error _ => pure "no"
  let isItToMeta ← try (if ← isDefEq n (mkRawNatLit v) then pure "yes" else pure "no") catch _ => pure "no"
  logInfo m!"{c}, {v}: {isIt}, {isItToMeta}"

run_meta asks `odd (2 ^ 31 + 5)
run_meta asks `below (2 ^ 64 + 5)
run_meta asks `below 5
run_meta asks `usual (2 ^ 70 + 1)
run_meta asks `usual (2 ^ 70 + 2)
