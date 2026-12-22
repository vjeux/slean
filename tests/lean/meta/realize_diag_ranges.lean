import Lean
open Lean Meta

/-! realizeValue / realizeConst diagnostics against Lean: messages logged inside a realization
are reported at each caller's range (setAllDiagRanges), and a realized value is shared by the
second call. -/

def foo := 1

structure MyKey where
  n : Nat
deriving BEq, Hashable, TypeName

structure MyVal where
  v : Nat
deriving TypeName

#eval show MetaM Unit from do
  let v ← realizeValue ``foo (MyKey.mk 1) (do logWarning "inside realization"; return MyVal.mk 5)
  IO.println s!"value {v.v}"

#eval show MetaM Unit from do
  let v ← realizeValue ``foo (MyKey.mk 1) (do logWarning "not run again"; return MyVal.mk 6)
  IO.println s!"value again {v.v}"
