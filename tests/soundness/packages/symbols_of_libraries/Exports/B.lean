import Exports.A

@[extern "symbols_of_libraries_any"] def keepOf (_α : Type) (x : Nat) : Nat := x + 1
@[extern "symbols_of_libraries_two"] def twoOf (x : UInt16) (_h : True) (y : UInt16) : UInt16 := x + y
@[noinline] def usesExports (n : Nat) : List Nat := [keepOf Bool n, (twoOf n.toUInt16 trivial 5).toNat]
