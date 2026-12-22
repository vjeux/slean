@[noinline, export slean_abi_hook_original] def Ways.exported (a b : Nat) : Nat := a + b + 100
@[implemented_by Ways.exported] def Ways.implemented (a b : Nat) : Nat := a + b + 100
@[noinline] def Ways.slow (a b : Nat) : Nat := b + a + 100
@[csimp] theorem Ways.slow_eq : @Ways.slow = @Ways.exported := by
  funext a b; simp [Ways.slow, Ways.exported, Nat.add_comm]
@[noinline, export slean_record_command_begin] def Ways.small (a : UInt32) : UInt32 := a + 3
@[noinline] def SleanAbi.nativeHalf (n : Nat) : Nat := n + 100
@[noinline] def SleanAbi.floatToInt8 (n : UInt8) : UInt8 := n + 50
@[noinline] def «Nat.add» (a b : Nat) : Nat := a * b + 7
@[noinline] def Ways.apply (f : Nat → Nat → Nat) (a b : Nat) : Nat := f a b
@[noinline] def Ways.apply32 (f : UInt32 → UInt32) (a : UInt32) : UInt32 := f a
@[noinline] def Ways.apply8 (f : UInt8 → UInt8) (a : UInt8) : UInt8 := f a

@[noinline] def Ways.all (n : Nat) : List Nat :=
  [Ways.exported n 3, Ways.implemented n 3, Ways.slow n 3, SleanAbi.nativeHalf n, «Nat.add» n 3,
    (Ways.small n.toUInt32).toNat, (SleanAbi.floatToInt8 n.toUInt8).toNat,
    Ways.apply Ways.exported n 3, Ways.apply Ways.implemented n 3, Ways.apply Ways.slow n 3,
    Ways.apply «Nat.add» n 3, (Ways.apply32 Ways.small n.toUInt32).toNat,
    (Ways.apply8 SleanAbi.floatToInt8 n.toUInt8).toNat]

@[noinline] def Ways.often (k : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:k] do s := (s + (Ways.all i).foldl (· + ·) 0) % 1000003
  return s
