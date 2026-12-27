@[noinline, export slean_import_const_maps_checked] def Early.exported (a b : Nat) : Nat := a + b + 100
@[implemented_by Early.exported] def Early.implemented (a b : Nat) : Nat := a + b + 100
@[noinline] def Early.slow (a b : Nat) : Nat := b + a + 100
@[csimp] theorem Early.slow_eq : @Early.slow = @Early.exported := by
  funext a b; simp [Early.slow, Early.exported, Nat.add_comm]
@[noinline, export slean_record_command_end] def Early.small (a : UInt32) : UInt32 := a + 3
@[noinline] def SleanAbi.nativeHalf (n : Nat) : Nat := n + 100
@[noinline] def SleanAbi.floatToInt8 (n : UInt8) : UInt8 := n + 50
@[noinline] def «Nat.add» (a b : Nat) : Nat := a * b + 7
@[noinline] def Early.apply (f : Nat → Nat → Nat) (a b : Nat) : Nat := f a b
@[noinline] def Early.apply32 (f : UInt32 → UInt32) (a : UInt32) : UInt32 := f a
@[noinline] def Early.apply8 (f : UInt8 → UInt8) (a : UInt8) : UInt8 := f a

@[noinline] def Early.all (n : Nat) : List Nat :=
  [Early.exported n 3, Early.implemented n 3, Early.slow n 3, SleanAbi.nativeHalf n, «Nat.add» n 3,
    (Early.small n.toUInt32).toNat, (SleanAbi.floatToInt8 n.toUInt8).toNat,
    Early.apply Early.exported n 3, Early.apply Early.implemented n 3, Early.apply Early.slow n 3,
    Early.apply «Nat.add» n 3, (Early.apply32 Early.small n.toUInt32).toNat,
    (Early.apply8 SleanAbi.floatToInt8 n.toUInt8).toNat]

@[noinline] def Early.often (k : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:k] do s := (s + (Early.all i).foldl (· + ·) 0) % 1000003
  return s
