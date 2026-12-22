module
public import Base
import Cee.Hid
initialize add "Cee"
@[extern "cee_inc"] public def inc (a : UInt32) : UInt32 := a + 1
@[extern "cee_ahead"] public opaque callsAhead (a : UInt32) : UInt32
@[extern "cee_apply"] public opaque apply (f : Nat → Nat) (n : Nat) : Nat
@[extern "cee_mix"] public opaque mix (a : UInt8) (b : Float) (c : UInt64) (d : UInt16) : Float
@[extern "cee_dec"] public opaque dec (a : UInt32) : UInt32
@[extern c inline "#1 + 5"] public opaque inlined (a : UInt32) : UInt32
@[noinline] public def viaCee (a : UInt32) : UInt32 := inc a
@[noinline] public def viaDec (a : UInt32) : UInt32 := dec a
@[noinline] public def viaHid (n : Nat) : Nat := helper n
@[noinline] public def tickCee : BaseIO Nat := tick 1
@[noinline] public def earlyCee (k : Nat) : List String := early k
@[noinline] public def funs (_ : Unit) : List (Nat → Nat) := [twice (· + 1), fun n => (inc n.toUInt32).toNat]
public def atCee : List String := now 13
