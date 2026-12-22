import P
import Q
namespace First
@[noinline] def both (n : Nat) : Nat := N.f n 1 * 1000 + N.f._redArg n
@[noinline] def byTheorem (n : Nat) : Nat := N.byTheorem n
@[noinline] def byAttribute (n : Nat) : Nat := N.byAttribute n
@[noinline] def byInline (n : Nat) : Nat := N.byInline n
@[noinline] def bytes (n : UInt8) : UInt8 := B.f n 1
@[noinline] def closesOverObjects (n : Nat) : Nat := N.app B.f._redArg n
@[noinline] def closes (x : UInt8) : UInt8 := G.app G.g x
@[noinline] def closesOverIt (x : UInt8) : UInt8 := G.app G.g._boxed x
@[noinline] def callsIt (x : UInt8) : UInt8 := G.g._boxed x
@[noinline] def arrays (x : Nat) : Array Nat := A.app A.g x
@[noinline] def arraysOfIt (x : Nat) : Array Nat := A.app A.g._boxed x
/-- These are clear: one function has the name. -/
@[noinline] def clear (n : Nat) : List Nat := [(G.g n.toUInt8).toNat, other n, (A.g #[] n).size]
end First
