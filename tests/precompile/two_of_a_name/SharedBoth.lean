/-! `Both.b`, and the one beside it, where the C compiler has them. -/
namespace SharedBoth
@[noinline] def app (f : UInt8 → UInt8) (n : UInt8) : UInt8 := f n
@[noinline] def b (n : UInt8) : UInt8 := n + 1
def b._boxed (n : UInt8) : UInt8 := n + 100
@[noinline] def clear (n : Nat) : Nat := n * 2
end SharedBoth
