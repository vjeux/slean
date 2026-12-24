import SharedBoth
/-! What closes over `SharedBoth.b`, a constant among it: its boxed version. -/
namespace SharedUses
@[noinline] def callsB (n : UInt8) : UInt8 := SharedBoth.b n
@[noinline] def closesOverB (n : UInt8) : UInt8 := SharedBoth.app SharedBoth.b n
def kept : UInt8 := closesOverB 3
@[noinline] def readsKept (n : UInt8) : UInt8 := kept + n
end SharedUses
