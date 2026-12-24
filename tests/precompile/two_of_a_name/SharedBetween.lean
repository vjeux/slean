import SharedMakes
import SharedTakes
/-! Sees `SharedMakes.r` and the function that `SharedTakes` declares as `SharedMakes.r._redArg`. -/
namespace SharedBetween
def callsR (n : Nat) : Nat := SharedMakes.r n 1
def callsItsName (n : Nat) : Nat := SharedMakes.r._redArg n
def closesOverB (n : UInt8) : UInt8 := SharedMakes.app SharedMakes.b n
def namesNone (n : Nat) : (Nat × UInt8 × List Nat × String) × (Nat × UInt8 × Nat × String) := (SharedMakes.all n, SharedTakes.all n)
end SharedBetween
