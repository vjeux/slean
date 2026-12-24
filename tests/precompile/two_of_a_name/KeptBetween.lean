import Makes
import Takes
/-! Sees `Makes.r` and the function that `Takes` declares as `Makes.r._redArg`. -/
namespace KeptBetween
def callsR (n : Nat) : Nat := Makes.r n 1
def callsItsName (n : Nat) : Nat := Makes.r._redArg n
def closesOverB (n : UInt8) : UInt8 := Makes.app Makes.b n
def namesNone (n : Nat) : (Nat × UInt8 × List Nat × String) × (Nat × UInt8 × Nat × String) := (Makes.all n, Takes.all n)
end KeptBetween
