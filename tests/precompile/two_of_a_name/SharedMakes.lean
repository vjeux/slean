/-! Functions for which Lean's compiler makes others: `SharedMakes.r._redArg`, `SharedMakes.b._boxed`, `SharedMakes.fs._lam_0`, … -/
namespace SharedMakes
@[noinline] def app (f : UInt8 → UInt8) (n : UInt8) : UInt8 := f n
@[noinline] def r (n : Nat) (_unused : Nat) : Nat := n + 1
@[noinline] def b (n : UInt8) : UInt8 := n + 1
@[noinline] def fs : List (Nat → Nat) := [fun x => x + 7]
@[noinline] def word (n : Nat) : String := if n = 0 then "zero" else "some"
/-- What this module names is its own, whoever declares what. -/
def all (n : Nat) : Nat × UInt8 × List Nat × String := (r n 1, app b n.toUInt8, fs.map (· n), word n)
def often : Nat → UInt8 → UInt8
  | 0, s => s
  | k + 1, s => often k (app b s)
end SharedMakes
