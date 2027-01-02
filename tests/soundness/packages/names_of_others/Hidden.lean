import Others
namespace Hidden
@[noinline] def call (n : Nat) : Nat := small n * 2
@[noinline] def closure (n : Nat) : Nat := twice (· + 1) n
@[noinline] def raised (n : Nat) : String := n.toSuperscriptString
@[noinline] def less (a b : Nat) : Bool := a % 5 < b % 5
@[noinline] def sorted (n : Nat) : Nat := ((List.range n).mergeSort less).length
@[noinline] def sine (x : Float) : Float := _root_.sine x * 2
@[noinline] def failed (s : String) : String := (_root_.failed s).push '!'
@[noinline] def squared (n : Nat) : Nat := _root_.squared n + 1
end Hidden
