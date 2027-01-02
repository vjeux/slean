import Others
namespace Hidden
@[noinline] def gcd (a b : Nat) : Nat := gcds (· + 1) a b
@[noinline] def mul (a b : Nat) : Nat := products (· + 1) a b
@[noinline] def append (s t : String) : String := joined (· + 1) s t 3
@[noinline] def pop (a : Array Nat) : Nat := popped (· + 1) a
@[noinline] def push (s : String) : Nat := pushed (· + 1) s
@[noinline] def word (n : Nat) : UInt64 := words (· + 1) n
@[noinline] def lt (s t : String) : Nat := less (· + 1) s t
end Hidden
