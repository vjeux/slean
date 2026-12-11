/-!
Syntax, macros and elaborators defined in the file and used right away: their parsers and
macro functions run interpreted, through stub closures called from native code, and their string
literals end up in syntax trees that later code compares by address. Each command must charge
the same heartbeats with Lean's C++ interpreter and with slean-ir.
-/

def f (x y : Nat) := x + 2*y

namespace Foo

local infix:65 (priority := high) "+" => f

theorem ex1 (x y : Nat) : x + y = f x y := rfl

end Foo

syntax "myterm" : term
macro_rules | `(myterm) => `(42 + 1)

#eval myterm

open Lean Elab Term in
elab "myelab" : term => do
  return mkNatLit 7

#eval myelab + 1

declare_syntax_cat arith
syntax num : arith
syntax arith "+" arith : arith
syntax "[arith|" arith "]" : term
macro_rules
  | `([arith| $n:num]) => `($n)
  | `([arith| $a + $b]) => `([arith| $a] + [arith| $b])

#eval [arith| 1 + 2 + 3]

notation "‖" x "‖" => x * x

#eval ‖(3 : Nat)‖
