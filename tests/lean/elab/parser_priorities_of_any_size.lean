import Lean
/-! Of two syntaxes that match the same text, the one of the greater priority is taken, whatever the
size of the two numbers (spec 023 FR96; `longestMatchStep` compares them as `Nat`s): two past 2^63
were one priority, and the text ambiguous. -/

macro (priority := 200) "small" : term => `(1)
macro (priority := 4294967296) "small" : term => `(2)
#eval small

macro (priority := 18446744073709551617) "big" : term => `(1)
macro (priority := 18446744073709551616) "big" : term => `(2)
#eval big
macro (priority := 9223372036854775808) "word" : term => `(1)
macro (priority := 9223372036854775809) "word" : term => `(2)
#eval word

syntax (priority := 9223372036854775807) "tac" : tactic
syntax (priority := 9223372036854775808) "tac" num ? : tactic
macro_rules | `(tactic| tac $[$n]?) => `(tactic| trivial)
example : True := by tac

notation:max (priority := 100000000000000000001) "nota" => 1
notation:max (priority := 100000000000000000000) "nota" => 2
#eval nota

/-! The same number twice is one priority still. -/

macro (priority := 18446744073709551616) "same" : term => `((1 : Nat))
macro (priority := 18446744073709551616) "same" : term => `((2 : Nat))
#check same
