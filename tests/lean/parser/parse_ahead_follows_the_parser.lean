/-!
spec 045 FR12: slean parses a command while the command before it elaborates, and keeps that parse
only when the command before left everything a parse reads as it was. Each command here changes
what the next command's parse reads (a notation's tokens, a namespace's scoped notation, the open
namespaces, a syntax extension, a new syntax category) and the next one uses it: a parse made ahead
and kept regardless would fail where Lean's own parse succeeds.
-/

notation "⟪" x "⟫" => x + 1
example : ⟪1⟫ = 2 := rfl

namespace ParseAhead
scoped notation "⟦" x "⟧" => x * 2
example : ⟦3⟧ = 6 := rfl
end ParseAhead

open ParseAhead in
example : ⟦4⟧ = 8 := rfl

open ParseAhead
example : ⟦5⟧ = 10 := rfl

syntax "twice! " term : term
macro_rules | `(twice! $x) => `($x + $x)
example : (twice! 2) = 4 := rfl

declare_syntax_cat parse_ahead_cat
syntax num : parse_ahead_cat
syntax "[pa|" parse_ahead_cat "]" : term
macro_rules | `([pa| $n:num]) => `($n)
example : [pa| 7] = 7 := rfl

infixl:65 " +++ " => fun (a b : Nat) => a + b + 1
example : 1 +++ 2 = 4 := rfl

section
local notation "oneLocal" => (1 : Nat)
example : oneLocal + oneLocal = 2 := rfl
end

/-- error: Unknown identifier `oneLocal` -/
#guard_msgs in
#check oneLocal

#check ⟪2⟫
