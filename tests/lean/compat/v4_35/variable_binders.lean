/-!
spec 036 FR3: up to Lean v4.35.0 the `variable` command has no visibility
modifier, so its syntax node is the keyword followed by the binders (v4.36
puts an optional visibility first). Each shape declares its binders.
-/

variable {C : Type} [LE C] (x : C)
theorem foo : x = x := rfl

variable (n : Nat) {m : Nat}
def addBoth := n + m

#check @foo
#check @addBoth
#eval addBoth 2 (m := 3)
