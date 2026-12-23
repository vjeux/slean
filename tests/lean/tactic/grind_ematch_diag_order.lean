/-!
spec 023 FR92: grind's E-matching diagnostics list their instances in Lean's order: the cost and
branching sorts are stable, and their ties keep `Std.HashMap.toList`'s order (`foldRev` consing,
so the map's own traversal order).
-/
set_option grind.ematch.diagnostics true
set_option grind.ematch.diagnostics.costThreshold 1
set_option grind.ematch.diagnostics.branchThreshold 1
set_option warn.sorry false

opaque p1 : Nat → Prop
opaque p2 : Nat → Prop
opaque p3 : Nat → Prop
opaque p4 : Nat → Prop
opaque p5 : Nat → Prop
opaque p6 : Nat → Prop

@[grind →] theorem th1 {x} : p1 x → p2 x := sorry
@[grind →] theorem th2 {x} : p2 x → p3 x := sorry
@[grind →] theorem th3 {x} : p2 x → p4 x := sorry

theorem th4 {x} : p3 x → p4 x → p5 x := sorry
grind_pattern th4 => p3 x, p4 x

@[grind →] theorem th5 {x} : p5 x → p6 x := sorry

example : p1 0 → p6 0 → False := by
  grind +verbose
