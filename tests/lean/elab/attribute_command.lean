/-!
The `attribute [...] ids` command (Lean/Elab/Declaration.lean's `elabAttr` over
Lean/Elab/Attributes.lean's `elabAttrs`): global, local and scoped attributes, an erased one, a
macro-expanded attribute, and the errors for an unknown attribute, a scoped attribute outside a
namespace and an unknown declaration (spec 001 FR1/FR3).
-/

def foo (n : Nat) : Nat := n + 1

attribute [simp] foo

example : foo 1 = 2 := by simp [foo]

attribute [-simp] foo

attribute [local simp] foo

/-- error: Unknown attribute `[nonexistentAttr]` -/
#guard_msgs in
attribute [nonexistentAttr] foo

/-- error: Scoped attributes must be used inside namespaces -/
#guard_msgs in
attribute [scoped simp] foo

namespace N
attribute [scoped simp] foo
end N

/-- error: Unknown constant `doesNotExist` -/
#guard_msgs in
attribute [simp] doesNotExist

macro "my_simp" : attr => `(attr| simp)

attribute [my_simp] foo

attribute [-simp] foo

theorem bar : True := trivial

attribute [inline] foo

/--
error: Unknown attribute `[unknownAttr2]`
---
error: Unknown attribute `[unknownAttr3]`
-/
#guard_msgs in
attribute [unknownAttr2, unknownAttr3] foo
