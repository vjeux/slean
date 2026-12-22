import Lean

/-!
The `inherit_doc` attribute (Lean/Elab/InheritDoc.lean): a declaration inheriting a docstring,
the warnings for a target without one and a declaration with its own, the errors for a missing
source, a local attribute, erasing, an unknown constant, a second `inherit_doc` and a cycle
(spec 001 FR1/FR3).
-/

/-- the doc of foo -/
def foo := 1

@[inherit_doc foo] def bar := 2

/-- info: some "the doc of foo" -/
#guard_msgs in
open Lean in
#eval show MetaM Unit from do
  IO.println (repr (← findDocString? (← getEnv) ``bar))

def nodoc := 0

/-- warning: nodoc does not have a doc string -/
#guard_msgs in
@[inherit_doc nodoc] def baz := 3

/-- warning: qux already has a doc string -/
#guard_msgs in
/-- own doc -/
@[inherit_doc foo] def qux := 4

/-- error: Invalid `[inherit_doc]` attribute: Could not infer doc source -/
#guard_msgs in
@[inherit_doc] def e1 := 5

/-- error: Invalid attribute scope: Attribute `[inherit_doc]` must be global, not `local` -/
#guard_msgs in
@[local inherit_doc foo] def e2 := 6

/-- error: Attribute `[inherit_doc]` cannot be erased -/
#guard_msgs in
attribute [-inherit_doc] bar

/-- error: Unknown constant `unknownThing` -/
#guard_msgs in
@[inherit_doc unknownThing] def e3 := 7

@[inherit_doc foo] def e4 := 8

/--
warning: e4 already has a doc string
---
error: invalid `[inherit_doc]` attribute, declaration `e4` already has an `[inherit_doc]` attribute
-/
#guard_msgs in
attribute [inherit_doc foo] e4

def cyc1 := 1

/-- warning: cyc1 does not have a doc string -/
#guard_msgs in
@[inherit_doc cyc1] def cyc2 := 2

/--
warning: cyc2 does not have a doc string
---
error: invalid `[inherit_doc]` attribute, cycle detected
-/
#guard_msgs in
attribute [inherit_doc cyc2] cyc1
