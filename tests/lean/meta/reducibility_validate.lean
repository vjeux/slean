import Lean

/-!
spec 004 FR3: the reducibility attribute handler's checks (`validate`, `addAttr`,
Lean/ReducibilityAttrs.lean) are ported. This prints slean's errors, compared with Lean's.
-/

def foo := 1
def baz := 2
theorem bar : True := trivial

attribute [reducible] bar
attribute [irreducible] foo
attribute [reducible] foo
attribute [instance_reducible] foo
attribute [implicit_reducible] foo
attribute [semireducible] foo
attribute [semireducible] baz
attribute [reducible] Nat.add
attribute [local reducible] baz
attribute [local semireducible] baz
attribute [local irreducible] baz
attribute [local instance_reducible] foo
attribute [local implicit_reducible] foo
namespace N
attribute [scoped reducible] baz
end N
set_option allowUnsafeReducibility true in
attribute [reducible] foo
#eval show Lean.MetaM Unit from do
  IO.println (repr (← Lean.getReducibilityStatus ``foo))
  IO.println (repr (← Lean.getReducibilityStatus ``baz))
