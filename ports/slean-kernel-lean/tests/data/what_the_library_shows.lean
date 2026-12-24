module

prelude
public import Init.Prelude

/-! spec 014 FR99: nothing is wrong in this module, which goes by the name of one of Lean's own library. The code of a function
by recursion, `Count.add._unsafe_rec`, is `partial`, and whoever imports the module sees an axiom in its place: an unsafe one,
but in v4.33, whose library the Lean before it compiled, one that isn't. -/

public section

inductive Count where
  | zero
  | next (n : Count)

def Count.add : Count → Count → Count
  | a, .zero => a
  | a, .next b => .next (add a b)
