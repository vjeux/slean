module

/-!
spec 027 FR27: a matcher's equation theorems that `simp` needs (`Match.getEquationsFor`) are
realized where it meets them, at each use while the splitter is not on the environment's branch,
and read from the extension's state, as Lean's are. `deriving BEq`'s `beq_spec` theorem, realized
when `#check` names it (a `realizeConst` action), simplifies the derived `beq`'s match, whose
equations the derive handler realized on another branch before: the splitter stays off the
action's branch. The statement prints as stock's.
-/

set_option deriving.beq.linear_construction_threshold 1000

public section

inductive L (α : Type u) : Type u
  | nil  : L α
  | cons : α → L α → L α
  deriving @[expose] BEq

#check instBEqL.beq_spec
