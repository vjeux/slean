-- spec 027 FR20: `GlueSession` in `whnf_shadow::continue_session` must not reuse an
-- `isExporting = true` session's opaque `ConstantInfo` / `unfold` tables across
-- `Environment.setExporting false` inside a `module` file (regression from `90f55f6841`,
-- reproducing `Init/Data/FloatArray/Basic.lean:80`).
module

public section

structure BoxArr where
  data : Array Nat

def BoxArr.size (a : BoxArr) : Nat :=
  a.data.size

def BoxArr.set (a : BoxArr) (i : Nat) (v : Nat) (h : i < a.size) : BoxArr :=
  match a, h with
  | ⟨ds⟩, h => ⟨ds.set i v h⟩

#eval (BoxArr.set ⟨#[1, 2, 3]⟩ 1 9 (by decide)).data
