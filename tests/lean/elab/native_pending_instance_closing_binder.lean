/-! spec 027 FR28: an instance still pending when a binder closes is abstracted over it, as
`mkLambdaFVars`' `elimMVarDeps` does (`?m := ?n h`, `?n` made outside the binder), and Lean's
next `synthesizeSyntheticMVars` synthesizes `?m` through that value (`isDefEq (?n h) inst`):
`LawfulEqCmp'.compare_eq_iff_eq`'s instance is stuck at its own application's end (`?cmp` is
known only once `.mp h` unifies it), so `fun h => …` holds `?n h` where an eager synthesis would
hold the instance (Std/Data/DTreeMap/Lemmas.lean's casts). The shadow build compares the two. -/

class LawfulEqCmp' {α : Type u} (cmp : α → α → Ordering) : Prop where
  compare_eq_iff_eq {a b : α} : cmp a b = .eq ↔ a = b

def castV {α : Type u} (β : α → Type v) (cmp : α → α → Ordering) [LawfulEqCmp' cmp] {k k' : α}
    (v : β k) : cmp k k' = .eq → β k' :=
  fun h => cast (congrArg β (LawfulEqCmp'.compare_eq_iff_eq.mp h)) v

theorem castV_rfl {α : Type u} (β : α → Type v) (cmp : α → α → Ordering) [LawfulEqCmp' cmp]
    {k : α} (v : β k) (h : cmp k k = .eq) : castV β cmp v h = v := rfl

#check @castV
