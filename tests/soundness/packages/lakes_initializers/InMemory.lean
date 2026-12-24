module
public import Lean
public import Lake
public section

initialize packagesName : Lean.Name ← pure Lake.packageAttr.attr.name

/-- Read when somebody asks, and not by the initializer. -/
def later : Lean.Name := Lake.packageAttr.attr.name

theorem three : (List.range 3).length = 3 := by native_decide
