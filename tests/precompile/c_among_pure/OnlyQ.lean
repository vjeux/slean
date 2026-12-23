module
public import Q
public meta import Q

/-! `Cee` comes through `Q` alone. -/
public theorem values : all 2 = 29 := by native_decide
public theorem ofEach : (viaP 0, viaQ 0, viaBase 0, viaHid 0) = (1, 100, 1000, 2000) := by native_decide
public theorem ofCee : (ofC 5, mixed 1) = ([6, 6, 10, 6], 20.0) := by native_decide
public theorem ofTypes : types 5 = (20, 77, 0.5) := by native_decide
public theorem ofLoop : loop 20000 = (List.range 20000).foldl (fun s i => (2 * s + i + 4) % 1009) 0 := by native_decide
/-- info: [10, 11, 111] -/
#guard_msgs in #eval ticks
/-- info: [121, 122, 222] -/
#guard_msgs in #eval ticks
/-- info: 223 -/
#guard_msgs in #eval tick 1
public theorem state : (atBase, atCee, atP) = (["Base"], ["Cee", "Base"], ["P", "Cee", "Base"]) := by native_decide
public theorem first : earlyCee 1 = ["P", "Cee", "Base"] := by native_decide
#eval add "file"
public theorem same : (earlyP 1, early 1) = (["P", "Cee", "Base"], ["P", "Cee", "Base"]) := by native_decide
public theorem after : now 15 = ["file", "P", "Cee", "Base"] := by native_decide
