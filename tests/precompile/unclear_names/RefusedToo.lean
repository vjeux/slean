module
public import M.Uses
public meta import M.Uses

/-! A theorem that is right, refused on purpose: no rule finer than "two functions of one name are unclear" has
been right for every program. -/
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
public theorem right : L.uses 0 = 100 := by native_decide
/-- cannot tell which function -/
#guard_msgs (error, substring := true) in
public theorem wrong : L.uses 0 = 7 := by native_decide
