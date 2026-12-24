module
public import Late.User
public meta import Late.User
/-! A module that `Late.User` has at compile time alone is compiled apart: where its files are is known for it too. -/
#guard Late.user 1 == 3
public theorem ran : Late.user 1 = 3 := by native_decide
