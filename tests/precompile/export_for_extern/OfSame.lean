import Same
/-- info: "the library's own" -/
#guard_msgs in #eval Same.hello
theorem values : (Same.get (), Same.hello) = ("the library's own", "the library's own") := by native_decide
