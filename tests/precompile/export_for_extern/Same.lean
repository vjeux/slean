import Same.Both
/-! A module of the library itself loads the shared library of `Same.Both` alone. -/
theorem Same.inside : Same.hello = "the library's own" := by native_decide
