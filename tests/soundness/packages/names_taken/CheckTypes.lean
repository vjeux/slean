import Adds
import Takes
/-! `Adds` has its own `adds._closed_2`, as it is imported first; the constant of that name, a number
below 4, is `Takes`'s. -/
theorem right : sums 30000 = 15110 := by native_decide
