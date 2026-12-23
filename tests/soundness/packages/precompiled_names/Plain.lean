/-! A module of a library that Lake does not compile by itself. -/
@[noinline] def Plain.word (n : Nat) : String := if n = 0 then "plain zero" else "plain some"
