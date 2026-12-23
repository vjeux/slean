/-! `word`'s strings are constants of their own, `word._closed_0` and `word._closed_1`. -/
@[noinline] def word (i : Nat) : String := if i % 3 == 0 then "abc" else "defgh"
