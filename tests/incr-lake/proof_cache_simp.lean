-- spec 017 FR48: a `simp` proof the cache holds after an import's new `@[simp]` lemma, which a
-- clean build's `simp` uses: elaborated again.
-- incr-lake: proof-cache
-- incr-lake: Ws/A.lean
def f (n : Nat) : Nat := n + 0
theorem f_eq (n : Nat) : f n = n := rfl
-- incr-lake: Ws/B.lean
import Ws.A
theorem tb (n : Nat) : f n + 0 = n := by simp [f]
-- incr-lake: edit Ws/A.lean
def f (n : Nat) : Nat := n + 0
@[simp] theorem f_eq (n : Nat) : f n = n := rfl
