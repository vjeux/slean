-- spec 017 FR48: a proof the cache holds is served only while what its elaboration read reads
-- the same. An instance added in the theorem's own file before it (and one an import adds) makes
-- `decide` pick another instance: the proof is elaborated again, as a clean build does.
-- incr-lake: proof-cache
-- incr-lake: Ws/A.lean
def P (n : Nat) : Prop := n = n
instance instA (n : Nat) : Decidable (P n) := isTrue rfl
-- incr-lake: Ws/B.lean
import Ws.A
theorem bar : P 3 := by decide
-- incr-lake: edit Ws/B.lean
import Ws.A
instance (priority := high) instB (n : Nat) : Decidable (P n) := isTrue rfl
theorem bar : P 3 := by decide
-- incr-lake: edit Ws/B.lean
import Ws.A
theorem bar : P 3 := by decide
-- incr-lake: edit Ws/A.lean
def P (n : Nat) : Prop := n = n
instance instA (n : Nat) : Decidable (P n) := isTrue rfl
instance (priority := high) instC (n : Nat) : Decidable (P n) := isTrue rfl
