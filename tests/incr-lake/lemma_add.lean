-- spec 043 FR13, FR16: a lemma added to a module (a new constant and its entries in declaration
-- extensions, `declRangeExt` among them) keeps every importer that does not look its name up: a
-- declaration extension's state holds the importer's own entries alone, so reading it is no read
-- of the imports.
-- incr-lake: Ws/A.lean
def f : Nat := 1
theorem f_eq : f = 1 := rfl
-- incr-lake: Ws/B.lean
import Ws.A
theorem tb : f + 1 = 2 := by rw [f_eq]
-- incr-lake: Ws/C.lean
import Ws.B
def c : Nat := 3
-- incr-lake: edit Ws/A.lean cut=Ws.B,Ws.C
def f : Nat := 1
theorem f_eq : f = 1 := rfl
/-- A new lemma, documented. -/
theorem new_lemma (n : Nat) : n + 0 = n := rfl
