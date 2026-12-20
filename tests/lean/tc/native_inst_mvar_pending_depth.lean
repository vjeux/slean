/-!
spec 023 FR34: the elaborator synthesizes an instance argument at the current
`synthPendingDepth` (`synthesizeInstMVarCore`), not one level deeper as `synthPending` does, so
its resolution resolves two levels of pending instances in its unifications as Lean's does:
Mathlib's `Algebra.to_smulCommClass`, whose `Algebra` instance, pending, resolves the
`CommSemiring` and `Semiring` instances it takes. One level short, the first instance failed and a
later one, which takes another instance, answered (Physlib's `leftMulHS` took the section's
`[CompleteSpace ℋ]`).
-/

class P (α : Type) where p : Nat
class Q (α : Type) where q : Nat
class S (α : Type) where s : Nat
/-- An `Algebra`: instance parameters, and a structure instance as a parent. -/
class Cls (α : Type) [P α] [Q α] extends S α
/-- An `SMulCommClass`: a class whose parameter is an instance. -/
class G (α : Type) [S α] : Prop where g : True

instance pNat : P Nat := ⟨0⟩
instance qNat : Q Nat := ⟨1⟩
instance sNat : S Nat := ⟨2⟩
instance clsNat : Cls Nat := { sNat with }

/-- Tried first: applying it unifies `sNat` with `Cls.toS ?c`, which resolves `?c` (one pending
level), whose instance `clsNat` resolves `?p` and `?q` (a second one). -/
instance (priority := high) gOfCls (α : Type) [P α] [Q α] [Cls α] : G α := ⟨trivial⟩

class Extra (α : Type) where e : Nat
instance extraNat : Extra Nat := ⟨3⟩
/-- Tried next: it takes another instance. -/
instance (priority := low) gOfExtra (α : Type) [S α] [Extra α] : G α := ⟨trivial⟩

def useG (α : Type) [S α] [G α] : Nat := S.s α

-- The application's instance argument, synthesized by the elaborator: `gOfCls Nat`.
def w : Nat := useG Nat + 0
set_option pp.explicit true in
set_option pp.proofs true in
#print w
