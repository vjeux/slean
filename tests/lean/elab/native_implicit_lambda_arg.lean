/-!
spec 027 FR28: nested sub-terms elaborated by the native Stage 4c elaborator (`elab_term_go`) MUST
respect `useImplicitLambda` when their expected type reduces to an implicit (`{x}`) or
instance-implicit (`[inst]`) `forall`, matching `Lean.Elab.Term.elabImplicitLambda` (e.g.
`GenContFract.IntFractPair.seq1` in `Mathlib.Algebra.ContinuedFractions.Computation.Basic`).
-/

def MyStream (α : Type u) := Nat → α
def MyStream.IsSeq {α : Type u} (s : MyStream (Option α)) : Prop :=
  ∀ {n}, s n = none → s (n + 1) = none
def MyStream.Seq (α : Type u) :=
  { s : MyStream (Option α) // ∀ {n}, s n = none → s (n + 1) = none }
def MyStream.Seq1 (α : Type u) := α × MyStream.Seq α
def MyStream.Seq.tail {α : Type u} (s : MyStream.Seq α) : MyStream.Seq α :=
  ⟨fun n => s.1 (n + 1), fun h => s.2 h⟩

structure MyPair (K : Type u) where
  b : Int
  fr : K

namespace MyPair
variable {K : Type u} [Add K]

protected def of (v : K) : MyPair K := ⟨0, v⟩

protected def stream (v : K) : MyStream (Option (MyPair K))
  | 0 => some (MyPair.of v)
  | n + 1 => (MyPair.stream v n).bind fun ap => some (MyPair.of (ap.fr + ap.fr))

theorem stream_isSeq (v : K) : (MyPair.stream v).IsSeq := by
  intro _ hyp
  simp [MyPair.stream, hyp]

protected def seq1 (v : K) : MyStream.Seq1 (MyPair K) :=
  ⟨MyPair.of v,
    MyStream.Seq.tail
      ⟨MyPair.stream v,
        stream_isSeq v⟩⟩

end MyPair

-- Also test instance-implicit expected type `[inst : C]` inside a nested constructor argument:
class MyTag (α : Type) where val : Nat
def needTag (α : Type) [t : MyTag α] : Nat := t.val
structure WrapTag (α : Type) where
  f : [MyTag α] → Nat

def mkWrapTag (α : Type) : WrapTag α :=
  ⟨needTag α⟩

set_option pp.all true
#print MyPair.seq1
#print mkWrapTag
