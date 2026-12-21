/-!
spec 036 FR3: Lean v4.37.0 (`src/kernel/inductive.h:84`, GitHub #33): a recursor that eliminates only into `Prop`
leaves its major premise as it is, also when that is a value and no proof: the kernel doesn't take `s` for
`S.mk s.1`. Lean v4.36.0's did, for every major premise that is no proof.
-/
universe u
set_option genInjectivity false in
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive S (α : Sort u) : Sort u where
  | mk (a : α) : S α

abbrev Q := Quot (fun _ _ : True => True)
abbrev viaRec (s : S.{1} Nat) : Q := S.rec (motive := fun _ => Q) (fun _ => Quot.mk _ trivial) s
def g (s : S.{1} Nat) : Nat := Quot.lift (fun _ : True => 42) (fun _ _ _ => rfl) (viaRec s)
opaque s : S.{1} Nat := S.mk 0

-- A constructor still reduces:
theorem ok : g (S.mk 0) = 42 := by decide +kernel

-- In a declaration's check, as reported (what is refused gets `sorry`):
#guard_msgs (drop error) in
theorem boom : g s = 42 := by decide +kernel
/-- info: 'boom' depends on axioms: [sorryAx] -/
#guard_msgs in #print axioms boom

-- In an inductive type's block:
abbrev Field (T : Type) : Type := Quot.lift (fun _ : True => (fun _ : Type => Nat) T) (fun _ _ _ => rfl) (viaRec s)
/--
error: (kernel) arg #1 of 'Bad.mk' contains a non valid occurrence of the datatypes being declared
-/
#guard_msgs in
inductive Bad : Type where
  | mk : Field Bad → Bad

-- True all the same, by the quotient's own rule:
theorem boom' : g s = 42 := by
  unfold g
  exact Quot.ind (β := fun q => Quot.lift (fun _ : True => 42) (fun _ _ _ => rfl) q = 42) (fun _ => rfl) _
/-- info: 'boom'' does not depend on any axioms -/
#guard_msgs in #print axioms boom'
