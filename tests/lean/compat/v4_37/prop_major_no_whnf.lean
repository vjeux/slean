/-!
spec 036 FR3: Lean v4.37.0 (`src/kernel/inductive.h:109`, GitHub #25): recursor reduction must
guard `whnf(major)` with `!is_prop(infer_type(major))`, so a non-K, non-structure-eta `Prop`
inductive major premise (`Acc`) given as an `abbrev`/`def` is NOT unfolded in kernel reduction
(`reduce_ind_rec`, `cases_unfold`, `derive::fire`), whereas a direct constructor major still
reduces.
-/

abbrev acc0 : Acc (fun (_ _ : Nat) => False) 0 :=
  Acc.intro 0 (fun _ h => False.elim h)

def f (h : Acc (fun (_ _ : Nat) => False) 0) : Nat :=
  @Acc.rec Nat (fun _ _ => False) (fun _ _ => Nat) (fun x _ _ => x) 0 h

-- Direct constructor major still reduces:
theorem ok : f (Acc.intro 0 (fun _ h => False.elim h)) = 0 := Eq.refl 0

-- POC 1: kernel defeq / declaration type mismatch
/--
error: (kernel) declaration type mismatch, 'boom' has type
  0 = 0
but it is expected to have type
  f acc0 = 0
-/
#guard_msgs in
theorem boom : f acc0 = 0 := Eq.refl 0

-- POC 2: positivity check
/--
error: (kernel) arg #1 of 'Bad.mk' contains a non valid occurrence of the datatypes being declared
-/
#guard_msgs in
inductive Bad : Type where
  | mk : (@Acc.rec Nat (fun _ _ => False) (fun _ _ => Type) (fun _ _ _ => Bad) 0 acc0) → Bad

-- POC 3: ensure_sort / type expected
abbrev T : Type 1 :=
  @Acc.rec Nat (fun _ _ => False) (fun _ _ => Type 1) (fun _ _ _ => Type) 0 acc0

/--
error: (kernel) type expected
  a
-/
#guard_msgs in
def idT (a : T) (x : a) : a := x
