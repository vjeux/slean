/-!
# The numbers that an array begins with are passed over in groups (spec 010 FR123)

Whoever copies an array that others hold, too, counts each object in it once more, and whoever frees one lets go of each. A number is nobody's to count.
So where an array is large the runtime looks at its elements eight at a time, with one test, as far as the first group that has an object in it
(`numbers_first`), copies these as they are, and goes on one by one behind them.

* `together_is_zero`: the one test of a group says whether there's an object in it.
* `first_le`, `numbers_before`: the elements that are passed over are the array's, and all of them are numbers.
* `walked_alike`: whoever goes over the elements one by one, and does nothing with a number, ends in the same state when he begins behind these. So each
  object is counted as often as before, and in the same order.
* `copied_alike`: the ones that are passed over, copied as they are, and the others behind them are the array.
* A control: with a test that asks for any number in the group, not for all, an object is passed over (`Controls.an_object_missed`).

| here | in the code | as read |
|---|---|---|
| `together`, `first` | `engines/slean-rt-core/src/object.rs` `numbers_first` | `a6ca659c` |
| `copied_alike`; `walked_alike`, for the counts | `engines/slean-rt-core/src/object.rs` `copy_large` | `07723376` |
| `walked_alike` | `engines/slean-rt-core/src/object.rs` `free_large` | `326e6ff4` |
-/

namespace NumbersInGroups

/-- An element is a word: a number if its lowest bit is set, else the address of an object. -/
abbrev Element := Nat

def number (x : Element) : Prop := x % 2 = 1

instance : Decidable (number x) := inferInstanceAs (Decidable (_ = _))

/-- What the one test of a group is made of. -/
def together (g : List Element) : Nat := g.foldl (· &&& ·) 1

theorem together_from (g : List Element) (a : Nat) (h : a ≤ 1) :
    g.foldl (· &&& ·) a = if a = 1 ∧ ∀ x ∈ g, number x then 1 else 0 := by
  induction g generalizing a with
  | nil =>
    match a, h with
    | 0, _ => rfl
    | 1, _ => simp
  | cons x g ih =>
    have hx : a &&& x = if a = 1 ∧ number x then 1 else 0 := by
      match a, h with
      | 0, _ => simp
      | 1, _ =>
        rw [Nat.and_comm, Nat.and_one_is_mod]
        rcases Nat.mod_two_eq_zero_or_one x with hn | hn <;> simp [number, hn]
    rw [List.foldl_cons, hx, ih _ (by split <;> omega)]
    by_cases ha : a = 1 <;> by_cases hn : number x <;> simp [ha, hn]

theorem together_is_zero (g : List Element) : together g = 0 ↔ ∃ x ∈ g, ¬number x := by
  unfold together
  rw [together_from g 1 (Nat.le_refl _)]
  by_cases h : ∀ x ∈ g, number x
  · simp
  · simp only [h, and_false, ite_false, true_iff]
    exact Classical.byContradiction fun hn => h fun x hx => Classical.byContradiction fun hk => hn ⟨x, hx, hk⟩

/-- How many elements come before the first group that has an object in it. -/
def first (xs : List Element) : Nat :=
  if h : 8 ≤ xs.length ∧ together (xs.take 8) ≠ 0 then 8 + first (xs.drop 8) else 0
termination_by xs.length
decreasing_by simp; omega

theorem first_le (xs : List Element) : first xs ≤ xs.length := by
  fun_induction first xs with
  | case1 xs h ih => simp at ih; omega
  | case2 xs h => omega

theorem numbers_before (xs : List Element) : ∀ x ∈ xs.take (first xs), number x := by
  fun_induction first xs with
  | case1 xs h ih =>
    intro x hx
    rw [List.take_add] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact Classical.byContradiction fun hn => h.2 ((together_is_zero _).2 ⟨x, hx, hn⟩)
    · exact ih x hx
  | case2 xs h => simp

theorem walked_alike {S : Type} (one : S → Element → S) (nothing : ∀ s x, number x → one s x = s) (xs : List Element) (s : S) :
    (xs.drop (first xs)).foldl one s = xs.foldl one s := by
  have before : ∀ (ys : List Element) (s : S), (∀ x ∈ ys, number x) → ys.foldl one s = s := by
    intro ys
    induction ys with
    | nil => intro s _; rfl
    | cons y ys ih =>
      intro s h
      rw [List.foldl_cons, nothing s y (h y (by simp))]
      exact ih s fun x hx => h x (by simp [hx])
  conv => rhs; rw [← List.take_append_drop (first xs) xs, List.foldl_append, before _ s (numbers_before xs)]

/-- The copy: what's passed over as it is, the others one by one. -/
def copied (xs : List Element) : List Element :=
  (xs.drop (first xs)).foldl (fun ys x => ys ++ [x]) (xs.take (first xs))

theorem copied_alike (xs : List Element) : copied xs = xs := by
  have one : ∀ (xs ys : List Element), xs.foldl (fun ys x => ys ++ [x]) ys = ys ++ xs := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => intro ys; rw [List.foldl_cons, ih]; simp
  rw [copied, one, List.take_append_drop]

namespace Controls

/-- With a test for any number in a group. -/
def firstOfAny (xs : List Element) : Nat :=
  if h : 8 ≤ xs.length ∧ (xs.take 8).any (· % 2 = 1) then 8 + firstOfAny (xs.drop 8) else 0
termination_by xs.length
decreasing_by simp; omega

theorem an_object_missed : ∃ xs : List Element, ∃ x ∈ xs.take (firstOfAny xs), ¬number x := by
  refine ⟨[1, 1, 1, 1, 4096, 1, 1, 1], 4096, ?_, by decide⟩
  simp [firstOfAny]

example : first ([1, 3, 5, 7, 9, 11, 13, 15] ++ [1, 1, 4096, 1, 1, 1, 1, 1] ++ [1, 1, 1, 1, 1, 1, 1, 1]) = 8 := by
  simp [first, together]

end Controls

#print axioms walked_alike
#print axioms copied_alike

end NumbersInGroups
