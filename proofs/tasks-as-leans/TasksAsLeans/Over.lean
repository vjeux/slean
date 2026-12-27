import TasksAsLeans.Tell

/-!
# A task ends, and its thread is over with it

From slean's state before to slean's state after, each with the line worked off. What's asked of the state here (`hold`, `told`, ...) is what the invariant
has to give.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V}

/-- Whether what `h` waits for has its value; or it has been told before. -/
def hasIt (D : LSt M L V) (h : LTh L) : Bool := h.waits.any (·.any D.has) || h.told

theorem hasIt_new (D : LSt M L V) : ForNew (hasIt D) := fun _ _ _ => rfl

/-- What a thread that waits is at: `IO.wait` of one task, or `IO.waitAny`. -/
def AtWait (_P : Prog M L V) (h : LTh L) : Prop := ∀ ts, h.waits = some ts → ∃ c l fs, h.frames = .runs c l :: fs

theorem again_one {W : LSt M L V} (a : State M L V) (ha : a.tasks = W.tasks) (x : LTh L) (tl : x.told = true → x.waits.any (·.any W.has) = true)
    (wt : AtWait P x) : (W.thread P { x with told := x.waits.isSome }).map (again a) = W.thread P { x with told := hasIt W x } := by
  obtain ⟨F, wk, ws, ln, to, rd, aq⟩ := x
  cases ws with
  | none =>
    have : hasIt W { frames := F, worker := wk, waits := none, lends := ln, told := to, ready := rd, asked := aq } = false := by
      cases to with
      | false => rfl
      | true => have := tl rfl; simp at this
    rw [this]
    simp only [LSt.thread]
    by_cases e : (F.filterMap LFr.abs).isEmpty = true
    · simp [e]
    · simp [e, again]
  | some ts =>
    obtain ⟨c, l, fs, hf⟩ := wt ts rfl
    dsimp only at hf
    subst hf
    have hh : hasIt W { frames := .runs c l :: fs, worker := wk, waits := some ts, lends := ln, told := to, ready := rd, asked := aq } = ts.any W.has := by
      cases to with
      | false => simp [hasIt]
      | true => have := tl rfl; simp only [Option.any_some] at this; simp [hasIt, this]
    rw [hh]
    cases hq : (ln || aq) with
    | false =>
      -- who gave up no place is there as one that hasn't asked yet
      simp only [LSt.thread, List.filterMap_cons, LFr.abs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hq]
      repeat' split
      all_goals simp_all [again]
    | true =>
      have fnd : (ts.find? fun t => (a.tasks t).any (·.val.isSome)).isNone = !ts.any W.has := by
        rw [ha, Bool.eq_iff_iff]
        simp [List.find?_eq_none, LSt.has]
      simp only [LSt.thread, List.filterMap_cons, LFr.abs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.map_some, again, Option.isSome_some,
        Bool.true_and, fnd, hq]
      cases ts.any W.has <;> simp

/-- After the mark, who finds no value is as before: that's `hasIt`. -/
theorem again_mark {W : LSt M L V} (told : ∀ i h, W.threads i = some h → h.told = true → h.waits.any (·.any W.has) = true)
    (wait : ∀ i h, W.threads i = some h → AtWait P h) (n : Nat) (over : ∀ i, n ≤ i → W.threads i = none) :
    agains (W.mark.raw P) n = (W.tellBy (hasIt W)).raw P := by
  have e : ∀ i, (agains (W.mark.raw P) n).threads i = ((W.tellBy (hasIt W)).raw P).threads i := fun i => by
    show (if i < n then ((W.mark.raw P).threads i).map _ else _) = _
    cases h : W.threads i with
    | none => simp [raw, mark, tellBy, tr, markTh, tellTh, h]
    | some x =>
      have lt : i < n := Nat.lt_of_not_le fun c => by rw [over i c] at h; cases h
      have e1 : (W.mark.raw P).threads i = W.thread P { x with told := x.waits.isSome } := by
        show ((W.threads i).map _).bind _ = _; rw [h]; rfl
      have e2 : ((W.tellBy (hasIt W)).raw P).threads i = W.thread P { x with told := hasIt W x } := by
        show ((W.threads i).map _).bind _ = _; rw [h]; rfl
      simp only [lt, ↓reduceIte, e1, e2]
      exact again_one (W.mark.raw P) rfl x (told i x h) (wait i x h)
  have : agains (W.mark.raw P) n = { (W.tellBy (hasIt W)).raw P with threads := (agains (W.mark.raw P) n).threads } := rfl
  rw [this, funext e]

end Tasks.LSt

#print axioms Tasks.LSt.again_mark
