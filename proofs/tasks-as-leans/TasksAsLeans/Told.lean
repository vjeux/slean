import TasksAsLeans.End

/-!
# Who is woken for nothing waits again

Official Lean's `notify_all` wakes everybody who waits for a task, whichever ended. Who finds no value waits again. slean tells only those that have one.
-/

namespace Tasks
variable {M L V : Type} {P : Prog M L V}

theorem lt_succ_of_ne (i n : Nat) (h : i ≠ n) : i < n + 1 ↔ i < n := by omega

/-- `h`, back asleep if what it waits for has no value. -/
def again (a : State M L V) (h : Thread L) : Thread L := match h.waits with
  | none => h
  | some ts => if h.told && (ts.find? fun t => (a.tasks t).any (·.val.isSome)).isNone then { h with told := false } else h

/-- The threads below `n` have done so. -/
def agains (a : State M L V) (n : Nat) : State M L V := { a with threads := fun i => if i < n then (a.threads i).map (again a) else a.threads i }

theorem agains_quiet {a : State M L V} (q : Official.comes a = none) (n : Nat) : Official.comes (agains a n) = none := by
  rw [← Option.isNone_iff_eq_none] at q ⊢
  have one : ∀ h : Thread L, (again a h).worker = h.worker ∧ (again a h).lends = h.lends := fun h => by
    unfold again; split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  have any : ∀ (p : Thread L → Bool), (∀ h, p (again a h) = p h) → ∀ j, ((agains a n).threads j).any p = (a.threads j).any p := fun p hp j => by
    simp only [agains]
    split
    · cases a.threads j with
      | none => rfl
      | some h => simp only [Option.map_some, Option.any_some]; exact hp h
    · rfl
  exact (LSt.comes_same (a := a) (b := agains a n) rfl rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (any (·.worker) fun h => (one h).1)
    (any (fun h => h.worker && !h.lends) fun h => by simp only [one h])).trans q

theorem agains_followed (a : State M L V) (h : a.lock = none) (q : Official.comes a = none) (il : ∀ j, (a.threads j).isSome = true → j ≤ a.nextTask) : ∀ n, Follows P a (agains a n)
  | 0 => by
    have : agains a 0 = a := by simp [agains]
    rw [this]; exact .refl
  | n + 1 => by
    refine (agains_followed a h q il n).trans ?_
    have next : ∀ y : Option (Thread L), y = (a.threads n).map (again a) →
        agains a (n + 1) = { agains a n with threads := upd (agains a n).threads n y } := fun y e => by
      simp only [agains]
      congr 1; funext i
      simp only [upd]
      by_cases e1 : i = n
      · subst e1; simp [e]
      · have : i < n + 1 ↔ i < n := lt_succ_of_ne i n e1
        simp [e1, this]
    have at_ : (agains a n).threads n = a.threads n := by simp [agains]
    cases ht : a.threads n with
    | none =>
      have : agains a (n + 1) = agains a n := by
        rw [next none (by simp [ht])]
        have : upd (agains a n).threads n none = (agains a n).threads := by
          funext i; simp only [upd]; split
          · next e => subst e; rw [at_, ht]
          · rfl
        rw [this]
      rw [this]; exact .refl
    | some x =>
      rw [next (some (again a x)) (by simp [ht])]
      by_cases c : again a x = x
      · have : upd (agains a n).threads n (some (again a x)) = (agains a n).threads := by
          funext i; simp only [upd]; split
          · next e => subst e; rw [at_, ht, c]
          · rfl
        rw [this]; exact .refl
      · cases hw : x.waits with
        | none => simp [again, hw] at c
        | some ts =>
          refine .one (k := ⟨il n (by rw [ht]; rfl), fun h hh hw' => by rw [at_, ht] at hh; cases hh; rw [hw] at hw'; cases hw'⟩) (.thread n) ?_ (.inr (agains_quiet q n))
          by_cases d : (x.told && (ts.find? fun t => (a.tasks t).any (·.val.isSome)).isNone) = true
          · have e : again a x = { x with told := false } := by simp only [again, hw, d, ↓reduceIte]
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at d
            have l : (agains a n).lock = none := h
            have f : (ts.find? fun t => ((agains a n).tasks t).any (·.val.isSome)) = none := d.2
            rw [e]
            simp only [Official.moves, Official.step, at_, ht, Option.bind_eq_bind, Option.bind_some, hw, d.1, l, f]
            simp [State.setThread]
            exact l
          · exact absurd (by simp only [again, hw, d, Bool.false_eq_true, ↓reduceIte]) c

end Tasks

#print axioms Tasks.agains_followed
