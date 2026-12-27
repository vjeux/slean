import TasksAsLeans.Goes

/-!
# The invariant after a step that changes a few tasks and one thread

`GoodAt.next`: whoever isn't among the changed ones (`C`) is as before, or canceled or dead since; the changed ones, and the thread that did it, are said one by one.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s' : LSt M L V} {loc loc' : Tid → Option Place} {lim lim' : List Tid}

/-- What `GoodAt` says of one task, by itself. -/
structure TaskOk (s : LSt M L V) (loc : Tid → Option Place) (t : Tid) (y : Task L V) : Prop where
  over : y.val.isSome → y.deps = [] ∧ y.code = none
  promise : y.promise = true → y.code = none
  dead : y.dead = true → y.code = none
  nowhere : loc t = none → y.code = none
  place : ∀ pl, loc t = some pl → y.val = none ∧ y.promise = false ∧ InPlace s.tasks y pl
  own : ∀ pl, loc t = some pl → pl ≠ .runs (t + 1) → s.threads (t + 1) = none

theorem GoodAt.next (g : s.GoodAt P lim loc) (C : Tid → Prop) (t0 : Option Tid) (places : (∀ pl t, t ∈ s'.at_ lim' pl ↔ loc' t = some pl) ∧ ∀ pl, (s'.at_ lim' pl).Nodup)
    (later : TLater s.tasks s'.tasks t0) (by_ : ∀ t, some t = t0 → C t) (n : s.nextTask ≤ s'.nextTask)
    (same : ∀ t, ¬ C t → loc' t = loc t ∧ (s.tasks t = none → s'.tasks t = none) ∧ ∀ x, s.tasks t = some x → ∃ y, s'.tasks t = some y ∧ y.val = x.val ∧ y.promise = x.promise ∧
      (x.val.isSome = true → x.deps = [] → y.deps = []) ∧ (y.dead = true → y.code = none ∨ y.dead = x.dead))
    (mine : ∀ t, C t → t < s'.nextTask ∧ ∃ y, s'.tasks t = some y ∧ s'.TaskOk loc' t y)
    (more : ∀ t, s.nextTask ≤ t → t < s'.nextTask → C t)
    (thr : ∀ i, (s'.threads i = s.threads i ∧ ∀ h, s'.threads i = some h → ∀ u ∈ running h.frames, some u ≠ t0) ∨ (s'.threads i = none ∨ i ≤ s'.nextTask) ∧ (∀ h, s'.threads i = some h → ThreadOk P s'.tasks i h) ∧
      ∀ t, ¬ C t → t + 1 = i → ∀ pl, loc t = some pl → pl ≠ .runs i → s'.threads i = none)
    (made : s'.withTask ≤ s'.made) : s'.GoodAt P lim' loc' where
  mem := places.1
  nodup := places.2
  task t pl hl := by
    by_cases c : C t
    · obtain ⟨_, y, hy, ok⟩ := mine t c
      exact ⟨y, hy, ok.place pl hl⟩
    · obtain ⟨e, _, f⟩ := same t c
      rw [e] at hl
      obtain ⟨x, hx, a1, a2, a3⟩ := g.task t pl hl
      obtain ⟨y, hy, b1, b2, _⟩ := f x hx
      obtain ⟨z, hz, _, _, lz⟩ := later t x hx
      rw [hy] at hz; cases hz
      exact ⟨y, hy, b1.trans a1, b2.trans a2, later.place (lz fun e => c (by_ t e)) a3⟩
  own t pl hl hn := by
    by_cases c : C t
    · obtain ⟨_, y, _, ok⟩ := mine t c; exact ok.own pl hl hn
    · obtain ⟨e, _, _⟩ := same t c
      rw [e] at hl
      rcases thr (t + 1) with ⟨h, _⟩ | ⟨_, _, h⟩
      · rw [h]; exact g.own t pl hl hn
      · exact h t c rfl pl hl hn
  over t y hy hv := by
    by_cases c : C t
    · obtain ⟨_, y', hy', ok⟩ := mine t c; rw [hy] at hy'; cases hy'; exact ok.over hv
    · obtain ⟨_, f0, f⟩ := same t c
      cases hx : s.tasks t with
      | none => rw [f0 hx] at hy; cases hy
      | some x =>
        obtain ⟨z, hz, b1, _, b3, _⟩ := f x hx
        rw [hy] at hz; cases hz
        obtain ⟨z, hz, _, _, lz⟩ := later t x hx
        rw [hy] at hz; cases hz
        rw [b1] at hv
        obtain ⟨o1, o2⟩ := g.over t x hx hv
        obtain ⟨_, _, d | d⟩ := lz fun e => c (by_ t e)
        · exact ⟨b3 hv o1, d.2⟩
        · exact ⟨b3 hv o1, d.1.trans o2⟩
  promise t y hy hp := by
    by_cases c : C t
    · obtain ⟨_, y', hy', ok⟩ := mine t c; rw [hy] at hy'; cases hy'; exact ok.promise hp
    · obtain ⟨_, f0, f⟩ := same t c
      cases hx : s.tasks t with
      | none => rw [f0 hx] at hy; cases hy
      | some x =>
        obtain ⟨z, hz, _, b2, _⟩ := f x hx
        rw [hy] at hz; cases hz
        obtain ⟨z, hz, _, _, lz⟩ := later t x hx
        rw [hy] at hz; cases hz
        obtain ⟨_, _, d | d⟩ := lz fun e => c (by_ t e)
        · exact d.2
        · exact d.1.trans (g.promise t x hx (b2 ▸ hp))
  dead t y hy hd := by
    by_cases c : C t
    · obtain ⟨_, y', hy', ok⟩ := mine t c; rw [hy] at hy'; cases hy'; exact ok.dead hd
    · obtain ⟨_, f0, f⟩ := same t c
      cases hx : s.tasks t with
      | none => rw [f0 hx] at hy; cases hy
      | some x =>
        obtain ⟨z, hz, _, _, _, b4⟩ := f x hx
        rw [hy] at hz; cases hz
        obtain ⟨z, hz, _, _, lz⟩ := later t x hx
        rw [hy] at hz; cases hz
        rcases b4 hd with h | h
        · exact h
        · obtain ⟨_, _, d | d⟩ := lz fun e => c (by_ t e)
          · exact d.2
          · exact d.1.trans (g.dead t x hx (h ▸ hd))
  nowhere t y hy hl := by
    by_cases c : C t
    · obtain ⟨_, y', hy', ok⟩ := mine t c; rw [hy] at hy'; cases hy'; exact ok.nowhere hl
    · obtain ⟨e, f0, f⟩ := same t c
      rw [e] at hl
      cases hx : s.tasks t with
      | none => rw [f0 hx] at hy; cases hy
      | some x =>
        obtain ⟨z, hz, _, _, lz⟩ := later t x hx
        rw [hy] at hz; cases hz
        obtain ⟨_, _, d | d⟩ := lz fun e => c (by_ t e)
        · exact d.2
        · exact d.1.trans (g.nowhere t x hx hl)
  there t := by
    by_cases c : C t
    · obtain ⟨a, y, hy, _⟩ := mine t c; simp [hy, a]
    · obtain ⟨_, f0, f⟩ := same t c
      cases hx : s.tasks t with
      | none =>
        have : ¬ t < s.nextTask := fun h => by have := (g.there t).mpr h; rw [hx] at this; cases this
        rw [f0 hx]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        exact fun h => c (more t (Nat.le_of_not_lt this) h)
      | some x =>
        obtain ⟨y, hy, _⟩ := f x hx
        have : t < s.nextTask := (g.there t).mp (by simp [hx])
        rw [hy]; simp only [Option.isSome_some, true_iff]; exact Nat.lt_of_lt_of_le this n
  threads i hi := by
    rcases thr i with ⟨h, _⟩ | ⟨h | h, _⟩
    · rw [h]; exact g.threads i (Nat.lt_of_le_of_lt n hi)
    · exact h
    · exact absurd hi (Nat.not_lt_of_le h)
  thread i h hh := by
    rcases thr i with ⟨e, apart⟩ | ⟨_, ok, _⟩
    · have hs := e ▸ hh
      refine later.thread (g.thread i h hs) (apart h hh) (fun u hu => ?_) (g.its hs)
      obtain ⟨y, hy, _⟩ := g.task u _ (g.runs_there hs hu); simp [hy]
    · exact ok h hh
  made := made

/-- A task that was in no place gets one. -/
theorem placed_new {a a' : Place → List Tid} (m : ∀ pl t, t ∈ a pl ↔ loc t = some pl) (n : ∀ pl, (a pl).Nodup) {t : Tid} {to : Place} (lt : loc t = none)
    (ht : ∃ l q, a to = l ++ q ∧ a' to = l ++ t :: q) (others : ∀ pl, pl ≠ to → a' pl = a pl) :
    (∀ pl u, u ∈ a' pl ↔ upd loc t (some to) u = some pl) ∧ ∀ pl, (a' pl).Nodup := by
  obtain ⟨l2, q2, e3, e4⟩ := ht
  have nt2 : t ∉ a to := fun h => by have := (m to t).mp h; rw [lt] at this; cases this
  constructor
  · intro pl u
    by_cases hu : u = t
    · subst hu
      simp only [upd, ↓reduceIte, Option.some.injEq]
      by_cases h1 : pl = to
      · subst h1; simp [e4]
      · rw [others pl h1, m, lt]; exact ⟨fun h => (nomatch h), fun h => absurd h.symm h1⟩
    · have e : upd loc t (some to) u = loc u := by simp [upd, hu]
      rw [e, ← m]
      by_cases h1 : pl = to
      · subst h1; rw [e4, e3]; simp [hu]
      · rw [others pl h1]
  · intro pl
    by_cases h1 : pl = to
    · subst h1
      have := n pl
      rw [e4]; rw [e3] at this nt2
      exact nodup_middle.mpr (List.nodup_cons.mpr ⟨nt2, this⟩)
    · rw [others pl h1]; exact n pl

/-- A number that's still free is in no place. -/
theorem GoodAt.unused (g : s.GoodAt P lim loc) {t : Tid} (h : s.nextTask ≤ t) : loc t = none ∧ s.tasks t = none ∧ s.threads (t + 1) = none := by
  have n : s.tasks t = none := by
    cases hx : s.tasks t with
    | none => rfl
    | some x => exact absurd ((g.there t).mp (by simp [hx])) (Nat.not_lt_of_le h)
  refine ⟨?_, n, g.threads _ (Nat.lt_succ_of_le h)⟩
  cases hl : loc t with
  | none => rfl
  | some pl => obtain ⟨x, hx, _⟩ := g.task t pl hl; rw [n] at hx; cases hx

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.next
#print axioms Tasks.LSt.placed_new
