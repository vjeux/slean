import TasksAsLeans.RetDone

/-! # The invariant after an end: what was in the limbo stands in the line -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place}

/-- What's in the limbo is handed in, as one entry or none. `se`: with it a worker that isn't counted among the threads any more. -/
theorem GoodAt.handsIn1 {l : List Tid} (g : s.GoodAt P l loc) (se : Bool) (ext : List Entry) (h1 : ext.flatMap (·.free) = l) (h2 : (ext.filter (·.settle)).length = se.toNat)
    (ns : ∀ t ∈ l, s.isSync t = false) (hm : s.withTask + se.toNat ≤ s.made) : ∃ loc', ({ s with line := s.line ++ ext } : LSt M L V).GoodAt P [] loc' := by
  have inl : ∀ t, t ∈ l ↔ loc t = some .limbo := fun t => g.mem .limbo t
  have fm : ({ s with line := s.line ++ ext } : LSt M L V).line.flatMap (·.free) = s.line.flatMap (·.free) ++ l := by
    show (s.line ++ ext).flatMap _ = _
    rw [List.flatMap_append, h1]
  refine ⟨fun t => if l.contains t then some .line else loc t, ?_⟩
  refine ⟨fun pl t => ?_, fun pl => ?_, fun t pl ht => ?_, fun t pl ht hn => ?_, g.over, g.promise, g.dead, fun u y hy hu => ?_, g.there, g.threads, g.thread, ?_⟩
  · have m := g.mem pl t
    by_cases hl : t ∈ l
    · have c : l.contains t = true := by simpa using hl
      have lt := (inl t).mp hl
      simp only [c, ↓reduceIte, Option.some.injEq]
      cases pl with
      | line => simp only [at_, fm]; simp [hl]
      | limbo => simp [at_]
      | queue _ | dep _ | left _ | runs _ =>
        refine ⟨fun h => ?_, fun h => by cases h⟩
        have := m.mp h; rw [lt] at this; cases this
    · have c : l.contains t = false := by simpa using hl
      simp only [c, Bool.false_eq_true, ↓reduceIte]
      rw [← m]
      cases pl with
      | line => simp only [at_, fm]; simp [hl]
      | limbo => simp [at_, hl]
      | queue _ | dep _ | left _ | runs _ => exact Iff.rfl
  · have n := g.nodup pl
    cases pl with
    | line =>
      simp only [at_, fm]
      refine List.nodup_append.mpr ⟨n, g.nodup .limbo, fun a ha b hb e => ?_⟩
      subst e
      have h1 := (g.mem .line a).mp ha
      rw [(inl a).mp hb] at h1; cases h1
    | limbo => exact List.nodup_nil
    | queue _ | dep _ | left _ | runs _ => exact n
  · by_cases hl : t ∈ l
    · have c : l.contains t = true := by simpa using hl
      simp only [c, ↓reduceIte, Option.some.injEq] at ht; subst ht
      obtain ⟨x, hx, a, b, d⟩ := g.task t _ ((inl t).mp hl)
      refine ⟨x, hx, a, b, ?_, d⟩
      have q := ns t hl
      simp only [LSt.isSync, hx, Option.any_some] at q
      cases hd : x.dead with
      | true => exact .inl rfl
      | false => right; intro e; simp [hd, e] at q
    · have c : l.contains t = false := by simpa using hl
      simp only [c, Bool.false_eq_true, ↓reduceIte] at ht
      exact g.task t pl ht
  · by_cases hl : t ∈ l
    · exact g.own t _ ((inl t).mp hl) (by simp)
    · have c : l.contains t = false := by simpa using hl
      simp only [c, Bool.false_eq_true, ↓reduceIte] at ht
      exact g.own t pl ht hn
  · split at hu
    · cases hu
    · exact g.nowhere u y hy hu
  · show s.count (·.worker) + s.back + ((s.line ++ ext).filter (·.settle)).length ≤ s.made
    rw [List.filter_append, List.length_append, h2]
    have m : s.count (·.worker) + s.back + (s.line.filter (·.settle)).length + se.toNat ≤ s.made := hm
    omega

theorem GoodAt.handsIn {l : List Tid} (g : s.GoodAt P l loc) (se : Bool) (ns : ∀ t ∈ l, s.isSync t = false) (hm : s.withTask + se.toNat ≤ s.made) :
    ∃ loc', ({ s with line := s.line ++ endEntry l se } : LSt M L V).GoodAt P [] loc' := by
  refine g.handsIn1 se _ ?_ (endEntry_settle l se).1 ns hm
  unfold endEntry; split
  · next h => simp only [Bool.and_eq_true, List.isEmpty_iff] at h; rw [h.1]; rfl
  · simp

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.handsIn
