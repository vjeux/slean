import TasksAsLeans.Entry

/-! # The invariant holds once the line is worked off -/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place}

/-- An entry is taken out of the line: its tasks are in the limbo. -/
theorem GoodAt.takes {e : Entry} {es : List Entry} (g : s.GoodAt P [] loc) (h : s.line = e :: es) :
    ∃ loc', ({ s with line := es } : LSt M L V).GoodAt P (e.free ++ []) loc' ∧ ∀ t ∈ e.free, s.isSync t = false := by
  have inl : ∀ t ∈ e.free, loc t = some .line := fun t ht => (g.mem .line t).mp (by simp [at_, h, ht])
  have nd := g.nodup .line
  simp only [at_, h, List.flatMap_cons] at nd
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp nd
  have dec : ∀ t, Decidable (t ∈ e.free) := fun t => List.instDecidableMemOfLawfulBEq t e.free
  refine ⟨fun t => if t ∈ e.free then some .limbo else loc t, ?_, fun t ht => ?_⟩
  · refine ⟨fun pl u => ?_, fun pl => ?_, fun u pl hu => ?_, fun u pl hu hn => ?_, g.over, g.promise, g.dead, fun u y hy hu => ?_, g.there, g.threads, g.thread, ?_⟩
    · have m := g.mem pl u
      by_cases hu : u ∈ e.free
      · simp only [hu, ↓reduceIte, Option.some.injEq]
        have lu := inl u hu
        cases pl with
        | limbo => simp [at_, hu]
        | line =>
          simp only [at_]
          refine ⟨fun c => absurd rfl (n3 u hu u c), fun c => by cases c⟩
        | queue _ | dep _ | left _ | runs _ =>
          simp only [at_] at m ⊢
          refine ⟨fun c => ?_, fun c => by cases c⟩
          have := m.mp c; rw [lu] at this; cases this
      · simp only [hu, ↓reduceIte]
        rw [← m]
        cases pl with
        | limbo => simp [at_, hu]
        | line => simp [at_, h, hu]
        | queue _ | dep _ | left _ | runs _ => rfl
    · cases pl with
      | limbo => simpa [at_] using n1
      | line => exact n2
      | queue p => exact g.nodup (.queue p)
      | dep u => exact g.nodup (.dep u)
      | left i => exact g.nodup (.left i)
      | runs i => exact g.nodup (.runs i)
    · split at hu
      · next hf => cases hu; obtain ⟨x, a, b, c, d⟩ := g.task u _ (inl u hf); exact ⟨x, a, b, c, d.2⟩
      · exact g.task u pl hu
    · split at hu
      · next hf => exact g.own u _ (inl u hf) (by simp)
      · exact g.own u pl hu hn
    · split at hu
      · cases hu
      · exact g.nowhere u y hy hu
    · have m := g.made
      have c : ({ s with line := es } : LSt M L V).coming ≤ s.coming := by
        unfold LSt.coming; rw [h]; simp only [List.filter_cons]; split
        · simp
        · exact Nat.le_refl _
      have w : ({ s with line := es } : LSt M L V).withTask + s.coming = s.withTask + ({ s with line := es } : LSt M L V).coming := by
        show s.count (·.worker) + s.back + _ + s.coming = s.count (·.worker) + s.back + s.coming + _
        omega
      show ({ s with line := es } : LSt M L V).withTask ≤ s.made
      omega
  · obtain ⟨x, hx, _, _, d, _⟩ := g.task t _ (inl t ht)
    simp only [LSt.isSync, hx, Option.any_some]
    rcases d with d | d
    · simp [d]
    · simp [d]

/-- **One entry.** -/
theorem GoodAt.works1 {e : Entry} {es : List Entry} (g : s.GoodAt P [] loc) (h : s.line = e :: es) :
    ∃ loc', (({ s with line := es } : LSt M L V).works1 e).GoodAt P [] loc' := by
  obtain ⟨l1, g1, ns⟩ := g.takes h
  have k : Keeps ({ s with line := es } : LSt M L V) (({ s with line := es } : LSt M L V).spare (({ s with line := es } : LSt M L V).none_ e.settle) e) :=
    .of_tasks (spare_tasks _ _ _)
  obtain ⟨l2, g2, _, _⟩ := (g1.spare (({ s with line := es } : LSt M L V).none_ e.settle) e).hands (({ s with line := es } : LSt M L V).none_ e.settle) e.free fun t ht =>
    (k.isSync t).trans (ns t ht)
  unfold LSt.works1 LSt.starts
  exact g2.starts _

theorem GoodAt.go : ∀ (es : List Entry) {s : LSt M L V} {loc : Tid → Option Place},
    s.GoodAt P [] loc → s.line = es → ∃ loc', (locked.go es s).GoodAt P [] loc'
  | [], _, loc, g, _ => ⟨loc, g⟩
  | e :: es, s, _, g, h => by
    obtain ⟨l1, g1⟩ := g.works1 h
    exact GoodAt.go es g1 (works1_line ..)

end Tasks.LSt

