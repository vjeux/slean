import TasksAsLeans.Give

/-!
# What stands in the line starts what it would have started, whoever does what meanwhile

`Past j s s1`: a step from `s` to `s1` that the line doesn't see, after which the thread `j` is there if it was. `Past.worked`: then the same number of entries, worked off, starts `j` in
the one state as in the other.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s1 : LSt M L V} {i j : Thr} {loc : Tid → Option Place}

/-- `n` entries are worked off, one by one. -/
def worked : Nat → LSt M L V → LSt M L V
  | 0, s => s
  | n + 1, s => match s.line with
    | [] => s
    | e :: es => worked n (({ s with line := es } : LSt M L V).works1 e)

theorem worked_all : ∀ (es : List Entry) {s : LSt M L V}, s.line = es → worked es.length s = locked.go es s
  | [], _, _ => rfl
  | e :: es, s, h => by
    simp only [List.length_cons, worked, h, locked.go]
    exact worked_all es (works1_line ..)

def Past (j : Thr) (s s1 : LSt M L V) : Prop := ∃ φ ψ m ext δ β A, s1 = s.tr φ ψ m ext δ β ∧ Hidden φ ψ A ∧ Plain φ ∧ s.Sees φ ψ m ext δ β A ∧ (∀ e ∈ s.line, ∀ t ∈ e.free, A t) ∧
  ∀ h, (ψ j (some h)).isSome = true

theorem Past.there (p : Past j s s1) (h : (s.threads j).isSome = true) : (s1.threads j).isSome = true := by
  obtain ⟨φ, ψ, m, ext, δ, β, A, rfl, _, _, _, _, k⟩ := p
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  show (ψ j (s.threads j)).isSome = true
  rw [hy]; exact k y

theorem Past.longer (p : Past j s s1) : s.line.length ≤ s1.line.length := by
  obtain ⟨φ, ψ, m, ext, δ, β, A, rfl, _⟩ := p
  show _ ≤ (s.line ++ ext).length
  rw [List.length_append]; exact Nat.le_add_right _ _

/-- One entry is worked off in both. -/
theorem Past.works (p : Past j s s1) {e : Entry} {es : List Entry} (h : s.line = e :: es) :
    ∃ es1, s1.line = e :: es1 ∧ Past j (({ s with line := es } : LSt M L V).works1 e) (({ s1 with line := es1 } : LSt M L V).works1 e) := by
  obtain ⟨φ, ψ, m, ext, δ, β, A, rfl, hi, pl, g, a, k⟩ := p
  refine ⟨es ++ ext, by show s.line ++ ext = _; rw [h]; rfl, ?_⟩
  have w := works1_tr hi pl (g.line es) e (a e (by rw [h]; exact List.mem_cons_self ..))
  exact ⟨φ, ψ, m, ext, δ, β, A, w.1, hi, pl, w.2, fun e' he => a e' (by rw [h]; exact List.mem_cons_of_mem _ (by rwa [works1_line] at he)), k⟩

/-- **The same number of entries starts the thread `j` in both.** -/
theorem Past.worked : ∀ (n : Nat) {s s1 : LSt M L V}, Past j s s1 → n ≤ s.line.length → ((worked n s).threads j).isSome = true →
    ((LSt.worked n s1).threads j).isSome = true
  | 0, _, _, p, _, h => p.there h
  | n + 1, s, s1, p, l, h => by
    cases hl : s.line with
    | nil => rw [hl] at l; cases l
    | cons e es =>
      obtain ⟨es1, h1, q⟩ := p.works hl
      simp only [LSt.worked, hl, h1] at h ⊢
      refine Past.worked n q ?_ h
      rw [works1_line]; rw [hl] at l; exact Nat.le_of_succ_le_succ l

/-- What starts takes nobody's thread. -/
theorem starts_stay : ∀ (n : Nat) (s : LSt M L V), (s.threads j).isSome = true → ((starts.go n s).threads j).isSome = true
  | 0, s, h => by show (s.allLeave.threads j).isSome = true; rw [allLeave_threads]; exact h
  | n + 1, s, h => by
    unfold starts.go
    split
    · exact h
    · cases hf : s.first with
      | none => show (s.allLeave.threads j).isSome = true; rw [allLeave_threads]; exact h
      | some a =>
        obtain ⟨t, s2⟩ := a
        have h2 : (s2.threads j).isSome = true := by rw [(first_rest hf).1]; exact h
        dsimp only
        split
        · exact starts_stay n s2 h2
        · cases hb : s2.begins t with
          | none => exact h2
          | some a =>
            refine starts_stay n _ ?_
            show (upd a.1.threads (t + 1) _ j).isSome = true
            simp only [upd]; split
            · rfl
            · rw [(begins_threads (s' := a.1) (l := a.2) hb).1]; exact h2

/-- Only the thread `i` goes on, or the memory changes. -/
theorem own_past (g : s.GoodAt P [] loc) (hi : (s.threads i).isSome = true) (m : M → M) (f : List (LFr L) → List (LFr L)) : Past j s (s.own m i f) := by
  have cn : ∀ (p : LTh L → Bool), (∀ h fs, p { h with frames := fs } = p h) →
      (s.tr (fun _ x => x) (fun j y => y.map fun h => if j = i then { h with frames := f h.frames } else h) m [] 0 0).count p = s.count p := fun p hp => own_count (m := m) (i := i) (f := f) s p hp
  refine ⟨fun _ x => x, fun j y => y.map fun h => if j = i then { h with frames := f h.frames } else h, m, [], 0, 0, s.Has, by simp only [LSt.own, tr, List.append_nil, Nat.add_zero],
    ⟨fun _ _ => rfl, fun _ _ x => ⟨x, rfl, rfl, rfl, rfl, rfl⟩, fun t a l w b => ?_, fun t a => ?_⟩, id_plain, ⟨fun p t ht => .inl ⟨p, ht⟩, fun _ _ _ _ _ _ _ => rfl, ?_, ?_, ?_, fun t a => ?_, fun t a => (g.has_thread a).2⟩,
    fun e he t ht => .inr ⟨e, he, ht⟩, fun h => rfl⟩
  iterate 2
    · have n : t + 1 ≠ i := fun e => by have := (g.has_thread a).1; rw [e] at this; rw [this] at hi; cases hi
      simp [n]
  · exact cn _ fun _ _ => rfl
  · unfold withTask; rw [cn _ fun _ _ => rfl]; simp [coming, tr]
  · unfold busy; rw [cn _ fun _ _ => rfl]; simp [coming, leaving, tr]
  · rw [(g.has_thread a).1]; rfl

/-- What a step of the thread `i` is to all others: the line doesn't see it, or it's worked off by it. -/
def Passes (i : Thr) (s s1 : LSt M L V) : Prop := ∀ j, j ≠ i → Past j s s1 ∨ ((s.locked.threads j).isSome = true → (s1.threads j).isSome = true)

end Tasks.LSt

#print axioms Tasks.LSt.Past.worked
