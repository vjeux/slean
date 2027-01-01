import Own.Total

/-! # In which order references are released makes no difference -/

namespace Own

/-- What the release of `v` does at once, and what has to be released then; `none`: nothing is there. -/
def letGo (H : Heap) : V → Option (Heap × List V)
  | .imm _ => some (H, [])
  | .ptr a => match H a with
    | none => none
    | some c => match c.count with
      | 0 => some (H, [])
      | 1 => some (H.set a none, c.fields)
      | k + 2 => some (H.set a (some { c with count := k + 1 }), [])

theorem letGo_none {H : Heap} {v} (h : letGo H v = none) : ∃ a, v = .ptr a ∧ H a = none := by
  cases v with
  | imm n => cases h
  | ptr a =>
    refine ⟨a, rfl, ?_⟩
    simp only [letGo] at h
    split at h
    · assumption
    · split at h <;> cases h

/-- The heap after it is the one before, but for the object. -/
theorem letGo_some {H H1 : Heap} {v X} (h : letGo H v = some (H1, X)) : (H1 = H ∧ X = [] ∧ ∀ a, v = .ptr a → ∃ c, H a = some c ∧ c.count = 0) ∨
    ∃ a c, v = .ptr a ∧ H a = some c ∧ ((c.count = 1 ∧ H1 = H.set a none ∧ X = c.fields) ∨
      ∃ k, c.count = k + 2 ∧ H1 = H.set a (some { c with count := k + 1 }) ∧ X = []) := by
  cases v with
  | imm n => cases h; exact .inl ⟨rfl, rfl, fun a e => by cases e⟩
  | ptr a =>
    simp only [letGo] at h
    split at h
    · cases h
    · rename_i c hc
      split at h
      · rename_i h0; cases h; exact .inl ⟨rfl, rfl, fun b e => by cases e; exact ⟨c, hc, h0⟩⟩
      · rename_i h1; cases h; exact .inr ⟨a, c, rfl, hc, .inl ⟨h1, rfl, rfl⟩⟩
      · rename_i k h2; cases h; exact .inr ⟨a, c, rfl, hc, .inr ⟨k, h2, rfl, rfl⟩⟩

/-- A release is that of the first, and of what comes then. -/
theorem drop_first {H v vs r} : Drop H (v :: vs) r ↔ match letGo H v with
    | none => r = none
    | some (H1, X) => Drop H1 (X ++ vs) r := by
  cases v with
  | imm n => exact ⟨fun h => by cases h with | imm h => exact h, .imm⟩
  | ptr a =>
    simp only [letGo]
    cases hc : H a with
    | none =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h with
        | dead => rfl
        | pers h1 | dec h1 | free h1 => rw [hc] at h1; cases h1
      · subst h; exact .dead hc
    | some c =>
      simp only
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h with
        | dead h1 => rw [hc] at h1; cases h1
        | pers h1 h2 h => rw [hc] at h1; cases h1; simp only [h2]; exact h
        | dec h1 h2 h => rw [hc] at h1; cases h1; simp only [h2]; exact h
        | free h1 h2 h => rw [hc] at h1; cases h1; simp only [h2]; exact h
      · split at h
        · rename_i h1; split at h1 <;> cases h1
        · rename_i H1 X h1
          split at h1 <;> cases h1
          · rename_i h2; exact .pers hc h2 h
          · rename_i h2; exact .free hc h2 h
          · rename_i k h2; exact .dec hc h2 h

/-- What isn't there isn't there after another release. -/
theorem letGo_dead {H H2 : Heap} {v w Y} (h : letGo H v = none) (h2 : letGo H w = some (H2, Y)) : letGo H2 v = none := by
  obtain ⟨a, rfl, ha⟩ := letGo_none h
  have : H2 a = none := by
    rcases letGo_some h2 with ⟨rfl, _⟩ | ⟨b, c, _, hb, h3⟩
    · exact ha
    · have e : a ≠ b := fun e => by subst e; rw [ha] at hb; cases hb
      rcases h3 with ⟨_, rfl, _⟩ | ⟨k, _, rfl, _⟩ <;> rw [Heap.set_ne _ _ e] <;> exact ha
  simp [letGo, this]

theorem letGo_other {H : Heap} {a b x} (h : a ≠ b) : letGo (H.set b x) (.ptr a) = (letGo H (.ptr a)).map fun (H1, X) => (H1.set b x, X) := by
  simp only [letGo, Heap.set_ne _ _ h]
  cases H a with
  | none => rfl
  | some c =>
    simp only
    split <;> simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    · funext z; simp only [Heap.set]; split <;> split <;> simp_all
    · funext z; simp only [Heap.set]; split <;> split <;> simp_all

/-- Two releases, the one first or the other. -/
theorem letGo_both {H H1 H2 : Heap} {v w X Y} (h1 : letGo H v = some (H1, X)) (h2 : letGo H w = some (H2, Y)) :
    (letGo H1 w = none ∧ letGo H2 v = none) ∨
      ∃ H3 X' Y', letGo H1 w = some (H3, Y') ∧ letGo H2 v = some (H3, X') ∧ (X ++ Y').Perm (Y ++ X') := by
  by_cases e : v = w
  · subst e
    rw [h1] at h2; cases h2
    cases h3 : letGo H1 v with
    | none => exact .inl ⟨rfl, rfl⟩
    | some r => exact .inr ⟨r.1, r.2, r.2, rfl, rfl, .refl _⟩
  · right
    rcases letGo_some h1 with ⟨rfl, rfl, _⟩ | ⟨a, c, rfl, hc, h3⟩
    · exact ⟨H2, [], Y, h2, by
        rcases letGo_some h2 with ⟨rfl, _⟩ | ⟨b, d, rfl, hd, h4⟩
        · exact h1
        · cases v with
          | imm n => rfl
          | ptr a =>
            have hab : a ≠ b := fun x => e (by rw [x])
            rcases h4 with ⟨_, rfl, _⟩ | ⟨k, _, rfl, _⟩ <;> rw [letGo_other hab, h1] <;> rfl, by simp⟩
    · rcases letGo_some h2 with ⟨rfl, rfl, _⟩ | ⟨b, d, rfl, hd, h4⟩
      · refine ⟨H1, X, [], ?_, h1, by simp⟩
        cases w with
        | imm n => rfl
        | ptr b =>
          have hab : b ≠ a := fun x => e (by rw [x])
          rcases h3 with ⟨_, rfl, _⟩ | ⟨k, _, rfl, _⟩ <;> rw [letGo_other hab, h2] <;> rfl
      · have hab : a ≠ b := fun x => e (by rw [x])
        have swap : ∀ x y, (H.set b y).set a x = (H.set a x).set b y := by
          intro x y; funext z; simp only [Heap.set]; split <;> split <;> simp_all
        rcases h3 with ⟨_, rfl, rfl⟩ | ⟨k, _, rfl, rfl⟩ <;> rcases h4 with ⟨_, rfl, rfl⟩ | ⟨l, _, rfl, rfl⟩ <;>
          refine ⟨_, _, _, by rw [letGo_other (Ne.symm hab), h2]; rfl, by rw [letGo_other hab, h1]; simp only [Option.map_some]; rw [swap], List.perm_append_comm⟩

/-- A release makes the heap smaller, or the list. -/
theorem letGo_less {top} {H H1 : Heap} {v X} (hb : ∀ a, top ≤ a → H a = none) (h : letGo H v = some (H1, X)) :
    (∀ a, top ≤ a → H1 a = none) ∧ (objects H1 top < objects H top ∨ objects H1 top = objects H top ∧ X = []) := by
  rcases letGo_some h with ⟨rfl, rfl, _⟩ | ⟨a, c, rfl, hc, h3⟩
  · exact ⟨hb, .inr ⟨rfl, rfl⟩⟩
  · have ha : a < top := by
      rcases Nat.lt_or_ge a top with h1 | h1
      · exact h1
      · rw [hb a h1] at hc; cases hc
    have keep : ∀ x b, top ≤ b → H.set a x b = none := fun x b hb' => by rw [Heap.set_ne _ _ (by omega)]; exact hb b hb'
    rcases h3 with ⟨_, rfl, rfl⟩ | ⟨k, _, rfl, rfl⟩
    · refine ⟨keep _, .inl ?_⟩
      have := objects_less hc top; simp only [ha, ite_true] at this; omega
    · exact ⟨keep _, .inr ⟨objects_same hc top, rfl⟩⟩

theorem drop_perm (top : Nat) (H : Heap) (hb : ∀ a, top ≤ a → H a = none) (vs ws : List V) (p : vs.Perm ws) (r) (d : Drop H vs r) : Drop H ws r := by
  match vs, ws with
  | [], ws => rw [List.nil_perm.1 p]; exact d
  | v :: vs, [] => exact absurd p.symm (by simp)
  | v :: vs, w :: ws =>
    rw [drop_first] at d ⊢
    by_cases e : v = w
    · subst e
      have p' := (List.perm_cons v).1 p
      cases h1 : letGo H v with
      | none => rw [h1] at d; exact d
      | some r1 =>
        obtain ⟨H1, X⟩ := r1
        rw [h1] at d
        obtain ⟨hb1, hl⟩ := letGo_less hb h1
        have t : objects H1 top < objects H top ∨ objects H1 top = objects H top ∧ (X ++ vs).length < (v :: vs).length :=
          hl.imp_right fun ⟨h, e⟩ => ⟨h, by subst e; simp⟩
        exact drop_perm top H1 hb1 (X ++ vs) (X ++ ws) (p'.append_left X) r d
    · -- (what else there is)
      obtain ⟨N, pw⟩ : ∃ N, ws.Perm (v :: N) := by
        have : v ∈ w :: ws := p.subset (List.mem_cons_self ..)
        rcases List.mem_cons.1 this with h | h
        · exact absurd h e
        · exact ⟨_, List.perm_cons_erase h⟩
      have pv : vs.Perm (w :: N) := (List.perm_cons v).1 (p.trans (((List.perm_cons w).2 pw).trans (.swap v w N)))
      have len : ws.length = N.length + 1 := by simpa using pw.length_eq
      have len' : vs.length = N.length + 1 := by simpa using pv.length_eq
      have pull : ∀ (x : V) (Z ys : List V), ys.Perm (x :: N) → (Z ++ ys).Perm (x :: (Z ++ N)) := fun x Z ys h =>
        (h.append_left Z).trans List.perm_middle
      cases h1 : letGo H v with
      | none =>
        rw [h1] at d; subst d
        cases h2 : letGo H w with
        | none => rfl
        | some r2 =>
          obtain ⟨H2, Y⟩ := r2
          obtain ⟨hb2, hl2⟩ := letGo_less hb h2
          have t : objects H2 top < objects H top ∨ objects H2 top = objects H top ∧ (v :: (Y ++ N)).length < (v :: vs).length :=
            hl2.imp_right fun ⟨h, e⟩ => ⟨h, by subst e; simp; omega⟩
          exact drop_perm top H2 hb2 (v :: (Y ++ N)) (Y ++ ws) (pull v Y ws pw).symm none (by rw [drop_first, letGo_dead h1 h2])
      | some r1 =>
        obtain ⟨H1, X⟩ := r1
        rw [h1] at d
        obtain ⟨hb1, hl1⟩ := letGo_less hb h1
        have t : objects H1 top < objects H top ∨ objects H1 top = objects H top ∧ (X ++ vs).length < (v :: vs).length :=
          hl1.imp_right fun ⟨h, e⟩ => ⟨h, by subst e; simp⟩
        have d1 := drop_perm top H1 hb1 (X ++ vs) (w :: (X ++ N)) (pull w X vs pv) r d
        rw [drop_first] at d1
        cases h2 : letGo H w with
        | none => rw [letGo_dead h2 h1] at d1; exact d1
        | some r2 =>
          obtain ⟨H2, Y⟩ := r2
          obtain ⟨hb2, hl2⟩ := letGo_less hb h2
          have t2 : objects H2 top < objects H top ∨ objects H2 top = objects H top ∧ (v :: (Y ++ N)).length < (v :: vs).length :=
            hl2.imp_right fun ⟨h, e⟩ => ⟨h, by subst e; simp; omega⟩
          refine drop_perm top H2 hb2 (v :: (Y ++ N)) (Y ++ ws) (pull v Y ws pw).symm r ?_
          rw [drop_first]
          rcases letGo_both h1 h2 with ⟨h3, h4⟩ | ⟨H3, X', Y', h3, h4, p3⟩
          · rw [h3] at d1; rw [h4]; exact d1
          · rw [h3] at d1; rw [h4]
            obtain ⟨hb3, hl3⟩ := letGo_less hb1 h3
            have t3 : objects H3 top < objects H top ∨ objects H3 top = objects H top ∧ (Y' ++ (X ++ N)).length < (v :: vs).length := by
              rcases hl1 with hl1 | ⟨hl1, e1⟩ <;> rcases hl3 with hl3 | ⟨hl3, e3⟩
              · exact .inl (by omega)
              · exact .inl (by omega)
              · exact .inl (by omega)
              · subst e1; subst e3; exact .inr ⟨by omega, by simp; omega⟩
            refine drop_perm top H3 hb3 (Y' ++ (X ++ N)) (X' ++ (Y ++ N)) ?_ r d1
            rw [← List.append_assoc, ← List.append_assoc]
            exact ((List.perm_append_comm.trans p3).trans List.perm_append_comm).append_right N
termination_by (objects H top, vs.length)
decreasing_by all_goals exact Prod.lex_def.2 (by assumption)

#print axioms drop_perm

end Own
