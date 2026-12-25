import Own.SameStep

/-! # Stores, releases and frees of both -/

namespace Own

section
variable {P Q : Prog} {H Hv H' : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {e e' : Env} {s : Two}

/-- A cell held alone, in all three heaps. -/
theorem three_cells (hr : Rel P s H Hv H' e e' F top W α) {r a d} (hop : (s.p.get r).opened = true) (ha : α r = .ptr a)
    (hap : s.settled.apart r = true) (hd : Hv a = some d) (h1 : d.count = 1) :
    H a = some d ∧ dueAt α s.settled.due a = 0 ∧ ∃ fs, H' a = some { d with fields := fs } ∧ fs.length = d.fields.length := by
  have hz := settled_apart hr hop ha hap
  obtain ⟨fs, h2, h3, _⟩ := hr.waits.get hd
  refine ⟨?_, hz, fs, h2, h3⟩
  rw [(settled_ok hr).due, raise_some hd, hz]; simp [h1]; cases d; simp_all

theorem settled_dueOk (hr : Rel P s H Hv H' e e' F top W α) {q : St} (hl : q.objs.length = s.p.objs.length) {Hv1 : Heap}
    (h : ∀ a, Hv a ≠ none → Hv1 a ≠ none) : ∀ r n, (r, n) ∈ s.settled.due → r < q.objs.length ∧ (n ≠ 0 → ∀ a, α r = .ptr a → Hv1 a ≠ none) := by
  intro r n hm
  obtain ⟨h1, h2⟩ := (settled_ok hr).dueOk r n hm
  rw [settled_p] at h1
  exact ⟨by omega, fun h3 a ha => h a (h2 h3 a ha)⟩

theorem set_live {a} {c : Cell} : ∀ b, Hv b ≠ none → Hv.set a (some c) b ≠ none := by
  intro b hb
  by_cases e1 : b = a
  · subst e1; simp
  · rw [Heap.set_ne _ _ e1]; exact hb

theorem sameSet (hr : RelX P s H H' e e') {c : Both} {x i y v i' z s2}
    (h : sameStep c s (.set x i y) (.set v i' z) = .ok s2) : i' = i ∧ e' v = e x ∧ ∀ a, e x = .ptr a → ∃ d fs, H a = some d ∧ d.count = 1 ∧
      H' a = some { d with fields := fs } ∧ fs.length = d.fields.length ∧ (i < d.fields.length →
        RelX P s2 (H.set a (some { d with fields := d.fields.set i (e.arg y) })) (H'.set a (some { d with fields := fs.set i (e'.arg z) })) e e') := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  simp only [sameStep] at h
  split at h
  · cases h
  · rename_i hs
    simp only [sameInstr, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    subst h1
    obtain ⟨r, h4, h⟩ := bind_ok h
    split at h
    · cases h
    · rename_i hap
      have hap : s.settled.apart r = true := by simpa using hap
      obtain ⟨q, h5, h⟩ := bind_ok h
      rw [settled_p] at h4 h5
      refine ⟨rfl, isIt_ok hr.sat hr.names h2, fun a hx => ?_⟩
      obtain ⟨hop, ha, d, hd, hc1⟩ := own1_ok hr.sat h4 hx
      obtain ⟨hH, hz, fs, hH', hl⟩ := three_cells hr hop ha hap hd hc1
      have hz' := argIs_ok hr.sat hr.names h3
      refine ⟨d, fs, hH, hc1, hH', hl, fun hi => ?_⟩
      obtain ⟨e1, ho⟩ := after_ok' h
      subst e1
      obtain ⟨F1, t1, _⟩ := set_ok hr.sat h5 hx hd hi
      have hlen := set_len h5
      rw [show H.set a (some { d with fields := d.fields.set i (e.arg y) }) =
        raise (dueAt α s.settled.due) (Hv.set a (some { d with fields := d.fields.set i (e.arg y) })) by
          rw [raise_set (.inl hz), ← (settled_ok hr).due]]
      refine ⟨_, F1, top, W, α, Rel.next t1 (by rw [settled_names]; exact hr.names.sub (Nat.le_of_eq hlen.symm) fun _ h => h) ho ?_ rfl
        (settled_dueOk hr hlen set_live)⟩
      rw [settled_wait]
      intro b
      by_cases e1 : b = a
      · subst e1
        refine .inr ⟨{ d with fields := d.fields.set i (e.arg y) }, fs.set i (e'.arg z), by simp, by simp, by simp [hl], fun j => ?_⟩
        by_cases e2 : j = i
        · subst e2; left; rw [List.getElem?_set_self hi, List.getElem?_set_self (by omega), hz']
        · simp only [List.getElem?_set_ne (Ne.symm e2)]
          obtain ⟨gs, h6, _, h7⟩ := hr.waits.get hd
          rw [hH'] at h6
          have : fs = gs := by simpa using h6
          subst this
          exact (h7 j).imp_right fun ⟨r', h8, h9⟩ => ⟨r', List.mem_filter.2 ⟨h8, by simp [e2]⟩, h9⟩
      · rw [Heap.set_ne _ _ e1, Heap.set_ne _ _ e1]
        rcases hr.waits b with h6 | ⟨c, gs, h6, h7, h8, h9⟩
        · exact .inl h6
        · refine .inr ⟨c, gs, h6, h7, h8, fun j => (h9 j).imp_right fun ⟨r', h10, h11⟩ => ⟨r', List.mem_filter.2 ⟨h10, ?_⟩, h11⟩⟩
          simp only [bne_iff_ne, ne_eq, Prod.mk.injEq, not_and]
          intro e2; subst e2; rw [ha] at h11; cases h11; exact absurd rfl e1

theorem Waits.cell {wait a d d' fs} (h : Waits α wait Hv H') (hd : Hv a = some d) (hd' : H' a = some { d with fields := fs })
    (hf : d'.fields = d.fields) : Waits α wait (Hv.set a (some d')) (H'.set a (some { d' with fields := fs })) := by
  obtain ⟨gs, h1, h2, h3⟩ := h.get hd
  rw [hd'] at h1
  have : fs = gs := by simpa using h1
  subst this
  intro b
  by_cases e1 : b = a
  · subst e1; exact .inr ⟨d', fs, by simp, by simp, by rw [hf]; exact h2, by rw [hf]; exact h3⟩
  · rw [Heap.set_ne _ _ e1, Heap.set_ne _ _ e1]; exact h b

theorem setTag_len {sigs find} {p q : St} {x k} (h : step sigs find p (.setTag x k) = .ok q) : q.objs.length = p.objs.length := by
  simp only [step] at h
  obtain ⟨r, _, h⟩ := bind_ok h
  cases h; simp [noFlags]

theorem sset_len {sigs find} {p q : St} {x k y} (h : step sigs find p (.sset x k y) = .ok q) : q = p := by
  simp only [step] at h
  obtain ⟨r, _, h⟩ := bind_ok h
  cases h; rfl

theorem sameTag (hr : RelX P s H H' e e') {c : Both} {x k v k' s2}
    (h : sameStep c s (.setTag x k) (.setTag v k') = .ok s2) : k' = k ∧ e' v = e x ∧ ∀ a, e x = .ptr a → ∃ d fs, H a = some d ∧ d.count = 1 ∧
      H' a = some { d with fields := fs } ∧
        RelX P s2 (H.set a (some { d with tag := (k, d.tag.2) })) (H'.set a (some { d with tag := (k, d.tag.2), fields := fs })) e e' := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  simp only [sameStep] at h
  split at h
  · cases h
  · rename_i hs
    simp only [sameInstr, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨h1, h2⟩ := hs
    subst h1
    obtain ⟨r, h4, h⟩ := bind_ok h
    split at h
    · cases h
    · rename_i hap
      have hap : s.settled.apart r = true := by simpa using hap
      obtain ⟨q, h5, h⟩ := bind_ok h
      rw [settled_p] at h4 h5
      refine ⟨rfl, isIt_ok hr.sat hr.names h2, fun a hx => ?_⟩
      obtain ⟨hop, ha, d, hd, hc1⟩ := own1_ok hr.sat h4 hx
      obtain ⟨hH, hz, fs, hH', hl⟩ := three_cells hr hop ha hap hd hc1
      refine ⟨d, fs, hH, hc1, hH', ?_⟩
      obtain ⟨e1, ho⟩ := after_ok' h
      subst e1
      obtain ⟨F1, t1, _⟩ := setTag_ok hr.sat h5 hx hd
      have hlen := setTag_len h5
      rw [show H.set a (some { d with tag := (k, d.tag.2) }) = raise (dueAt α s.settled.due) (Hv.set a (some { d with tag := (k, d.tag.2) })) by
          rw [raise_set (.inl hz), ← (settled_ok hr).due]]
      refine ⟨_, F1, top, W, α, Rel.next t1 (by rw [settled_names]; exact hr.names.sub (Nat.le_of_eq hlen.symm) fun _ h => h) ho ?_ rfl
        (settled_dueOk hr hlen set_live)⟩
      rw [settled_wait]
      exact hr.waits.cell (d' := { d with tag := (k, d.tag.2) }) hd hH' rfl

theorem sameNum (hr : RelX P s H H' e e') {c : Both} {x k y v k' z s2}
    (h : sameStep c s (.sset x k y) (.sset v k' z) = .ok s2) : k' = k ∧ e' z = e y ∧ e' v = e x ∧ ∀ a, e x = .ptr a → ∃ d fs, H a = some d ∧ d.count = 1 ∧
      H' a = some { d with fields := fs } ∧ ∀ n, e y = .imm n →
        RelX P s2 (H.set a (some { d with nums := upd d.nums k n })) (H'.set a (some { d with nums := upd d.nums k n, fields := fs })) e e' := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  simp only [sameStep] at h
  split at h
  · cases h
  · rename_i hs
    simp only [sameInstr, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    subst h1
    obtain ⟨r, h4, h⟩ := bind_ok h
    split at h
    · cases h
    · rename_i hap
      have hap : s.settled.apart r = true := by simpa using hap
      obtain ⟨q, h5, h⟩ := bind_ok h
      rw [settled_p] at h4 h5
      refine ⟨rfl, isIt_ok hr.sat hr.names h3, isIt_ok hr.sat hr.names h2, fun a hx => ?_⟩
      obtain ⟨hop, ha, d, hd, hc1⟩ := own1_ok hr.sat h4 hx
      obtain ⟨hH, hz, fs, hH', hl⟩ := three_cells hr hop ha hap hd hc1
      refine ⟨d, fs, hH, hc1, hH', fun n _ => ?_⟩
      obtain ⟨e1, ho⟩ := after_ok' h
      subst e1
      obtain ⟨F1, t1, _⟩ := sset_ok hr.sat h5 (n := n) hx hd
      have hlen : q.objs.length = s.p.objs.length := by rw [sset_len h5]
      rw [show H.set a (some { d with nums := upd d.nums k n }) = raise (dueAt α s.settled.due) (Hv.set a (some { d with nums := upd d.nums k n })) by
          rw [raise_set (.inl hz), ← (settled_ok hr).due]]
      refine ⟨_, F1, top, W, α, Rel.next t1 (by rw [settled_names]; exact hr.names.sub (Nat.le_of_eq hlen.symm) fun _ h => h) ho ?_ rfl
        (settled_dueOk hr hlen set_live)⟩
      rw [settled_wait]
      exact hr.waits.cell (d' := { d with nums := upd d.nums k n }) hd hH' rfl

/-! ## Releases -/

/-- A release touches none of `O`, objects that nothing it gets to refers to. -/
theorem drop_waits {wait} {O : Nat → Prop} {vs r'} (hd : Drop H' vs r') : ∀ {Hv}, Waits α wait Hv H' → (∀ r i a, (r, i) ∈ wait → α r = .ptr a → O a) →
    (∀ a, O a → V.ptr a ∉ vs) → (∀ b c, ¬ O b → Hv b = some c → ∀ a, O a → V.ptr a ∉ c.fields) →
    (r' = none ∧ Drop Hv vs none) ∨ ∃ H1' Hv1, r' = some H1' ∧ Drop Hv vs (some Hv1) ∧ Waits α wait Hv1 H1' := by
  have same : ∀ {Hv H' : Heap} {a}, Waits α wait Hv H' → (∀ r i a, (r, i) ∈ wait → α r = .ptr a → O a) → ¬ O a → H' a = Hv a :=
    fun h h1 h2 => h.same fun r i hm ha => h2 (h1 r i _ hm ha)
  have rest : ∀ {Hv : Heap} {a x}, (∀ c, x = some c → ∃ d, Hv a = some d ∧ c.fields = d.fields) →
      (∀ b c, ¬ O b → Hv b = some c → ∀ a, O a → V.ptr a ∉ c.fields) → ∀ b c, ¬ O b → Hv.set a x b = some c → ∀ a, O a → V.ptr a ∉ c.fields := by
    intro Hv a x hx h b c hb hc a' ha'
    by_cases e1 : b = a
    · subst e1; rw [Heap.set_same] at hc
      obtain ⟨d, h1, h2⟩ := hx c hc
      rw [h2]; exact h b d hb h1 a' ha'
    · rw [Heap.set_ne _ _ e1] at hc; exact h b c hb hc a' ha'
  induction hd with
  | nil H => intro Hv h _ _ _; exact .inr ⟨H, Hv, rfl, .nil _, h⟩
  | imm _ ih =>
    intro Hv h h1 h2 h3
    rcases ih h h1 (fun a ha hm => h2 a ha (List.mem_cons_of_mem _ hm)) h3 with ⟨h4, h5⟩ | ⟨H1, Hv1, h4, h5, h6⟩
    · exact .inl ⟨h4, .imm h5⟩
    · exact .inr ⟨H1, Hv1, h4, .imm h5, h6⟩
  | dead ha => intro Hv h _ _ _; exact .inl ⟨rfl, .dead (h.dead.2 ha)⟩
  | @pers H a vs c r ha h0 _ ih =>
    intro Hv h h1 h2 h3
    have hO : ¬ O a := fun h4 => h2 a h4 (List.mem_cons_self ..)
    have hc := same h h1 hO
    rw [ha] at hc
    rcases ih h h1 (fun a ha hm => h2 a ha (List.mem_cons_of_mem _ hm)) h3 with ⟨h4, h5⟩ | ⟨H1, Hv1, h4, h5, h6⟩
    · exact .inl ⟨h4, .pers hc.symm h0 h5⟩
    · exact .inr ⟨H1, Hv1, h4, .pers hc.symm h0 h5, h6⟩
  | @dec H a vs c k r ha hk _ ih =>
    intro Hv h h1 h2 h3
    have hO : ¬ O a := fun h4 => h2 a h4 (List.mem_cons_self ..)
    have hc := same h h1 hO
    rw [ha] at hc
    rcases ih (h.set _) h1 (fun a ha hm => h2 a ha (List.mem_cons_of_mem _ hm))
      (rest (fun d hd => ⟨c, hc.symm, by cases hd; rfl⟩) h3) with ⟨h4, h5⟩ | ⟨H1, Hv1, h4, h5, h6⟩
    · exact .inl ⟨h4, .dec hc.symm hk h5⟩
    · exact .inr ⟨H1, Hv1, h4, .dec hc.symm hk h5, h6⟩
  | @free H a vs c r ha hk _ ih =>
    intro Hv h h1 h2 h3
    have hO : ¬ O a := fun h4 => h2 a h4 (List.mem_cons_self ..)
    have hc := same h h1 hO
    rw [ha] at hc
    rcases ih (h.set _) h1 (fun a' ha' hm => by
        rcases List.mem_append.1 hm with hm | hm
        · exact h3 a c hO hc.symm a' ha' hm
        · exact h2 a' ha' (List.mem_cons_of_mem _ hm))
      (rest (fun d hd => by cases hd) h3) with ⟨h4, h5⟩ | ⟨H1, Hv1, h4, h5, h6⟩
    · exact .inl ⟨h4, .free hc.symm hk h5⟩
    · exact .inr ⟨H1, Hv1, h4, .free hc.symm hk h5, h6⟩

/-- What a release frees stays free. -/
theorem drop_dead {H : Heap} {vs r} (hd : Drop H vs r) : ∀ {H1}, r = some H1 → ∀ {a}, H a = none → H1 a = none := by
  have set : ∀ {H : Heap} {b c x}, H b = some c → ∀ {a}, H a = none → H.set b x a = none := by
    intro H b c x hb a ha
    rw [Heap.set_ne _ _ (fun e => by subst e; rw [hb] at ha; cases ha)]; exact ha
  induction hd with
  | nil H => intro H1 h a ha; cases h; exact ha
  | imm _ ih => intro H1 h a ha; exact ih h ha
  | dead _ => intro H1 h; cases h
  | pers _ _ _ ih => intro H1 h a ha; exact ih h ha
  | dec hc _ _ ih => intro H1 h a ha; exact ih h (set hc ha)
  | free hc _ _ ih => intro H1 h a ha; exact ih h (set hc ha)

/-- A release does the same where more is counted, of nothing that it frees. -/
theorem drop_raise {d : Nat → Nat} {H : Heap} {vs r} (hd : Drop H vs r) : ∀ {H1}, r = some H1 → (∀ a, H1 a = none → d a = 0) →
    Drop (raise d H) vs (some (raise d H1)) := by
  induction hd with
  | nil H => intro H1 h _; cases h; exact .nil _
  | imm _ ih => intro H1 h hz; exact .imm (ih h hz)
  | dead _ => intro H1 h; cases h
  | pers hc h0 _ ih => intro H1 h hz; exact .pers (raise_some hc) (by simp [h0]) (ih h hz)
  | @dec H a vs c k r hc hk _ ih =>
    intro H1 h hz
    refine .dec (k := k + d a) (raise_some hc) (by simp only [hk]; rw [ite_eq_right (by omega)]; omega) ?_
    have := ih h hz
    have e1 : raise d (H.set a (some { c with count := k + 1 })) = (raise d H).set a (some { c with count := k + d a + 1 }) := by
      funext b
      by_cases e : b = a
      · subst e; simp only [raise, Heap.set_same, Option.map_some]; rw [ite_eq_right (by omega)]; congr 2; omega
      · simp [raise, Heap.set_ne _ _ e]
    rw [e1] at this; exact this
  | @free H a vs c r hc hk hd ih =>
    intro H1 h hz
    have h0 : d a = 0 := hz a (drop_dead hd h (by simp))
    refine .free (raise_some hc) (by simp [hk, h0]) ?_
    have := ih h hz
    rw [raise_set_none] at this; exact this

theorem sameDec (hr : RelX P s H H' e e') {c : Both} {x k v k' s2 r'}
    (h : sameStep c s (.dec x k) (.dec v k') = .ok s2) (hd : Drop H' (List.replicate k' (e' v)) r') :
    ∃ H1 H1', r' = some H1' ∧ Drop H (List.replicate k (e x)) (some H1) ∧ RelX P s2 H1 H1' e e' := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  simp only [sameStep] at h
  split at h
  · cases h
  · rename_i hs
    simp only [sameInstr, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨h1, h2⟩ := hs
    subst h1
    obtain ⟨q, h5, h⟩ := bind_ok h
    rw [settled_p] at h5
    split at h
    · cases h
    rename_i hlive
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hlive
    obtain ⟨e1, ho⟩ := after_ok' h
    subst e1
    rw [isIt_ok hr.sat hr.names h2] at hd
    -- what is held alone after the references are given up is not among what they get to
    have h5' := h5
    simp only [step] at h5'
    obtain ⟨w, h6, h5'⟩ := bind_ok h5'
    obtain ⟨p1, h7, h5'⟩ := bind_ok h5'
    cases h5'
    obtain ⟨t0, f0, o0⟩ := noFlags_ok hr.sat
    obtain ⟨F1, t1, _, m1⟩ := consumeN_ok t0 (by rw [o0]; exact var_ok hr.sat h6) h7
    have hO : ∀ a, (W.priv a ∨ ∃ t, (p1.get t).opened = true ∧ α t = .ptr a) → refs F1 top a = 0 ∧ V.ptr a ∉ List.replicate k (e x) := by
      intro a ha
      rcases ha with ha | ⟨t, ht, ha⟩
      · obtain ⟨h8, _, _, h9, _⟩ := t1.priv a ha; exact ⟨h8, fun h => h9 (List.mem_append_left _ h)⟩
      · obtain ⟨_, _, _, _, _, h8, _, _, h9⟩ := t1.opened_one ht ha
        refine ⟨h8, fun h => ?_⟩
        have := cnt_pos.2 (List.mem_append_left [] h); omega
    have hlen : p1.objs.length = s.p.objs.length := by rw [m1.len, o0]
    rcases drop_waits (O := fun a => W.priv a ∨ ∃ t, (p1.get t).opened = true ∧ α t = .ptr a) hd hr.waits
      (fun r i a hm ha => .inr ⟨r, by have := ho r i (by simpa using hm); simpa [tidy_get] using this, ha⟩)
      (fun a ha => (hO a ha).2) (fun b c hb hc a ha hm => by
        have hF : F1 b = c.fields := Classical.byContradiction fun h8 => hb ((t1.full b c hc h8).imp_left And.left)
        have hbt : b < top := t1.inv.lt hc
        have := refs_pos (F := F1) (a := a) hbt (by rw [hF]; exact hm)
        have := (hO a ha).1; omega) with ⟨_, h9⟩ | ⟨H1', H1, h8, h9, h10⟩
    · obtain ⟨_, _, h11, _⟩ := dec_step hr.sat h5 h9; cases h11
    · obtain ⟨H2, F2, h11, t2, _⟩ := dec_step hr.sat h5 h9
      cases h11
      have hl : ∀ r n, (r, n) ∈ s.settled.due → n ≠ 0 → ∀ a, α r = .ptr a → H1 a ≠ none := fun r n hm hn a ha => by
        have := (hlive _ hm).resolve_left hn
        obtain ⟨d, hd⟩ := t2.live (alive_sound this) ha
        rw [hd]; simp
      refine ⟨_, H1', h8, by rw [(settled_ok hr).due]; exact drop_raise h9 rfl fun a ha => dueAt_zero fun r n hm hra =>
        Classical.byContradiction fun hn => hl r n hm hn a hra ha, H1, F2, top, W, α,
        Rel.next t2 ?_ ho (by rw [settled_wait]; exact h10) rfl fun r n hm => ?_⟩
      · rw [settled_names]; exact hr.names.sub (by simp [hlen]) fun _ h => h
      · obtain ⟨h12, _⟩ := (settled_ok hr).dueOk r n hm
        rw [settled_p] at h12
        exact ⟨by simp [hlen]; omega, fun hn a ha => hl r n hm hn a ha⟩

theorem due_none {l : List (Nat × Nat)} {a} (h : dueAt α l a = 0) : ∀ r n, (r, n) ∈ l → α r = .ptr a → n = 0 := by
  induction l with
  | nil => intro _ _ h; cases h
  | cons x l ih =>
    obtain ⟨r', n'⟩ := x
    simp only [dueAt] at h
    intro r n hm ha
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm; simp only [ha, ite_true] at h; omega
    · exact ih (by omega) r n hm ha

theorem del_len {sigs find} {p q : St} {x} (h : step sigs find p (.del x) = .ok q) : q.objs.length = p.objs.length := by
  simp only [step] at h
  obtain ⟨w, _, h⟩ := bind_ok h
  split at h
  · split at h
    · cases h; rfl
    · split at h
      · cases h; simp [noFlags]
      · cases h
  · cases h; rfl

theorem sameDel (hr : RelX P s H H' e e') {c : Both} {x v s2}
    (h : sameStep c s (.del x) (.del v) = .ok s2) : e' v = e x ∧ (∀ m, e x = .imm m → RelX P s2 H H' e e') ∧
      ∀ a, e x = .ptr a → ∃ d fs, H a = some d ∧ d.count = 1 ∧ H' a = some { d with fields := fs } ∧
        RelX P s2 (H.set a none) (H'.set a none) e e' := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  simp only [sameStep] at h
  split at h
  · cases h
  · rename_i hs
    simp only [sameInstr, Bool.not_eq_true', Bool.not_eq_false] at hs
    refine ⟨isIt_ok hr.sat hr.names hs, ?_⟩
    obtain ⟨q, h5, h⟩ := bind_ok h
    rw [settled_p] at h5 h
    have hlen := del_len h5
    have hn : Names α e e' q s.settled.names := by rw [settled_names]; exact hr.names.sub (Nat.le_of_eq hlen.symm) fun _ h => h
    obtain ⟨d1, d2⟩ := del_step hr.sat h5
    split at h
    · rename_i r hl
      obtain ⟨hrl, hx⟩ := hr.sat.env x _ hl
      split at h
      · cases h
      · rename_i hap
        obtain ⟨e1, ho⟩ := after_ok' h
        subst e1
        refine ⟨fun m hm => ⟨Hv, F, top, W, α, Rel.next (d1 m hm) hn ho ?_ (settled_ok hr).due (settled_dueOk hr hlen fun _ h => h)⟩, fun a ha => ?_⟩
        · rw [settled_wait]
          refine hr.waits.mono fun r' i a hm' ha => ⟨r', List.mem_filter.2 ⟨hm', ?_⟩, ha⟩
          simp only [bne_iff_ne, ne_eq]
          intro e1; subst e1; rw [← hx, hm] at ha; cases ha
        · obtain ⟨⟨d, hd, hc1⟩, F1, t1, _⟩ := d2 a ha
          have ha' : α r = .ptr a := by rw [← hx, ha]
          have hni := not_immediate hr.sat hrl ha'
          have hap : s.settled.apart r = true := by simpa [hni] using hap
          have hop : (s.p.get r).opened = true := by
            simp only [step] at h5
            obtain ⟨w, h6, h5⟩ := bind_ok h5
            simp only [St.var, hl] at h6; cases h6
            simp only [hni] at h5
            split at h5
            · rename_i h7; cases h7
            · split at h5
              · rename_i h7; exact h7
              · cases h5
          obtain ⟨hH, hz, fs, hH', _⟩ := three_cells hr hop ha' hap hd hc1
          refine ⟨d, fs, hH, hc1, hH', _, F1, top, W, α, Rel.next t1 hn ho ?_ ?_ fun r' n hm' => ?_⟩
          · rw [settled_wait]
            intro b
            by_cases e1 : b = a
            · subst e1; exact .inl (by simp)
            · rw [Heap.set_ne _ _ e1, Heap.set_ne _ _ e1]
              rcases hr.waits b with h6 | ⟨c, gs, h6, h7, h8, h9⟩
              · exact .inl h6
              · refine .inr ⟨c, gs, h6, h7, h8, fun j => (h9 j).imp_right fun ⟨r', h10, h11⟩ => ⟨r', List.mem_filter.2 ⟨h10, ?_⟩, h11⟩⟩
                simp only [bne_iff_ne, ne_eq]
                intro e2; subst e2; rw [ha'] at h11; cases h11; exact absurd rfl e1
          · rw [raise_set_none, ← (settled_ok hr).due]
          · obtain ⟨h6, h7⟩ := (settled_ok hr).dueOk r' n hm'
            rw [settled_p] at h6
            refine ⟨by omega, fun h8 b hb => ?_⟩
            by_cases e1 : b = a
            · subst e1; exact absurd (due_none hz r' n hm' hb) h8
            · rw [Heap.set_ne _ _ e1]; exact h7 h8 b hb
    · rename_i hl
      obtain ⟨e1, ho⟩ := after_ok' h
      subst e1
      refine ⟨fun m hm => ⟨Hv, F, top, W, α, Rel.next (d1 m hm) hn ho (by rw [settled_wait]; exact hr.waits) (settled_ok hr).due
        (settled_dueOk hr hlen fun _ h => h)⟩, fun a ha => ?_⟩
      exfalso
      simp only [step] at h5
      obtain ⟨w, h6, h5⟩ := bind_ok h5
      have hw := var_ok hr.sat h6
      rw [ha] at hw
      have h7 : lookup x s.p.env = some w := by
        simp only [St.var] at h6
        split at h6
        · cases h6
        · rename_i h8; cases h6; exact h8
        · cases h6
      cases w with
      | ref r => exact hl r h7
      | imm k => cases k <;> simp [VRel, isPtr] at hw
      | flag r => simp [VRel] at hw
      | gone => simp only [St.var, h7] at h6; cases h6

end
end Own
