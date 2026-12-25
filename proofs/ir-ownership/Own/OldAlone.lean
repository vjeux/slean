import Own.Alone

/-! # What the old code does alone -/

namespace Own

section
variable {P : Prog} {H Hv H' : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {e e' : Env} {s : Two}

theorem Leads.refl {g : Fn} {is t} : Leads P g H e is t H e is t := fun _ _ _ h => h

theorem expr_known {sigs find p i y ex} {o : IsObj} {r w'} (he : ex = .proj i y) (hl : lookup y p.env = some (.ref r))
    (hs : lookup i (p.get r).slots = some w') {q w} (h : expr sigs find p o ex = .ok (q, w)) : alive p r = true := by
  subst he
  simp only [expr, St.var, hl] at h
  obtain ⟨w0, h0, h⟩ := bind_ok h
  cases h0
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hal; simpa using hal

/-- The old `x` gets what `y` holds, a number. -/
theorem old_renamed (hr : Rel P s H Hv H' e e' F top W α) {x y} (h : isNumber s.p y = true) :
    RelX P (s.renameOld x y) H H' (upd e x (e y)) e' := by
  have hp : (s.renameOld x y).p = (match lookup y s.p.env with | some w => s.p.bind x w | none => s.p) := rfl
  cases hl : lookup y s.p.env with
  | none => simp [isNumber, hl] at h
  | some w =>
    rw [hl] at hp; simp only at hp
    refine ⟨Hv, F, top, W, α, ?_, ?_, hr.names.renameOld (by rw [hp]; simp), hr.due, by rw [hp]; exact hr.dueOk, hr.waits, by rw [hp]; exact hr.opened⟩
    · rw [hp]; exact bind_env hr.sat (hr.sat.env y w hl)
    · rw [hp]; exact hr.quiet

theorem oldInc (hr : RelX P s H H' e e') {c : Both} {g : Fn} {js u x k is t s1 is1 t1}
    (h : oldOnly c s js u (.inc x k :: is) t = some (.ok (s1, is1, t1))) :
    ∃ H1 e1, RelX P s1 H1 H' e1 e' ∧ Leads P g H e (.inc x k :: is) t H1 e1 is1 t1 := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  simp only [oldOnly, Option.some.injEq] at h
  obtain ⟨o, h1, h⟩ := bind_ok h
  obtain ⟨c1, c2⟩ := counted_ok h1 hr.sat
  cases o with
  | none =>
    cases h
    refine ⟨H, e, ⟨Hv, F, top, W, α, hr⟩, .of fun m r hrun => ⟨m, Nat.le_refl _, ?_⟩⟩
    rcases c2 rfl with ⟨n, hn⟩ | ⟨a, d, ha, hd, h0⟩
    · exact .incImm hn hrun
    · refine .incPers (c := { d with count := 0 }) ha ?_ rfl hrun
      rw [hr.due, raise_some hd]; simp [h0]
  | some r =>
    simp only at h
    split at h
    · rename_i hal
      cases h
      have hal := alive_sound hal
      obtain ⟨hl, hx, _⟩ := c1 r rfl
      have hd : ∀ a, dueAt α (addDue r k s.due) a = dueAt α s.due a + (if α r = .ptr a then k else 0) := fun a => dueAt_add
      obtain ⟨d1, d2⟩ := due_heap (Hv := Hv) hd
      have hok : ∀ r' n, (r', n) ∈ addDue r k s.due → r' < s.p.objs.length ∧ (n ≠ 0 → ∀ a, α r' = .ptr a → Hv a ≠ none) := by
        intro r' n hm
        rcases mem_addDue hm with h2 | h2
        · subst h2
          refine ⟨hl, fun _ a ha => ?_⟩
          obtain ⟨c, hc⟩ := hr.sat.live hal ha; rw [hc]; simp
        · exact hr.dueOk r' n h2
      have mk : ∀ H1, H1 = raise (dueAt α (addDue r k s.due)) Hv → RelX P { s with due := addDue r k s.due } H1 H' e e' :=
        fun H1 h2 => ⟨Hv, F, top, W, α, hr.sat, hr.quiet, hr.names, h2, hok, hr.waits, hr.opened⟩
      cases ha : α r with
      | imm n =>
        refine ⟨H, e, mk H (by rw [d1 n ha]; exact hr.due), .of fun m r hrun => ⟨m, Nat.le_refl _, .incImm (by rw [hx, ha]) hrun⟩⟩
      | ptr a =>
        obtain ⟨c, hc⟩ := hr.sat.live hal ha
        obtain ⟨d3, d4⟩ := d2 a c ha hc
        by_cases h0 : c.count = 0
        · refine ⟨H, e, mk H (by rw [d3 h0]; exact hr.due), .of fun m r hrun => ⟨m, Nat.le_refl _, ?_⟩⟩
          refine .incPers (c := { c with count := 0 }) (by rw [hx, ha]) ?_ rfl hrun
          rw [hr.due, raise_some hc]; simp [h0]
        · refine ⟨_, e, mk _ rfl, .of fun m r hrun => ⟨m, Nat.le_refl _, ?_⟩⟩
          refine .inc (c := { c with count := c.count + dueAt α s.due a }) (by rw [hx, ha]) ?_ (by show c.count + _ ≠ 0; omega) ?_
          · rw [hr.due, raise_some hc]; simp [h0]
          · rw [hr.due]; rw [d4 h0] at hrun; exact hrun
    · cases h

theorem oldDec (hr : RelX P s H H' e e') {c : Both} {g : Fn} {js u x k is t s1 is1 t1}
    (h : oldOnly c s js u (.dec x k :: is) t = some (.ok (s1, is1, t1))) :
    ∃ H1 e1, RelX P s1 H1 H' e1 e' ∧ Leads P g H e (.dec x k :: is) t H1 e1 is1 t1 := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  simp only [oldOnly] at h
  split at h
  · rename_i r h1
    obtain ⟨c1, _⟩ := counted_ok h1 hr.sat
    obtain ⟨hl, hx, _⟩ := c1 r rfl
    split at h
    · rename_i due ht
      split at h
      · rename_i hal
        cases h
        have hal := alive_sound hal
        have hd : ∀ a, dueAt α s.due a = dueAt α due a + (if α r = .ptr a then k else 0) := fun a => dueAt_take ht
        obtain ⟨d1, d2⟩ := due_heap (Hv := Hv) hd
        have mk : RelX P { s with due := due } (raise (dueAt α due) Hv) H' e e' := by
          refine ⟨Hv, F, top, W, α, hr.sat, hr.quiet, hr.names, rfl, fun r' n hm => ?_, hr.waits, hr.opened⟩
          obtain ⟨m, h2, h3⟩ := mem_takeDue ht hm
          obtain ⟨h4, h5⟩ := hr.dueOk r' m h2
          exact ⟨h4, fun h6 => h5 (by omega)⟩
        refine ⟨_, e, mk, .of fun m r' hrun => ⟨m, Nat.le_refl _, .dec ?_ hrun⟩⟩
        rw [hx, hr.due]
        cases ha : α r with
        | imm n => rw [d1 n ha]; exact drop_imm k
        | ptr a =>
          obtain ⟨c, hc⟩ := hr.sat.live hal ha
          obtain ⟨d3, d4⟩ := d2 a c ha hc
          by_cases h0 : c.count = 0
          · rw [d3 h0]; exact drop_pers (raise_some hc) (by simp [h0]) k
          · rw [d4 h0]
            have := drop_many (k := k) (H := (raise (dueAt α due) Hv).set a (some { c with count := c.count + dueAt α due a + k }))
              (a := a) (c := { c with count := c.count + dueAt α due a + k }) (n := c.count + dueAt α due a - 1)
              (Heap.set_same ..) (by show c.count + dueAt α due a + k = _; omega)
            have e1 : ((raise (dueAt α due) Hv).set a (some { c with count := c.count + dueAt α due a + k })).set a
                (some { c with count := c.count + dueAt α due a - 1 + 1 }) = raise (dueAt α due) Hv := by
              funext b
              by_cases e2 : b = a
              · subst e2; rw [Heap.set_same, raise_some hc]; simp only [h0, ite_false, Option.some.injEq, Cell.mk.injEq, and_true]; omega
              · rw [Heap.set_ne _ _ e2, Heap.set_ne _ _ e2]
            simp only at this
            rw [e1] at this; exact this
      · cases h
    · cases h
  · rename_i h1
    split at h
    · cases h
    · cases h
      refine ⟨H, e, ⟨Hv, F, top, W, α, hr⟩, .of fun m r hrun => ⟨m, Nat.le_refl _, .dec ?_ hrun⟩⟩
      rcases (counted_ok h1 hr.sat).2 rfl with ⟨n, hn⟩ | ⟨a, d, ha, hd, h0⟩
      · rw [hn]; exact drop_imm k
      · rw [ha, hr.due]; exact drop_pers (raise_some hd) (by simp [h0]) k
  · cases h

theorem oldDel (hr : RelX P s H H' e e') {c : Both} {g : Fn} {js u x is t s1 is1 t1}
    (h : oldOnly c s js u (.del x :: is) t = some (.ok (s1, is1, t1))) :
    ∃ H1 e1, RelX P s1 H1 H' e1 e' ∧ Leads P g H e (.del x :: is) t H1 e1 is1 t1 := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  simp only [oldOnly] at h
  split at h
  · rename_i h1
    cases h
    simp only [Bool.and_eq_true] at h1
    refine ⟨H, e, ⟨Hv, F, top, W, α, hr⟩, .of fun m r hrun => ⟨m, Nat.le_refl _, ?_⟩⟩
    obtain ⟨n, hn⟩ := isNumber_ok hr.sat h1.1
    exact .delImm hn hrun
  · cases h

theorem set_len {sigs find} {p q : St} {x i y} (h : step sigs find p (.set x i y) = .ok q) : q.objs.length = p.objs.length := by
  simp only [step] at h
  obtain ⟨r, _, h⟩ := bind_ok h
  obtain ⟨w, _, h⟩ := bind_ok h
  cases h; simp [noFlags]

theorem oldSet (hr : RelX P s H H' e e') {c : Both} {g : Fn} {js u x i y is t s1 is1 t1}
    (h : oldOnly c s js u (.set x i y :: is) t = some (.ok (s1, is1, t1))) :
    ∃ H1 e1, RelX P s1 H1 H' e1 e' ∧ Leads P g H e (.set x i y :: is) t H1 e1 is1 t1 := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  simp only [oldOnly] at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    obtain ⟨r, h1, h⟩ := bind_ok h
    split at h
    · cases h
    · rename_i hap
      have hap : s.apart r = true := by simpa using hap
      obtain ⟨q, h2, h⟩ := bind_ok h
      obtain ⟨w, h3, h⟩ := bind_ok h
      split at h
      · rename_i was hwas
        obtain ⟨s2, h4, h⟩ := bind_ok h
        obtain ⟨e1, ho⟩ := after_ok' h4
        subst e1
        obtain ⟨hop, hxr⟩ := own1_opened hr.sat h1
        have hrl := hr.sat.opened_lt hop
        -- (a field of it is known, so it is an object)
        obtain ⟨a, d, v, ha, hd, h7, h8, _⟩ := (hr.sat.objs r hrl).slot
          (.base (by have := hr.sat.opened_own hop; simp [Obj.base, this])) i was hwas
        have hx : e x = .ptr a := hxr.trans ha
        obtain ⟨_, _, d', hd', hc1⟩ := own1_ok hr.sat h1 hx
        rw [hd] at hd'; cases hd'
        have hi : i < d.fields.length := by
          rcases Nat.lt_or_ge i d.fields.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at h7; cases h7
        obtain ⟨F1, t1', _⟩ := set_ok hr.sat h2 hx hd hi
        have hz := apart_ok hr hop ha hap
        have hl := set_len h2
        have hH : H a = some d := by rw [hr.due, raise_some hd, hz]; simp [hc1]; cases d; simp_all
        have hn : Names α e e' q s.names := hr.names.sub (Nat.le_of_eq hl.symm) fun _ h => h
        have hH1 : H.set a (some { d with fields := d.fields.set i (e.arg y) }) =
            raise (dueAt α s.due) (Hv.set a (some { d with fields := d.fields.set i (e.arg y) })) := by
          rw [raise_set (.inl hz), ← hr.due]
        have hdo : ∀ r' n, (r', n) ∈ s.due → r' < q.objs.length ∧ (n ≠ 0 → ∀ b, α r' = .ptr b →
            Hv.set a (some { d with fields := d.fields.set i (e.arg y) }) b ≠ none) := by
          intro r' n hm
          obtain ⟨h9, h10⟩ := hr.dueOk r' n hm
          refine ⟨by omega, fun h11 b hb => ?_⟩
          by_cases e2 : b = a
          · subst e2; simp
          · rw [Heap.set_ne _ _ e2]; exact h10 h11 b hb
        refine ⟨H.set a (some { d with fields := d.fields.set i (e.arg y) }), e, ?_, ?_⟩
        · have hw := arg_ok hr.sat h3
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨h, _, _⟩ := h
          subst h
          split
          · rename_i hs
            have : e.arg y = v := by
              unfold sameVal at hs
              split at hs
              · rename_i r1 r2; simp only [beq_iff_eq] at hs; subst hs; rw [hw.2, h8.2]
              · rename_i r1 r2; simp only [beq_iff_eq] at hs; subst hs
                rw [show e.arg y = .imm _ from hw]; exact h8.symm
              · cases hs
            have e2 : (some { d with fields := d.fields.set i (e.arg y) } : Option Cell) = some d := by
              have : d.fields.set i (e.arg y) = d.fields := by
                rw [this]
                apply List.ext_getElem?; intro j
                by_cases e3 : j = i
                · subst e3; rw [List.getElem?_set_self hi, h7]
                · rw [List.getElem?_set_ne (Ne.symm e3)]
              rw [this]
            refine ⟨_, F1, top, W, α, Rel.next t1' hn ho ?_ hH1 hdo⟩
            rw [e2, Heap.set_self hd]; exact hr.waits
          · refine ⟨_, F1, top, W, α, Rel.next t1' hn (fun r' j hm => ?_) ?_ hH1 hdo⟩
            · rcases List.mem_cons.1 hm with hm | hm
              · cases hm
                have := (tidy_ok t1').1
                have h9 := h2
                simp only [step] at h9
                obtain ⟨r2, h10, h9⟩ := bind_ok h9
                rw [h1] at h10; cases h10
                obtain ⟨_, _, h9⟩ := bind_ok h9
                cases h9
                rw [tidy_get, St.get_setObj_same _ (by simpa [noFlags] using hrl)]
                simp only [tidy_get]; exact hop
              · exact ho r' j hm
            · intro b
              by_cases e2 : b = a
              · subst e2
                obtain ⟨fs, h9, h10, h11⟩ := hr.waits.get hd
                refine .inr ⟨{ d with fields := d.fields.set i (e.arg y) }, fs, by simp, h9, by simp [h10], fun j => ?_⟩
                by_cases e3 : j = i
                · subst e3; exact .inr ⟨r, List.mem_cons_self .., ha⟩
                · simp only [List.getElem?_set_ne (Ne.symm e3)]
                  exact (h11 j).imp_right fun ⟨r', h12, h13⟩ => ⟨r', List.mem_cons_of_mem _ h12, h13⟩
              · rw [Heap.set_ne _ _ e2]
                rcases hr.waits b with h9 | ⟨c, fs, h9, h10, h11, h12⟩
                · exact .inl h9
                · exact .inr ⟨c, fs, h9, h10, h11, fun j => (h12 j).imp_right fun ⟨r', h13, h14⟩ =>
                    ⟨r', List.mem_cons_of_mem _ h13, h14⟩⟩
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, h9, h10⟩ := h
          subst h9; subst h10
          exact .of fun m r' hrun => ⟨m, Nat.le_refl _, .set hx hH hc1 hi hrun⟩
      · cases h

theorem oldLet (hr : RelX P s H H' e e') {c : Both} (hsig : ∀ f σ, findSig f c.sigs = some σ → P.sig f = σ) {g : Fn} {js u x o ex is t s1 is1 t1}
    (h : oldOnly c s js u (.vdecl x o ex :: is) t = some (.ok (s1, is1, t1))) :
    ∃ H1 e1, RelX P s1 H1 H' e1 e' ∧ Leads P g H e (.vdecl x o ex :: is) t H1 e1 is1 t1 := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  have go : ∀ {v} {r : R (Two × List Instr × Term)}, r = (do
      let q ← step c.sigs findSig s.p (.vdecl x o ex)
      let s' ← s.after q
      .ok (s'.bindOld x, is, t)) → r = .ok (s1, is1, t1) →
      Eval P Hv e ex (.ok Hv v) → Eval P H e ex (.ok H v) → (isPtr v = true → o = true) →
      ∃ H1 e1, RelX P s1 H1 H' e1 e' ∧ Leads P g H e (.vdecl x o ex :: is) t H1 e1 is1 t1 := by
    intro v r h0 h1 h2 h3 h4
    subst h0
    obtain ⟨q, h5, h1⟩ := bind_ok h1
    obtain ⟨s', h6, h1⟩ := bind_ok h1
    cases h1
    exact ⟨H, _, old_known hr hsig h5 h6 h2 h3 h4⟩
  have go2 : ∀ {y}, isNumber s.p y = true → (.ok ((s.nameOld y).renameOld x y, is, t) : R (Two × List Instr × Term)) = .ok (s1, is1, t1) →
      (∀ n, e y = .imm n → Eval P H e ex (.ok H (.imm n))) →
      ∃ H1 e1, RelX P s1 H1 H' e1 e' ∧ Leads P g H e (.vdecl x o ex :: is) t H1 e1 is1 t1 := by
    intro y hn h1 h2
    cases h1
    obtain ⟨n, hn'⟩ := isNumber_ok hr.sat hn
    obtain ⟨Hv, F, top, W, α, hr⟩ := nameOld_ok ⟨Hv, F, top, W, α, hr⟩ y
    exact ⟨H, _, old_renamed hr (nameOld_number hn), .of fun m r hrun => ⟨m, Nat.le_refl _, .bind (h2 n hn') (by simp [isPtr]) (by rw [← hn']; exact hrun)⟩⟩
  simp only [oldOnly] at h
  split at h
  · rename_i i y
    split at h
    · rename_i r hl
      have fld : ∀ {w'}, lookup i (s.p.get r).slots = some w' → (do
          let q ← step c.sigs findSig s.p (.vdecl x o (.proj i y))
          let s' ← s.after q
          .ok (s'.bindOld x, is, t) : R (Two × List Instr × Term)) = .ok (s1, is1, t1) → o = true →
          ∃ H1 e1, RelX P s1 H1 H' e1 e' ∧ Leads P g H e (.vdecl x o (.proj i y) :: is) t H1 e1 is1 t1 := by
        intro w' hs h ho
        -- the object is there, or the step would have failed
        have h' := h
        obtain ⟨q, h5, _⟩ := bind_ok h'
        simp only [step] at h5
        obtain ⟨⟨q1, w⟩, h6, _⟩ := bind_ok h5
        have hl' : lookup y (tidy s.p).env = some (.ref r) := by simpa using hl
        have hal := alive_sound (expr_known rfl hl' (by rw [tidy_get]; exact hs) h6)
        have st := (tidy_ok hr.sat).1
        obtain ⟨hrl, hy⟩ := hr.sat.env y _ hl
        obtain ⟨b, d, v, h7, h8, h9, _, _⟩ := (st.objs r (by simpa using hrl)).slot hal i w' (by rw [tidy_get]; exact hs)
        refine go rfl h (v := v) (.proj (by rw [hy, h7]) h8 h9) ?_ fun _ => ho
        refine .proj (c := { d with count := if d.count = 0 then 0 else d.count + dueAt α s.due b }) (by rw [hy, h7]) ?_ h9
        rw [hr.due]; exact raise_some h8
      split at h
      · rename_i hs
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          exact fld hs (Option.some.inj h) hc.1
        · cases h
      · rename_i hs
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          exact fld hs (Option.some.inj h) hc.1
        · cases h
      · cases h
    · cases h
  · rename_i y
    split at h
    · rename_i r hl
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hop, hap⟩, hob⟩ := hc
        obtain ⟨hrl, hy⟩ := hr.sat.env y _ hl
        obtain ⟨a, ha⟩ := isObject_ok hr.sat (.base (by have := hr.sat.opened_own hop; simp [Obj.base, this])) hob
        obtain ⟨d, hd, h1, _⟩ := hr.sat.opened_one hop ha
        have hz := apart_ok hr hop ha hap
        have e1 : Eval P Hv e (.isShared y) (.ok Hv (.imm 0)) := by
          have := Eval.isShared (P := P) (e := e) (x := y) (by rw [hy, ha]) hd; rw [ite_eq_left h1] at this; exact this
        refine go rfl h (v := .imm 0) e1 ?_ (by simp [isPtr])
        have h2 : H a = some { d with count := 1 } := by rw [hr.due, raise_some hd, hz]; simp [h1]
        have := Eval.isShared (P := P) (e := e) (x := y) (by rw [hy, ha]) h2; exact this
      · split at h
        · rename_i hc
          simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
          obtain ⟨⟨⟨⟨r', n⟩, hm, e1, hn⟩, hal⟩, hob⟩ := hc
          simp only at e1 hn; subst e1
          cases h
          obtain ⟨hrl, hy⟩ := hr.sat.env y _ hl
          obtain ⟨a, ha⟩ := isObject_ok hr.sat (alive_sound hal) hob
          have hlv := (hr.dueOk r' n hm).2 hn a ha
          obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hlv
          have hge : n ≤ dueAt α s.due a := dueAt_ge hm ha
          refine ⟨H, upd e x (.imm 1), ⟨Hv, F, top, W, α, ?_, ?_, ?_, hr.due, ?_, hr.waits, ?_⟩, .of fun m r hrun => ⟨m, Nat.le_refl _, .bind (v := .imm 1) ?_ (by simp [isPtr]) hrun⟩⟩
          · exact bind_env hr.sat (w := .imm (some 1)) (v := .imm 1) rfl
          · exact hr.quiet
          · exact (hr.names.old (x := x) (v := .imm 1)).sub (by simp [Two.bindOld]) fun _ h => h
          · simpa [Two.bindOld] using hr.dueOk
          · simpa [Two.bindOld] using hr.opened
          · have h2 : H a = some { d with count := if d.count = 0 then 0 else d.count + dueAt α s.due a } := by rw [hr.due]; exact raise_some hd
            have := Eval.isShared (P := P) (e := e) (x := y) (by rw [hy, ha]) h2
            simp only at this
            rw [ite_eq_right (by split <;> omega)] at this; exact this
        · cases h
    · cases h
  · rename_i k
    split at h
    · cases h
    · simp only [Option.some.injEq] at h
      exact go rfl h (v := .imm k) .num .num (by simp [isPtr])
  · rename_i y
    split at h
    · rename_i hn; exact go2 hn (Option.some.inj h) fun n h1 => .small h1
    · cases h
  · rename_i y
    split at h
    · rename_i hn; exact go2 hn (Option.some.inj h) fun n h1 => .scalarImm h1
    · cases h
  · cases h

/-- The old code jumps. -/
theorem oldJump (hr : RelX P s H H' e e') {c : Both} {js u j ys s1 is1 t1}
    (h : oldOnly c s js u [] (.jmp j ys) = some (.ok (s1, is1, t1))) :
    ∃ b, c.olds.find? (·.j == j) = some b ∧ b.params.length = ys.length ∧ is1 = b.body.is ∧ t1 = b.body.tm ∧
      RelX P s1 H H' (bindAll e b.params (ys.map e.arg)) e' := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  simp only [oldOnly, Option.some.injEq] at h
  split at h
  · rename_i b hb
    obtain ⟨ws, h1, h⟩ := bind_ok h
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · rename_i hnd
        cases h
        have hnd : (b.params.map (·.x)).Nodup := by simpa using hnd
        have hws := args_ok hr.sat h1
        have hlen : b.params.length = ys.length := by
          have := hws.length; simp at this; omega
        refine ⟨b, hb, hlen, rfl, rfl, Hv, F, top, W, α, ?_⟩
        have hol : (bindParams s.p b.params ws).objs = s.p.objs := bindParams_len
        have hg : ∀ r, (bindParams s.p b.params ws).get r = s.p.get r := fun r => by simp only [St.get, hol]
        refine ⟨bindParams_ok hr.sat hws, ?_, ?_, hr.due, by rw [hol]; exact hr.dueOk, hr.waits, fun r i hm => by rw [hg]; exact hr.opened r i hm⟩
        · intro r hr1 r2; rw [hg] at hr1 ⊢; exact hr.quiet r hr1 r2
        · intro k u hm
          rcases List.mem_append.1 hm with hm | hm
          · simp only [List.mem_flatten, List.mem_map, Prod.exists] at hm
            obtain ⟨l, ⟨p, y, hpy, hl1⟩, hm⟩ := hm
            subst hl1
            split at hm
            · rename_i z
              simp only [List.mem_filterMap, Prod.exists] at hm
              obtain ⟨k', u', hm1, hm2⟩ := hm
              split at hm2
              · rename_i hk
                cases hm2
                simp only [Bool.and_eq_true, beq_iff_eq] at hk
                obtain ⟨h5, _⟩ := hr.names k' u hm1
                refine ⟨?_, fun _ h => (by cases h)⟩
                rw [h5, hk.1]
                have : (p, e.arg (.var z)) ∈ b.params.zip (ys.map e.arg) := by
                  rw [List.zip_map_right]; exact List.mem_map.2 ⟨(p, .var z), hpy, rfl⟩
                exact (bindAll_mem hnd this).symm
              · cases hm2
            · cases hm
          · simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hm
            obtain ⟨h5, h6⟩ := hr.names k u hm.1
            refine ⟨?_, by rw [hol]; exact h6⟩
            rw [h5]
            cases k with
            | old y => exact (bindAll_not fun p hp e1 => hm.2 p hp (by rw [e1])).symm
            | _ => rfl
  · cases h

theorem oldEnd (hr : RelX P s H H' e e') {c : Both} {g : Fn} (hc : c.olds = blocksB g.body) {js u t s1 is1 t1}
    (h : oldOnly c s js u [] t = some (.ok (s1, is1, t1))) :
    ∃ H1 e1, RelX P s1 H1 H' e1 e' ∧ Leads P g H e [] t H1 e1 is1 t1 := by
  cases t with
  | ret a => simp [oldOnly] at h
  | unreachable => simp [oldOnly] at h
  | jmp j ys =>
    obtain ⟨b, hb, hlen, rfl, rfl, h1⟩ := oldJump hr h
    exact ⟨H, _, h1, .of fun m r hrun => ⟨m + 1, Nat.le_succ _, .jmp (by rw [← hc]; exact hb) hlen hrun⟩⟩
  | case x as =>
    obtain ⟨Hv, F, top, W, α, hr⟩ := hr
    simp only [oldOnly] at h
    split at h
    · cases h
    · split at h
      · rename_i k r hk
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨b, h1, h⟩ := h
        cases h
        obtain ⟨w, h2, h3⟩ := Option.bind_eq_some_iff.1 hk
        have ht : tagOf H (e x) = some (k, r) := by
          rw [hr.due, tagOf_raise]; exact kindOf_ok hr.sat (hr.sat.env x w h2) h3
        refine ⟨H, e, ⟨Hv, F, top, W, α, hr⟩, .of fun m r' hrun => ⟨m, Nat.le_refl _, ?_⟩⟩
        rcases alternative_ok h1 with h4 | h4
        · exact .caseCtor ht h4 hrun
        · exact .caseDefault ht h4 hrun
      · cases h

/-- What the old code does alone, it does, and the relation holds again. -/
theorem oldOnly_ok (hr : RelX P s H H' e e') {c : Both} (hsig : ∀ f σ, findSig f c.sigs = some σ → P.sig f = σ) {g : Fn} (hc : c.olds = blocksB g.body) {js u is t s1 is1 t1}
    (h : oldOnly c s js u is t = some (.ok (s1, is1, t1))) :
    ∃ H1 e1, RelX P s1 H1 H' e1 e' ∧ Leads P g H e is t H1 e1 is1 t1 := by
  cases is with
  | nil => exact oldEnd hr hc h
  | cons i is =>
    cases i with
    | vdecl x o ex => exact oldLet hr hsig h
    | jdecl j ps b =>
      simp only [oldOnly] at h; cases h
      exact ⟨H, e, hr, .of fun m r hrun => ⟨m, Nat.le_refl _, .jdecl hrun⟩⟩
    | set x i y => exact oldSet hr h
    | setTag x k => simp [oldOnly] at h
    | sset x k y => simp [oldOnly] at h
    | inc x k => exact oldInc hr h
    | dec x k => exact oldDec hr h
    | del x => exact oldDel hr h

end
end Own
