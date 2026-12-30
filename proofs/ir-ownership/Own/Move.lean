import Own.Open

/-! # Steps that change the heap -/

namespace Own

section
variable {P : Prog} {H H' : Heap} {F F' : Nat → List V} {W : Outside} {top top' : Nat} {gv gv' : List V}
  {α : Nat → V} {e : Env} {p q : St}

/-! ## A new object of the checker's -/

theorem Alive.push {o} (hl : ∀ s, s < p.objs.length → ∀ l, l ∈ (p.get s).lenders → l < p.objs.length) {s}
    (h : Alive (p.push o) s) (hs : s < p.objs.length) : Alive p s := by
  induction h with
  | base h => rw [St.get_push] at h; simp only [Nat.ne_of_lt hs, ite_false] at h; exact .base h
  | lent h _ ih =>
    rw [St.get_push] at h; simp only [Nat.ne_of_lt hs, ite_false] at h
    exact .lent h (ih (hl _ hs _ h))

theorem VRel.push {n w v x} (h : VRel H α n w v) (hH : ∀ a c, H a = some c → H' a = some c) :
    VRel H' (upd α n x) (n + 1) w v := by
  cases w with
  | imm k => cases k <;> exact h
  | ref s => exact ⟨by have := h.1; omega, by rw [upd_ne _ _ (by have := h.1; omega)]; exact h.2⟩
  | flag s =>
    refine ⟨by have := h.1; omega, h.2.imp_right fun ⟨h1, a, c, h2, h3, h4⟩ => ⟨h1, a, c, ?_, hH a c h3, h4⟩⟩
    rw [upd_ne _ _ (by have := h.1; omega)]; exact h2
  | gone => trivial

/-- The heap grows, perhaps, and the checker names one more value. -/
theorem push_ok (h : Sat P H F top W gv α e p) {v o}
    (inv : HInv H' F' top' fun a => W.rest a + (held p α a + if v = .ptr a then o.own else 0) + cnt a gv')
    (hH : ∀ a c, H a = some c → H' a = some c) (hF : ∀ a, H a ≠ none → F' a = F a)
    (hfull : ∀ a c, H' a = some c → H a = none → F' a ≠ c.fields → o.opened = true ∧ v = .ptr a)
    (hgv : ∀ a, W.priv a → V.ptr a ∉ gv' ∧ (v = .ptr a → o.untouched = true) ∧ refs F' top' a = 0)
    (hlent : ∀ a c, W.priv a → H a = some c → F a ≠ c.fields → v ≠ .ptr a)
    (hobj : ObjOk H' F' W.rest (upd α p.objs.length v) (p.push o) p.objs.length o) :
    Sat P H' F' top' W gv' (upd α p.objs.length v) e (p.push o) ∧ Adv W H F H' F' := by
  have hsub : ∀ b x, V.ptr x ∈ F b → V.ptr x ∈ F' b := by
    intro b x hx
    rw [hF b (fun e => by rw [h.inv.dead b e] at hx; cases hx)]; exact hx
  have hout : ∀ a, Prot H F W.rest a → Prot H' F' W.rest a := by
    rintro a ⟨r, h1, h2⟩
    exact ⟨r, h1.imp_right fun ⟨c, hc, h0⟩ => ⟨c, hH r c hc, h0⟩, h2.sub hsub⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact inv.congr fun a => by rw [held_push]
  · intro a c hc hne
    cases ha : H a with
    | none =>
      obtain ⟨h1, h2⟩ := hfull a c hc ha hne
      exact .inr ⟨p.objs.length, by simp [St.get_push, h1], by simp [h2]⟩
    | some d =>
      have := hH a d ha; rw [hc] at this; cases this
      rw [hF a (by simp [ha])] at hne
      refine (h.full a c ha hne).imp (fun ⟨h1, h2⟩ => ⟨h1, fun t ht => ?_⟩) fun ⟨t, h1, h2⟩ => ⟨t, ?_, ?_⟩
      · simp only [St.len_push] at ht
        by_cases e : t = p.objs.length
        · subst e; simpa using hlent a c h1 ha hne
        · rw [upd_ne _ _ e]; exact h2 t (by omega)
      · rw [St.get_push]; simp [Nat.ne_of_lt (h.opened_lt h1), h1]
      · rw [upd_ne _ _ (Nat.ne_of_lt (h.opened_lt h1))]; exact h2
  · intro x w hx
    rw [St.len_push]
    exact (h.env x w (by simpa using hx)).push hH
  · intro t ht
    simp only [St.len_push] at ht
    by_cases e : t = p.objs.length
    · subst e; simpa [St.get_push] using hobj
    · have htl : t < p.objs.length := by omega
      have hl := fun s hs l hl => ((h.objs s hs).lend l hl).1
      have ok := h.objs t htl
      have hαt : upd α p.objs.length v t = α t := upd_ne _ _ e
      have hal := fun (h : Alive (p.push o) t) => h.push hl htl
      rw [show (p.push o).get t = p.get t by rw [St.get_push]; simp [e]]
      refine ⟨by rw [hαt]; exact ok.imm, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hαt]; exact ok.asked, ?_, by
        rw [hαt]; exact fun h1 => ⟨(ok.once h1).1, fun a ha => by
          obtain ⟨c, hc, h2⟩ := (ok.once h1).2 a ha; exact ⟨c, hH a c hc, h2⟩⟩⟩
      rotate_right
      · rw [hαt]; intro h1 k h2
        obtain ⟨a, c, h3, h4, h5⟩ := ok.boxed (hal h1) k h2
        exact ⟨a, c, h3, hH a c h4, h5⟩
      · rw [hαt]; intro h1 a ha; obtain ⟨c, hc, h0⟩ := ok.pers h1 a ha; exact ⟨c, hH a c hc, h0⟩
      · rw [hαt]; intro h1 a ha; exact hout a (ok.outer h1 a ha)
      · rw [hαt]; intro l h1
        obtain ⟨h2, h3⟩ := ok.lend l h1
        refine ⟨by simp; omega, fun h4 a ha => ?_⟩
        exact (h3 (h4.push hl h2) a ha).imp
          (fun ⟨b, hb, hr⟩ => ⟨b, by rw [upd_ne _ _ (by omega)]; exact hb, hr.sub hsub⟩) (hout a)
      · rw [hαt]; intro h1
        obtain ⟨h2, h3⟩ := ok.opened h1
        refine ⟨h2, fun a ha => ?_⟩
        obtain ⟨c, h4, h5, h6⟩ := h3 a ha
        exact ⟨c, hH a c h4, h5, by rw [hF a (by simp [h4])]; exact h6⟩
      · rw [hαt]; intro h1 h2 k hk
        obtain ⟨a, c, h3, h4, h5⟩ := ok.tag (hal h1) h2 k hk
        exact ⟨a, c, h3, hH a c h4, h5⟩
      · rw [hαt]; intro h1 i w hw
        obtain ⟨a, c, x, h3, h4, h5, h6, h7⟩ := ok.slot (hal h1) i w hw
        exact ⟨a, c, x, h3, hH a c h4, h5, by rw [St.len_push]; exact h6.push hH, h7⟩
  · refine ⟨fun f a hf => ?_, h.const.held⟩
    obtain ⟨c, hc, h0⟩ := h.const.pers f a hf; exact ⟨c, hH a c hc, h0⟩
  · intro a ha
    obtain ⟨h1, h2, ⟨c, hc, h0⟩, h4, h5⟩ := h.priv a ha
    obtain ⟨h6, h7, h8⟩ := hgv a ha
    refine ⟨h8, h2, ⟨c, hH a c hc, h0⟩, h6, fun t ht => ?_⟩
    simp only [St.len_push] at ht
    by_cases e : t = p.objs.length
    · subst e; simpa [St.get_push] using h7
    · rw [upd_ne _ _ e, St.get_push]; simpa [e] using h5 t (by omega)
  · intro a _ c hc
    exact ⟨hF a (by simp [hc]), c, hH a c hc, rfl, rfl, Iff.rfl, rfl⟩
  · intro a ha
    obtain ⟨_, _, ⟨c, hc, _⟩, _⟩ := h.priv a ha
    rw [hc]; exact hH a c hc

/-! ## Something else runs, and leaves what is held as it was -/

/-- `L`: references nobody has any more. -/
theorem move_ok (h : Sat P H F top W gv α e p) (hflag : NoFlags p) {L : Nat → Nat} (henv : q.env = p.env)
    (hlen : q.objs.length = p.objs.length)
    (hobj : ∀ t, q.get t = { p.get t with own := (q.get t).own, once := (q.get t).once } ∧ (0 < (q.get t).own → Alive p t))
    (inv : HInv H' F' top' fun a => W.rest a + L a + held q α a + cnt a gv')
    (keep : Keep (fun a => W.rest a + held q α a) H F H' F')
    (hop : ∀ t, (q.get t).opened = true → 0 < (q.get t).own ∧ ∀ a, α t = .ptr a → H' a = H a)
    (hon : ∀ t, (q.get t).once = true → (p.get t).once = true ∧ (p.get t).own ≤ (q.get t).own ∧
      ∀ a, α t = .ptr a → ∃ c, H' a = some c ∧ c.count = 1)
    (hfull : ∀ a c, H' a = some c → F' a ≠ c.fields →
      W.priv a ∧ (∀ s, s < q.objs.length → α s ≠ .ptr a) ∨ ∃ t, (q.get t).opened = true ∧ α t = .ptr a)
    (hpriv : ∀ a, W.priv a → refs F' top' a = 0 ∧ H' a = H a ∧ V.ptr a ∉ gv') :
    Sat P H' F' top' ⟨fun a => W.rest a + L a, W.priv⟩ gv' α e q := by
  have hal : ∀ t, Alive q t → Alive p t := by
    intro t; refine Alive.mono (p := p) ?_ ?_
    · intro t h1
      by_cases h2 : 0 < (q.get t).own
      · exact (hobj t).2 h2
      · refine .base ?_; rw [(hobj t).1] at h1; simp only [Obj.base] at h1 ⊢
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 ⊢
        rcases h1 with ((h1 | h1) | h1) | h1
        · exact absurd h1 h2
        · exact .inl (.inl (.inr h1))
        · exact .inl (.inr h1)
        · exact .inr h1
    · intro t l h1 _ h3; rw [(hobj t).1] at h1; exact .lent h1 h3
  -- what `q` says is so before the move
  have ok0 : ∀ t, t < q.objs.length → ObjOk H F W.rest α q t (q.get t) := by
    intro t ht
    have ok := h.objs t (by omega)
    refine ok.ghost (by rw [(hobj t).1]) (by rw [(hobj t).1]) (by rw [(hobj t).1]) (by rw [(hobj t).1])
      (by rw [(hobj t).1]) (hal t) (by omega) (fun _ h => h) ?_ ?_ (by rw [(hobj t).1]; exact ⟨rfl, rfl⟩)
      fun h1 => ⟨.inl (hon t h1).1, (hon t h1).2.1⟩
    · intro l hl; rw [(hobj t).1] at hl
      obtain ⟨h1, h2⟩ := ok.lend l hl; exact ⟨by omega, fun h3 => h2 (hal l h3)⟩
    · intro h1
      refine ⟨(hop t h1).1, ?_⟩
      have h2 : (q.get t).opened = (p.get t).opened := by rw [(hobj t).1]
      have h3 : (q.get t).masked = (p.get t).masked := by rw [(hobj t).1]
      rw [h2] at h1; rw [h3]; exact (ok.opened h1).2
  have hprot := fun t (ht : Alive q t) => prot_of ok0 ht
  have hle : ∀ a, W.rest a + held q α a ≤ W.rest a + held p α a + cnt a gv + held q α a := fun _ => by omega
  have hinv' : HInv H F top fun a => W.rest a + held p α a + cnt a gv := h.inv
  -- everything something keeps alive is there
  have hreach : ∀ {r a}, Prot H F (fun a => W.rest a + held q α a) r → Reach F r a → Reach F' r a := by
    intro r a hr hra
    induction hra with
    | refl => exact .refl _
    | @step x y h1 hm ih =>
      have hx : ∃ c, H x = some c := by
        cases hc : H x with
        | some c => exact ⟨c, rfl⟩
        | none => rw [h.inv.dead x hc] at hm; cases hm
      obtain ⟨c, hc⟩ := hx
      exact .step ih (by rw [(keep x (hr.reach h1) c hc).1]; exact hm)
  have hbelow : ∀ {r a}, Prot H F (fun a => W.rest a + held q α a) r → Below F r a → Below F' r a := by
    rintro r a hr ⟨d, h1, hm⟩
    obtain ⟨c, hc⟩ : ∃ c, H d = some c := by
      cases hc : H d with
      | some c => exact ⟨c, rfl⟩
      | none => rw [h.inv.dead d hc] at hm; cases hm
    exact ⟨d, hreach hr h1, by rw [(keep d (hr.reach h1) c hc).1]; exact hm⟩
  have hrest : ∀ a, Prot H F W.rest a → Prot H' F' (fun a => W.rest a + L a) a := by
    rintro a ⟨r, h1, h2⟩
    have hr : Prot H F (fun a => W.rest a + held q α a) r :=
      ⟨r, h1.imp_left fun h => by show 0 < W.rest r + held q α r; omega, .refl r⟩
    refine ⟨r, h1.imp (fun h => by show 0 < W.rest r + L r; omega) ?_, hreach hr h2⟩
    rintro ⟨c, hc, h0⟩
    obtain ⟨_, d, hd, _, _, h3, _⟩ := keep r hr c hc
    exact ⟨d, hd, h3.2 h0⟩
  refine ⟨inv, hfull, ?_, ?_, ?_, ?_⟩
  · rw [henv, hlen]; intro x w hx
    have := h.env x w hx
    cases w with
    | flag s => exact absurd hx (hflag x s)
    | imm k => cases k <;> exact this
    | ref s => exact this
    | gone => trivial
  · intro t ht
    have ok := ok0 t ht
    refine ⟨ok.imm, ?_, fun h1 a ha => hrest a (ok.outer h1 a ha), ?_, ?_, ?_, ?_, ok.asked, ?_,
      fun h1 => ⟨(ok.once h1).1, (hon t h1).2.2⟩⟩
    rotate_right
    · intro h1 k h2
      obtain ⟨a, c, ha, hc, h3, h5⟩ := ok.boxed h1 k h2
      obtain ⟨_, d, hd, h4, h6, _⟩ := keep a (hprot t h1 a ha) c hc
      exact ⟨a, d, ha, hd, h4.trans h3, h6.trans h5⟩
    · intro h1 a ha
      obtain ⟨c, hc, h0⟩ := ok.pers h1 a ha
      obtain ⟨_, d, hd, _, _, h3, _⟩ := keep a ⟨a, .inr ⟨c, hc, h0⟩, .refl a⟩ c hc
      exact ⟨d, hd, h3.2 h0⟩
    · intro l hl
      obtain ⟨h1, h2⟩ := ok.lend l hl
      refine ⟨h1, fun h3 a ha => ?_⟩
      exact (h2 h3 a ha).imp (fun ⟨b, hb, hr⟩ => ⟨b, hb, hbelow (hprot l h3 b hb) hr⟩) (hrest a)
    · intro h1
      obtain ⟨h2, h3⟩ := ok.opened h1
      refine ⟨h2, fun a ha => ?_⟩
      obtain ⟨c, hc, h3, h4⟩ := h3 a ha
      refine ⟨c, by rw [(hop t h1).2 a ha]; exact hc, h3, ?_⟩
      rw [(keep a (hprot t (.base (by simp [Obj.base, h2])) a ha) c hc).1]; exact h4
    · intro h1 h2 k hk
      obtain ⟨a, c, ha, hc, h3⟩ := ok.tag h1 h2 k hk
      obtain ⟨_, d, hd, h4, _⟩ := keep a (hprot t h1 a ha) c hc
      exact ⟨a, d, ha, hd, h4.trans h3⟩
    · intro h1 i w hw
      obtain ⟨a, c, v, ha, hc, h3, h4, h5⟩ := ok.slot h1 i w hw
      obtain ⟨_, d, hd, _, h6, _⟩ := keep a (hprot t h1 a ha) c hc
      refine ⟨a, d, v, ha, hd, by rw [h6]; exact h3, ?_, h5⟩
      cases w with
      | flag s => exact absurd rfl (h5 s)
      | imm k => cases k <;> exact h4
      | ref s => exact h4
      | gone => trivial
  · refine ⟨fun f a hf => ?_, (h.const.more L).held⟩
    obtain ⟨c, hc, h0⟩ := h.const.pers f a hf
    obtain ⟨_, d, hd, _, _, h3, _⟩ := keep a ⟨a, .inr ⟨c, hc, h0⟩, .refl a⟩ c hc
    exact ⟨d, hd, h3.2 h0⟩
  · intro a ha
    obtain ⟨_, h2, h3, _, h5⟩ := h.priv a ha
    obtain ⟨h6, h7, h8⟩ := hpriv a ha
    exact ⟨h6, by show 0 < W.rest a + L a; omega, by rw [h7]; exact h3, h8, by
      rw [hlen]; intro t ht e; rw [(hobj t).1]; exact h5 t ht e⟩

/-! ## Changing an object the function holds alone -/

theorem alive_setObj {s o} (hb : o.base = true → Alive p s)
    (hl : ∀ l, l ∈ o.lenders → Alive p l → Alive p s) {t} (h : Alive (p.setObj s o) t) : Alive p t := by
  refine Alive.mono (p := p) ?_ ?_ h
  · intro t h1; rw [St.get_setObj] at h1; split at h1
    · rename_i h2; rw [h2.1]; exact hb h1
    · exact .base h1
  · intro t l h1 _ h3; rw [St.get_setObj] at h1; split at h1
    · rename_i h2; rw [h2.1]; exact hl l h1 h3
    · exact .lent h1 h3

/-- What is held once is nothing else that's known to be there. -/
theorem Sat.once_far (h : Sat P H F top W gv α e p) {s a} (hop : (p.get s).once = true) (ha : α s = .ptr a) {t} (ht : Alive p t)
    (hts : t ≠ s) {b} (hb : α t = .ptr b) : b ≠ a := fun e => by
  subst e
  obtain ⟨c, hc, h1, hown, _⟩ := h.once_one hop ha
  have hl : s < p.objs.length := by
    rcases Nat.lt_or_ge s p.objs.length with h1 | h1
    · exact h1
    · rw [p.get_ge h1] at hop; simp at hop
  exact hts (h.alone hl ha hc h1 (by omega) ht hb (.refl _))

/-- No other object the checker says is there is the opened one, or reaches it. -/
theorem Sat.far (h : Sat P H F top W gv α e p) (_ : NoDeps p) {s a} (hop : (p.get s).opened = true)
    (ha : α s = .ptr a) {t} (ht : Alive p t) (hts : t ≠ s) {b} (hb : α t = .ptr b) :
    b ≠ a ∧ ∀ x, Reach F b x → x ≠ a ∧ ∀ X, Reach (upd F a X) b x := by
  obtain ⟨c, hc, h1, _, hown, hz, _⟩ := h.opened_one hop ha
  have hba : b ≠ a := fun e => by
    subst e
    exact hts (h.alone (h.opened_lt hop) ha hc h1 (by omega) ht hb (.refl _))
  refine ⟨hba, fun x hr => ?_⟩
  have := fun X => hr.avoid (X := X) hz (fun b hb => h.inv.ref_lt b hb) hba
  exact ⟨(this []).2, fun X => (this X).1⟩

/-- The rest of a state, when an opened object's cell changes or goes. -/
theorem others_ok (h : Sat P H F top W gv α e p) (hd : NoDeps p) {s a o' X} {x : Option Cell}
    (hop : (p.get s).opened = true) (ha : α s = .ptr a)
    (hb : o'.base = true → Alive p s) (hl : ∀ l, l ∈ o'.lenders → l ∈ (p.get s).lenders) :
    (NoFlags p → ∀ y w, lookup y p.env = some w → VRel (H.set a x) α p.objs.length w (e y)) ∧
    (∀ t, t ≠ s → t < p.objs.length → ObjOk (H.set a x) (upd F a X) W.rest α (p.setObj s o') t (p.get t)) ∧
    (∀ b, Prot H F W.rest b → b ≠ a ∧ Prot (H.set a x) (upd F a X) W.rest b) ∧
    Consts P (H.set a x) W ∧
    (∀ t, Alive (p.setObj s o') t → Alive p t) := by
  obtain ⟨c, hc, h1, hF, hown, hz, hr, hheld, _⟩ := h.opened_one hop ha
  have hal : ∀ t, Alive (p.setObj s o') t → Alive p t := fun t => alive_setObj hb fun l h2 h3 => .lent (hl l h2) h3
  have hout : ∀ b, Prot H F W.rest b → b ≠ a ∧ Prot (H.set a x) (upd F a X) W.rest b := by
    intro b hp
    have hne : b ≠ a := fun e => by
      subst e; exact not_prot h.inv h.rest_le hc (by omega) hz hr hp
    refine ⟨hne, ?_⟩
    obtain ⟨r, h2, h3⟩ := hp
    have hra : r ≠ a := fun e => by
      subst e
      rcases h2 with h2 | ⟨y, hy, h0⟩
      · omega
      · rw [hc] at hy; cases hy; omega
    exact ⟨r, h2.imp_right fun ⟨y, hy, h0⟩ => ⟨y, by rw [Heap.set_ne _ _ hra]; exact hy, h0⟩,
      (h3.avoid hz (fun b hb => h.inv.ref_lt b hb) hra).1⟩
  have hv : ∀ w v, (∀ t, w ≠ .flag t) → VRel H α p.objs.length w v → VRel (H.set a x) α p.objs.length w v := by
    intro w v hw h2
    cases w with
    | flag t => exact absurd rfl (hw t)
    | imm k => cases k <;> exact h2
    | ref t => exact h2
    | gone => trivial
  refine ⟨fun hflag y w hy => hv w _ (fun t e => hflag y t (by rw [hy, e])) (h.env y w hy), ?_, hout, ?_, hal⟩
  · intro t hts ht
    have ok := h.objs t ht
    have far := fun (h2 : Alive (p.setObj s o') t) b hb => h.far hd hop ha (hal t h2) hts (b := b) hb
    refine ⟨ok.imm, ?_, fun h2 b hb => (hout b (ok.outer h2 b hb)).2, ?_, ?_, ?_, ?_, ok.asked, ?_, fun h2 => ?_⟩
    rotate_right
    · obtain ⟨h3, h4⟩ := ok.once h2
      refine ⟨h3, fun b hb => ?_⟩
      obtain ⟨d, hd', h4⟩ := h4 b hb
      have : b ≠ a := fun e => by
        subst e; have := held_ge2 (h.opened_lt hop) ht (Ne.symm hts) ha hb; omega
      exact ⟨d, by rw [Heap.set_ne _ _ this]; exact hd', h4⟩
    rotate_right
    · intro h2 k h3
      obtain ⟨b, d, hb, hd', h4⟩ := ok.boxed (hal t h2) k h3
      exact ⟨b, d, hb, by rw [Heap.set_ne _ _ (far h2 b hb).1]; exact hd', h4⟩
    · intro h2 b hb
      obtain ⟨y, hy, h0⟩ := ok.pers h2 b hb
      have : b ≠ a := fun e => by subst e; rw [hc] at hy; cases hy; omega
      exact ⟨y, by rw [Heap.set_ne _ _ this]; exact hy, h0⟩
    · intro l h2
      obtain ⟨h3, h4⟩ := ok.lend l h2
      refine ⟨by simpa using h3, fun h5 b hb => ?_⟩
      have hls : l ≠ s := fun e => by subst e; exact hd l hop t h2
      exact (h4 (hal l h5) b hb).imp
        (fun ⟨d, hd', hr'⟩ => ⟨d, hd', hr'.avoid hz (fun b hb => h.inv.ref_lt b hb) (h.far hd hop ha (hal l h5) hls hd').1⟩)
        fun hp => (hout b hp).2
    · intro h2
      obtain ⟨h3, h4⟩ := ok.opened h2
      refine ⟨h3, fun b hb => ?_⟩
      obtain ⟨d, hd', h4, h5⟩ := h4 b hb
      have : b ≠ a := fun e => by
        subst e; have := held_ge2 (h.opened_lt hop) ht (Ne.symm hts) ha hb; omega
      exact ⟨d, by rw [Heap.set_ne _ _ this]; exact hd', h4, by rw [upd_ne _ _ this]; exact h5⟩
    · intro h2 h3 k hk
      obtain ⟨b, d, hb, hd', h4⟩ := ok.tag (hal t h2) h3 k hk
      exact ⟨b, d, hb, by rw [Heap.set_ne _ _ (far h2 b hb).1]; exact hd', h4⟩
    · intro h2 i w hw
      obtain ⟨b, d, v, hb, hd', h4, h5, h6⟩ := ok.slot (hal t h2) i w hw
      exact ⟨b, d, v, hb, by rw [Heap.set_ne _ _ (far h2 b hb).1]; exact hd', h4,
        by rw [St.len_setObj]; exact hv w v h6 h5, h6⟩
  · refine ⟨fun f b hf => ?_, h.const.held⟩
    obtain ⟨y, hy, h0⟩ := h.const.pers f b hf
    have : b ≠ a := fun e => by subst e; rw [hc] at hy; cases hy; omega
    exact ⟨y, by rw [Heap.set_ne _ _ this]; exact hy, h0⟩

theorem change_ok (h : Sat P H F top W gv α e p) (hd : NoDeps p) (hflag : NoFlags p) {s a c c' o'}
    (hop : (p.get s).opened = true) (ha : α s = .ptr a) (hc : H a = some c) (hcount : c'.count = c.count)
    (hcnt : ∀ b, cnt b (Lent o'.masked c'.fields) ≤ cnt b (F a))
    (h1 : o'.own = (p.get s).own) (h2 : o'.opened = true) (h3 : o'.immediate = (p.get s).immediate)
    (h4 : o'.persistent = (p.get s).persistent) (h5 : o'.outer = (p.get s).outer)
    (h6 : o'.lenders = (p.get s).lenders) (htag : ∀ t, o'.tag = some t → c'.tag = t)
    (hslot : ∀ i w, lookup i o'.slots = some w → ∃ v, c'.fields[i]? = some v ∧ VRel H α p.objs.length w v ∧
      ∀ t, w ≠ .flag t) (hbox : ∀ k, o'.boxed = some k → c'.tag = (0, k) ∧ c'.fields = []) :
    ∃ F', Sat P (H.set a (some c')) F' top W gv α e (p.setObj s o') ∧ Adv W H F (H.set a (some c')) F' := by
  have hs := h.opened_lt hop
  obtain ⟨d, hd', hn, hF, hown, hz, hr, hheld, hg⟩ := h.opened_one hop ha
  rw [hc] at hd'; cases hd'
  have aliveS : Alive p s := .base (by simp [Obj.base, hown])
  obtain ⟨o1, o2, o3, o4, o5⟩ := others_ok h hd (o' := o') (X := Lent o'.masked c'.fields) (x := some c') hop ha
    (fun _ => aliveS) (fun l hl => by rw [h6] at hl; exact hl)
  have hheld' : ∀ b, held (p.setObj s o') α b = held p α b := held_setObj_own h1
  have okS := h.objs s hs
  refine ⟨upd F a (Lent o'.masked c'.fields), ⟨?_, ?_, by simpa using o1 hflag, ?_, o4, ?_⟩, ?_, ?_⟩
  · refine h.inv.change hc (by omega) hcount (Lent.masked _ _) (fun b => .inr ?_) (fun _ => ?_) ?_
    · have := hcnt b; have := hheld' b; omega
    · have := hheld' a; omega
    · intro b x hb hx hne
      have := (h.inv.full b x hx hne).1; have := hheld' b; omega
  · intro b x hb hne
    by_cases e : b = a
    · subst e; exact .inr ⟨s, by rw [p.get_setObj_same hs]; exact h2, ha⟩
    · rw [Heap.set_ne _ _ e] at hb; rw [upd_ne _ _ e] at hne
      refine (h.full b x hb hne).imp (fun h7 => by simpa using h7) fun ⟨t, h7, h8⟩ => ⟨t, ?_, h8⟩
      by_cases e' : t = s
      · subst e'; rw [p.get_setObj_same hs]; exact h2
      · rw [p.get_setObj_ne e']; exact h7
  · intro t ht
    simp only [St.len_setObj] at ht
    by_cases e : t = s
    · subst e
      rw [p.get_setObj_same hs]
      refine ⟨fun h7 => ?_, fun h7 b hb => ?_, fun h7 b hb => ?_, fun l hl => ?_, fun _ => ?_, fun _ _ k hk => ?_,
        fun _ i w hw => ?_, fun _ => ⟨a, ha⟩, fun _ k h7 => ⟨a, c', ha, by simp, hbox k h7⟩,
        fun _ => ⟨by omega, fun b hb => by rw [ha] at hb; cases hb; exact ⟨c', by simp, by omega⟩⟩⟩
      · rw [h3] at h7; obtain ⟨n, hn', _⟩ := okS.imm h7; rw [ha] at hn'; cases hn'
      · rw [h4] at h7; obtain ⟨x, hx, h0⟩ := okS.pers h7 b hb
        rw [ha] at hb; cases hb; rw [hc] at hx; cases hx; omega
      · rw [h5] at h7; exact (o3 b (okS.outer h7 b hb)).2
      · rw [h6] at hl
        obtain ⟨h7, _⟩ := okS.lend l hl
        refine ⟨by simpa using h7, fun h8 b hb => ?_⟩
        rw [ha] at hb; cases hb
        -- nothing keeps the opened object alive but the function
        rcases (okS.lend l hl).2 (o5 l h8) a ha with ⟨d, hd', hr'⟩ | hp
        · exact absurd hr' (h.below_none hz)
        · exact .inr (o3 a hp).2
      · exact ⟨by omega, fun b hb => by rw [ha] at hb; cases hb; exact ⟨c', by simp, by omega, by simp⟩⟩
      · exact ⟨a, c', ha, by simp, htag k hk⟩
      · obtain ⟨v, h7, h8, h9⟩ := hslot i w hw
        refine ⟨a, c', v, ha, by simp, h7, ?_, h9⟩
        rw [St.len_setObj]
        cases w with
        | flag t => exact absurd rfl (h9 t)
        | imm k => cases k <;> exact h8
        | ref t => exact h8
        | gone => trivial
    · rw [p.get_setObj_ne e]; exact o2 t e ht
  · intro b hb
    obtain ⟨h7, h8, ⟨x, hx, h0⟩, h9, h10⟩ := h.priv b hb
    have hba : b ≠ a := fun e => by subst e; omega
    refine ⟨?_, h8, ⟨x, by rw [Heap.set_ne _ _ hba]; exact hx, h0⟩, h9, fun t ht e => ?_⟩
    · have := refs_upd (F := F) (Lent o'.masked c'.fields) (h.inv.lt hc) b
      have := hcnt b; omega
    · have hts : t ≠ s := fun e' => by subst e'; rw [ha] at e; cases e; exact hba rfl
      rw [p.get_setObj_ne hts]; exact h10 t (by simpa using ht) e
  · intro b hp x hx
    obtain ⟨hba, _⟩ := o3 b hp
    exact ⟨upd_ne _ _ hba, x, by rw [Heap.set_ne _ _ hba]; exact hx, rfl, rfl, Iff.rfl, rfl⟩
  · intro b hb
    obtain ⟨_, h8, _⟩ := h.priv b hb
    exact Heap.set_ne _ _ fun e => by subst e; omega

theorem free_ok (h : Sat P H F top W gv α e p) (hd : NoDeps p) (hflag : NoFlags p) {s a}
    (hop : (p.get s).opened = true) (ha : α s = .ptr a) :
    ∃ F', Sat P (H.set a none) F' top W gv α e (p.setObj s {}) ∧ Adv W H F (H.set a none) F' := by
  have hs := h.opened_lt hop
  obtain ⟨c, hc, hn, hF, hown, hz, hr, hheld, hg⟩ := h.opened_one hop ha
  obtain ⟨o1, o2, o3, o4, o5⟩ := others_ok h hd (o' := {}) (X := []) (x := none) hop ha
    (fun h => by simp [Obj.base] at h) (fun l hl => by simp at hl)
  have hheld' : ∀ b, held (p.setObj s {}) α b + (if α s = .ptr b then 1 else 0) = held p α b := by
    intro b
    have := held_setObj (p := p) (α := α) (o := {}) (a := b) hs
    rw [hown] at this
    by_cases e : α s = .ptr b
    · simp only [e, ite_true] at this ⊢; omega
    · simp only [e, ite_false] at this ⊢; omega
  have hself : held (p.setObj s {}) α a = 0 := by have := hheld' a; simp only [ha, ite_true] at this; omega
  refine ⟨upd F a [], ⟨?_, ?_, by simpa using o1 hflag, ?_, o4, ?_⟩, ?_, ?_⟩
  · refine h.inv.free hc (by omega) hz (by omega) (fun b hb => ?_) ?_
    · have := hheld' b; simp only [ha, ptr_ne hb, ite_false] at this; omega
    · intro b x hb hx hne
      have := (h.inv.full b x hx hne).1; have := hheld' b; simp only [ha, ptr_ne hb, ite_false] at this; omega
  · intro b x hb hne
    by_cases e : b = a
    · subst e; simp at hb
    · rw [Heap.set_ne _ _ e] at hb; rw [upd_ne _ _ e] at hne
      refine (h.full b x hb hne).imp (fun h7 => by simpa using h7) fun ⟨t, h7, h8⟩ => ⟨t, ?_, h8⟩
      have : t ≠ s := fun e' => by subst e'; rw [ha] at h8; cases h8; exact e rfl
      rw [p.get_setObj_ne this]; exact h7
  · intro t ht
    simp only [St.len_setObj] at ht
    by_cases e : t = s
    · subst e
      rw [p.get_setObj_same hs]
      have dead : ¬ Alive (p.setObj t {}) t := by
        intro h1
        cases h1 with
        | base h1 => rw [p.get_setObj_same hs] at h1; simp [Obj.base] at h1
        | lent h1 _ => rw [p.get_setObj_same hs] at h1; simp at h1
      exact ⟨fun h1 => by simp at h1, fun h1 => by simp at h1, fun h1 => by simp at h1, fun l h1 => by simp at h1,
        fun h1 => by simp at h1, fun h1 => absurd h1 dead, fun h1 => absurd h1 dead, fun h1 => by simp at h1, fun h1 => absurd h1 dead,
        fun h1 => by simp at h1⟩
    · rw [p.get_setObj_ne e]; exact o2 t e ht
  · intro b hb
    obtain ⟨h7, h8, ⟨x, hx, h0⟩, h9, h10⟩ := h.priv b hb
    have hba : b ≠ a := fun e => by subst e; omega
    refine ⟨?_, h8, ⟨x, by rw [Heap.set_ne _ _ hba]; exact hx, h0⟩, h9, fun t ht e => ?_⟩
    · have := refs_upd (F := F) [] (h.inv.lt hc) b
      simp at this; omega
    · have hts : t ≠ s := fun e' => by subst e'; rw [ha] at e; cases e; exact hba rfl
      rw [p.get_setObj_ne hts]; exact h10 t (by simpa using ht) e
  · intro b hp x hx
    obtain ⟨hba, _⟩ := o3 b hp
    exact ⟨upd_ne _ _ hba, x, by rw [Heap.set_ne _ _ hba]; exact hx, rfl, rfl, Iff.rfl, rfl⟩
  · intro b hb
    obtain ⟨_, h8, _⟩ := h.priv b hb
    exact Heap.set_ne _ _ fun e => by subst e; omega

/-! ## Counting -/

/-- An object is counted once more, for nobody: it is never freed. -/
theorem nobody_ok (h : Sat P H F top W gv α e p) (hd : NoDeps p) (hflag : NoFlags p) {t b c} (hal : Alive p t)
    (hno : (p.get t).opened = false) (hnu : (p.get t).untouched = false) (hn1 : (p.get t).once = false) (hb : α t = .ptr b) (hc : H b = some c)
    (h0 : c.count ≠ 0) :
    Sat P (H.set b (some { c with count := c.count + 1 })) F top ⟨fun x => W.rest x + if x = b then 1 else 0, W.priv⟩ gv α e p ∧
      Adv W H F (H.set b (some { c with count := c.count + 1 })) F := by
  have keep : ∀ r : Nat → Nat, Keep r H F (H.set b (some { c with count := c.count + 1 })) F := by
    intro r x _ d hx
    refine ⟨rfl, ?_⟩
    by_cases e : x = b
    · subst e; rw [hc] at hx; cases hx
      exact ⟨{ c with count := c.count + 1 }, by simp, rfl, rfl, by simp; omega⟩
    · exact ⟨d, by rw [Heap.set_ne _ _ e]; exact hx, rfl, rfl, Iff.rfl, rfl⟩
  have hpriv : ∀ x, W.priv x → x ≠ b := fun x hx e => by
    subst e; have := (h.priv x hx).2.2.2.2 t hal.lt hb; rw [hnu] at this; cases this
  refine ⟨?_, ⟨keep _, fun x hx => Heap.set_ne _ _ (hpriv x hx)⟩⟩
  refine move_ok (q := p) (L := fun x => if x = b then 1 else 0) h hflag rfl rfl
    (fun s => ⟨rfl, fun h => .base (by simp [Obj.base, h])⟩) ?_ (keep _) ?_ ?_ (fun x d hx => ?_)
    (fun x hx => ⟨(h.priv x hx).1, Heap.set_ne _ _ (hpriv x hx), (h.priv x hx).2.2.2.1⟩)
  · refine h.inv.recount hc h0 (by omega) ?_ (fun _ => by simp; omega) (fun x hx => by simp [hx])
    obtain ⟨d, hd', h1⟩ : ∃ d, H b = some d ∧ (d.count = 0 ∨ refs F top b + (W.rest b + held p α b + cnt b gv) ≤ d.count) := by
      by_cases h2 : 0 < refs F top b + (W.rest b + held p α b + cnt b gv)
      · exact h.inv.acc b h2
      · exact ⟨c, hc, .inr (by omega)⟩
    rw [hc] at hd'; cases hd'
    simp only [ite_true]; omega
  · intro s hs
    refine ⟨((h.objs s (h.opened_lt hs)).opened hs).1, fun x hx => ?_⟩
    have hts : t ≠ s := fun e => by subst e; rw [hno] at hs; cases hs
    have : b ≠ x := (h.far hd hs hx hal hts hb).1
    exact Heap.set_ne _ _ (Ne.symm this)
  · intro s hs
    refine ⟨hs, Nat.le_refl _, fun x hx => ?_⟩
    have hts : t ≠ s := fun e => by subst e; rw [hn1] at hs; cases hs
    obtain ⟨d, hd', h2, _⟩ := h.once_one hs hx
    exact ⟨d, by rw [Heap.set_ne _ _ (Ne.symm (h.once_far hs hx hal hts hb))]; exact hd', h2⟩
  · by_cases e : x = b
    · subst e; simp at hx; subst hx; exact h.full x c hc
    · rw [Heap.set_ne _ _ e] at hx; exact h.full x d hx

theorem inc_ok (h : Sat P H F top W gv α e p) (hd : NoDeps p) (hflag : NoFlags p) {s n}
    (hal : Alive p s) (hno : (p.get s).opened = false) (hnu : (p.get s).untouched = false) :
    (∀ m, α s = .imm m → Sat P H F top W gv α e (p.setObj s { p.get s with own := (p.get s).own + n, once := false })) ∧
    (∀ a c, α s = .ptr a → H a = some c → c.count = 0 →
      Sat P H F top W gv α e (p.setObj s { p.get s with own := (p.get s).own + n, once := false })) ∧
    (∀ a c, α s = .ptr a → H a = some c → c.count ≠ 0 →
      Sat P (H.set a (some { c with count := c.count + n })) F top W gv α e
        (p.setObj s { p.get s with own := (p.get s).own + n, once := false }) ∧
      Adv W H F (H.set a (some { c with count := c.count + n })) F) := by
  have hs := hal.lt
  have hobj : ∀ t, (p.setObj s { p.get s with own := (p.get s).own + n, once := false }).get t =
      { p.get t with own := ((p.setObj s { p.get s with own := (p.get s).own + n, once := false }).get t).own,
                     once := ((p.setObj s { p.get s with own := (p.get s).own + n, once := false }).get t).once } ∧
      (0 < ((p.setObj s { p.get s with own := (p.get s).own + n, once := false }).get t).own → Alive p t) := by
    intro t
    by_cases e : t = s
    · subst e; rw [p.get_setObj_same hs]; exact ⟨rfl, fun _ => hal⟩
    · rw [p.get_setObj_ne e]; exact ⟨rfl, fun h => .base (by simp [Obj.base, h])⟩
  have hopen : ∀ t, ((p.setObj s { p.get s with own := (p.get s).own + n, once := false }).get t).opened = true →
      t ≠ s ∧ (p.get t).opened = true ∧ (p.setObj s { p.get s with own := (p.get s).own + n, once := false }).get t = p.get t := by
    intro t h1
    by_cases e : t = s
    · subst e; rw [p.get_setObj_same hs] at h1; simp [hno] at h1
    · rw [p.get_setObj_ne e] at h1 ⊢; exact ⟨e, h1, rfl⟩
  have honce : ∀ t, ((p.setObj s { p.get s with own := (p.get s).own + n, once := false }).get t).once = true →
      t ≠ s ∧ (p.get t).once = true ∧ (p.setObj s { p.get s with own := (p.get s).own + n, once := false }).get t = p.get t := by
    intro t h1
    by_cases e : t = s
    · subst e; rw [p.get_setObj_same hs] at h1; cases h1
    · rw [p.get_setObj_ne e] at h1 ⊢; exact ⟨e, h1, rfl⟩
  -- (where the heap stays as it is)
  have hon0 : ∀ t, ((p.setObj s { p.get s with own := (p.get s).own + n, once := false }).get t).once = true → (p.get t).once = true ∧
      (p.get t).own ≤ ((p.setObj s { p.get s with own := (p.get s).own + n, once := false }).get t).own ∧
      ∀ a, α t = .ptr a → ∃ c, H a = some c ∧ c.count = 1 := by
    intro t h1
    obtain ⟨_, h2, h3⟩ := honce t h1; rw [h3]
    exact ⟨h2, Nat.le_refl _, fun a ha => by obtain ⟨c, hc, h4, _⟩ := h.once_one h2 ha; exact ⟨c, hc, h4⟩⟩
  have hheld : ∀ b, held (p.setObj s { p.get s with own := (p.get s).own + n, once := false }) α b =
      held p α b + if α s = .ptr b then n else 0 := by
    intro b
    have := held_setObj (p := p) (α := α) (o := { p.get s with own := (p.get s).own + n, once := false }) (a := b) hs
    by_cases e : α s = .ptr b
    · simp only [e, ite_true] at this ⊢; omega
    · simp only [e, ite_false] at this ⊢; omega
  have hfull : ∀ (H' : Heap), (∀ b c, H' b = some c → ∃ d, H b = some d ∧ c.fields = d.fields) →
      ∀ b c, H' b = some c → F b ≠ c.fields →
        W.priv b ∧ (∀ t, t < (p.setObj s { p.get s with own := (p.get s).own + n, once := false }).objs.length → α t ≠ .ptr b) ∨
        ∃ t, ((p.setObj s { p.get s with own := (p.get s).own + n, once := false }).get t).opened = true ∧ α t = .ptr b := by
    intro H' hH b c hb hne
    obtain ⟨d, hd', h1⟩ := hH b c hb
    rw [h1] at hne
    refine (h.full b d hd' hne).imp (fun h2 => by simpa using h2) fun ⟨t, h2, h3⟩ => ⟨t, ?_, h3⟩
    have : t ≠ s := fun e => by subst e; rw [hno] at h2; cases h2
    rw [p.get_setObj_ne this]; exact h2
  refine ⟨fun m hm => ?_, fun a c ha hc h0 => ?_, fun a c ha hc h0 => ?_⟩
  · exact move_ok (L := fun _ => 0) h hflag (by simp) (by simp) hobj
      (h.inv.congr fun b => by rw [hheld b]; simp [hm]) (.refl _ _ _)
      (fun t h1 => by
        obtain ⟨_, h2, h3⟩ := hopen t h1; rw [h3]
        exact ⟨((h.objs t (h.opened_lt h2)).opened h2).1, fun _ _ => rfl⟩) hon0
      (hfull H fun b c hb => ⟨c, hb, rfl⟩) (fun b hb => ⟨(h.priv b hb).1, rfl, (h.priv b hb).2.2.2.1⟩)
  · exact move_ok (L := fun _ => 0) h hflag (by simp) (by simp) hobj
      (h.inv.addPers (fun b => by rw [hheld b]; omega) fun b => by
        by_cases e : α s = .ptr b
        · rw [ha] at e; cases e; exact .inl ⟨c, hc, h0⟩
        · right; rw [hheld b]; simp [e]) (.refl _ _ _)
      (fun t h1 => by
        obtain ⟨_, h2, h3⟩ := hopen t h1; rw [h3]
        exact ⟨((h.objs t (h.opened_lt h2)).opened h2).1, fun _ _ => rfl⟩) hon0
      (hfull H fun b c hb => ⟨c, hb, rfl⟩) (fun b hb => ⟨(h.priv b hb).1, rfl, (h.priv b hb).2.2.2.1⟩)
  · have cell : ∀ b, (H.set a (some { c with count := c.count + n })) b = H b ∨ b = a := fun b => by
      by_cases e : b = a
      · exact .inr e
      · exact .inl (Heap.set_ne _ _ e)
    have keep : ∀ r : Nat → Nat, Keep r H F (H.set a (some { c with count := c.count + n })) F := by
      intro r b _ d hb
      refine ⟨rfl, ?_⟩
      by_cases e : b = a
      · subst e; rw [hc] at hb; cases hb
        exact ⟨{ c with count := c.count + n }, by simp, rfl, rfl, by simp; omega⟩
      · exact ⟨d, by rw [Heap.set_ne _ _ e]; exact hb, rfl, rfl, Iff.rfl, rfl⟩
    have hpriv : ∀ b, W.priv b → b ≠ a := fun b hb e => by
      subst e; have := (h.priv b hb).2.2.2.2 s hs ha; rw [hnu] at this; cases this
    refine ⟨?_, ⟨keep _, fun b hb => Heap.set_ne _ _ (hpriv b hb)⟩⟩
    refine move_ok (L := fun _ => 0) h hflag (by simp) (by simp) hobj ?_ (keep _) ?_
      (fun t h1 => by
        obtain ⟨h4, h2, h3⟩ := honce t h1; rw [h3]
        refine ⟨h2, Nat.le_refl _, fun b hb => ?_⟩
        obtain ⟨d, hd', h5, _⟩ := h.once_one h2 hb
        exact ⟨d, by rw [Heap.set_ne _ _ (Ne.symm (h.once_far h2 hb hal (Ne.symm h4) ha))]; exact hd', h5⟩)
      (hfull _ fun b d hb => ?_) (fun b hb => ⟨(h.priv b hb).1, Heap.set_ne _ _ (hpriv b hb), (h.priv b hb).2.2.2.1⟩)
    · refine h.inv.recount hc h0 (by omega) ?_ (fun hne => ?_) (fun b hb => ?_)
      · obtain ⟨d, hd', h1⟩ : ∃ d, H a = some d ∧ (d.count = 0 ∨ refs F top a + (W.rest a + held p α a + cnt a gv) ≤ d.count) := by
          by_cases h2 : 0 < refs F top a + (W.rest a + held p α a + cnt a gv)
          · exact h.inv.acc a h2
          · exact ⟨c, hc, .inr (by omega)⟩
        rw [hc] at hd'; cases hd'
        rw [hheld a]; simp only [ha, ite_true]; omega
      · have := (h.inv.full a c hc hne).1; rw [hheld a]; omega
      · rw [hheld b]; simp only [ha, ptr_ne hb, ite_false]; omega
    · intro t h1
      obtain ⟨h4, h2, h3⟩ := hopen t h1; rw [h3]
      refine ⟨((h.objs t (h.opened_lt h2)).opened h2).1, fun b hb => ?_⟩
      have : a ≠ b := (h.far hd h2 hb hal (Ne.symm h4) ha).1
      exact Heap.set_ne _ _ (Ne.symm this)
    · by_cases e : b = a
      · subst e; simp at hb; subst hb; exact ⟨c, hc, rfl⟩
      · rw [Heap.set_ne _ _ e] at hb; exact ⟨d, hb, rfl⟩

/-! ## Releasing -/

/-- After something else ran, an object with lent fields is one of the function's, as before. -/
theorem full_of_keep (h : Sat P H F top W gv α e p) {rest' : Nat → Nat}
    (hr : ∀ a, rest' a = W.rest a + held p α a) (keep : Keep rest' H F H' F')
    (hf : ∀ a c, H' a = some c → F' a ≠ c.fields → 0 < rest' a) :
    ∀ a c, H' a = some c → F' a ≠ c.fields →
      W.priv a ∧ (∀ s, s < p.objs.length → α s ≠ .ptr a) ∨ ∃ t, (p.get t).opened = true ∧ α t = .ptr a := by
  intro a c hc hne
  have h2 := hf a c hc hne
  · have hp : Prot H F rest' a := ⟨a, .inl h2, .refl a⟩
    obtain ⟨d, hd⟩ := (hp.mono (rest' := fun a => W.rest a + held p α a + cnt a gv)
      fun b => by have := hr b; omega).live h.inv
    obtain ⟨h3, d', hd', _, h4, _⟩ := keep a hp d hd
    rw [hc] at hd'; cases hd'
    rw [h3, h4] at hne
    exact h.full a d hd hne

theorem drop_ok {vs r} (h : Sat P H F top W vs α e p) (hflag : NoFlags p) (hr : Drop H vs r) :
    ∃ H' F', r = some H' ∧ Sat P H' F' top W [] α e p ∧ Adv W H F H' F' := by
  obtain ⟨H', F', e, h1, h2, h3⟩ := hr.ok (F := F) (top := top) (rest := fun a => W.rest a + held p α a) h.inv (by
    intro a c hc hne
    rcases h.full a c hc hne with h1 | ⟨t, h1, h2⟩
    · have := (h.priv a h1.1).2.1; omega
    · have := held_ge (h.opened_lt h1) h2
      have := ((h.objs t (h.opened_lt h1)).opened h1).1; omega)
  refine ⟨H', F', e, ?_, h2.mono fun _ => Nat.le_add_right _ _, fun a ha => ?_⟩
  · refine move_ok (L := fun _ => 0) h hflag rfl rfl (fun t => ⟨rfl, fun h => .base (by simp [Obj.base, h])⟩)
      (h1.congr fun a => by simp) h2 (fun t ht => ?_) (fun t ht => ⟨ht, Nat.le_refl _, fun a ha => ?_⟩) ?_ (fun a ha => ?_)
    rotate_left
    · obtain ⟨c, hc, h4, _, hz, _, _, hg⟩ := h.once_one ht ha
      exact ⟨c, by rw [(h3 a hz fun hm => by have := cnt_pos.2 hm; omega).1]; exact hc, h4⟩
    rotate_right
    · refine ⟨h.opened_own ht, fun a ha => ?_⟩
      obtain ⟨c, hc, _, _, hown, hz, _, _, hg⟩ := h.opened_one ht ha
      exact (h3 a hz fun hm => by have := cnt_pos.2 hm; omega).1
    · exact full_of_keep h (fun _ => rfl) h2 fun a c hc hne => (h1.full a c hc hne).1
    · obtain ⟨h4, _, _, h5, _⟩ := h.priv a ha
      obtain ⟨h6, h7⟩ := h3 a h4 h5
      exact ⟨h7, h6, by simp⟩
  · obtain ⟨h4, _, _, h5, _⟩ := h.priv a ha
    exact (h3 a h4 h5).1

end

end Own
