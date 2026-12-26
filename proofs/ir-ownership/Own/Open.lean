import Own.Ghost

/-! # Opening an object that has one reference, the function's -/

namespace Own

theorem lookup_mem {β} {l : List (Nat × β)} {i w} (h : lookup i l = some w) : (i, w) ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨j, v⟩ := a
    simp only [lookup] at h
    split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-- What `liveSlots` gives: known fields, each once, whose objects are there and are not `s`. -/
theorem liveSlots_go {p : St} {s seen xs} :
    (∀ i w, (i, w) ∈ liveSlots.go p s seen xs → i ∉ seen ∧ lookup i xs = some w ∧
      ((∃ k, w = .imm k) ∨ ∃ r, w = .ref r ∧ Alive p r ∧ r ≠ s ∧ r < p.objs.length)) ∧
    ((liveSlots.go p s seen xs).map (·.1)).Nodup := by
  induction xs generalizing seen with
  | nil => simp [liveSlots.go]
  | cons a xs ih =>
    obtain ⟨j, w'⟩ := a
    -- the field is passed over
    have skip : (∀ i w, (i, w) ∈ liveSlots.go p s (j :: seen) xs → i ∉ seen ∧ lookup i ((j, w') :: xs) = some w ∧
        ((∃ k, w = .imm k) ∨ ∃ r, w = .ref r ∧ Alive p r ∧ r ≠ s ∧ r < p.objs.length)) ∧
        ((liveSlots.go p s (j :: seen) xs).map (·.1)).Nodup := by
      refine ⟨fun i w h => ?_, ih.2⟩
      obtain ⟨h1, h2, h3⟩ := ih.1 i w h
      simp only [List.mem_cons, not_or] at h1
      exact ⟨h1.2, by simp [lookup, h1.1, h2], h3⟩
    -- the field is taken
    have take : j ∉ seen → ((∃ k, w' = .imm k) ∨ ∃ r, w' = .ref r ∧ Alive p r ∧ r ≠ s ∧ r < p.objs.length) →
        (∀ i w, (i, w) ∈ (j, w') :: liveSlots.go p s (j :: seen) xs → i ∉ seen ∧ lookup i ((j, w') :: xs) = some w ∧
        ((∃ k, w = .imm k) ∨ ∃ r, w = .ref r ∧ Alive p r ∧ r ≠ s ∧ r < p.objs.length)) ∧
        (((j, w') :: liveSlots.go p s (j :: seen) xs).map (·.1)).Nodup := by
      intro hj hw
      refine ⟨fun i w h => ?_, ?_⟩
      · rcases List.mem_cons.1 h with e | h
        · cases e; exact ⟨hj, by simp [lookup], hw⟩
        · exact skip.1 i w h
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih.2⟩
        obtain ⟨⟨i, w⟩, h1, h2⟩ := List.mem_map.1 hm
        simp at h2; subst h2
        exact (ih.1 i w h1).1 (List.mem_cons_self ..)
    simp only [liveSlots.go]
    split
    · refine ⟨fun i w h => ?_, ih.2⟩
      rename_i hs
      obtain ⟨h1, h2, h3⟩ := ih.1 i w h
      have : i ≠ j := fun e => h1 (by subst e; simpa using hs)
      exact ⟨h1, by simp [lookup, this, h2], h3⟩
    · rename_i hs
      have hs : j ∉ seen := by simpa using hs
      split
      · rename_i r
        split
        · rename_i hc
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
          exact take hs (.inr ⟨r, rfl, alive_sound hc.1.1, hc.1.2, hc.2⟩)
        · exact skip
      · exact take hs (.inl ⟨_, rfl⟩)
      · exact skip

/-- What lending does: some objects are held more, and those not once any more. -/
theorem lend_foldl (ks : List (Nat × Val)) (p : St) :
    (ks.foldl (fun p k => lendOne p k.2) p).env = p.env ∧
    (ks.foldl (fun p k => lendOne p k.2) p).objs.length = p.objs.length ∧
    ∀ t, ∃ n, (ks.foldl (fun p k => lendOne p k.2) p).get t =
        { p.get t with own := n, once := (p.get t).once && decide (n = (p.get t).own) } ∧ (p.get t).own ≤ n ∧
      ((p.get t).own < n → ∃ i, (i, Val.ref t) ∈ ks) := by
  have self : ∀ o : Obj, o = { o with own := o.own, once := o.once && decide (o.own = o.own) } := fun o => by cases o; simp
  induction ks generalizing p with
  | nil => exact ⟨rfl, rfl, fun t => ⟨_, self _, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩⟩
  | cons k ks ih =>
    obtain ⟨i, w⟩ := k
    have one : (lendOne p w).env = p.env ∧ (lendOne p w).objs.length = p.objs.length ∧
        ∀ t, ∃ n, (lendOne p w).get t = { p.get t with own := n, once := (p.get t).once && decide (n = (p.get t).own) } ∧ (p.get t).own ≤ n ∧
          ((p.get t).own < n → w = .ref t) := by
      unfold lendOne
      split
      · rename_i r
        simp only
        split
        · exact ⟨rfl, rfl, fun t => ⟨_, self _, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩⟩
        · refine ⟨rfl, by simp, fun t => ?_⟩
          rw [St.get_setObj]; split
          · rename_i h; rw [h.1]; exact ⟨(p.get r).own + 1, by simp, Nat.le_succ _, fun _ => rfl⟩
          · exact ⟨_, self _, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
      · exact ⟨rfl, rfl, fun t => ⟨_, self _, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩⟩
    obtain ⟨h1, h2, h3⟩ := ih (lendOne p w)
    simp only [List.foldl_cons]
    refine ⟨h1.trans one.1, h2.trans one.2.1, fun t => ?_⟩
    obtain ⟨n, hn, hle, hlt⟩ := h3 t
    obtain ⟨m, hm, hle', hlt'⟩ := one.2.2 t
    rw [hm] at hn hle hlt
    refine ⟨n, ?_, Nat.le_trans hle' hle, fun h => ?_⟩
    · simp only at hle
      have : (((p.get t).once && decide (m = (p.get t).own)) && decide (n = m)) = ((p.get t).once && decide (n = (p.get t).own)) := by
        rw [Bool.and_assoc, ← Bool.decide_and]
        exact congrArg _ (decide_eq_decide.2 (by omega))
      rw [hn, this]
    rcases Nat.lt_or_ge m n with h4 | h4
    · obtain ⟨j, hj⟩ := hlt h4; exact ⟨j, List.mem_cons_of_mem _ hj⟩
    · have := hlt' (by simp at hle; omega); subst this; exact ⟨i, List.mem_cons_self ..⟩

theorem Lent.cons {m : List Nat} {fs : List V} {i : Nat} (hm : i ∉ m) {v} (h : fs[i]? = some v) (b) :
    cnt b (Lent (i :: m) fs) + (if v = .ptr b then 1 else 0) = cnt b (Lent m fs) := by
  have hs : Lent (i :: m) fs = (Lent m fs).set i (.imm 0) := by
    apply List.ext_getElem?; intro j
    rw [List.getElem?_set, Lent.length, Lent.get, Lent.get]
    have hl : i < fs.length := by
      rcases Nat.lt_or_ge i fs.length with h1 | h1
      · exact h1
      · rw [List.getElem?_eq_none h1] at h; cases h
    by_cases e : i = j
    · subst e; simp [hl]
    · have : j ≠ i := fun e' => e e'.symm
      simp [e, this]
  have h2 : (Lent m fs)[i]? = some v := by rw [Lent.get]; simp [hm, h]
  have := cnt_set (a := b) (w := .imm 0) h2
  rw [hs]; simpa using this

/-- The references in the lent fields are the function's instead of the object's. -/
theorem lend_count {α : Nat → V} {fs : List V} (ks : List (Nat × Val)) (p : St)
    (hk : ∀ i w, (i, w) ∈ ks → ∃ v, fs[i]? = some v ∧ ∀ r, w = .ref r → r < p.objs.length ∧ v = α r)
    (hn : (ks.map (·.1)).Nodup) (b) :
    cnt b (Lent (ks.map (·.1)) fs) + held (ks.foldl (fun p k => lendOne p k.2) p) α b ≤ cnt b fs + held p α b := by
  induction ks generalizing p with
  | nil => simp [Lent.nil]
  | cons k ks ih =>
    obtain ⟨i, w⟩ := k
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨v, hv, hr⟩ := hk i w (List.mem_cons_self ..)
    have hl : (lendOne p w).objs.length = p.objs.length := by
      have := (lend_foldl [(i, w)] p).2.1; simpa using this
    have h1 := ih (lendOne p w) (fun j w' h => by rw [hl]; exact hk j w' (List.mem_cons_of_mem _ h)) hn.2
    have h2 := Lent.cons hn.1 hv b
    have h3 : held (lendOne p w) α b ≤ held p α b + if v = .ptr b then 1 else 0 := by
      unfold lendOne; split
      · rename_i r
        obtain ⟨hrl, hvr⟩ := hr r rfl
        simp only
        split
        · omega
        · have := held_setObj (p := p) (α := α) (o := { p.get r with own := (p.get r).own + 1, once := false }) (a := b) hrl
          rw [hvr]
          by_cases e : α r = .ptr b
          · simp only [e, ite_true] at this ⊢; omega
          · simp only [e, ite_false] at this ⊢; omega
      · omega
    simp only [List.map_cons, List.foldl_cons]; omega

theorem Lent.cnt_le (m : List Nat) (fs : List V) (b) : cnt b (Lent m fs) ≤ cnt b fs := by
  induction m with
  | nil => rw [Lent.nil]; exact Nat.le_refl _
  | cons i m ih =>
    by_cases h : i ∈ m
    · have : Lent (i :: m) fs = Lent m fs := by
        apply List.ext_getElem?; intro j; rw [Lent.get, Lent.get]
        by_cases e : j = i
        · subst e; simp [h]
        · simp [e]
      rw [this]; exact ih
    · cases hv : fs[i]? with
      | some v => have := Lent.cons h hv b; omega
      | none =>
        have : Lent (i :: m) fs = Lent m fs := by
          apply List.ext_getElem?; intro j; rw [Lent.get, Lent.get]
          by_cases e : j = i
          · subst e; simp [hv]
          · simp [e]
        rw [this]; exact ih

/-- A way that does not start at `a`, to which nothing refers, does not pass by it. -/
theorem Reach.avoid {F : Nat → List V} {top a} (hz : refs F top a = 0) (hb : ∀ b, V.ptr a ∈ F b → b < top) {X d b}
    (hd : d ≠ a) (hr : Reach F d b) : Reach (upd F a X) d b ∧ b ≠ a := by
  induction hr with
  | refl => exact ⟨.refl _, hd⟩
  | @step x y _ hm ih =>
    refine ⟨.step ih.1 (by rw [upd_ne _ _ ih.2]; exact hm), fun e => ?_⟩
    subst e; have := refs_pos (hb x hm) hm; omega

theorem Below.avoid {F : Nat → List V} {top a} (hz : refs F top a = 0) (hb : ∀ b, V.ptr a ∈ F b → b < top) {X d b}
    (hd : d ≠ a) (hr : Below F d b) : Below (upd F a X) d b := by
  obtain ⟨x, h1, h2⟩ := hr
  obtain ⟨h3, h4⟩ := h1.avoid hz hb hd
  exact ⟨x, h3, by rw [upd_ne _ _ h4]; exact h2⟩

theorem HInv.ref_lt {H F top held} (h : HInv H F top held) {a} (b) (hm : V.ptr a ∈ F b) : b < top := by
  rcases Nat.lt_or_ge b top with h1 | h1
  · exact h1
  · rw [h.dead b (h.bound b h1)] at hm; cases hm

theorem open_ok {P : Prog} {H : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {gv : List V}
    {α : Nat → V} {e : Env} {p : St} {s a c} (h : Sat P H F top W gv α e p) (hs : s < p.objs.length)
    (ha : α s = .ptr a) (hc : H a = some c) (h1 : c.count = 1) (ho : 0 < (p.get s).own)
    (hno : (p.get s).opened = false) :
    ∃ F', Sat P H F' top W gv α e (openObj p s) ∧ Adv W H F H F' ∧ (openObj p s).env = p.env ∧
      (openObj p s).objs.length = p.objs.length ∧ ((openObj p s).get s).opened = true ∧ NoDeps (openObj p s) := by
  have one := h.one hs ha hc h1 ho
  have okS := h.objs s hs
  have aliveS : Alive p s := .base (by simp [Obj.base, one.1])
  -- nothing of it is lent yet
  have hFa : F a = c.fields := by
    by_cases e : F a = c.fields
    · exact e
    · rcases h.full a c hc e with h2 | ⟨t, h2, h3⟩
      · have := (h.priv a h2.1).2.1; omega
      · exfalso
        have e' : s ≠ t := fun e => by subst e; rw [hno] at h2; cases h2
        have := held_ge2 hs (h.opened_lt h2) e' ha h3
        have := (h.objs t (h.opened_lt h2)).opened h2; omega
  have live := liveSlots_go (p := p) (s := s) (seen := []) (xs := (p.get s).slots)
  obtain ⟨hks, hnd⟩ := live
  have fields : ∀ i w, (i, w) ∈ liveSlots p s → ∃ v, c.fields[i]? = some v ∧
      VRel H α p.objs.length w v ∧ ∀ t, w ≠ .flag t := by
    intro i w hm
    obtain ⟨a', c', v, h2, h3, h4, h5⟩ := okS.slot aliveS i w (hks i w hm).2.1
    rw [ha] at h2; cases h2; rw [hc] at h3; cases h3
    exact ⟨v, h4, h5⟩
  -- the state with the known fields lent, and then with `s` opened
  obtain ⟨l1, l2, l3⟩ := lend_foldl (liveSlots p s) p
  have own_s : ((liveSlots p s).foldl (fun p k => lendOne p k.2) p).get s = p.get s := by
    obtain ⟨n, hn, h2, h3⟩ := l3 s
    have : ¬ (p.get s).own < n := fun h4 => by
      obtain ⟨i, hi⟩ := h3 h4
      rcases (hks i _ hi).2.2 with ⟨k, hk⟩ | ⟨r, hr, _, hr', _⟩
      · cases hk
      · cases hr; exact hr' rfl
    rw [hn, show n = (p.get s).own by omega]; cases p.get s; simp
  unfold openObj
  simp only
  generalize hp' : (liveSlots p s).foldl (fun p k => lendOne p k.2) p = p' at *
  rw [own_s]
  generalize hq : p'.setObj s { p.get s with opened := true, masked := (liveSlots p s).map (·.1), slots := liveSlots p s } = q at *
  have hsl : s < p'.objs.length := by omega
  have q_s : q.get s = { p.get s with opened := true, masked := (liveSlots p s).map (·.1), slots := liveSlots p s } := by
    rw [← hq, St.get_setObj_same _ hsl]
  have q_ne : ∀ t, t ≠ s → q.get t = p'.get t := fun t e => by rw [← hq, St.get_setObj_ne _ e]
  have q_len : q.objs.length = p.objs.length := by rw [← hq]; simp [l2]
  have q_env : q.env = p.env := by rw [← hq]; simp [l1]
  -- how each object of the new state compares
  have q_obj : ∀ t, ∃ n, (p.get t).own ≤ n ∧ ((p.get t).own < n → ∃ i, (i, Val.ref t) ∈ liveSlots p s) ∧
      ((tidy q).get t).own = n ∧ ((tidy q).get t).immediate = (p.get t).immediate ∧
      ((tidy q).get t).persistent = (p.get t).persistent ∧ ((tidy q).get t).outer = (p.get t).outer ∧
      ((tidy q).get t).tag = (p.get t).tag ∧
      (∀ l, l ∈ ((tidy q).get t).lenders → l ∈ (p.get t).lenders ∧ l ≠ s) ∧
      (t ≠ s → ((tidy q).get t).slots = (p.get t).slots ∧ ((tidy q).get t).opened = (p.get t).opened ∧
        ((tidy q).get t).masked = (p.get t).masked) := by
    intro t
    have hlend : ∀ l, l ∈ ((tidy q).get t).lenders → l ∈ (q.get t).lenders ∧ l ≠ s := by
      intro l hl
      rw [tidy_get] at hl
      obtain ⟨h2, h3⟩ := List.mem_filter.1 hl
      refine ⟨h2, fun e => ?_⟩
      subst e; rw [q_s] at h3; simp at h3
    by_cases et : t = s
    · subst et
      refine ⟨(p.get t).own, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), ?_⟩
      rw [tidy_get, q_s]
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun h => absurd rfl h⟩
      intro l hl; have := hlend l (by rw [tidy_get, q_s]; exact hl); rw [q_s] at this; exact this
    · obtain ⟨n, hn, h2, h3⟩ := l3 t
      refine ⟨n, h2, h3, ?_⟩
      have h4 : q.get t = { p.get t with own := n, once := (p.get t).once && decide (n = (p.get t).own) } := by rw [q_ne t et, hn]
      rw [tidy_get, h4]
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
      intro l hl; have := hlend l (by rw [tidy_get, h4]; exact hl); rw [h4] at this; exact this
  have q_open : ((tidy q).get s).opened = true := by rw [tidy_get, q_s]
  have q_un : ∀ t, ((tidy q).get t).untouched = (p.get t).untouched := by
    intro t; rw [tidy_get]
    by_cases e : t = s
    · subst e; rw [q_s]
    · obtain ⟨n, hn, _⟩ := l3 t; rw [q_ne t e, hn]
  have q_as : ∀ t, ((tidy q).get t).asked = (p.get t).asked ∧ ((tidy q).get t).boxed = (p.get t).boxed := by
    intro t; rw [tidy_get]
    by_cases e : t = s
    · subst e; rw [q_s]; exact ⟨rfl, rfl⟩
    · obtain ⟨n, hn, _⟩ := l3 t; rw [q_ne t e, hn]; exact ⟨rfl, rfl⟩
  have q_once : ∀ t, ((tidy q).get t).once = true → (p.get t).once = true ∧ (p.get t).own ≤ ((tidy q).get t).own := by
    intro t; rw [tidy_get]
    by_cases e : t = s
    · subst e; rw [q_s]; exact fun h => ⟨h, Nat.le_refl _⟩
    · obtain ⟨n, hn, h2, _⟩ := l3 t; rw [q_ne t e, hn]
      simp only [Bool.and_eq_true]; exact fun h => ⟨h.1, h2⟩
  have hal : ∀ t, Alive (tidy q) t → Alive p t := by
    intro t; refine Alive.mono (p := p) ?_ ?_
    · intro t h2
      obtain ⟨n, h3, h4, h5, h6, h7, h8, _⟩ := q_obj t
      by_cases e : (p.get t).own < n
      · obtain ⟨i, hi⟩ := h4 e
        rcases (hks i _ hi).2.2 with ⟨k, hk⟩ | ⟨r, hr, hal, _⟩
        · cases hk
        · cases hr; exact hal
      · refine .base ?_
        simp only [Obj.base, h5, h6, h7, h8] at h2 ⊢
        rwa [show (p.get t).own = n by omega]
    · intro t l h2 _ h3
      obtain ⟨n, _, _, _, _, _, _, _, h4, _⟩ := q_obj t
      exact .lent (h4 l h2).1 h3
  -- a child of `s` is not `s`'s object
  have child : ∀ i r, (i, Val.ref r) ∈ liveSlots p s → ∀ d, α r = .ptr d → d ≠ a := by
    intro i r hi d hd e; subst e
    obtain ⟨v, hv, hr, _⟩ := fields i _ hi
    have : V.ptr d ∈ F d := by
      rw [hFa]; exact List.mem_iff_getElem?.2 ⟨i, by rw [hv, hr.2, hd]⟩
    have := refs_pos (h.inv.lt hc) this; omega
  -- nothing else that is there reaches `s`'s object
  have far : ∀ t, Alive (tidy q) t → ∀ d, α t = .ptr d → Reach F d a → t = s := by
    intro t ht
    induction ht with
    | @base t hb =>
      intro d hd hr
      have htl : t < p.objs.length := (hal t (.base hb)).lt
      have ok := h.objs t htl
      have e := h.reach_zero one.2.1 hr
      subst e
      by_cases e : t = s
      · exact e
      · exfalso
        obtain ⟨n, h3, h4, h5, h6, h7, h8, _⟩ := q_obj t
        simp only [Obj.base, h5, h6, h7, h8, Bool.or_eq_true, decide_eq_true_eq] at hb
        rcases hb with ((hb | hb) | hb) | hb
        · by_cases e' : (p.get t).own < n
          · obtain ⟨i, hi⟩ := h4 e'; exact child i t hi d hd rfl
          · have := held_ge2 hs htl (Ne.symm e) ha hd; omega
        · obtain ⟨x, hx, h0⟩ := ok.pers hb d hd; rw [hc] at hx; cases hx; omega
        · exact not_prot h.inv (rest := W.rest) h.rest_le hc (by omega) one.2.1 one.2.2.1 (ok.outer hb d hd)
        · obtain ⟨x, hx, _⟩ := ok.imm hb; rw [hx] at hd; cases hd
    | @lent t l hl hal' ih =>
      intro d hd hr
      obtain ⟨n, _, _, _, _, _, _, _, h4, _⟩ := q_obj t
      obtain ⟨h5, h6⟩ := h4 l hl
      have htl : t < p.objs.length := (hal t (.lent hl hal')).lt
      rcases ((h.objs t htl).lend l h5).2 (hal l hal') d hd with ⟨x, hx, hr'⟩ | hp
      · exact absurd (ih x hx (hr'.reach.trans hr)) h6
      · exact absurd (hp.reach hr) (not_prot h.inv (rest := W.rest) h.rest_le hc (by omega) one.2.1 one.2.2.1)
  have refl_lt : ∀ b, V.ptr a ∈ F b → b < top := fun b hb => h.inv.ref_lt b hb
  have hout : ∀ b, Prot H F W.rest b → Prot H (upd F a (Lent ((liveSlots p s).map (·.1)) c.fields)) W.rest b := by
    rintro b ⟨r, h2, h3⟩
    have hr : r ≠ a := fun e => by
      subst e
      rcases h2 with h2 | ⟨x, hx, h0⟩
      · omega
      · rw [hc] at hx; cases hx; omega
    exact ⟨r, h2, (h3.avoid one.2.1 refl_lt hr).1⟩
  have held_q : ∀ b, held (tidy q) α b = held p' α b := by
    intro b
    refine held_eq (by simp [q_len, l2]) (fun t _ => ?_) b
    by_cases et : t = s
    · subst et; rw [tidy_get, q_s, own_s]
    · rw [tidy_get, q_ne t et]
  have res := h.at_one (q := tidy q) (F2 := Lent ((liveSlots p s).map (·.1)) c.fields) hs ha hc h1 ho
    (Lent.masked _ _) (by simp [q_len]) (by simp [q_env])
    (fun b => .inr (by
      rw [held_q, hFa, ← hp']
      exact lend_count (liveSlots p s) p (fun i w hm => by
        obtain ⟨v, hv, hr, _⟩ := fields i w hm
        exact ⟨v, hv, fun r e => by subst e; exact hr⟩) hnd b))
    (fun b _ => by rw [hFa]; exact Lent.cnt_le _ _ b) q_un
    (fun _ => q_open)
    (fun t e ht => by
      obtain ⟨n, _, _, _, _, _, _, _, _, h4⟩ := q_obj t
      rw [(h4 e).2.1]; exact ht)
    (fun t ht => by
      obtain ⟨n, h3, _, h5, _, _, _, _, _, h4⟩ := q_obj t
      rw [h5]
      by_cases e : t = s
      · subst e; omega
      · rw [(h4 e).2.1] at ht
        have := ((h.objs t (h.opened_lt ht)).opened ht).1; omega)
    (fun t ht => by
      obtain ⟨n, h3, _, h5, h6, h7, h8, h9, h10, h4⟩ := q_obj t
      have ok := h.objs t ht
      have lend : ∀ l, l ∈ ((tidy q).get t).lenders → l < (tidy q).objs.length ∧
          (Alive (tidy q) l → ∀ b, α t = .ptr b →
            Kept H (upd F a (Lent ((liveSlots p s).map (·.1)) c.fields)) W.rest α l b) := by
        intro l hl
        obtain ⟨h11, h12⟩ := h10 l hl
        obtain ⟨h13, h14⟩ := ok.lend l h11
        refine ⟨by simp [q_len, h13], fun h15 b hb => ?_⟩
        refine (h14 (hal l h15) b hb).imp (fun ⟨d, hd, hr⟩ => ?_) (hout b)
        have hda : d ≠ a := fun e => by subst e; exact h12 (far l h15 d hd (.refl _))
        exact ⟨d, hd, hr.avoid one.2.1 refl_lt hda⟩
      by_cases et : t = s
      · subst et
        -- the known fields that are left are known as before
        have ok' : ObjOk H F W.rest α p t { p.get t with slots := liveSlots p t } :=
          { ok with slot := fun h i w hw => ok.slot h i w (hks i w (lookup_mem hw)).2.1 }
        refine ok'.ghost h6 h7 h8 h9 (by rw [tidy_get, q_s]) (hal t) (by simp [q_len]) hout lend ?_ (q_as t)
          fun h => ⟨.inl (q_once t h).1, (q_once t h).2⟩
        intro _
        refine ⟨by omega, fun b hb => ?_⟩
        rw [ha] at hb; cases hb
        exact ⟨c, hc, h1, by rw [tidy_get, q_s]; simp⟩
      · refine ok.ghost h6 h7 h8 h9 (h4 et).1 (hal t) (by simp [q_len]) hout lend ?_ (q_as t)
          fun h => ⟨.inl (q_once t h).1, (q_once t h).2⟩
        intro h11
        rw [(h4 et).2.1] at h11
        obtain ⟨h12, h13⟩ := ok.opened h11
        refine ⟨by omega, fun b hb => ?_⟩
        obtain ⟨d, h14, h15, h16⟩ := h13 b hb
        have hba : b ≠ a := fun e => by subst e; have := held_ge2 hs ht (Ne.symm et) ha hb; omega
        exact ⟨d, h14, h15, by rw [upd_ne _ _ hba, h16, (h4 et).2.2]⟩)
  exact ⟨_, res.1, res.2, by simp [q_env], by simp [q_len], q_open, tidy_nodeps q⟩

/-- Opening one object leaves the others opened or not, and each held as often at least. -/
theorem openObj_get (p : St) (s) : (∀ t, ((openObj p s).get t).untouched = (p.get t).untouched) ∧
    ∀ t, t ≠ s → ((openObj p s).get t).opened = (p.get t).opened ∧ (p.get t).own ≤ ((openObj p s).get t).own := by
  obtain ⟨l1, l2, l3⟩ := lend_foldl (liveSlots p s) p
  unfold openObj
  simp only
  refine ⟨fun t => ?_, fun t e => ?_⟩
  · rw [tidy_get]; simp only
    refine (St.untouched_setObj _ (by rfl) t).trans ?_
    obtain ⟨n, hn, _⟩ := l3 t; rw [hn]
  · rw [tidy_get]; simp only
    rw [St.get_setObj_ne _ e]
    obtain ⟨n, hn, h1, _⟩ := l3 t; rw [hn]; exact ⟨rfl, h1⟩

@[simp] theorem openObj_env (p : St) (s) : (openObj p s).env = p.env := by
  unfold openObj; simp only [tidy_env, St.env_setObj]; exact (lend_foldl (liveSlots p s) p).1

@[simp] theorem openObj_len (p : St) (s) : (openObj p s).objs.length = p.objs.length := by
  unfold openObj; simp only [tidy_len, St.len_setObj]; exact (lend_foldl (liveSlots p s) p).2.1

@[simp] theorem reopen_env (p : St) (ss) : (reopen p ss).env = p.env := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih => exact (ih _).trans (openObj_env p s)

@[simp] theorem reopen_len (p : St) (ss) : (reopen p ss).objs.length = p.objs.length := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih => exact (ih _).trans (openObj_len p s)

theorem reopen_untouched (p : St) (ss) (t) : ((reopen p ss).get t).untouched = (p.get t).untouched := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih => exact (ih _).trans ((openObj_get p s).1 t)

/-- Opened, a tagged scalar is what it was: no field of it is lent. -/
theorem open_scalar {P : Prog} {H : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {gv : List V} {α : Nat → V} {e : Env}
    {p : St} (h : Sat P H F top W gv α e p) {s n} (ho : 0 < (p.get s).own) (hn : α s = .imm n) :
    Sat P H F top W gv α e (openObj p s) := by
  have hal : Alive p s := .base (by simp [Obj.base, ho])
  have ok := h.objs s hal.lt
  have e1 : openObj p s = tidy (p.setObj s { p.get s with opened := true, masked := [], slots := [] }) := by
    simp [openObj, liveSlots, liveSlots.go, scalar_slots h hal hn]
  rw [e1]
  refine (tidy_ok (scalar_set (o' := { p.get s with opened := true, masked := [], slots := [] }) h hal hn (fun _ h => h)
    (fun h1 t ht => ?_) (fun h1 => ?_) rfl (fun _ => ho) (fun h1 => h1) (hone := fun _ => ho))).1
  · obtain ⟨m, hm, h2⟩ := ok.imm h1; rw [hn] at hm; cases hm; exact h2 t ht
  · cases ht : (p.get s).tag with
    | none => rfl
    | some t => obtain ⟨a, _, ha, _⟩ := ok.tag hal h1 t ht; rw [hn] at ha; cases ha

/-- The objects `ss`, each with one reference, which the function holds, are opened again. -/
theorem reopen_ok {P : Prog} {H : Heap} {top : Nat} {W : Outside} {gv : List V} {α : Nat → V} {e : Env}
    {ss : List Nat} : ∀ {F : Nat → List V} {p : St}, Sat P H F top W gv α e p → ss.Nodup →
    (∀ s, s ∈ ss → s < p.objs.length ∧ 0 < (p.get s).own ∧ (p.get s).opened = false ∧
      ∀ a, α s = .ptr a → ∃ c, H a = some c ∧ c.count = 1) →
    ∃ F', Sat P H F' top W gv α e (reopen p ss) ∧ Adv W H F H F' := by
  induction ss with
  | nil => intro F p h _ _; exact ⟨F, h, .refl ..⟩
  | cons s ss ih =>
    intro F p h hn hs
    simp only [List.nodup_cons] at hn
    obtain ⟨h1, h2, h3, h4⟩ := hs s (List.mem_cons_self ..)
    obtain ⟨F1, s1, a1⟩ : ∃ F1, Sat P H F1 top W gv α e (openObj p s) ∧ Adv W H F H F1 := by
      cases hv : α s with
      | imm n => exact ⟨F, open_scalar h h2 hv, .refl ..⟩
      | ptr a =>
        obtain ⟨c, h5, h6⟩ := h4 a hv
        obtain ⟨F1, s1, a1, _⟩ := open_ok h h1 hv h5 h6 h2 h3
        exact ⟨F1, s1, a1⟩
    obtain ⟨F2, s2, a2⟩ := ih s1 hn.2 fun t ht => by
      have e : t ≠ s := fun e => hn.1 (by rw [← e]; exact ht)
      obtain ⟨h7, h8, h9, h10⟩ := hs t (List.mem_cons_of_mem _ ht)
      obtain ⟨h11, h12⟩ := (openObj_get p s).2 t e
      exact ⟨by simpa using h7, by omega, by rw [h11]; exact h9, h10⟩
    exact ⟨F2, s2, h.trans' a1 a2⟩

end Own
