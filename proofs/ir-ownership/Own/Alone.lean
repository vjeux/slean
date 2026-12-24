import Own.Two

/-! # What one code does alone -/

namespace Own

section
variable {P : Prog} {H Hv H' : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {e e' : Env} {s : Two}

/-- `s` tells of the two runs. -/
def RelX (P : Prog) (s : Two) (H H' : Heap) (e e' : Env) : Prop := ∃ Hv F top W α, Rel P s H Hv H' e e' F top W α

theorem after_ok' {q : St} {s1 : Two} (h : s.after q = .ok s1) :
    s1 = { s with p := tidy q } ∧ ∀ r i, (r, i) ∈ s.wait → ((tidy q).get r).opened = true := by
  simp only [Two.after] at h
  split at h
  · rename_i hok
    cases h
    refine ⟨rfl, fun r i hm => ?_⟩
    simp only [Two.ok, List.all_eq_true] at hok
    exact hok (r, i) hm
  · cases h

/-- What a step leaves: the parts of the relation, put together. -/
theorem Rel.next {q : St} {Hv1 H1 H1' : Heap} {e1 e1' : Env} {F1 top1 W1 α1 names wait due}
    (s1 : Sat P Hv1 F1 top1 W1 [] α1 e1 q) (hn : Names α1 e1 e1' q names)
    (ho : ∀ r i, (r, i) ∈ wait → ((tidy q).get r).opened = true) (hw : Waits α1 wait Hv1 H1')
    (hH : H1 = raise (dueAt α1 due) Hv1)
    (hd : ∀ r n, (r, n) ∈ due → r < q.objs.length ∧ (n ≠ 0 → ∀ a, α1 r = .ptr a → Hv1 a ≠ none)) :
    Rel P { p := tidy q, names, wait, due } H1 Hv1 H1' e1 e1' F1 top1 W1 α1 :=
  ⟨(tidy_ok s1).1, tidy_nodeps q, hn.sub (by simp) fun _ h => h, hH, by simpa using hd, hw, ho⟩

theorem takeRef_ok {p q : St} {r k} (h : Sat P H F top W [] α e p) (hq : takeRef p r k = .ok q) :
    q.objs.length = p.objs.length ∧ r < p.objs.length ∧
    (∀ m, α r = .imm m → ∃ F', Sat P H F' top W [] α e q) ∧
    (∀ a, α r = .ptr a → ∃ c, H a = some c ∧ (c.count = 0 → ∃ F', Sat P H F' top W [] α e q) ∧
      (c.count ≠ 0 → ∃ F', Sat P (H.set a (some { c with count := c.count + k })) F' top W [] α e q)) := by
  simp only [takeRef] at hq
  obtain ⟨p1, h2, hq⟩ := bind_ok hq
  split at hq
  · rename_i hal
    split at hq
    · cases hq
    rename_i hnu
    cases hq
    obtain ⟨s0, f0, o0⟩ := noFlags_ok h
    obtain ⟨F1, s1, a1, m1, ho1⟩ := (close_ok (fuel p)).1 s0 h2
    obtain ⟨s2, m2⟩ := tidy_ok s1
    have hal := alive_sound hal
    have hno : ((tidy p1).get r).opened = false := by rw [tidy_get]; exact ho1
    obtain ⟨i1, i2, i3⟩ := inc_ok (n := k) s2 (tidy_nodeps _) ((f0.same m1).same m2) hal hno (by simpa using hnu)
    have hl : (tidy p1).objs.length = p.objs.length := by rw [m2.len, m1.len, o0]
    refine ⟨by simpa using hl, by have := hal.lt; omega, fun m hm => ⟨F1, i1 m hm⟩, fun a ha => ?_⟩
    obtain ⟨c, hc⟩ := s2.live hal ha
    exact ⟨c, hc, fun h0 => ⟨F1, i2 a c ha hc h0⟩, fun h0 => ⟨F1, (i3 a c ha hc h0).1⟩⟩
  · cases hq

/-! ## The new code alone -/

theorem Waits.count {wait a c c'} (k : Nat) (h : Waits α wait Hv H') (hc : Hv a = some c) (hc' : H' a = some c') :
    Waits α wait (Hv.set a (some { c with count := c.count + k })) (H'.set a (some { c' with count := c'.count + k })) := by
  obtain ⟨fs, h1, h2, h3⟩ := h.get hc
  rw [hc'] at h1; cases h1
  intro b
  by_cases e : b = a
  · subst e; exact .inr ⟨{ c with count := c.count + k }, fs, by simp, by simp, h2, h3⟩
  · rw [Heap.set_ne _ _ e, Heap.set_ne _ _ e]; exact h b

theorem newInc (hr : RelX P s H H' e e') {is v k js s1 js1} (h : newOnly s is (.inc v k :: js) = some (.ok (s1, js1))) :
    js1 = js ∧ (∀ m, e' v = .imm m → RelX P s1 H H' e e') ∧
    (∀ a, e' v = .ptr a → ∃ c, H' a = some c ∧ (c.count = 0 → RelX P s1 H H' e e') ∧
      (c.count ≠ 0 → RelX P s1 H (H'.set a (some { c with count := c.count + k })) e e')) := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  simp only [newOnly] at h
  split at h
  · rename_i r m hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    have hv : e' v = α r := named_ok hr.names hp.1.1
    simp only [Option.some.injEq] at h
    split at h
    · rename_i due ht
      obtain ⟨q, h1, h⟩ := bind_ok h
      obtain ⟨s2, h2, h⟩ := bind_ok h
      cases h
      obtain ⟨e1, ho⟩ := after_ok' h2
      subst e1
      obtain ⟨hl, hrl, t1, t2⟩ := takeRef_ok hr.sat h1
      have hn : Names α e e' q s.names := hr.names.sub (Nat.le_of_eq hl.symm) fun _ h => h
      have hd : ∀ Hv1 : Heap, (∀ a, Hv a ≠ none → Hv1 a ≠ none) → ∀ r' n, (r', n) ∈ due → r' < q.objs.length ∧
          (n ≠ 0 → ∀ a, α r' = .ptr a → Hv1 a ≠ none) := by
        intro Hv1 h3 r' n hm
        obtain ⟨m', h4, h5⟩ := mem_takeDue ht hm
        obtain ⟨h6, h7⟩ := hr.dueOk r' m' h4
        exact ⟨by omega, fun h8 a ha => h3 a (h7 (by omega) a ha)⟩
      have hdue : ∀ a, α r ≠ .ptr a → dueAt α s.due a = dueAt α due a := fun a ha => by simp [dueAt_take ht, ha]
      refine ⟨rfl, fun m' hm => ?_, fun a ha => ?_⟩
      · obtain ⟨F1, s3⟩ := t1 m' (by rw [← hv, hm])
        refine ⟨Hv, F1, top, W, α, Rel.next s3 hn ho hr.waits ?_ (hd Hv fun _ h => h)⟩
        rw [hr.due]
        exact raise_congr fun a _ => hdue a (by rw [← hv, hm]; simp)
      · have ha' : α r = .ptr a := by rw [← hv, ha]
        obtain ⟨c, hc, t3, t4⟩ := t2 a ha'
        obtain ⟨fs, hc', _, _⟩ := hr.waits.get hc
        refine ⟨_, hc', fun h0 => ?_, fun h0 => ?_⟩
        · obtain ⟨F1, s3⟩ := t3 h0
          refine ⟨Hv, F1, top, W, α, Rel.next s3 hn ho hr.waits ?_ (hd Hv fun _ h => h)⟩
          rw [hr.due]
          funext b
          by_cases e1 : b = a
          · subst e1; rw [raise_some hc, raise_some hc]; simp [show c.count = 0 from h0]
          · exact congrFun (raise_congr (H := Hv.set a none) (fun b' hb' => hdue b' (by
              rw [ha']; intro e2; cases e2; simp at hb')) |>.trans rfl) b |> fun h => by
                simpa [raise, Heap.set_ne _ _ e1] using h
        · obtain ⟨F1, s3⟩ := t4 h0
          refine ⟨_, F1, top, W, α, Rel.next s3 hn ho (hr.waits.count k hc hc') ?_ (hd _ fun b hb => ?_)⟩
          · rw [hr.due]
            funext b
            by_cases e1 : b = a
            · subst e1
              have h0 : c.count ≠ 0 := h0
              have h1 : c.count + k ≠ 0 := by omega
              have := dueAt_take (α := α) (a := b) ht
              simp only [ha', ite_true] at this
              rw [raise_some hc, raise_some (c := { c with count := c.count + k }) (by simp)]
              simp only [h0, h1, ite_false, this, Option.some.injEq, Cell.mk.injEq, and_true]
              omega
            · simp only [raise, Heap.set_ne _ _ e1, hdue b (by rw [ha']; intro e2; cases e2; exact e1 rfl)]
          · by_cases e1 : b = a
            · subst e1; simp
            · rw [Heap.set_ne _ _ e1]; exact hb
    · cases h
  · split at h
    · rename_i hu
      cases h
      refine ⟨rfl, fun _ _ => ⟨Hv, F, top, W, α, hr⟩, fun a ha => ?_⟩
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hu
      obtain ⟨⟨k', u⟩, hm, hu, hk⟩ := hu
      simp only at hu hk
      subst hu
      obtain ⟨h1, h2⟩ := hr.names k' u hm
      rw [ha] at h1
      cases k' with
      | obj r =>
        simp only [uncounted, Bool.or_eq_true] at hk
        have hrl := h2 r rfl
        rcases hk with hk | hk
        · obtain ⟨m, h3, _⟩ := (hr.sat.objs r hrl).imm hk
          rw [den, h3] at h1; cases h1
        · obtain ⟨c, h3, h4⟩ := (hr.sat.objs r hrl).pers hk a h1.symm
          obtain ⟨fs, hc', _, _⟩ := hr.waits.get h3
          exact ⟨_, hc', fun _ => ⟨Hv, F, top, W, α, hr⟩, fun h5 => absurd h4 h5⟩
      | num n => cases h1
      | old x => cases hk
    · cases h

theorem newSet (hr : RelX P s H H' e e') {is v i z js s1 js1} (h : newOnly s is (.set v i z :: js) = some (.ok (s1, js1))) :
    js1 = js ∧ ∃ a c, e' v = .ptr a ∧ H' a = some c ∧ c.count = 1 ∧ i < c.fields.length ∧
      RelX P s1 H (H'.set a (some { c with fields := c.fields.set i (e'.arg z) })) e e' := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  simp only [newOnly] at h
  split at h
  · rename_i r i' hf
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨e1, h1⟩, h2⟩ := hp
    subst e1
    cases h
    have hv : e' v = α r := named_ok hr.names h1
    have hop := hr.opened r i' hm
    obtain ⟨w, h4, h5⟩ := Option.any_eq_true _ _ |>.1 h2
    -- (a field of it is known, so it is an object)
    obtain ⟨a, c, x, ha, hc, h6, h7, _⟩ := (hr.sat.objs r (hr.sat.opened_lt hop)).slot
      (.base (by have := hr.sat.opened_own hop; simp [Obj.base, this])) i' w h4
    obtain ⟨c', hc', h3, _⟩ := hr.sat.opened_one hop ha
    rw [hc] at hc'; cases hc'
    have h8 : e'.arg z = x := argVal_ok hr.sat hr.names h5 h7
    obtain ⟨fs, h9, h10, h11⟩ := hr.waits.get hc
    have hi : i' < c.fields.length := by
      rcases Nat.lt_or_ge i' c.fields.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at h6; cases h6
    refine ⟨rfl, a, _, by rw [hv, ha], h9, h3, by simpa [h10] using hi, Hv, F, top, W, α, ?_⟩
    refine ⟨hr.sat, hr.quiet, hr.names, hr.due, hr.dueOk, ?_, fun r' j hm' => hr.opened r' j (List.mem_filter.1 hm').1⟩
    intro b
    by_cases e1 : b = a
    · subst e1
      refine .inr ⟨c, fs.set i' (e'.arg z), hc, by simp, by simp [h10], fun j => ?_⟩
      by_cases e2 : j = i'
      · subst e2; left; rw [h8, h6]; simp [h10, hi]
      · simp only [List.getElem?_set_ne (Ne.symm e2)]
        rcases h11 j with h12 | ⟨r', h12, h13⟩
        · exact .inl h12
        · exact .inr ⟨r', List.mem_filter.2 ⟨h12, by simp [e2]⟩, h13⟩
    · rw [Heap.set_ne _ _ e1]
      rcases hr.waits b with h12 | ⟨d, gs, h12, h13, h14, h15⟩
      · exact .inl h12
      · refine .inr ⟨d, gs, h12, h13, h14, fun j => ?_⟩
        rcases h15 j with h16 | ⟨r', h16, h17⟩
        · exact .inl h16
        · refine .inr ⟨r', List.mem_filter.2 ⟨h16, ?_⟩, h17⟩
          simp only [bne_iff_ne, ne_eq, Prod.mk.injEq, not_and]
          intro e2; subst e2; rw [ha] at h17; cases h17; exact absurd rfl e1
  · cases h

theorem newNum (hr : RelX P s H H' e e') {is v o k js s1 js1} (h : newOnly s is (.vdecl v o (.num k) :: js) = some (.ok (s1, js1))) :
    js1 = js ∧ RelX P s1 H H' e (upd e' v (.imm k)) := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  have key : RelX P (s.bindNew v (.num k)) H H' e (upd e' v (.imm k)) :=
    ⟨Hv, F, top, W, α, hr.sat, hr.quiet, hr.names.new rfl (fun _ h => by cases h), hr.due, hr.dueOk, hr.waits, hr.opened⟩
  simp only [newOnly] at h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, key⟩
  · cases h; exact ⟨rfl, key⟩

theorem newLet {is v o ex js r} (h : newOnly s is (.vdecl v o ex :: js) = some r) : ∃ k, ex = .num k := by
  cases ex <;> simp [newOnly] at h ⊢

/-! ## The old code alone -/

/-- A run of `c` that ends in `r` and enters at least `n` functions and join points. -/
def Old (P : Prog) (n : Nat) (c : Conf) (r : Out) : Prop := ∃ m, n ≤ m ∧ Run P m c r

/-- `is; t` leads to `is1; t1`. -/
def Leads (P : Prog) (g : Fn) (H : Heap) (e : Env) (is : List Instr) (t : Term) (H1 : Heap) (e1 : Env) (is1 : List Instr) (t1 : Term) : Prop :=
  ∀ n r, Old P n (.code g H1 e1 is1 t1) r → Old P n (.code g H e is t) r

theorem Leads.of {g : Fn} {is t H1 e1 is1 t1} (h : ∀ m r, Run P m (.code g H1 e1 is1 t1) r → ∃ m', m ≤ m' ∧ Run P m' (.code g H e is t) r) :
    Leads P g H e is t H1 e1 is1 t1 := by
  intro n r ⟨m, h1, h2⟩
  obtain ⟨m', h3, h4⟩ := h m r h2
  exact ⟨m', Nat.le_trans h1 h3, h4⟩

theorem counted_ok {p : St} {x o} (h : counted p x = .ok o) (hs : Sat P H F top W [] α e p) :
    (∀ r, o = some r → r < p.objs.length ∧ e x = α r ∧ uncounted p r = false) ∧
    (o = none → (∃ n, e x = .imm n) ∨ ∃ a c, e x = .ptr a ∧ H a = some c ∧ c.count = 0) := by
  unfold counted at h
  split at h
  · rename_i r hl
    obtain ⟨h1, h2⟩ := hs.env x _ hl
    split at h
    · rename_i hu
      cases h
      refine ⟨fun _ h => (by cases h), fun _ => ?_⟩
      simp only [uncounted, Bool.or_eq_true] at hu
      rcases hu with hu | hu
      · obtain ⟨n, h3, _⟩ := (hs.objs r h1).imm hu
        exact .inl ⟨n, by rw [h2, h3]⟩
      · cases ha : α r with
        | imm n => exact .inl ⟨n, by rw [h2, ha]⟩
        | ptr a => obtain ⟨c, h3, h4⟩ := (hs.objs r h1).pers hu a ha; exact .inr ⟨a, c, by rw [h2, ha], h3, h4⟩
    · rename_i hu
      cases h
      exact ⟨fun r' h => by cases h; exact ⟨h1, h2, by simpa using hu⟩, fun h => by cases h⟩
  · rename_i k hl
    cases h
    refine ⟨fun _ h => (by cases h), fun _ => .inl ?_⟩
    have := hs.env x _ hl
    cases k with
    | none => cases h : e x with | imm n => exact ⟨n, rfl⟩ | ptr a => rw [h] at this; cases this
    | some n => exact ⟨n, this⟩
  · rename_i r hl
    cases h
    refine ⟨fun _ h => (by cases h), fun _ => .inl ?_⟩
    obtain ⟨_, h1 | ⟨h1, _⟩⟩ := hs.env x _ hl
    · exact ⟨1, h1⟩
    · exact ⟨0, h1⟩
  · cases h

/-- No count of `r`'s is due. -/
theorem apart_ok (hr : Rel P s H Hv H' e e' F top W α) {r a} (hop : (s.p.get r).opened = true) (ha : α r = .ptr a)
    (h : s.apart r = true) : dueAt α s.due a = 0 := by
  refine dueAt_zero fun r' n hm ha' => ?_
  obtain ⟨c, hc, h1, _⟩ := hr.sat.opened_one hop ha
  simp only [Two.apart, List.all_eq_true] at h
  have := h _ hm
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  have hl := (hr.dueOk r' n hm).1
  rcases this with (h2 | h2) | ⟨h2, h3⟩
  · exact h2
  · simp only [uncounted, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · obtain ⟨m, h3, _⟩ := (hr.sat.objs r' hl).imm h2; rw [ha'] at h3; cases h3
    · obtain ⟨d, h3, h4⟩ := (hr.sat.objs r' hl).pers h2 a ha'
      rw [hc] at h3; cases h3; omega
  · exact absurd rfl (hr.sat.far hr.quiet hop ha (alive_sound h3) h2 ha').1

theorem noDue_ok (hr : Rel P s H Hv H' e e' F top W α) (h : s.noDue = true) : H = Hv ∧
    Rel P { s with due := [] } H Hv H' e e' F top W α := by
  have key : H = Hv := by
    rw [hr.due]
    refine raise_zero fun a c hc h0 => dueAt_zero fun r n hm ha => ?_
    simp only [Two.noDue, List.all_eq_true] at h
    have := h _ hm
    simp only [Bool.or_eq_true, beq_iff_eq, uncounted] at this
    have hl := (hr.dueOk r n hm).1
    rcases this with h2 | h2 | h2
    · exact h2
    · obtain ⟨m, h3, _⟩ := (hr.sat.objs r hl).imm h2; rw [ha] at h3; cases h3
    · obtain ⟨d, h3, h4⟩ := (hr.sat.objs r hl).pers h2 a ha
      rw [hc] at h3; cases h3; exact absurd h4 h0
  refine ⟨key, hr.sat, hr.quiet, hr.names, ?_, fun _ _ h => (by cases h), hr.waits, hr.opened⟩
  rw [key]; exact (raise_zero fun _ _ _ _ => rfl).symm

theorem drop_imm {H : Heap} {m} : ∀ k, Drop H (List.replicate k (.imm m)) (some H)
  | 0 => .nil H
  | k + 1 => .imm (drop_imm k)

theorem drop_pers {H : Heap} {a c} (hc : H a = some c) (h0 : c.count = 0) : ∀ k, Drop H (List.replicate k (.ptr a)) (some H)
  | 0 => .nil H
  | k + 1 => .pers hc h0 (drop_pers hc h0 k)

theorem drop_many {a} : ∀ {k} {H : Heap} {c n}, H a = some c → c.count = n + 1 + k →
    Drop H (List.replicate k (.ptr a)) (some (H.set a (some { c with count := n + 1 })))
  | 0, H, c, n, hc, h => by
    have : (some { c with count := n + 1 } : Option Cell) = some c := by cases c; simp_all
    rw [this, Heap.set_self hc]; exact .nil H
  | k + 1, H, c, n, hc, h => by
    refine .dec hc (k := n + k) (by omega) ?_
    have := drop_many (k := k) (H := H.set a (some { c with count := n + k + 1 })) (c := { c with count := n + k + 1 }) (n := n)
      (Heap.set_same ..) (by show n + k + 1 = n + 1 + k; omega)
    have e : (H.set a (some { c with count := n + k + 1 })).set a (some { c with count := n + 1 }) =
        H.set a (some { c with count := n + 1 }) := by
      funext b; by_cases e : b = a <;> simp [Heap.set, e]
    rw [e] at this; exact this

/-- `n` references more or fewer of `r` are due. -/
theorem due_heap {r k due due'} (hd : ∀ a, dueAt α due' a = dueAt α due a + (if α r = .ptr a then k else 0)) :
    (∀ m, α r = .imm m → raise (dueAt α due') Hv = raise (dueAt α due) Hv) ∧
    (∀ a c, α r = .ptr a → Hv a = some c →
      (c.count = 0 → raise (dueAt α due') Hv = raise (dueAt α due) Hv) ∧
      (c.count ≠ 0 → raise (dueAt α due') Hv =
        (raise (dueAt α due) Hv).set a (some { c with count := c.count + dueAt α due a + k }))) := by
  refine ⟨fun m hm => raise_congr fun a _ => by simp [hd, hm], fun a c ha hc => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · funext b
    by_cases e1 : b = a
    · subst e1; rw [raise_some hc, raise_some hc]; simp [h0]
    · have : dueAt α due' b = dueAt α due b := by
        rw [hd, ha]; simp; intro e2; exact absurd e2.symm e1
      simp only [raise, this]
  · funext b
    by_cases e1 : b = a
    · subst e1
      rw [raise_some hc, Heap.set_same]
      simp only [h0, ite_false, hd, ha, ite_true, Option.some.injEq, Cell.mk.injEq, and_true]; omega
    · have : dueAt α due' b = dueAt α due b := by
        rw [hd, ha]; simp; intro e2; exact absurd e2.symm e1
      rw [Heap.set_ne _ _ e1]; simp only [raise, this]

/-- A `let` of the old code whose value it has already. -/
theorem old_known (hr : Rel P s H Hv H' e e' F top W α) {c : Both} (hsig : ∀ f σ, findSig f c.sigs = some σ → P.sig f = σ) {g : Fn} {x o ex q s1 v is t}
    (h1 : step c.sigs findSig s.p (.vdecl x o ex) = .ok q) (h2 : s.after q = .ok s1)
    (hx : Eval P Hv e ex (.ok Hv v)) (hx' : Eval P H e ex (.ok H v)) (ho : isPtr v = true → o = true) :
    RelX P (s1.bindOld x) H H' (upd e x v) e' ∧ Leads P g H e (.vdecl x o ex :: is) t H (upd e x v) is t := by
  obtain ⟨e1, ho1⟩ := after_ok' h2
  subst e1
  simp only [step] at h1
  obtain ⟨⟨q1, w⟩, h3, h1⟩ := bind_ok h1
  cases h1
  obtain ⟨F1, top1, α1, L, s1, _, hw, hg⟩ := (eval_ok (tidy_ok hr.sat).1 (tidy_nodeps _) hsig h3 hx).2 _ _ rfl ho
  have hg : Grows α s.p α1 q1 := ⟨by simpa using hg.1, fun r hr => hg.2 r (by simpa using hr)⟩
  refine ⟨⟨Hv, F1, top1, ⟨fun a => W.rest a + L a, W.priv⟩, α1, ?_⟩, .of fun m r hrun => ⟨m, Nat.le_refl _, .bind hx' ho hrun⟩⟩
  have hdue : dueAt α1 s.due = dueAt α s.due := dueAt_congr fun r n hm => hg.2 r (hr.dueOk r n hm).1
  refine Rel.next (q := q1.bind x w) (bind_env s1 hw) ?_ ho1 (hr.waits.mono fun r i a hm ha => ⟨r, hm, ?_⟩) ?_ fun r n hm => ?_
  · exact (hr.names.grows (q := q1.bind x w) ⟨hg.1, hg.2⟩).old
  · rw [hg.2 r (hr.sat.opened_lt (hr.opened r i hm))]; exact ha
  · rw [hdue]; exact hr.due
  · obtain ⟨h4, h5⟩ := hr.dueOk r n hm
    refine ⟨Nat.lt_of_lt_of_le h4 hg.1, fun h6 a ha => h5 h6 a ?_⟩
    rw [← hg.2 r h4]; exact ha

theorem bindAll_not {ps : List Param} : ∀ {vs e} {x}, (∀ p, p ∈ ps → p.x ≠ x) → bindAll e ps vs x = e x := by
  induction ps with
  | nil => intro vs e x _; cases vs <;> rfl
  | cons p ps ih =>
    intro vs e x h
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [bindAll]
      rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
      exact upd_ne _ _ fun e => h p (List.mem_cons_self ..) e.symm

theorem bindAll_mem {ps : List Param} : ∀ {vs e} {p : Param} {v}, (ps.map (·.x)).Nodup → (p, v) ∈ ps.zip vs → bindAll e ps vs p.x = v := by
  induction ps with
  | nil => intro vs e p v _ h; simp at h
  | cons q ps ih =>
    intro vs e p v hn h
    cases vs with
    | nil => simp at h
    | cons u vs =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      simp only [bindAll]
      rcases h with ⟨h1, h2⟩ | h
      · subst h1; subst h2
        rw [bindAll_not fun q hq => hn.1 q hq]; simp
      · exact ih hn.2 h

theorem bindParams_len {ps : List Param} : ∀ {ws p}, (bindParams p ps ws).objs = p.objs := by
  induction ps with
  | nil => intro ws p; cases ws <;> rfl
  | cons q ps ih => intro ws p; cases ws with | nil => rfl | cons w ws => simp only [bindParams]; rw [ih]; rfl

theorem kindOf_ok (hs : Sat P H F top W [] α e s.p) {w v k isRef} (hv : VRel H α s.p.objs.length w v)
    (h : kindOf s.p w = some (k, isRef)) : tagOf H v = some (k, isRef) := by
  unfold kindOf at h
  split at h
  · cases h; rw [show v = .imm _ from hv]; rfl
  · rename_i r
    split at h
    · rename_i hal
      have hal := alive_sound hal
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨k', h1, h2, h3⟩ := h
      subst h2
      rw [hv.2]
      cases hi : (s.p.get r).immediate with
      | true =>
        obtain ⟨m, h4, h5⟩ := (hs.objs r hv.1).imm hi
        rw [h4]; simp only [tagOf, h5 _ h1]; simp [← h3, hi]
      | false =>
        obtain ⟨a, c, h4, h5, h6⟩ := (hs.objs r hv.1).tag hal hi _ h1
        rw [h4]; simp only [tagOf, h5, Option.map_some, h6]; simp [← h3, hi]
    · cases h
  · cases h

theorem tagOf_raise {d v} : tagOf (raise d Hv) v = tagOf Hv v := by
  cases v with
  | imm n => rfl
  | ptr a => simp only [tagOf, raise, Option.map_map]; rfl

theorem alternative_ok {k r as b} (h : alternative k r as = some b) :
    pick k.1 as = some (.ctor k r b) ∨ pick k.1 as = some (.default b) := by
  unfold alternative at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2; cases h; simp only [Bool.and_eq_true, beq_iff_eq] at h2; rw [h1, h2.1, h2.2]; exact .inl rfl
    · cases h
  · rename_i h1; cases h; exact .inr h1
  · cases h

end
end Own
