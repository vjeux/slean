import Own.With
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

/-! ## Numbers with a name -/

/-- A number with a name of its own. -/
theorem push_number {p : St} (h : Sat P H F top W [] α e p) {v} (hv : isPtr v = false) :
    Sat P H F top W [] (upd α p.objs.length v) e (p.push { immediate := true }) := by
  have hv' : ∀ a, v ≠ .ptr a := fun a e => by rw [e] at hv; cases hv
  refine push_zero h rfl (fun a _ e => absurd e (hv' a)) (fun a _ _ _ _ => hv' a) ⟨fun _ => ?_, by simp, by simp, by simp, by simp, by simp,
    fun _ i w hw => by simp [lookup] at hw, by simp, by simp, by simp⟩
  cases v with
  | imm n => exact ⟨n, by simp, by simp⟩
  | ptr a => cases hv

theorem nameIt_ok {p : St} (h : Sat P H F top W [] α e p) (x) : ∃ α', Sat P H F top W [] α' e (nameIt p x) ∧
    Grows α p α' (nameIt p x) ∧ ∀ r, r < p.objs.length → (nameIt p x).get r = p.get r := by
  unfold nameIt
  split
  · rename_i hc
    simp only [beq_iff_eq] at hc
    have hv : isPtr (e x) = false := h.env x _ hc
    have h1 := push_number h hv
    refine ⟨_, rebind h1 (x := x) (w := .ref p.objs.length) ⟨by simp, by simp⟩, ⟨by simp, fun r hr => upd_ne _ _ (by omega)⟩, fun r hr => ?_⟩
    simp [St.get_push, Nat.ne_of_lt hr]
  · exact ⟨α, h, .refl .., fun _ _ => rfl⟩

/-- More is known of what the function holds, of objects it knew; it may know of more. -/
theorem Rel.knows {q : St} {α'} (hr : Rel P s H Hv H' e e' F top W α) (h : Sat P Hv F top W [] α' e q) (hg : Grows α s.p α' q)
    (hq : ∀ r, r < s.p.objs.length → (q.get r).opened = (s.p.get r).opened) (hd : NoDeps q) :
    Rel P { s with p := q } H Hv H' e e' F top W α' := by
  refine ⟨h, hd, hr.names.grows hg, ?_, fun r n hm => ?_, hr.waits.mono fun r i a hm ha => ⟨r, hm, ?_⟩, fun r i hm => ?_⟩
  · rw [hr.due]; exact congrFun (congrArg raise (dueAt_congr fun r n hm => (hg.2 r (hr.dueOk r n hm).1).symm)) Hv
  · obtain ⟨h1, h2⟩ := hr.dueOk r n hm
    exact ⟨Nat.lt_of_lt_of_le h1 hg.1, fun h3 a ha => h2 h3 a (by rw [← hg.2 r h1]; exact ha)⟩
  · rw [hg.2 r (hr.sat.opened_lt (hr.opened r i hm))]; exact ha
  · have := hr.opened r i hm
    rw [hq r (hr.sat.opened_lt this)]; exact this

theorem nameOld_ok (hr : RelX P s H H' e e') (y) : RelX P (s.nameOld y) H H' e e' := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  obtain ⟨α', h1, h2, h3⟩ := nameIt_ok hr.sat y
  refine ⟨Hv, F, top, W, α', hr.knows h1 h2 (fun r hr => by rw [h3 r hr]) ?_⟩
  unfold nameIt; split
  · intro r hop t hm
    simp only [St.get_bind, St.get_push] at hop hm
    split at hm
    · cases hm
    · split at hop
      · cases hop
      · exact hr.quiet r hop t hm
  · exact hr.quiet

theorem nameOld_number {y} (h : isNumber s.p y = true) : isNumber (s.nameOld y).p y = true := by
  unfold Two.nameOld nameIt; simp only; split
  · have h1 : ((s.p.push { immediate := true }).get s.p.objs.length).immediate = true := by simp [St.get_push]
    simp only [isNumber, St.bind, lookup, ite_true]; exact h1
  · exact h

/-! ## What the new code's variables hold -/

theorem isNumber_ok {p : St} {x} (hs : Sat P H F top W [] α e p) (h : isNumber p x = true) : ∃ n, e x = .imm n := by
  unfold isNumber at h
  split at h
  · rename_i r hl
    obtain ⟨h2, h3⟩ := hs.env x _ hl
    obtain ⟨n, h4, _⟩ := (hs.objs r h2).imm h
    exact ⟨n, by rw [h3, h4]⟩
  · rename_i k hl
    have := hs.env x _ hl
    cases k with
    | none => cases h2 : e x with | imm n => exact ⟨n, rfl⟩ | ptr a => rw [h2] at this; cases this
    | some n => exact ⟨n, this⟩
  · rename_i r hl
    obtain ⟨_, h2 | ⟨h2, _⟩⟩ := hs.env x _ hl
    · exact ⟨1, h2⟩
    · exact ⟨0, h2⟩
  · cases h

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

theorem numberNow_ok (hr : Rel P s H Hv H' e e' F top W α) {u} (h : numberNow s u = true) : ∃ n, e' u = .imm n := by
  simp only [numberNow, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨k, v⟩, hm, hv, hk⟩ := h
  simp only at hv hk; subst hv
  obtain ⟨h1, h2⟩ := hr.names k v hm
  rw [h1]
  cases k with
  | num n => exact ⟨n, rfl⟩
  | old x => exact isNumber_ok hr.sat hk
  | obj r => obtain ⟨m, h3, _⟩ := (hr.sat.objs r (h2 r rfl)).imm hk; exact ⟨m, h3⟩

theorem uncountedNow_ok (hr : Rel P s H Hv H' e e' F top W α) {u} (h : uncountedNow s u = true) :
    ∀ a, e' u = .ptr a → ∃ c, H' a = some c ∧ c.count = 0 := by
  simp only [uncountedNow, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨k, v⟩, hm, hv, hk⟩ := h
  simp only at hv hk; subst hv
  obtain ⟨h1, h2⟩ := hr.names k v hm
  intro a ha
  rw [h1] at ha
  cases k with
  | num n => cases ha
  | old x => obtain ⟨n, hn⟩ := isNumber_ok hr.sat hk; rw [show den α e (.old x) = e x from rfl, hn] at ha; cases ha
  | obj r =>
    simp only [uncounted, Bool.or_eq_true] at hk
    rcases hk with hk | hk
    · obtain ⟨m, h3, _⟩ := (hr.sat.objs r (h2 r rfl)).imm hk
      rw [show den α e (.obj r) = α r from rfl, h3] at ha; cases ha
    · obtain ⟨c, h3, h4⟩ := (hr.sat.objs r (h2 r rfl)).pers hk a ha
      obtain ⟨fs, hc, _⟩ := hr.waits.get h3
      exact ⟨_, hc, h4⟩

theorem aloneNow_ok (hr : Rel P s H Hv H' e e' F top W α) {u} (h : aloneNow s u = true) :
    ∃ a c, e' u = .ptr a ∧ H' a = some c ∧ c.count = 1 := by
  simp only [aloneNow, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨k, v⟩, hm, hv, hk⟩ := h
  simp only at hv hk; subst hv
  cases k with
  | num n => cases hk
  | old x => cases hk
  | obj r =>
    simp only [Bool.and_eq_true] at hk
    obtain ⟨a, ha⟩ := isObject_ok hr.sat (.base (by have := hr.sat.opened_own hk.1; simp [Obj.base, this])) hk.2
    obtain ⟨c, hc, h1, _⟩ := hr.sat.opened_one hk.1 ha
    obtain ⟨fs, hc', _⟩ := hr.waits.get hc
    exact ⟨a, _, (hr.names (.obj r) _ hm).1.trans ha, hc', h1⟩

theorem fieldNow_ok (hr : Rel P s H Hv H' e e' F top W α) {u i w} (h : fieldNow s u i = some w) :
    ∃ a c v, e' u = .ptr a ∧ H' a = some c ∧ c.fields[i]? = some v ∧ VRel Hv α s.p.objs.length w v := by
  obtain ⟨⟨k, u'⟩, hm, h1⟩ := List.exists_of_findSome?_eq_some h
  replace h := h1
  simp only at h
  split at h
  · rename_i hu
    simp only [beq_iff_eq] at hu; subst hu
    split at h
    · rename_i r
      split at h
      · cases h
      · rename_i hc
        simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
        obtain ⟨h1, h2⟩ := hr.names _ _ hm
        have hal := alive_sound hc.2
        obtain ⟨a, c, v, ha, hd, h7, h8, _⟩ := (hr.sat.objs r (h2 r rfl)).slot hal i w h
        obtain ⟨fs, hc', _, h9⟩ := hr.waits.get hd
        refine ⟨a, _, v, h1.trans ha, hc', ?_, h8⟩
        rcases h9 i with h9 | ⟨r', h9, h10⟩
        · exact h9.trans h7
        · -- (what waits is a store into an object that is the function's alone, so it's this one)
          have hop := hr.opened r' i h9
          by_cases e1 : r = r'
          · subst e1; exact absurd h9 hc.1
          · exact absurd rfl (hr.sat.far hr.quiet hop h10 hal e1 ha).1
    · cases h
  · cases h

theorem kindNow_ok (hr : Rel P s H Hv H' e e' F top W α) {u k} (h : kindNow s u = some k) : tagOf H' (e' u) = some k := by
  obtain ⟨⟨k', u'⟩, hm, h1⟩ := List.exists_of_findSome?_eq_some h
  replace h := h1
  simp only at h
  split at h
  · rename_i hu
    simp only [beq_iff_eq] at hu; subst hu
    obtain ⟨h1, h2⟩ := hr.names _ _ hm
    rw [h1, tagOf_waits hr.waits]
    obtain ⟨k, p⟩ := k
    cases k' with
    | num n => cases h; rfl
    | obj r => exact kindOf_ok (w := .ref r) hr.sat ⟨h2 r rfl, rfl⟩ h
    | old x =>
      obtain ⟨w, h3, h4⟩ := Option.bind_eq_some_iff.1 h
      exact kindOf_ok hr.sat (hr.sat.env x w h3) h4
  · cases h

/-- Releasing what nothing counts. -/
theorem drop_uncounted {H : Heap} {v r} (h : ∀ a, v = .ptr a → ∃ c, H a = some c ∧ c.count = 0) :
    ∀ {k}, Drop H (List.replicate k v) r → r = some H
  | 0, hd => by cases hd; rfl
  | k + 1, hd => by
    rw [List.replicate_succ] at hd
    cases hd with
    | imm hd => exact drop_uncounted h hd
    | dead hn => obtain ⟨c, hc, _⟩ := h _ rfl; rw [hn] at hc; cases hc
    | pers hc _ hd => exact drop_uncounted h hd
    | dec hc h1 _ => obtain ⟨c, hc', h0⟩ := h _ rfl; rw [hc] at hc'; cases hc'; omega
    | free hc h1 _ => obtain ⟨c, hc', h0⟩ := h _ rfl; rw [hc] at hc'; cases hc'; omega

/-! ## The new code alone -/

theorem Waits.count {wait a c c'} (k : Nat) (h : Waits α wait Hv H') (hc : Hv a = some c) (hc' : H' a = some c') :
    Waits α wait (Hv.set a (some { c with count := c.count + k })) (H'.set a (some { c' with count := c'.count + k })) := by
  obtain ⟨fs, h1, h2, h3⟩ := h.get hc
  rw [hc'] at h1; cases h1
  intro b
  by_cases e : b = a
  · subst e; exact .inr ⟨{ c with count := c.count + k }, fs, by simp, by simp, h2, h3⟩
  · rw [Heap.set_ne _ _ e, Heap.set_ne _ _ e]; exact h b

theorem newInc (hr : RelX P s H H' e e') {c : Both} {is t v k js u s1 js1 u1} (h : newOnly c s is t (.inc v k :: js) u = some (.ok (s1, js1, u1))) :
    (js1 = js ∧ u1 = u) ∧ (∀ m, e' v = .imm m → RelX P s1 H H' e e') ∧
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
      refine ⟨⟨rfl, rfl⟩, fun m' hm => ?_, fun a ha => ?_⟩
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
      refine ⟨⟨rfl, rfl⟩, fun _ _ => ⟨Hv, F, top, W, α, hr⟩, fun a ha => ?_⟩
      obtain ⟨c, hc, h0⟩ := uncountedNow_ok hr hu a ha
      exact ⟨c, hc, fun _ => ⟨Hv, F, top, W, α, hr⟩, fun h1 => absurd h0 h1⟩
    · cases h

theorem newSet (hr : RelX P s H H' e e') {c : Both} {is t v i z js u s1 js1 u1} (h : newOnly c s is t (.set v i z :: js) u = some (.ok (s1, js1, u1))) :
    (js1 = js ∧ u1 = u) ∧ ∃ a c, e' v = .ptr a ∧ H' a = some c ∧ c.count = 1 ∧ i < c.fields.length ∧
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
    refine ⟨⟨rfl, rfl⟩, a, _, by rw [hv, ha], h9, h3, by simpa [h10] using hi, Hv, F, top, W, α, ?_⟩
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

/-- A store of what is there already leaves the new code's heap as it was. -/
theorem stored_ok (hr : RelX P s H H' e e') {js js1} (h : stored s js = some js1) : ∃ v i z, js = .set v i z :: js1 ∧
    ∃ a c, e' v = .ptr a ∧ H' a = some c ∧ c.count = 1 ∧ i < c.fields.length ∧
      RelX P s H (H'.set a (some { c with fields := c.fields.set i (e'.arg z) })) e e' := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  unfold stored at h
  split at h
  · rename_i v i z js0
    split at h
    · rename_i hs
      cases h
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists] at hs
      obtain ⟨k, u, hm, e1, hs⟩ := hs
      subst e1
      split at hs
      · rename_i r
        simp only [Bool.and_eq_true] at hs
        obtain ⟨hop, hs⟩ := hs
        obtain ⟨w, h4, h5⟩ := Option.any_eq_true _ _ |>.1 hs
        obtain ⟨hv, hl⟩ := hr.names _ _ hm
        obtain ⟨a, c, x, ha, hc, h6, h7, _⟩ := (hr.sat.objs r (hl r rfl)).slot
          (.base (by have := hr.sat.opened_own hop; simp [Obj.base, this])) i w h4
        obtain ⟨c', hc', h3, _⟩ := hr.sat.opened_one hop ha
        rw [hc] at hc'; cases hc'
        have h8 : e'.arg z = x := argVal_ok hr.sat hr.names h5 h7
        obtain ⟨fs, h9, h10, h11⟩ := hr.waits.get hc
        have hi : i < c.fields.length := by
          rcases Nat.lt_or_ge i c.fields.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at h6; cases h6
        refine ⟨_, i, z, rfl, a, _, hv.trans ha, h9, h3, by simpa [h10] using hi, Hv, F, top, W, α, hr.sat, hr.quiet, hr.names, hr.due, hr.dueOk, ?_, hr.opened⟩
        intro b
        by_cases e1 : b = a
        · subst e1
          refine .inr ⟨c, fs.set i (e'.arg z), hc, by simp, by simp [h10], fun j => ?_⟩
          by_cases e2 : j = i
          · subst e2; left; rw [h8, h6]; simp [h10, hi]
          · simp only [List.getElem?_set_ne (Ne.symm e2)]; exact h11 j
        · rw [Heap.set_ne _ _ e1]; exact hr.waits b
      · cases hs
    · cases h
  · cases h

theorem bindNew_ok (hr : RelX P s H H' e e') {v k w} (h : ∀ {Hv F top W α}, Rel P s H Hv H' e e' F top W α → den α e k = w ∧ ∀ r, k = .obj r → r < s.p.objs.length) :
    RelX P (s.bindNew v k) H H' e (upd e' v w) := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  obtain ⟨h1, h2⟩ := h hr
  exact ⟨Hv, F, top, W, α, hr.sat, hr.quiet, hr.names.new h1 h2, hr.due, hr.dueOk, hr.waits, hr.opened⟩

/-- The new code jumps. -/
theorem newJump (hr : RelX P s H H' e e') {c : Both} {is t l zs s1 js1 u1}
    (h : newOnly c s is t [] (.jmp l zs) = some (.ok (s1, js1, u1))) :
    ∃ b, c.news.find? (·.j == l) = some b ∧ b.params.length = zs.length ∧ js1 = b.body.is ∧ u1 = b.body.tm ∧
      RelX P s1 H H' e (bindAll e' b.params (zs.map e'.arg)) := by
  simp only [newOnly] at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    split at h
    · rename_i b hb
      split at h
      · cases h
      · rename_i hl
        split at h
        · cases h
        · rename_i hn
          cases h
          obtain ⟨Hv, F, top, W, α, hr⟩ := hr
          exact ⟨b, hb, (Classical.not_not.1 hl).symm, rfl, rfl, Hv, F, top, W, α, hr.sat, hr.quiet,
            hr.names.given (Classical.not_not.1 hn), hr.due, hr.dueOk, hr.waits, hr.opened⟩
    · cases h

/-- **A step the new code takes alone** leads to a state that `s1` tells of; it may be a jump. -/
theorem newOnly_ok {Q : Prog} {C : CallsDo} {new : Fn} (hr : RelX P s H H' e e') {c : Both} (hc : c.news = blocksB new.body) {is t js u s1 js1 u1 r N}
    (h : newOnly c s is t js u = some (.ok (s1, js1, u1))) (hrun : Code Q C new N H' e' js u r) :
    (r = .more ∧ N = 0) ∨ ∃ N1 H1' e1', N1 ≤ N ∧ N ≤ N1 + 1 ∧ RelX P s1 H H1' e e1' ∧ Code Q C new N1 H1' e1' js1 u1 r := by
  have on : ∀ {H1' e1' s1 js1 u1}, RelX P s1 H H1' e e1' → Code Q C new N H1' e1' js1 u1 r →
      (r = .more ∧ N = 0) ∨ ∃ N1 H1' e1', N1 ≤ N ∧ N ≤ N1 + 1 ∧ RelX P s1 H H1' e e1' ∧ Code Q C new N1 H1' e1' js1 u1 r :=
    fun h1 h2 => .inr ⟨_, _, _, Nat.le_refl _, Nat.le_succ _, h1, h2⟩
  cases js with
  | nil =>
    cases u with
    | ret a => simp [newOnly] at h
    | unreachable => simp [newOnly] at h
    | jmp l zs =>
      obtain ⟨b, hb, hl, rfl, rfl, h1⟩ := newJump hr h
      rw [hc] at hb
      cases hrun with
      | stop => exact .inl ⟨rfl, rfl⟩
      | lost h2 => exact absurd hl (h2 b hb)
      | jmp hb' _ hrun => rw [hb] at hb'; cases hb'; exact .inr ⟨_, _, _, Nat.le_succ _, Nat.le_refl _, h1, hrun⟩
    | case v as =>
      simp only [newOnly] at h
      split at h
      · cases h
      · split at h
        · rename_i k p hk
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b, h1, h⟩ := h
          cases h
          have ht : tagOf H' (e' v) = some (k, p) := by obtain ⟨Hv, F, top, W, α, hr⟩ := hr; exact kindNow_ok hr hk
          have h2 := alternative_ok h1
          cases hrun with
          | stop => exact .inl ⟨rfl, rfl⟩
          | caseBad hv hn => rw [hv] at ht; simp [tagOf, hn] at ht
          | caseCtor ht' hp hrun =>
            rw [ht] at ht'; cases ht'
            rcases h2 with h2 | h2 <;> rw [hp] at h2 <;> cases h2
            exact on hr hrun
          | caseDefault ht' hp hrun =>
            rw [ht] at ht'; cases ht'
            rcases h2 with h2 | h2 <;> rw [hp] at h2 <;> cases h2
            exact on hr hrun
          | caseNone ht' hp =>
            rw [ht] at ht'; cases ht'
            rcases h2 with h2 | h2 <;> rw [hp] at h2 <;> cases h2
          | caseKind ht' hp hne =>
            rw [ht] at ht'; cases ht'
            rcases h2 with h2 | h2 <;> rw [hp] at h2 <;> cases h2
            exact absurd rfl hne
        · cases h
  | cons j js =>
    cases j with
    | jdecl l ps b =>
      simp only [newOnly] at h; cases h
      cases hrun with
      | stop => exact .inl ⟨rfl, rfl⟩
      | jdecl hrun => exact on hr hrun
    | inc v k =>
      obtain ⟨⟨e1, e2⟩, h1, h2⟩ := newInc hr h
      subst e1; subst e2
      cases hrun with
      | stop => exact .inl ⟨rfl, rfl⟩
      | incImm hv hrun => exact on (h1 _ hv) hrun
      | incPers hv hc h0 hrun =>
        obtain ⟨c, hc', h3, _⟩ := h2 _ hv
        rw [hc] at hc'; cases hc'; exact on (h3 h0) hrun
      | inc hv hc h0 hrun =>
        obtain ⟨c, hc', _, h3⟩ := h2 _ hv
        rw [hc] at hc'; cases hc'; exact on (h3 h0) hrun
      | incBad hv hc =>
        obtain ⟨c, hc', _⟩ := h2 _ hv
        rw [hc] at hc'; cases hc'
    | dec v k =>
      simp only [newOnly] at h
      split at h
      · rename_i hu
        cases h
        have h1 : ∀ a, e' v = .ptr a → ∃ c, H' a = some c ∧ c.count = 0 := by
          obtain ⟨Hv, F, top, W, α, hr⟩ := hr; exact uncountedNow_ok hr hu
        cases hrun with
        | stop => exact .inl ⟨rfl, rfl⟩
        | dec hd hrun => cases drop_uncounted h1 hd; exact on hr hrun
        | decBad hd => cases drop_uncounted h1 hd
      · cases h
    | set v i z =>
      obtain ⟨⟨e1, e2⟩, a, c, hv, hc, h1, hi, h2⟩ := newSet hr h
      subst e1; subst e2
      cases hrun with
      | stop => exact .inl ⟨rfl, rfl⟩
      | set hv' hc' _ _ hrun => rw [hv] at hv'; cases hv'; rw [hc] at hc'; cases hc'; exact on h2 hrun
      | setBad hv' hc' => rw [hv] at hv'; cases hv'; exact absurd h1 (hc' c hc)
      | setConfused h3 => have := h3 a c hv hc; omega
    | setTag => simp [newOnly] at h
    | sset => simp [newOnly] at h
    | del => simp [newOnly] at h
    | vdecl v o ex =>
      -- (it gives `w`, and leaves the heap as it is)
      have go : ∀ {w s1}, (∀ r', Eval Q H' e' ex r' → r' = .ok H' w) → (isPtr w = true → o = true) → RelX P s1 H H' e (upd e' v w) →
          (∀ f ys, ex ≠ .call f ys) → (∀ f ys, ex ≠ .ap f ys) →
          (r = .more ∧ N = 0) ∨ ∃ N1 H1' e1', N1 ≤ N ∧ N ≤ N1 + 1 ∧ RelX P s1 H H1' e e1' ∧ Code Q C new N1 H1' e1' js u r := by
        intro w s1 h1 h2 h3 h4 h5
        cases hrun with
        | stop => exact .inl ⟨rfl, rfl⟩
        | bad hx => cases h1 _ hx
        | confused hx => cases h1 _ hx
        | bind hx _ hrun => cases h1 _ hx; exact on h3 hrun
        | mistyped hx hv => cases h1 _ hx; exact absurd (h2 hv) (by simp)
        | callBad | callConfused | callMore | call | callMistyped => exact absurd rfl (h4 _ _)
        | apply | applyDangling | applyMistyped => exact absurd rfl (h5 _ _)
      have num : ∀ k, RelX P (s.bindNew v (.num k)) H H' e (upd e' v (.imm k)) := fun k =>
        bindNew_ok hr fun _ => ⟨rfl, fun _ h => by cases h⟩
      cases ex with
      | num k =>
        have : js1 = js ∧ u1 = u ∧ s1 = s.bindNew v (.num k) := by
          simp only [newOnly] at h
          split at h
          · split at h
            · cases h
            · cases h; exact ⟨rfl, rfl, rfl⟩
          · cases h; exact ⟨rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, rfl⟩ := this
        exact go (fun r' hx => by cases hx; rfl) (by simp [isPtr]) (num k) (by simp) (by simp)
      | isShared w =>
        simp only [newOnly] at h
        split at h
        · rename_i ha
          cases h
          obtain ⟨a, c, h1, h2, h3⟩ : ∃ a c, e' w = .ptr a ∧ H' a = some c ∧ c.count = 1 := by
            obtain ⟨Hv, F, top, W, α, hr⟩ := hr; exact aloneNow_ok hr ha
          refine go (fun r' hx => ?_) (by simp [isPtr]) (num 0) (by simp) (by simp)
          cases hx with
          | isShared hv hc => rw [h1] at hv; cases hv; rw [h2] at hc; cases hc; simp [h3]
          | isSharedDead hv hc => rw [h1] at hv; cases hv; rw [h2] at hc; cases hc
          | isSharedImm hv => rw [h1] at hv; cases hv
        · cases h
      | proj i w =>
        simp only [newOnly] at h
        split at h
        · cases h
        · have fld : ∀ {f}, fieldNow s w i = some f → ∃ x, (∀ r', Eval Q H' e' (.proj i w) r' → r' = .ok H' x) ∧
              ∀ {k}, (∀ {Hv F top W α}, Rel P s H Hv H' e e' F top W α → VRel Hv α s.p.objs.length f x → den α e k = x ∧ ∀ r, k = .obj r → r < s.p.objs.length) →
                RelX P (s.bindNew v k) H H' e (upd e' v x) := by
            intro f hf
            obtain ⟨Hv, F, top, W, α, hr⟩ := hr
            obtain ⟨a, c, x, h1, h2, h3, h4⟩ := fieldNow_ok hr hf
            refine ⟨x, fun r' hx => ?_, fun {k} hk => ?_⟩
            · cases hx with
              | proj hv hc hi => rw [h1] at hv; cases hv; rw [h2] at hc; cases hc; rw [h3] at hi; cases hi; rfl
              | projDead hv hc => rw [h1] at hv; cases hv; rw [h2] at hc; cases hc
              | projNone hv hc hi => rw [h1] at hv; cases hv; rw [h2] at hc; cases hc; rw [h3] at hi; cases hi
              | projImm hv => rw [h1] at hv; cases hv
            · obtain ⟨k1, k2⟩ := hk hr h4
              exact ⟨Hv, F, top, W, α, hr.sat, hr.quiet, hr.names.new k1 k2, hr.due, hr.dueOk, hr.waits, hr.opened⟩
          split at h
          · rename_i a hf
            split at h
            · rename_i ho
              cases h
              obtain ⟨x, h1, h2⟩ := fld hf
              exact go h1 (fun _ => ho) (h2 fun _ hv => ⟨hv.2.symm, fun r h => by cases h; exact hv.1⟩) (by simp) (by simp)
            · cases h
          · rename_i n hf
            cases h
            obtain ⟨x, h1, h2⟩ := fld hf
            have hx : x = .imm n := by
              obtain ⟨Hv, F, top, W, α, hr⟩ := hr
              obtain ⟨a, c, y, k1, k2, k3, k4⟩ := fieldNow_ok hr hf
              have := h1 _ (.proj k1 k2 k3); cases this; exact k4
            exact go h1 (by rw [hx]; simp [isPtr]) (h2 fun _ hv => ⟨hv.symm, fun r h => by cases h⟩) (by simp) (by simp)
          · cases h
      | small w =>
        simp only [newOnly] at h
        split at h
        · rename_i hn
          cases h
          obtain ⟨Hv, F, top, W, α, hr⟩ := hr
          obtain ⟨n, hn⟩ := numberNow_ok hr hn
          refine go (w := e' w) (fun r' hx => ?_) (by rw [hn]; simp [isPtr])
            ⟨Hv, F, top, W, α, hr.sat, hr.quiet, hr.names.renameNew, hr.due, hr.dueOk, hr.waits, hr.opened⟩ (by simp) (by simp)
          cases hx with
          | small hv => rw [hv]
          | smallPtr hv => rw [hn] at hv; cases hv
        · cases h
      | scalar k w =>
        cases k with
        | succ k => simp [newOnly] at h
        | zero =>
          simp only [newOnly] at h
          split at h
          · rename_i hn
            cases h
            obtain ⟨Hv, F, top, W, α, hr⟩ := hr
            obtain ⟨n, hn⟩ := numberNow_ok hr hn
            refine go (w := e' w) (fun r' hx => ?_) (by rw [hn]; simp [isPtr])
              ⟨Hv, F, top, W, α, hr.sat, hr.quiet, hr.names.renameNew, hr.due, hr.dueOk, hr.waits, hr.opened⟩ (by simp) (by simp)
            cases hx with
            | scalar hv => rw [hn] at hv; cases hv
            | scalarImm hv => rw [hv]
            | scalarDead hv => rw [hn] at hv; cases hv
          · cases h
      | ctor | reuse | frame | elem | const | interp | call | pap | ap | leaf | boxed | unbox => simp [newOnly] at h

/-! ## The old code alone -/

/-- How many steps the new code may take for one of the old: it may jump where the old code doesn't, but no further than the check
goes in one function. -/
def many : Nat := reach + 1

/-- A run of `c` that ends in `r`, and is long enough for one of the new code in `n` steps, `k` of which it may take alone. -/
def Old (P : Prog) (k n : Nat) (c : Conf) (r : Out) : Prop := ∃ m, n ≤ many * m + k ∧ Run P m c r

theorem old_succ {n m k : Nat} (h : n ≤ many * m + k) : n + 1 ≤ many * (m + 1) + k := by
  unfold many reach at *; omega
theorem old_add {a b m m' k : Nat} (h : a ≤ many * m + 0) (h' : b ≤ many * m' + k) : a + b ≤ many * (m + m') + k := by
  unfold many reach at *; omega
theorem old_mono {n m m' k : Nat} (h : n ≤ many * m + k) (hm : m ≤ m') : n ≤ many * m' + k := by
  unfold many reach at *; omega
/-- A function entered, or a copy of its loop: from there the check goes as far again. -/
theorem old_enter {n m k : Nat} (h : n ≤ many * m + k) (hk : k ≤ reach) : n + 1 ≤ many * (m + 1) + 0 := by
  unfold many reach at *; omega
theorem Old.more {P k k' n c r} (h : Old P k n c r) (hk : k ≤ k') : Old P k' n c r := by
  obtain ⟨m, h1, h2⟩ := h; exact ⟨m, by omega, h2⟩

/-- `is; t` leads to `is1; t1`. -/
def Leads (P : Prog) (g : Fn) (H : Heap) (e : Env) (is : List Instr) (t : Term) (H1 : Heap) (e1 : Env) (is1 : List Instr) (t1 : Term) : Prop :=
  ∀ k n r, Old P k n (.code g H1 e1 is1 t1) r → Old P k n (.code g H e is t) r

theorem Leads.of {g : Fn} {is t H1 e1 is1 t1} (h : ∀ m r, Run P m (.code g H1 e1 is1 t1) r → ∃ m', m ≤ m' ∧ Run P m' (.code g H e is t) r) :
    Leads P g H e is t H1 e1 is1 t1 := by
  intro k n r ⟨m, h1, h2⟩
  obtain ⟨m', h3, h4⟩ := h m r h2
  exact ⟨m', old_mono h1 h3, h4⟩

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

theorem bindParams_len {ps : List Param} : ∀ {ws p}, (bindParams p ps ws).objs = p.objs := by
  induction ps with
  | nil => intro ws p; cases ws <;> rfl
  | cons q ps ih => intro ws p; cases ws with | nil => rfl | cons w ws => simp only [bindParams]; rw [ih]; rfl

end
end Own
