import Own.OldAlone

/-! # One `let` of both -/

namespace Own

section
variable {P Q : Prog} {H Hv H' : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {e e' : Env} {s : Two}

/-- What an expression that is no call does to both heaps: nothing, or one new object. -/
def Made (Hv Hv1 H' H1' : Heap) : Prop :=
  (Hv1 = Hv ∧ H1' = H') ∨ ∃ a c, Hv a = none ∧ c.count = 1 ∧ Hv1 = Hv.set a (some c) ∧ H1' = H'.set a (some c)

theorem Made.live {Hv Hv1 H' H1' : Heap} (h : Made Hv Hv1 H' H1') {a} (ha : Hv a ≠ none) : Hv1 a ≠ none := by
  rcases h with ⟨h, _⟩ | ⟨b, c, h1, _, h2, _⟩
  · rw [h]; exact ha
  · rw [h2]
    by_cases e1 : a = b
    · subst e1; simp
    · rw [Heap.set_ne _ _ e1]; exact ha

theorem Made.waits {Hv Hv1 H' H1' : Heap} {wait} (h : Made Hv Hv1 H' H1') (hw : Waits α wait Hv H') : Waits α wait Hv1 H1' := by
  rcases h with ⟨h1, h2⟩ | ⟨b, c, _, _, h1, h2⟩
  · rw [h1, h2]; exact hw
  · rw [h1, h2]; exact hw.set _

theorem eval_same (hw : SameWorld P Q) (hr : Rel P s H Hv H' e e' F top W α) {c : Both} {ex ex' r'}
    (h : sameExpr c s ex ex' = true) (hcall : ∀ f ys, ex ≠ .call f ys)
    (hel : ∀ x i a, ex = .elem x i → e x = .ptr a → ∀ r j, (r, j) ∈ s.wait → α r ≠ .ptr a)
    (hpr : ∀ i x a, ex = .proj i x → e x = .ptr a → ∀ r, (r, i) ∈ s.wait → α r ≠ .ptr a)
    (hx : Eval Q H' e' ex' r') :
    (r' = .bad → Eval P Hv e ex .bad) ∧ (r' = .confused → Eval P H e ex .confused) ∧
    ∀ H1' v, r' = .ok H1' v → ∃ Hv1, Made Hv Hv1 H' H1' ∧ Eval P Hv e ex (.ok Hv1 v) ∧
      Eval P H e ex (.ok (raise (dueAt α s.due) Hv1) v) := by
  have hH := hr.due
  have hz : ∀ a, Hv a = none → dueAt α s.due a = 0 := fun a ha => dueAt_zero fun r n hm hra => by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact h0
    · exact absurd ha ((hr.dueOk r n hm).2 (by omega) a hra)
  have hnone : ∀ {a}, H' a = none → Hv a = none ∧ H a = none := fun {a} ha => by
    have := hr.waits.dead.2 ha; exact ⟨this, by rw [hH]; exact raise_none.2 this⟩
  have hsome : ∀ {a c'}, H' a = some c' → ∃ c, Hv a = some c ∧ H a = some { c with count := if c.count = 0 then 0 else c.count + dueAt α s.due a } ∧
      c' = { c with fields := c'.fields } ∧ c'.fields.length = c.fields.length ∧
      ∀ i : Nat, c'.fields[i]? = c.fields[i]? ∨ ∃ r, (r, i) ∈ s.wait ∧ α r = .ptr a := fun {a c'} hc => by
    obtain ⟨c, h1, h2, h3, h4⟩ := hr.waits.get' hc
    exact ⟨c, h1, by rw [hH]; exact raise_some h1, h2, h3, h4⟩
  have same : ∀ {v}, Eval P Hv e ex (.ok Hv v) → Eval P H e ex (.ok H v) → ∀ H1' v', Out.ok H' v = .ok H1' v' →
      ∃ Hv1, Made Hv Hv1 H' H1' ∧ Eval P Hv e ex (.ok Hv1 v') ∧ Eval P H e ex (.ok (raise (dueAt α s.due) Hv1) v') := by
    intro v h1 h2 H1' v' he
    cases he
    exact ⟨Hv, .inl ⟨rfl, rfl⟩, h1, by rw [← hH]; exact h2⟩
  have new : ∀ {a : Nat} {d : Cell}, H' a = none → d.count = 1 →
      (∀ H0 : Heap, H0 a = none → Eval P H0 e ex (.ok (H0.set a (some d)) (.ptr a))) → ∀ H1' v', Out.ok (H'.set a (some d)) (.ptr a) = .ok H1' v' →
      ∃ Hv1, Made Hv Hv1 H' H1' ∧ Eval P Hv e ex (.ok Hv1 v') ∧ Eval P H e ex (.ok (raise (dueAt α s.due) Hv1) v') := by
    intro a d ha h1 h2 H1' v' he
    cases he
    obtain ⟨h3, h4⟩ := hnone ha
    refine ⟨_, .inr ⟨a, d, h3, h1, rfl, rfl⟩, h2 Hv h3, ?_⟩
    rw [raise_set (.inl (hz a h3)), ← hH]; exact h2 H h4
  have it : ∀ {x u}, s.isIt x u = true → e' u = e x := fun h => isIt_ok hr.sat hr.names h
  have args : ∀ {ys zs}, s.argsAre ys zs = true → zs.map e'.arg = ys.map e.arg := fun h => argsAre_ok hr.sat hr.names h
  cases ex with
  | call f ys => exact absurd rfl (hcall f ys)
  | reuse x k ys => simp [sameExpr] at h
  | ap f ys => simp [sameExpr] at h
  | ctor k r ys =>
    cases ex' <;> simp only [sameExpr, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    cases hx with
    | imm => exact ⟨(by simp), (by simp), same .imm .imm⟩
    | ctor ha => rw [args h]; exact ⟨(by simp), (by simp), new ha rfl fun H0 h0 => .ctor h0⟩
  | proj i x =>
    cases ex' <;> simp only [sameExpr, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨⟨rfl, h⟩, _⟩ := h
    have hu := it h
    cases hx with
    | @proj _ _ a c' v hx hc hv =>
      rw [hu] at hx
      obtain ⟨c, h1, h2, _, _, h3⟩ := hsome hc
      have h4 : c.fields[i]? = some v := by
        rcases h3 i with h3 | ⟨r, h3, h5⟩
        · rw [← h3]; exact hv
        · exact absurd h5 (hpr i x a rfl hx r h3)
      exact ⟨(by simp), (by simp), same (.proj hx h1 h4) (.proj hx h2 h4)⟩
    | projDead hx hc => rw [hu] at hx; exact ⟨fun _ => .projDead hx (hnone hc).1, (by simp), (by simp)⟩
    | @projNone _ _ a c' hx hc hv =>
      rw [hu] at hx
      obtain ⟨c, h1, h2, _, h4, h3⟩ := hsome hc
      have h5 : c.fields[i]? = none := by
        rw [List.getElem?_eq_none_iff] at hv ⊢; omega
      exact ⟨(by simp), fun _ => .projNone hx h2 h5, (by simp)⟩
    | projImm hx => rw [hu] at hx; exact ⟨(by simp), fun _ => .projImm hx, (by simp)⟩
  | elem x i =>
    cases ex' <;> simp only [sameExpr, Bool.and_eq_true, Bool.false_eq_true] at h
    have hu := it h.1
    have hi := argIs_ok hr.sat hr.names h.2
    -- the array is as it was: no store into it waits
    have cell : ∀ {a c'}, e x = .ptr a → H' a = some c' → Hv a = some c' ∧
        H a = some { c' with count := if c'.count = 0 then 0 else c'.count + dueAt α s.due a } := fun {a c'} hx hc => by
      have h1 := hr.waits.same (hel x i a rfl hx)
      rw [hc] at h1
      exact ⟨h1.symm, by rw [hH]; exact raise_some h1.symm⟩
    cases hx with
    | elem hx hc hn hv =>
      rw [hu] at hx; rw [hi] at hn
      obtain ⟨h1, h2⟩ := cell hx hc
      exact ⟨(by simp), (by simp), same (.elem hx h1 hn hv) (.elem hx h2 hn hv)⟩
    | elemDead hx hc => rw [hu] at hx; exact ⟨fun _ => .elemDead hx (hnone hc).1, (by simp), (by simp)⟩
    | elemNone hx hc hn hv =>
      rw [hu] at hx; rw [hi] at hn
      exact ⟨(by simp), fun _ => .elemNone hx (cell hx hc).2 hn hv, (by simp)⟩
    | elemBig hx hc hn =>
      rw [hu] at hx; rw [hi] at hn
      exact ⟨(by simp), fun _ => .elemBig hx (cell hx hc).2 hn, (by simp)⟩
    | elemImm hx => rw [hu] at hx; exact ⟨(by simp), fun _ => .elemImm hx, (by simp)⟩
  | scalar k x =>
    cases ex' <;> simp only [sameExpr, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    have hu := it h
    cases hx with
    | @scalar _ _ a c' hx hc =>
      rw [hu] at hx
      obtain ⟨c, h1, h2, h3, _⟩ := hsome hc
      have h4 : c'.nums = c.nums := by rw [h3]
      rw [h4]
      exact ⟨(by simp), (by simp), same (.scalar hx h1)
        (.scalar (c := { c with count := if c.count = 0 then 0 else c.count + dueAt α s.due a }) hx h2)⟩
    | scalarImm hx => rw [hu] at hx; exact ⟨(by simp), (by simp), same (.scalarImm hx) (.scalarImm hx)⟩
    | scalarNone hx => rw [hu] at hx; exact ⟨(by simp), fun _ => .scalarNone hx, (by simp)⟩
    | scalarDead hx hc => rw [hu] at hx; exact ⟨fun _ => .scalarDead hx (hnone hc).1, (by simp), (by simp)⟩
  | const f =>
    cases ex' <;> simp only [sameExpr, beq_iff_eq, Bool.false_eq_true] at h
    subst h
    cases hx
    have : Q.const f = P.const f := by rw [hw]
    rw [this]; exact ⟨(by simp), (by simp), same .const .const⟩
  | pap f ys =>
    cases ex' <;> simp only [sameExpr, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    cases hx with
    | pap ha =>
      have : Q.lit f = P.lit f := by rw [hw]
      rw [args h, this]; exact ⟨(by simp), (by simp), new ha rfl fun H0 h0 => .pap h0⟩
    | papOnce =>
      have : Q.const ("closure " ++ f) = P.const ("closure " ++ f) := by rw [hw]
      have hys : ys = [] := by have := args h; simpa using this.symm
      subst hys
      rw [this]; exact ⟨(by simp), (by simp), same .papOnce .papOnce⟩
  | leaf a =>
    cases ex' <;> simp only [sameExpr, beq_iff_eq, Bool.false_eq_true] at h
    subst h
    cases hx with
    | @leaf _ _ t ha =>
      have : Q.lit a = P.lit a := by rw [hw]
      rw [this]; exact ⟨(by simp), (by simp), new ha rfl fun H0 h0 => .leaf (t := t) h0⟩
    | leafOnce =>
      have : Q.const ("literal " ++ a) = P.const ("literal " ++ a) := by rw [hw]
      rw [this]; exact ⟨(by simp), (by simp), same .leafOnce .leafOnce⟩
  | boxed x =>
    cases ex' <;> simp only [sameExpr, Bool.false_eq_true] at h
    have hu := it h
    cases hx with
    | boxed hx ha => rw [hu] at hx; exact ⟨(by simp), (by simp), new ha rfl fun H0 h0 => .boxed hx h0⟩
    | boxedPtr hx => rw [hu] at hx; exact ⟨(by simp), fun _ => .boxedPtr hx, (by simp)⟩
  | num n =>
    cases ex' <;> simp only [sameExpr, beq_iff_eq, Bool.false_eq_true] at h
    subst h
    cases hx; exact ⟨(by simp), (by simp), same .num .num⟩
  | small x =>
    cases ex' <;> simp only [sameExpr, Bool.false_eq_true] at h
    have hu := it h
    cases hx with
    | small hx => rw [hu] at hx; exact ⟨(by simp), (by simp), same (.small hx) (.small hx)⟩
    | smallPtr hx => rw [hu] at hx; exact ⟨(by simp), fun _ => .smallPtr hx, (by simp)⟩
  | isShared x =>
    cases ex' <;> simp only [sameExpr, Bool.and_eq_true, Bool.false_eq_true] at h
    have hu := it h.1
    have hHv := (noDue_ok hr h.2).1
    cases hx with
    | @isShared _ a c' hx hc =>
      rw [hu] at hx
      obtain ⟨c, h1, _, h3, _⟩ := hsome hc
      have h4 : c'.count = c.count := by rw [h3]
      rw [h4]
      exact ⟨(by simp), (by simp), same (.isShared hx h1) (.isShared hx (by rw [hHv]; exact h1))⟩
    | isSharedDead hx hc => rw [hu] at hx; exact ⟨fun _ => .isSharedDead hx (hnone hc).1, (by simp), (by simp)⟩
    | isSharedImm hx => rw [hu] at hx; exact ⟨(by simp), fun _ => .isSharedImm hx, (by simp)⟩

/-! ## The state after it -/

/-- A number with a name of its own: nothing counts it. -/
theorem push_number {p : St} (h : Sat P H F top W [] α e p) {v} (hv : isPtr v = false) :
    Sat P H F top W [] (upd α p.objs.length v) e (p.push { own := 1, outer := true }) := by
  have hv' : ∀ a, v ≠ .ptr a := fun a e => by rw [e] at hv; cases hv
  refine (push_ok (gv' := []) h (v := v) (o := { own := 1, outer := true }) (h.inv.congr fun a => by simp [hv' a]) (fun _ _ h => h)
    (fun _ _ => rfl) (fun a c h1 h2 => by rw [h1] at h2; cases h2) (fun a ha => ?_) ?_).1
  · obtain ⟨h1, _⟩ := h.priv a ha; exact ⟨by simp, hv' a, h1⟩
  · refine ⟨by simp, by simp, fun _ a ha => ?_, by simp, by simp, by simp, fun _ i w hw => by simp [lookup] at hw⟩
    simp at ha; exact absurd ha (hv' a)

theorem nameNumber_ok {p : St} (h : Sat P H F top W [] α e p) (x) : ∃ α', Sat P H F top W [] α' e (nameNumber p x) ∧
    Grows α p α' (nameNumber p x) ∧ ∀ r, r < p.objs.length → (nameNumber p x).get r = p.get r := by
  unfold nameNumber
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hv : isPtr (e x) = false := h.env x _ hc.2
    have h1 := push_number h hv
    refine ⟨_, rebind h1 (x := x) (w := .ref p.objs.length) ⟨by simp, by simp⟩, ⟨by simp, fun r hr => upd_ne _ _ (by omega)⟩, fun r hr => ?_⟩
    simp [St.get_push, Nat.ne_of_lt hr]
  · exact ⟨α, h, .refl .., fun _ _ => rfl⟩

theorem clear_argsAre {ys zs} : ({ s with due := [] } : Two).argsAre ys zs = s.argsAre ys zs := by
  induction ys generalizing zs with
  | nil => cases zs <;> rfl
  | cons y ys ih => cases zs with | nil => rfl | cons z zs => simp only [Two.argsAre, ih]; rfl

theorem clear_sameExpr {c : Both} {ex ex'} (h : sameExpr c s ex ex' = true) : sameExpr c { s with due := [] } ex ex' = true := by
  cases ex <;> cases ex' <;> simp only [sameExpr, clear_argsAre, Bool.and_eq_true] at h ⊢ <;>
    first
    | exact h
    | exact ⟨h.1, rfl⟩
    | (cases h; done)
    | simp_all

theorem settled_ok (hr : Rel P s H Hv H' e e' F top W α) : Rel P s.settled H Hv H' e e' F top W α := by
  unfold Two.settled; split
  · rename_i h; exact (noDue_ok hr h).2
  · exact hr

theorem settled_expr {c : Both} {ex ex'} (h : sameExpr c s ex ex' = true) : sameExpr c s.settled ex ex' = true := by
  unfold Two.settled; split
  · exact clear_sameExpr h
  · exact h

theorem settled_apart (hr : Rel P s H Hv H' e e' F top W α) {r a} (hop : (s.p.get r).opened = true) (ha : α r = .ptr a)
    (h : s.settled.apart r = true) : dueAt α s.settled.due a = 0 := by
  have hr' := settled_ok hr
  have hp : s.settled.p = s.p := by unfold Two.settled; split <;> rfl
  exact apart_ok hr' (by rw [hp]; exact hop) ha h

@[simp] theorem settled_p : s.settled.p = s.p := by unfold Two.settled; split <;> rfl
@[simp] theorem settled_names : s.settled.names = s.names := by unfold Two.settled; split <;> rfl
@[simp] theorem settled_wait : s.settled.wait = s.wait := by unfold Two.settled; split <;> rfl

/-- After a `let` of both that gave `v`: the state the check goes on with tells of both runs. -/
theorem let_next (hr : Rel P s H Hv H' e e' F top W α) {q s1 s2 : _} {x u w v} {Hv1 H1' F1 top1 W1 α1}
    (h1 : Sat P Hv1 F1 top1 W1 [] α1 (upd e x v) q) (hg : Grows α s.p α1 q)
    (h2 : s.settled.after (nameNumber q x) = .ok s1) (hw : lookup x (nameNumber q x).env = some w)
    (h3 : s2 = s1.bindBoth x w u) (hwt : Waits α s.wait Hv1 H1')
    (hlive : ∀ r n a, (r, n) ∈ s.settled.due → n ≠ 0 → α r = .ptr a → Hv1 a ≠ none) :
    RelX P s2 (raise (dueAt α s.settled.due) Hv1) H1' (upd e x v) (upd e' u v) := by
  obtain ⟨e1, ho⟩ := after_ok' h2
  obtain ⟨α2, t1, g1, _⟩ := nameNumber_ok h1 x
  have hg2 := hg.trans g1
  have hr2 := settled_ok hr
  have hwv := t1.env x w hw
  simp only [upd_same] at hwv
  subst h3; subst e1
  refine ⟨Hv1, F1, top1, W1, α2, ?_⟩
  refine Rel.next (q := nameNumber q x) (due := s.settled.due) (wait := s.settled.wait) t1 ?_ ho ?_ ?_ fun r n hm => ?_
  · refine Names.new ?_ ?_ ?_
    · rw [settled_names]; exact (hr.names.grows hg2).old
    · cases w with
      | imm k => cases k with | none => simp [den] | some n => exact hwv.symm
      | ref r => exact hwv.2.symm
      | flag r => simp [den]
      | gone => simp [den]
    · intro r hk
      cases w with
      | imm k => cases k <;> cases hk
      | ref r' => cases hk; exact hwv.1
      | flag r' => cases hk
      | gone => cases hk
  · rw [settled_wait]
    exact hwt.mono fun r i a hm ha => ⟨r, hm, by rw [hg2.2 r (hr.sat.opened_lt (hr.opened r i hm))]; exact ha⟩
  · rw [dueAt_congr fun r n hm => ?_]
    have := (hr2.dueOk r n hm).1
    rw [settled_p] at this; exact (hg2.2 r this).symm
  · obtain ⟨h4, h5⟩ := hr2.dueOk r n hm
    rw [settled_p] at h4
    exact ⟨Nat.lt_of_lt_of_le h4 hg2.1, fun h6 a ha => hlive r n a hm h6 (by rw [← hg2.2 r h4]; exact ha)⟩

theorem sameStep_let {c : Both} {x o ex u o' ex' s2} (h : sameStep c s (.vdecl x o ex) (.vdecl u o' ex') = .ok s2) :
    ∃ q w s1, sameExpr c s ex ex' = true ∧ o = o' ∧ step c.sigs findSig s.p (.vdecl x o ex) = .ok q ∧
      lookup x (nameNumber q x).env = some w ∧ s.settled.after (nameNumber q x) = .ok s1 ∧ s2 = s1.bindBoth x w u := by
  simp only [sameStep] at h
  split at h
  · cases h
  · rename_i hs
    simp only [sameInstr, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨q, h1, h⟩ := bind_ok h
    split at h
    · rename_i w hw
      obtain ⟨s1, h2, h⟩ := bind_ok h
      cases h
      rw [settled_p] at h1
      exact ⟨q, w, s1, hs.2, hs.1.2, h1, hw, h2, rfl⟩
    · cases h

/-- What an array's element is read of, no store into waits. -/
theorem elem_apart (hr : Rel P s H Hv H' e e' F top W α) {c : Both} {x o y i0 q s1}
    (h1 : step c.sigs findSig s.p (.vdecl x o (.elem y i0)) = .ok q) (h2 : s.settled.after (nameNumber q x) = .ok s1)
    {a} (ha : e y = .ptr a) : ∀ r i, (r, i) ∈ s.wait → α r ≠ .ptr a := by
  intro r i hm hra
  obtain ⟨_, ho⟩ := after_ok' h2
  have hop := ho r i (by simpa using hm)
  simp only [tidy_get] at hop
  have hrl := hr.sat.opened_lt (hr.opened r i hm)
  simp only [step] at h1
  obtain ⟨⟨q1, w⟩, h3, h1⟩ := bind_ok h1
  cases h1
  simp only [expr] at h3
  obtain ⟨w0, h4, h3⟩ := bind_ok h3
  have st := (tidy_ok hr.sat).1
  have hw0 := var_ok st h4
  rw [ha] at hw0
  split at h3
  · rename_i r0
    obtain ⟨p1, h5, h3⟩ := bind_ok h3
    obtain ⟨F1, t1, _, m1, hno⟩ := (close_ok _).1 st h5
    obtain ⟨t2, m2⟩ := tidy_ok t1
    split at h3
    · cases h3
    · rename_i hal
      have hal := alive_sound (by simpa using hal)
      have hlen : (tidy p1).objs.length = s.p.objs.length := by rw [m2.len, m1.len]; simp
      have hno : ((tidy p1).get r0).opened = false := by rw [tidy_get]; exact hno
      -- `r` is still opened there
      have hget : ∀ q2, (q2 = tidy p1 ∨ ∃ o', q2 = (tidy p1).push o') → ((nameNumber (q2.bind x w) x).get r).opened = true →
          ((tidy p1).get r).opened = true := by
        intro q2 h6 h7
        have h8 : (nameNumber (q2.bind x w) x).get r = q2.get r := by
          have hl2 : r < q2.objs.length := by
            rcases h6 with h6 | ⟨o', h6⟩
            · rw [h6]; omega
            · rw [h6, St.len_push]; omega
          unfold nameNumber; split
          · simp [St.get_push, Nat.ne_of_lt hl2]
          · simp
        rw [h8] at h7
        rcases h6 with h6 | ⟨o', h6⟩
        · rw [← h6]; exact h7
        · rw [h6, St.get_push] at h7
          rw [if_neg (by omega)] at h7; exact h7
      have hopr : ((tidy p1).get r).opened = true := by
        split at h3
        · cases h3; exact hget _ (.inl rfl) hop
        · split at h3
          · cases h3; exact hget _ (.inr ⟨_, rfl⟩) hop
          · split at h3
            · cases h3; exact hget _ (.inr ⟨_, rfl⟩) hop
            · cases h3; exact hget _ (.inr ⟨_, rfl⟩) hop
      have hne : r0 ≠ r := fun e => by rw [e, hopr] at hno; cases hno
      exact (t2.far (tidy_nodeps _) hopr hra hal hne hw0.2.symm).1 rfl
  · cases h3

/-- Nor into the field that is read. -/
theorem proj_apart (hr : Rel P s H Hv H' e e' F top W α) {c : Both} {x o i y u' q}
    (h0 : sameExpr c s (.proj i y) (.proj i u') = true)
    (h1 : step c.sigs findSig s.p (.vdecl x o (.proj i y)) = .ok q) {a} (ha : e y = .ptr a) :
    ∀ r, (r, i) ∈ s.wait → α r ≠ .ptr a := by
  intro r hm hra
  simp only [sameExpr, Bool.and_eq_true, beq_iff_eq] at h0
  have h0 := h0.2
  simp only [step] at h1
  obtain ⟨⟨q1, w⟩, h3, _⟩ := bind_ok h1
  simp only [expr] at h3
  obtain ⟨w0, h4, h3⟩ := bind_ok h3
  have st := (tidy_ok hr.sat).1
  have hw0 := var_ok st h4
  rw [ha] at hw0
  split at h3
  · rename_i r0
    split at h3
    · cases h3
    · split at h3
      · cases h3
      · rename_i hal
        have hal := alive_sound (by simpa using hal)
        have hl : lookup y s.p.env = some (.ref r0) := by
          simp only [St.var, tidy_env] at h4
          split at h4
          · cases h4
          · rename_i h5; cases h4; exact h5
          · cases h4
        rw [hl] at h0
        have hne : r0 ≠ r := fun e => by subst e; simp [hm] at h0
        have hopr : ((tidy s.p).get r).opened = true := by rw [tidy_get]; exact hr.opened r i hm
        exact (st.far (tidy_nodeps _) hopr hra hal hne hw0.2.symm).1 rfl
  · cases h3

/-- One `let` of both that is no call. -/
theorem sameLet (hw : SameWorld P Q) (hr : RelX P s H H' e e') {c : Both} {x o ex u o' ex' s2 r'}
    (h : sameStep c s (.vdecl x o ex) (.vdecl u o' ex') = .ok s2) (hcall : ∀ f ys, ex ≠ .call f ys) (hx : Eval Q H' e' ex' r') :
    o = o' ∧ r' ≠ .bad ∧ (r' = .confused → Eval P H e ex .confused) ∧
    ∀ H1' v, r' = .ok H1' v → ∃ H1, Eval P H e ex (.ok H1 v) ∧
      ((isPtr v = true → o = true) → RelX P s2 H1 H1' (upd e x v) (upd e' u v)) := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  obtain ⟨q, w, s1, h1, h2, h3, h4, h5, h6⟩ := sameStep_let h
  have hr2 := settled_ok hr
  obtain ⟨k1, k2, k3⟩ := eval_same hw hr2 (settled_expr h1) hcall
    (fun y i a he ha => by subst he; rw [settled_wait]; exact elem_apart hr h3 h5 ha)
    (fun i y a he ha => by
      subst he
      cases ex' <;> simp only [sameExpr, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h1
      obtain ⟨⟨h7, h8⟩, h9⟩ := h1
      subst h7
      rw [settled_wait]
      exact proj_apart hr (u' := _) (by simp only [sameExpr, Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨trivial, h8⟩, h9⟩) h3 ha) hx
  have h3' := h3
  simp only [step] at h3
  obtain ⟨⟨q1, w1⟩, h7, h3⟩ := bind_ok h3
  cases h3
  have ev := fun {r} hr' => eval_ok (tidy_ok hr.sat).1 (tidy_nodeps _) h7 (r := r) hr'
  refine ⟨h2, fun he => (ev (k1 he)).1 rfl, k2, fun H1' v he => ?_⟩
  obtain ⟨Hv1, m, e1, e2⟩ := k3 H1' v he
  refine ⟨_, e2, fun ho => ?_⟩
  obtain ⟨F1, top1, α1, t1, _, hw1, hg⟩ := (ev e1).2 _ _ rfl ho
  have hg : Grows α s.p α1 (q1.bind x w1) := ⟨by simpa using hg.1, fun r hr => hg.2 r (by simpa using hr)⟩
  exact let_next hr (bind_env t1 hw1) hg h5 h4 h6 (m.waits hr.waits) fun r n a hm h8 ha =>
    m.live ((hr2.dueOk r n hm).2 h8 a ha)

end
end Own
