import Own.Loop
import Own.Sound

/-! # What the state of the loop's check says of two runs -/

namespace Own

/-- A program with functions changed. -/
def SameWorld (P Q : Prog) : Prop := Q.toWorld = P.toWorld

/-! ## Heaps -/

/-- `H` with the references `d` more. -/
def raise (d : Nat → Nat) (H : Heap) : Heap := fun a =>
  (H a).map fun c => { c with count := if c.count = 0 then 0 else c.count + d a }

/-- The references to `a` that are due. -/
def dueAt (α : Nat → V) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (s, n) :: l, a => (if α s = .ptr a then n else 0) + dueAt α l a

/-- `H'` is `H` but for fields that wait to be written. -/
def Waits (α : Nat → V) (wait : List (Nat × Nat)) (H H' : Heap) : Prop :=
  ∀ a, (H a = none ∧ H' a = none) ∨ ∃ c fs, H a = some c ∧ H' a = some { c with fields := fs } ∧
    fs.length = c.fields.length ∧ ∀ i : Nat, fs[i]? = c.fields[i]? ∨ ∃ r, (r, i) ∈ wait ∧ α r = .ptr a

theorem raise_some {d H a c} (h : H a = some c) :
    raise d H a = some { c with count := if c.count = 0 then 0 else c.count + d a } := by simp [raise, h]
theorem raise_none {d H a} : raise d H a = none ↔ H a = none := by simp [raise]

theorem raise_zero {d H} (h : ∀ a c, H a = some c → c.count ≠ 0 → d a = 0) : raise d H = H := by
  funext a
  cases hc : H a with
  | none => simp [raise, hc]
  | some c =>
    simp only [raise, hc, Option.map_some]
    by_cases h0 : c.count = 0
    · simp only [h0, ite_true]; cases c; simp_all
    · simp only [h0, ite_false, h a c hc h0]; rfl

theorem raise_congr {d d' H} (h : ∀ a, H a ≠ none → d a = d' a) : raise d H = raise d' H := by
  funext a
  cases hc : H a with
  | none => simp [raise, hc]
  | some c => simp only [raise, hc, Option.map_some, h a (by rw [hc]; simp)]

theorem raise_set {d H a c} (h : d a = 0 ∨ c.count = 0) : raise d (H.set a (some c)) = (raise d H).set a (some c) := by
  funext b
  by_cases e : b = a
  · subst e
    simp only [raise, Heap.set_same, Option.map_some, Option.some.injEq]
    by_cases h0 : c.count = 0
    · simp only [h0, ite_true]; cases c; simp_all
    · simp only [h0, ite_false]; rcases h with h | h
      · rw [h]; rfl
      · exact absurd h h0
  · simp [raise, Heap.set_ne _ _ e]

theorem raise_set_none {d H a} : raise d (H.set a none) = (raise d H).set a none := by
  funext b
  by_cases e : b = a
  · subst e; simp [raise]
  · simp [raise, Heap.set_ne _ _ e]

theorem Waits.get {α wait H H' a c} (h : Waits α wait H H') (hc : H a = some c) : ∃ fs, H' a = some { c with fields := fs } ∧
    fs.length = c.fields.length ∧ ∀ i : Nat, fs[i]? = c.fields[i]? ∨ ∃ r, (r, i) ∈ wait ∧ α r = .ptr a := by
  rcases h a with ⟨h1, _⟩ | ⟨d, fs, h1, h2, h3, h4⟩
  · rw [hc] at h1; cases h1
  · rw [hc] at h1; cases h1; exact ⟨fs, h2, h3, h4⟩

theorem Waits.get' {α wait H H' a c'} (h : Waits α wait H H') (hc : H' a = some c') : ∃ c, H a = some c ∧ c' = { c with fields := c'.fields } ∧
    c'.fields.length = c.fields.length ∧ ∀ i : Nat, c'.fields[i]? = c.fields[i]? ∨ ∃ r, (r, i) ∈ wait ∧ α r = .ptr a := by
  rcases h a with ⟨_, h1⟩ | ⟨d, fs, h1, h2, h3, h4⟩
  · rw [hc] at h1; cases h1
  · rw [hc] at h2; cases h2; exact ⟨d, h1, rfl, h3, h4⟩

theorem Waits.dead {α wait H H' a} (h : Waits α wait H H') : H a = none ↔ H' a = none := by
  rcases h a with ⟨h1, h2⟩ | ⟨d, fs, h1, h2, _⟩
  · simp [h1, h2]
  · simp [h1, h2]

/-- An object no field of which waits is as the old code has it. -/
theorem Waits.same {α wait H H' a} (h : Waits α wait H H') (hn : ∀ r i, (r, i) ∈ wait → α r ≠ .ptr a) : H' a = H a := by
  rcases h a with ⟨h1, h2⟩ | ⟨d, fs, h1, h2, h3, h4⟩
  · rw [h1, h2]
  · have : fs = d.fields := by
      apply List.ext_getElem?; intro i
      rcases h4 i with h5 | ⟨r, h5, h6⟩
      · exact h5
      · exact absurd h6 (hn r i h5)
    rw [h1, h2, this]

theorem Waits.nil {α H H'} (h : Waits α [] H H') : H' = H := by
  funext a; exact h.same fun _ _ h => by cases h

theorem Waits.refl {α wait H} : Waits α wait H H := by
  intro a
  cases hc : H a with
  | none => exact .inl ⟨rfl, rfl⟩
  | some c => exact .inr ⟨c, c.fields, rfl, rfl, rfl, fun _ => .inl rfl⟩

theorem Waits.set {α wait H H' a} (h : Waits α wait H H') (x) : Waits α wait (H.set a x) (H'.set a x) := by
  intro b
  by_cases e : b = a
  · subst e
    cases x with
    | none => exact .inl (by simp)
    | some c => exact .inr ⟨c, c.fields, by simp, by simp, rfl, fun _ => .inl rfl⟩
  · rw [Heap.set_ne _ _ e, Heap.set_ne _ _ e]; exact h b

theorem Waits.mono {α α' wait wait' H H'} (h : Waits α wait H H')
    (hw : ∀ r i a, (r, i) ∈ wait → α r = .ptr a → ∃ r', (r', i) ∈ wait' ∧ α' r' = .ptr a) : Waits α' wait' H H' := by
  intro a
  rcases h a with h1 | ⟨c, fs, h1, h2, h3, h4⟩
  · exact .inl h1
  · refine .inr ⟨c, fs, h1, h2, h3, fun i => ?_⟩
    rcases h4 i with h5 | ⟨r, h5, h6⟩
    · exact .inl h5
    · exact .inr (hw r i a h5 h6)

/-! ## Counts that are due -/

theorem dueAt_add {α s k l a} : dueAt α (addDue s k l) a = dueAt α l a + (if α s = .ptr a then k else 0) := by
  induction l with
  | nil => simp [addDue, dueAt]
  | cons x l ih =>
    obtain ⟨r, n⟩ := x
    simp only [addDue]
    split
    · rename_i e; subst e; simp only [dueAt]; split <;> omega
    · simp only [dueAt, ih]; omega

theorem dueAt_take {α s k l l' a} (h : takeDue s k l = some l') : dueAt α l a = dueAt α l' a + (if α s = .ptr a then k else 0) := by
  induction l generalizing l' with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨r, n⟩ := x
    simp only [takeDue] at h
    split at h
    · rename_i e; subst e
      split at h
      · cases h; simp only [dueAt]; split <;> omega
      · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨l1, h1, h2⟩ := h
      subst h2; simp only [dueAt, ih h1]; omega

theorem mem_addDue {s k l r n} (h : (r, n) ∈ addDue s k l) : r = s ∨ (r, n) ∈ l := by
  induction l with
  | nil => simp only [addDue, List.mem_singleton, Prod.mk.injEq] at h; exact .inl h.1
  | cons x l ih =>
    obtain ⟨r', n'⟩ := x
    simp only [addDue] at h
    split at h
    · rename_i e
      rcases List.mem_cons.1 h with h | h
      · cases h; exact .inl e
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 h with h | h
      · exact .inr (by rw [h]; exact List.mem_cons_self ..)
      · exact (ih h).imp_right (List.mem_cons_of_mem _)

theorem mem_takeDue {s k l l' r n} (h : takeDue s k l = some l') (hm : (r, n) ∈ l') : ∃ m, (r, m) ∈ l ∧ n ≤ m := by
  induction l generalizing l' with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨r', n'⟩ := x
    simp only [takeDue] at h
    split at h
    · split at h
      · cases h
        rcases List.mem_cons.1 hm with hm | hm
        · cases hm; exact ⟨n', List.mem_cons_self .., by omega⟩
        · exact ⟨n, List.mem_cons_of_mem _ hm, Nat.le_refl _⟩
      · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨l1, h1, h2⟩ := h
      subst h2
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact ⟨n, List.mem_cons_self .., Nat.le_refl _⟩
      · obtain ⟨m, h3, h4⟩ := ih h1 hm; exact ⟨m, List.mem_cons_of_mem _ h3, h4⟩

theorem dueAt_zero {α l a} (h : ∀ r n, (r, n) ∈ l → α r = .ptr a → n = 0) : dueAt α l a = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨r, n⟩ := x
    simp only [dueAt, ih fun r' n' h' => h r' n' (List.mem_cons_of_mem _ h')]
    split
    · rename_i e; simp [h r n (List.mem_cons_self ..) e]
    · rfl

theorem dueAt_congr {α α' l} (h : ∀ r n, (r, n) ∈ l → α' r = α r) : dueAt α' l = dueAt α l := by
  funext a
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨r, n⟩ := x
    simp only [dueAt, h r n (List.mem_cons_self ..), ih fun r' n' h' => h r' n' (List.mem_cons_of_mem _ h')]

/-! ## Names -/

/-- What a name stands for. -/
def den (α : Nat → V) (e : Env) : Key → V
  | .old x => e x
  | .obj s => α s
  | .num n => .imm n

def Names (α : Nat → V) (e e' : Env) (p : St) (names : List (Key × Nat)) : Prop :=
  ∀ k u, (k, u) ∈ names → e' u = den α e k ∧ ∀ r, k = .obj r → r < p.objs.length

section
variable {P : Prog} {H Hv H' : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {gv : List V} {α : Nat → V} {e e' : Env} {s : Two}

theorem named_ok (hn : Names α e e' s.p s.names) {k u} (h : s.named k u = true) : e' u = den α e k :=
  (hn k u (by simpa [Two.named] using h)).1

theorem immediate_num (h : Sat P H F top W gv α e s.p) {r n} (hs : r < s.p.objs.length) (h1 : (s.p.get r).immediate = true)
    (h2 : (s.p.get r).tag = some (n, 0)) : α r = .imm n := by
  obtain ⟨m, h3, h4⟩ := (h.objs r hs).imm h1
  have := h4 _ h2; cases this; exact h3

theorem valIs_ok (h : Sat P H F top W gv α e s.p) (hn : Names α e e' s.p s.names) {u w v}
    (hw : s.valIs u w = true) (hv : VRel H α s.p.objs.length w v) : e' u = v := by
  cases w with
  | imm k =>
    cases k with
    | none => simp [Two.valIs] at hw
    | some n => rw [named_ok hn hw]; exact hv.symm
  | ref r =>
    obtain ⟨h1, h2⟩ := hv
    simp only [Two.valIs, Bool.or_eq_true] at hw
    rcases hw with hw | hw
    · rw [named_ok hn hw]; exact h2.symm
    · split at hw
      · rename_i n h3 h4
        rw [named_ok hn hw, h2, immediate_num h h1 h3 h4]; rfl
      · cases hw
  | flag r => simp [Two.valIs] at hw
  | gone => simp [Two.valIs] at hw

theorem isIt_ok (h : Sat P H F top W gv α e s.p) (hn : Names α e e' s.p s.names) {x u} (hw : s.isIt x u = true) : e' u = e x := by
  simp only [Two.isIt, Bool.and_eq_true, Bool.or_eq_true] at hw
  rcases hw.2 with hw | hw
  · exact named_ok hn hw
  · obtain ⟨w, h1, h2⟩ := Option.any_eq_true _ _ |>.1 hw
    exact valIs_ok h hn h2 (h.env x w h1)

theorem isZero_ok (h : Sat P H F top W gv α e s.p) {w v} (hw : s.isZero w = true) (hv : VRel H α s.p.objs.length w v) : v = .imm 0 := by
  unfold Two.isZero at hw
  split at hw
  · exact hv
  · rename_i r
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    rw [hv.2]; exact immediate_num h hv.1 hw.1 hw.2
  · cases hw

theorem argVal_ok (h : Sat P H F top W gv α e s.p) (hn : Names α e e' s.p s.names) {w v z} (hw : s.argVal w z = true)
    (hv : VRel H α s.p.objs.length w v) : e'.arg z = v := by
  cases z with
  | var u => simp only [Two.argVal, Bool.and_eq_true] at hw; exact valIs_ok h hn hw.2 hv
  | erased => exact (isZero_ok h hw hv).symm

theorem argIs_ok (h : Sat P H F top W gv α e s.p) (hn : Names α e e' s.p s.names) {y z} (hw : s.argIs y z = true) : e'.arg z = e.arg y := by
  cases y with
  | var x =>
    cases z with
    | var u => exact isIt_ok h hn hw
    | erased =>
      simp only [Two.argIs, Bool.and_eq_true] at hw
      obtain ⟨w, h1, h2⟩ := Option.any_eq_true _ _ |>.1 hw.2
      exact (isZero_ok h h2 (h.env x w h1)).symm
  | erased =>
    cases z with
    | var u => simp only [Two.argIs, Bool.and_eq_true] at hw; exact named_ok hn hw.2
    | erased => rfl

theorem argsAre_ok (h : Sat P H F top W gv α e s.p) (hn : Names α e e' s.p s.names) : ∀ {ys zs}, s.argsAre ys zs = true →
    zs.map e'.arg = ys.map e.arg
  | [], [], _ => rfl
  | y :: ys, z :: zs, hw => by
    simp only [Two.argsAre, Bool.and_eq_true] at hw
    simp only [List.map_cons, argIs_ok h hn hw.1, argsAre_ok h hn hw.2]
  | [], _ :: _, hw => by simp [Two.argsAre] at hw
  | _ :: _, [], hw => by simp [Two.argsAre] at hw

theorem Names.sub {p q : St} {names names'} (h : Names α e e' p names) (hl : p.objs.length ≤ q.objs.length)
    (hs : ∀ n, n ∈ names' → n ∈ names) : Names α e e' q names' :=
  fun k u hm => ⟨(h k u (hs _ hm)).1, fun r hr => Nat.lt_of_lt_of_le ((h k u (hs _ hm)).2 r hr) hl⟩

theorem Names.grows {α1 : Nat → V} {p q : St} {names} (h : Names α e e' p names) (hg : Grows α p α1 q) : Names α1 e e' q names := by
  intro k u hm
  obtain ⟨h1, h2⟩ := h k u hm
  refine ⟨?_, fun r hr => Nat.lt_of_lt_of_le (h2 r hr) hg.1⟩
  rw [h1]
  cases k with
  | obj r => exact (hg.2 r (h2 r rfl)).symm
  | _ => rfl

/-- The old `x` is bound to `v`. -/
theorem Names.old {names p x v} (h : Names α e e' p names) : Names α (upd e x v) e' p (names.filter (·.1 != .old x)) := by
  intro k u hm
  simp only [List.mem_filter, bne_iff_ne, ne_eq] at hm
  obtain ⟨h1, h2⟩ := h k u hm.1
  refine ⟨?_, h2⟩
  rw [h1]
  cases k with
  | old y =>
    have : y ≠ x := fun e => hm.2 (by rw [e])
    simp [den, upd_ne _ _ this]
  | _ => rfl

/-- The new `u` is bound to `v`, which `k` stands for. -/
theorem Names.new {names p u v k} (h : Names α e e' p names) (hk : den α e k = v) (hr : ∀ r, k = .obj r → r < p.objs.length) :
    Names α e (upd e' u v) p ((k, u) :: names.filter (·.2 != u)) := by
  intro k' u' hm
  rcases List.mem_cons.1 hm with hm | hm
  · cases hm; exact ⟨by simp [hk], hr⟩
  · simp only [List.mem_filter, bne_iff_ne, ne_eq] at hm
    obtain ⟨h1, h2⟩ := h k' u' hm.1
    exact ⟨by rw [upd_ne _ _ hm.2]; exact h1, h2⟩

end

/-! ## The relation -/

/-- `s` tells of a run of the old code, in heap `H` with variables `e`, and one of the new, in `H'` with `e'`.
`Hv`: the heap with the new one's counts and the old one's fields. -/
structure Rel (P : Prog) (s : Two) (H Hv H' : Heap) (e e' : Env) (F : Nat → List V) (top : Nat) (W : Outside) (α : Nat → V) : Prop where
  sat : Sat P Hv F top W [] α e s.p
  quiet : NoDeps s.p
  names : Names α e e' s.p s.names
  due : H = raise (dueAt α s.due) Hv
  dueOk : ∀ r n, (r, n) ∈ s.due → r < s.p.objs.length ∧ (n ≠ 0 → ∀ a, α r = .ptr a → Hv a ≠ none)
  waits : Waits α s.wait Hv H'
  opened : ∀ r i, (r, i) ∈ s.wait → (s.p.get r).opened = true

end Own
