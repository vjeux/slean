import Own.Inline
import Own.Replace

/-! # What a run of code with calls replaced has to do with one of the old code -/

namespace Own
open Tie Inl

/-! ## What stands for a variable -/

/-- What `m` says is so. -/
def Tied (m : Ties) (e e' : Env) : Prop := ∀ t, t ∈ m → e'.arg t.z = e t.x ∧ (t.num = true → isPtr (e t.x) = false)

section
variable {m m' : Ties} {e e' : Env}

theorem Tied.var (h : Tied m e e') {x v} (hv : isVar m x v = true) : e' v = e x := by
  simp only [isVar, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨t, h1, h2, h3⟩ := hv
  have := (h t h1).1; rw [h3, h2] at this; exact this

theorem Tied.arg (h : Tied m e e') {y z} (hv : isArg m y z = true) : e'.arg z = e.arg y := by
  cases y with
  | erased => cases z with
    | erased => rfl
    | var _ => simp [isArg] at hv
  | var x =>
    simp only [isArg, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨t, h1, h2, h3⟩ := hv
    have := (h t h1).1; rw [h3, h2] at this; exact this

theorem Tied.args (h : Tied m e e') : ∀ {ys zs}, areArgs m ys zs = true → zs.map e'.arg = ys.map e.arg
  | [], [], _ => rfl
  | y :: ys, z :: zs, hv => by
    simp only [areArgs, Bool.and_eq_true] at hv
    simp only [List.map_cons, h.arg hv.1, h.args hv.2]
  | [], _ :: _, hv => by simp [areArgs] at hv
  | _ :: _, [], hv => by simp [areArgs] at hv

theorem areArgs_len : ∀ {ys zs}, areArgs m ys zs = true → ys.length = zs.length
  | [], [], _ => rfl
  | y :: ys, z :: zs, hv => by
    simp only [areArgs, Bool.and_eq_true] at hv
    simp only [List.length_cons, areArgs_len hv.2]
  | [], _ :: _, hv => by simp [areArgs] at hv
  | _ :: _, [], hv => by simp [areArgs] at hv

theorem Tied.num (h : Tied m e e') {y} (hv : isNum m y = true) : isPtr (e.arg y) = false := by
  cases y with
  | erased => rfl
  | var x =>
    simp only [isNum, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨t, h1, h2, h3⟩ := hv
    have := (h t h1).2 h3; rw [h2] at this; exact this

theorem Tied.within (h : Tied m' e e') (hw : within m m' = true) : Tied m e e' := fun t ht => by
  simp only [Tie.within, List.all_eq_true] at hw
  exact h t (by simpa using hw t ht)

theorem Tied.bind (h : Tied m e e') {x v w num} (hn : num = true → isPtr w = false) :
    Tied (bind m x v num) (upd e x w) (upd e' v w) := by
  intro t ht
  simp only [Tie.bind, List.mem_cons, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
  rcases ht with ht | ⟨h1, h2, h3⟩
  · subst ht; simp only [Env.arg, upd_same]; exact ⟨trivial, hn⟩
  · rw [upd_ne _ _ h2]
    refine ⟨?_, (h t h1).2⟩
    rw [← (h t h1).1]
    cases hz : t.z with
    | erased => rfl
    | var u => exact upd_ne _ _ fun e1 => h3 (by rw [hz, e1])

theorem Tied.fresh {p : Place} (h : Tied p.m e e') {v w} (hf : fresh (some p) v = true) : Tied p.m e (upd e' v w) := by
  intro t ht
  refine ⟨?_, (h t ht).2⟩
  simp only [Own.fresh, List.all_eq_true, bne_iff_ne, ne_eq] at hf
  have h1 := hf t ht
  rw [← (h t ht).1]
  cases hz : t.z with
  | erased => rfl
  | var u => exact upd_ne _ _ fun e1 => h1 (by rw [hz, e1])

theorem numsFor_ok (h : Tied m e e') : ∀ {ps : List Param} {ys}, numsFor m ps ys = true → ps.length = ys.length →
    argsOk ps (ys.map e.arg) = true
  | [], [], _, _ => rfl
  | q :: ps, y :: ys, hv, hl => by
    simp only [numsFor, Bool.and_eq_true, Bool.or_eq_true] at hv
    simp only [List.map_cons, argsOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    exact ⟨hv.1.symm.imp h.num id, numsFor_ok h hv.2 (by simpa using hl)⟩
  | [], _ :: _, _, hl => by cases hl
  | _ :: _, [], _, hl => by cases hl

/-- The parameters of a join point bound on both sides. -/
theorem joined_ok {pl : Option Place} : ∀ {qs qs' : List Param} {m m' : Ties} {vs : List V} {e e' : Env}, Tied m e e' →
    joined pl m qs qs' = some m' → argsOk qs vs = true → qs.length = vs.length →
    Tied m' (bindAll e qs vs) (bindAll e' qs' vs) ∧ ∀ p e0, pl = some p → Tied p.m e0 e' → Tied p.m e0 (bindAll e' qs' vs)
  | [], [], m, m', vs, e, e', h, hj, _, _ => by
    simp only [joined, Option.some.injEq] at hj; subst hj
    cases vs <;> exact ⟨h, fun _ _ _ h => h⟩
  | q :: qs, q' :: qs', m, m', v :: vs, e, e', h, hj, ha, hl => by
    simp only [joined] at hj
    split at hj
    · rename_i hf
      simp only [argsOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha
      obtain ⟨h1, h2⟩ := joined_ok (h.bind (x := q.x) (v := q'.x) (w := v) (num := !q.obj) fun hn => by
        rcases ha.1 with h1 | h1
        · exact h1
        · rw [h1] at hn; cases hn) hj ha.2 (by simpa using hl)
      refine ⟨h1, fun p e0 hp h3 => h2 p e0 hp (h3.fresh (by rw [← hp]; exact hf))⟩
    · cases hj
  | [], _ :: _, _, _, _, _, _, _, hj, _, _ => by simp [joined] at hj
  | _ :: _, [], _, _, _, _, _, _, hj, _, _ => by simp [joined] at hj
  | _ :: _, _ :: _, _, _, [], _, _, _, _, _, hl => by cases hl

/-- A callee's parameters bound to what the caller gives. -/
theorem given_ok (h : Tied m e e') : ∀ {qs : List Param} {ys} {m0 m1 : Ties} {ec : Env}, Tied m0 ec e' →
    given' m m0 qs ys = some m1 → Tied m1 (bindAll ec qs (ys.map e.arg)) e' ∧ argsOk qs (ys.map e.arg) = true
  | [], [], m0, m1, ec, h0, hg => by simp only [given', Option.some.injEq] at hg; subst hg; exact ⟨h0, rfl⟩
  | q :: qs, y :: ys, m0, m1, ec, h0, hg => by
    simp only [given'] at hg
    obtain ⟨z, hz, hg⟩ := Option.bind_eq_some_iff.1 hg
    split at hg
    · cases hg
    rename_i hn
    simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false] at hn
    have hv : e'.arg z = e.arg y := by
      cases y with
      | erased => simp only [stands', Option.some.injEq] at hz; subst hz; rfl
      | var x =>
        simp only [stands', Option.map_eq_some_iff] at hz
        obtain ⟨t, h1, h2⟩ := hz
        have h3 := List.find?_some h1
        simp only [beq_iff_eq] at h3
        rw [← h2, (h t (List.mem_of_find?_eq_some h1)).1, h3]; rfl
    have hp : q.obj = false → isPtr (e.arg y) = false := fun hq => h.num (hn hq)
    simp only [List.map_cons, bindAll, argsOk]
    obtain ⟨h1, h2⟩ := given_ok h (m0 := ⟨q.x, z, !q.obj⟩ :: m0.filter fun t => t.x != q.x) (ec := upd ec q.x (e.arg y)) (by
      intro t ht
      simp only [List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq] at ht
      rcases ht with ht | ⟨h1, h2⟩
      · subst ht; simp only [upd_same]; exact ⟨hv, fun h => hp (by simpa using h)⟩
      · rw [upd_ne _ _ h2]; exact h0 t h1) hg
    refine ⟨h1, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    cases hq : q.obj with
    | true => exact ⟨.inr rfl, h2⟩
    | false => exact ⟨.inl (hp hq), h2⟩
  | [], _ :: _, _, _, _, _, hg => by simp [given'] at hg
  | _ :: _, [], _, _, _, _, hg => by simp [given'] at hg

theorem given_len : ∀ {qs : List Param} {ys} {m0 m1 : Ties}, given' m m0 qs ys = some m1 → qs.length = ys.length
  | [], [], _, _, _ => rfl
  | q :: qs, y :: ys, m0, m1, hg => by
    simp only [given'] at hg
    obtain ⟨z, hz, hg⟩ := Option.bind_eq_some_iff.1 hg
    split at hg
    · cases hg
    · simp only [List.length_cons, given_len hg]
  | [], _ :: _, _, _, hg => by simp [given'] at hg
  | _ :: _, [], _, _, hg => by simp [given'] at hg

/-- What evaluates in the new code evaluates to the same in the old. -/
theorem eval_tied {P Q : Prog} (hw : SameWorld P Q) (h : Tied m e e') {H ex ex' r} (ht : tiedE m ex ex' = true)
    (hx : Eval Q H e' ex' r) : Eval P H e ex r := by
  have hx := eval_world hw hx
  have ea : ∀ y z, isArg m y z = true → e'.arg z = e.arg y := fun _ _ h1 => h.arg h1
  have ev : ∀ x v, isVar m x v = true → e' v = e x := fun _ _ h1 => h.var h1
  have es : ∀ ys zs, areArgs m ys zs = true → zs.map e'.arg = ys.map e.arg := fun _ _ h1 => h.args h1
  cases ex <;> cases ex' <;> simp only [tiedE, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
  case ctor.ctor =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht; subst h1; subst h2
    cases hx with
    | imm => exact .imm
    | ctor h4 => rw [es _ _ h3]; exact .ctor h4
  case reuse.reuse =>
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ht; subst h2; subst h4
    have h1 := ev _ _ h1
    have h3 := es _ _ h3
    cases hx with
    | reuseNew a b c => rw [h3]; exact .reuseNew (h1 ▸ a) b c
    | reuse a b c d f => rw [h3] at f ⊢; exact .reuse (h1 ▸ a) b c d f
    | reuseBad a b => exact .reuseBad (h1 ▸ a) b
    | reuseNone a b => exact .reuseNone (h1 ▸ a) b
    | reuseOther a b c => rw [h3] at c; exact .reuseOther (h1 ▸ a) b c
  case proj.proj =>
    obtain ⟨h1, h2⟩ := ht; subst h1
    have h2 := ev _ _ h2
    cases hx with
    | proj a b c => exact .proj (h2 ▸ a) b c
    | projDead a b => exact .projDead (h2 ▸ a) b
    | projNone a b c => exact .projNone (h2 ▸ a) b c
    | projImm a => exact .projImm (h2 ▸ a)
  case elem.elem =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht
    have h1 := ea _ _ h1; have h2 := ev _ _ h2; have h3 := ea _ _ h3
    cases hx with
    | elem a b c d => exact .elem (h2 ▸ a) b (h3 ▸ c) d
    | elemElse a b c d => rw [h1] at d ⊢; exact .elemElse (h2 ▸ a) b (by rw [← h3]; exact c) d
    | elemElseDead a b c d => rw [h1] at d; exact .elemElseDead (h2 ▸ a) b (by rw [← h3]; exact c) d
    | elemDead a b => exact .elemDead (h2 ▸ a) b
    | elemImm a => exact .elemImm (h2 ▸ a)
  case scalar.scalar =>
    obtain ⟨h1, h2⟩ := ht; subst h1
    have h2 := ev _ _ h2
    cases hx with
    | scalar a b => exact .scalar (h2 ▸ a) b
    | scalarImm a => exact .scalarImm (h2 ▸ a)
    | scalarNone a => exact .scalarNone (h2 ▸ a)
    | scalarDead a b => exact .scalarDead (h2 ▸ a) b
  case const.const => subst ht; cases hx; exact .const
  case interp.interp => subst ht; cases hx; exact .interp
  case call.call => cases hx
  case pap.pap =>
    obtain ⟨h1, h2⟩ := ht; subst h1
    have hl := areArgs_len h2
    cases hx with
    | pap h4 => rw [es _ _ h2]; exact .pap h4
    | papOnce => cases (List.length_eq_zero_iff.1 hl); exact .papOnce
    | papHeld h4 => exact .papHeld h4
  case ap.ap => cases hx
  case leaf.leaf => subst ht; cases hx with
    | leaf a => exact .leaf a
    | leafOnce => exact .leafOnce
  case unbox.unbox =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht; subst h1; subst h2
    have h3 := ev _ _ h3
    cases hx with
    | unbox a b c => exact .unbox (h3 ▸ a) b c
    | unboxDead a b => exact .unboxDead (h3 ▸ a) b
    | unboxOther a b c => exact .unboxOther (h3 ▸ a) b c
    | unboxImm a => exact .unboxImm (h3 ▸ a)
  case boxed.boxed =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht; subst h1; subst h2
    have h2 := ev _ _ h3
    cases hx with
    | boxed a b c => exact .boxed (h2 ▸ a) b c
    | boxedPtr a => exact .boxedPtr (h2 ▸ a)
  case num.num => subst ht; cases hx; exact .num
  case small.small =>
    have h2 := ev _ _ ht
    cases hx with
    | small a => exact .small (h2 ▸ a)
    | smallPtr a => exact .smallPtr (h2 ▸ a)
  case isShared.isShared =>
    have h2 := ev _ _ ht
    cases hx with
    | isShared a b => exact .isShared (h2 ▸ a) b
    | isSharedDead a b => exact .isSharedDead (h2 ▸ a) b
    | isSharedImm a => exact .isSharedImm (h2 ▸ a)

theorem pick_tied {f : Body → Body → Bool} {t} : ∀ {as as' : List Alt}, tiedA f as as' = true →
    (pick t as' = none → pick t as = none) ∧
    (∀ k r b', pick t as' = some (.ctor k r b') → ∃ b, pick t as = some (.ctor k r b) ∧ f b b' = true) ∧
    (∀ b', pick t as' = some (.default b') → ∃ b, pick t as = some (.default b) ∧ f b b' = true)
  | [], [], _ => ⟨fun _ => rfl, fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | .ctor k r b :: as, .ctor k' r' b' :: as', h => by
    simp only [tiedA, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    subst h1; subst h2
    have ih := pick_tied (t := t) h4
    simp only [pick]
    split
    · exact ⟨fun h => (by cases h), fun k r b1 h => (by cases h; exact ⟨b, rfl, h3⟩), fun b1 h => (by cases h)⟩
    · exact ih
  | .default b :: as, .default b' :: as', h => by
    simp only [tiedA, Bool.and_eq_true] at h
    obtain ⟨h3, h4⟩ := h
    obtain ⟨i1, i2, i3⟩ := pick_tied (t := t) h4
    simp only [pick]
    cases h5 : pick t as' with
    | none =>
      rw [i1 h5]
      exact ⟨fun h => (by cases h), fun k r b1 h => (by cases h), fun b1 h => (by cases h; exact ⟨b, rfl, h3⟩)⟩
    | some a =>
      cases a with
      | ctor k r b1 =>
        obtain ⟨b2, h6, h7⟩ := i2 k r b1 h5
        rw [h6]
        exact ⟨fun h => (by cases h), fun k r b1 h => (by cases h; exact ⟨b2, rfl, h7⟩), fun b1 h => (by cases h)⟩
      | default b1 =>
        obtain ⟨b2, h6, h7⟩ := i3 b1 h5
        rw [h6]
        exact ⟨fun h => (by cases h), fun k r b1 h => (by cases h), fun b1 h => (by cases h; exact ⟨b2, rfl, h7⟩)⟩
  | [], _ :: _, h => by simp [tiedA] at h
  | .ctor .. :: _, [], h => by simp [tiedA] at h
  | .default _ :: _, [], h => by simp [tiedA] at h
  | .ctor .. :: _, .default _ :: _, h => by simp [tiedA] at h
  | .default _ :: _, .ctor .. :: _, h => by simp [tiedA] at h

end

/-! ## The two runs -/

/-- Code of `g` that the first check has accepted, in a state that it knows. -/
def Chk (P : Prog) (g : Fn) (H : Heap) (F : Nat → List V) (W : Outside) (e : Env) (is : List Instr) (t : Term) : Prop :=
  ∃ cert top α p, FnOk P g cert ∧ Sat P H F top W [] α e p ∧ chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p is t = .ok ()

/-- Where a caller goes on once the callee at place `p` returns: `is; t`, and in the new code the join point `p.k`. -/
def Rest (c : Inl) (p : Place) (is : List Instr) (t : Term) : Prop :=
  match p.k with
  | none => is = [] ∧ t = .ret (.var p.x)
  | some k => ∃ b' q num fuel, (blocksB c.new.body).find? (·.j == k) = some b' ∧ b'.params = [q] ∧
      (num = true → p.num = true) ∧ c.walk fuel none (bind p.m p.x q.x num) is t b'.body.is b'.body.tm = true

/-- The caller that waits for the callee at `p`, if there is one: its variables `e0`, and that it's checked from where it goes on. -/
def Behind (P : Prog) (c : Inl) (H : Heap) (F : Nat → List V) (W : Outside) (e' e0 : Env) (is0 : List Instr) (t0 : Term) :
    Option Place → Prop
  | none => True
  | some p => c.places.find? (·.x == p.x) = some p ∧ Tied p.m e0 e' ∧
      (Rest c p is0 t0 ∧ (p.num = false → ∀ g, c.fnAt (some p) = some g → g.sig.ret = true)) ∧
      ∀ H' v, Post H F W H' v → (∀ g, c.fnAt (some p) = some g → HeldRet g.sig.held H' v) → (isPtr v = true → p.num = false) →
        ∃ F' W', Chk P c.old H' F' W' (upd e0 p.x v) is0 t0

/-- What `n` steps of the new code that end in `r` are in the old: those of the function itself; or of the callee, and then of the
caller once it has returned. -/
def Does (P : Prog) (c : Inl) (g : Fn) (n : Nat) (H : Heap) (e : Env) (is : List Instr) (t : Term) (e0 : Env) (is0 : List Instr)
    (t0 : Term) (r : Out) : Option Place → Prop
  | none => Old P 0 n (.code g H e is t) r
  | some p => ((∀ H' v, r ≠ .ok H' v) ∧ Old P 0 n (.code g H e is t) r) ∨
      ∃ n1 n2 H' v, n ≤ many * (n1 + 1 + n2) ∧ Run P n1 (.code g H e is t) (.ok H' v) ∧ (isPtr v = true → p.num = false) ∧
        Run P n2 (.code c.old H' (upd e0 p.x v) is0 t0) r

section
variable {P : Prog} {c : Inl} {g : Fn} {n : Nat} {H H1 : Heap} {F F1 : Nat → List V} {W : Outside} {e e1 e' e1' e0 : Env}
  {is is1 is0 : List Instr} {t t1 t0 : Term} {r : Out} {pl : Option Place}

/-- What the old code does first, for `k` steps of the new. -/
theorem Does.lift (k : Nat) (h : Does P c g n H1 e1 is1 t1 e0 is0 t0 r pl)
    (f : ∀ m r', Run P m (.code g H1 e1 is1 t1) r' → ∃ m', many * m + k ≤ many * m' ∧ Run P m' (.code g H e is t) r') :
    Does P c g (n + k) H e is t e0 is0 t0 r pl := by
  have old : ∀ {r'}, Old P 0 n (.code g H1 e1 is1 t1) r' → Old P 0 (n + k) (.code g H e is t) r' := by
    rintro r' ⟨m, h1, h2⟩
    obtain ⟨m', h3, h4⟩ := f m r' h2
    exact ⟨m', by omega, h4⟩
  cases pl with
  | none => exact old h
  | some p =>
    rcases h with ⟨h1, h2⟩ | ⟨n1, n2, H', v, h1, h2, h3, h4⟩
    · exact .inl ⟨h1, old h2⟩
    · obtain ⟨m', h5, h6⟩ := f n1 _ h2
      exact .inr ⟨m', n2, H', v, by unfold many reach at *; omega, h6, h3, h4⟩

theorem Does.lift0 (h : Does P c g n H1 e1 is1 t1 e0 is0 t0 r pl)
    (f : ∀ m r', Run P m (.code g H1 e1 is1 t1) r' → Run P m (.code g H e is t) r') :
    Does P c g n H e is t e0 is0 t0 r pl := h.lift 0 fun m r' h => ⟨m, Nat.le_refl _, f m r' h⟩

/-- A run that doesn't return. -/
theorem Does.end' {m} (hr : ∀ H' v, r ≠ .ok H' v) (hn : n ≤ many * m + 0) (h : Run P m (.code g H e is t) r) :
    Does P c g n H e is t e0 is0 t0 r pl := by
  cases pl with
  | none => exact ⟨m, hn, h⟩
  | some p => exact .inl ⟨hr, m, hn, h⟩


end
end Own
