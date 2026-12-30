import Own.Alike

/-! # Code does the same whatever is in an object that it can't get to -/

namespace Own

/-- `v` is a number, or an address of `S`. -/
def Sees (S : Nat → Prop) (v : V) : Prop := ∀ b, v = .ptr b → S b

/-- The addresses `S`, from which one gets to no others, and to which the constants belong; and `a`, an object that's none of them. -/
structure Unseen (P : Prog) (S : Nat → Prop) (H : Heap) (a : Nat) (c : Cell) : Prop where
  shut : ∀ b x, S b → H b = some x → ∀ v, v ∈ x.fields → Sees S v
  const : ∀ f, Sees S (P.const f)
  interp : ∀ f, Sees S (P.interp f)
  out : ¬ S a
  cell : H a = some c

/-- What code compiled elsewhere does goes by what it gets to from its arguments, and nothing else is changed by it: whatever is in another object, it
does the same, and leaves that object as it is. -/
structure Reached (P : Prog) : Prop where
  extern : ∀ {f H vs H' v S a c}, P.extern f H vs H' v → Unseen P S H a c → (∀ v, v ∈ vs → Sees S v) → ∀ d,
    P.extern f (H.set a (some d)) vs (H'.set a (some d)) v ∧ ∃ S', (∀ b, S b → S' b) ∧ Unseen P S' H' a c ∧ Sees S' v
  apply : ∀ {H vs H' v S a c}, P.apply H vs H' v → Unseen P S H a c → (∀ v, v ∈ vs → Sees S v) → ∀ d,
    P.apply (H.set a (some d)) vs (H'.set a (some d)) v ∧ ∃ S', (∀ b, S b → S' b) ∧ Unseen P S' H' a c ∧ Sees S' v

/-- The same end, with another cell at `a`. -/
def Out.at (a : Nat) (d : Cell) : Out → Out
  | .ok H v => .ok (H.set a (some d)) v
  | r => r

theorem Heap.set_comm (H : Heap) {a b : Nat} (h : a ≠ b) (x y) : (H.set a x).set b y = (H.set b y).set a x := by
  funext z; simp only [Heap.set]; split <;> split <;> simp_all

section
variable {P : Prog} {S : Nat → Prop} {H H' : Heap} {a : Nat} {c d : Cell} {e : Env}

theorem Sees.imm (n) : Sees S (.imm n) := fun _ h => by cases h
theorem Sees.mono {S S' : Nat → Prop} {v} (h : Sees S v) (hS : ∀ b, S b → S' b) : Sees S' v := fun b e => hS b (h b e)
theorem Sees.arg (he : ∀ x, Sees S (e x)) (y : Arg) : Sees S (e.arg y) := by cases y with | var x => exact he x | erased => exact .imm 0
theorem Sees.args (he : ∀ x, Sees S (e x)) (ys : List Arg) : ∀ v, v ∈ ys.map e.arg → Sees S v := fun v hv => by
  obtain ⟨y, _, e1⟩ := List.mem_map.1 hv; subst e1; exact .arg he y
theorem Sees.upd (he : ∀ x, Sees S (e x)) {x v} (hv : Sees S v) : ∀ y, Sees S (upd e x v y) := fun y => by
  by_cases h : y = x
  · subst h; simpa using hv
  · rw [upd_ne _ _ h]; exact he y

theorem Sees.bindAll {ps vs} (he : ∀ x, Sees S (e x)) (hv : ∀ v, v ∈ vs → Sees S v) : ∀ x, Sees S (Own.bindAll e ps vs x) := by
  induction ps generalizing e vs with
  | nil => simpa [Own.bindAll] using he
  | cons p ps ih =>
    cases vs with
    | nil => simpa [Own.bindAll] using he
    | cons v vs =>
      simp only [Own.bindAll]
      exact ih (.upd he (hv v (List.mem_cons_self ..))) fun w hw => hv w (List.mem_cons_of_mem _ hw)

theorem Unseen.ne (u : Unseen P S H a c) {b} (h : S b) : b ≠ a := fun e => u.out (e ▸ h)
theorem Unseen.get (u : Unseen P S H a c) {b} (h : S b) (d) : (H.set a (some d)) b = H b := Heap.set_ne _ _ (u.ne h)
theorem Unseen.free (u : Unseen P S H a c) {b} (h : H b = none) : b ≠ a := fun e => by subst e; rw [u.cell] at h; cases h

/-- A new object, or another one in the place of one that's seen, where what it holds is seen. -/
theorem Unseen.put (u : Unseen P S H a c) {b : Nat} {n : Cell} (hb : b ≠ a) (hn : ∀ v, v ∈ n.fields → Sees S v) :
    Unseen P (fun x => S x ∨ x = b) (H.set b (some n)) a c where
  shut := fun x y hx hy v hv => by
    by_cases e1 : x = b
    · subst e1; rw [Heap.set_same] at hy; cases hy; exact (hn v hv).mono fun _ => .inl
    · rw [Heap.set_ne _ _ e1] at hy
      exact (u.shut x y (hx.resolve_right e1) hy v hv).mono fun _ => .inl
  const := fun f => (u.const f).mono fun _ => .inl
  interp := fun f => (u.interp f).mono fun _ => .inl
  out := fun h => h.elim u.out fun e => hb e.symm
  cell := by rw [Heap.set_ne _ _ (Ne.symm hb)]; exact u.cell

/-- The same objects, but for one that's gone, or that has another count or other numbers. -/
theorem Unseen.less (u : Unseen P S H a c) {b : Nat} {n : Option Cell} (hb : b ≠ a)
    (hn : ∀ y, n = some y → ∀ v, v ∈ y.fields → Sees S v) : Unseen P S (H.set b n) a c where
  shut := fun x y hx hy v hv => by
    by_cases e1 : x = b
    · subst e1; rw [Heap.set_same] at hy; exact hn y hy v hv
    · rw [Heap.set_ne _ _ e1] at hy; exact u.shut x y hx hy v hv
  const := u.const
  interp := u.interp
  out := u.out
  cell := by rw [Heap.set_ne _ _ (Ne.symm hb)]; exact u.cell

theorem Unseen.more (u : Unseen P S H a c) {v H1} (h : oneMore H v = some H1) (hv : Sees S v) (d) :
    oneMore (H.set a (some d)) v = some (H1.set a (some d)) ∧ Unseen P S H1 a c := by
  cases v with
  | imm n => simp only [oneMore] at h ⊢; cases h; exact ⟨rfl, u⟩
  | ptr b =>
    have hb := hv b rfl
    simp only [oneMore, u.get hb] at h ⊢
    cases h1 : H b with
    | none => rw [h1] at h; cases h
    | some y =>
      rw [h1] at h; simp only [Option.map_some, Option.some.injEq] at h ⊢
      split at h
      · subst h; simp_all
      · rename_i h0
        subst h; simp only [h0, ite_false]
        exact ⟨Heap.set_comm _ (Ne.symm (u.ne hb)) _ _, u.less (u.ne hb) fun y' e => by cases e; exact u.shut b y hb h1⟩

/-- What an expression looks at. -/
def argVar : Arg → List Nat
  | .var x => [x]
  | .erased => []
def Expr.vars : Expr → List Nat
  | .ctor _ _ ys | .frame _ _ ys | .call _ ys | .pap _ ys => ys.flatMap argVar
  | .reuse x _ ys _ | .ap x ys => x :: ys.flatMap argVar
  | .proj _ x | .scalar _ x | .unbox _ _ x | .boxed _ _ x | .small x | .isShared x => [x]
  | .elem d x i => argVar d ++ x :: argVar i
  | .const _ | .interp _ | .leaf _ | .num _ => []

theorem Sees.arg' {y : Arg} (he : ∀ x, x ∈ argVar y → Sees S (e x)) : Sees S (e.arg y) := by
  cases y with
  | var x => exact he x (List.mem_singleton.2 rfl)
  | erased => exact .imm 0
theorem Sees.args' {ys : List Arg} (he : ∀ x, x ∈ ys.flatMap argVar → Sees S (e x)) : ∀ v, v ∈ ys.map e.arg → Sees S v := fun v hv => by
  obtain ⟨y, hy, e1⟩ := List.mem_map.1 hv; subst e1; exact .arg' fun x hx => he x (List.mem_flatMap.2 ⟨y, hy, hx⟩)

/-- What a frame leaves: the same step in the other heap, and what's seen after it. -/
theorem eval_frame (u : Unseen P S H a c) {ex r} (he : ∀ x, x ∈ ex.vars → Sees S (e x)) (h : Eval P H e ex r) (hnb : r ≠ .bad) (d) :
    Eval P (H.set a (some d)) e ex (r.at a d) ∧ ∀ H' v, r = .ok H' v → ∃ S', (∀ b, S b → S' b) ∧ Unseen P S' H' a c ∧ Sees S' v := by
  have new : ∀ {b n}, H b = none → (∀ v, v ∈ (n : Cell).fields → Sees S v) →
      (H.set a (some d)) b = none ∧ (H.set a (some d)).set b (some n) = (H.set b (some n)).set a (some d) ∧
        ∀ H' v, Out.ok (H.set b (some n)) (.ptr b) = .ok H' v → ∃ S', (∀ b, S b → S' b) ∧ Unseen P S' H' a c ∧ Sees S' v := by
    intro b n hb hn
    have hne := u.free hb
    exact ⟨by rw [Heap.set_ne _ _ hne]; exact hb, Heap.set_comm _ (Ne.symm hne) _ _, fun H' v e1 => by
      cases e1; exact ⟨_, fun _ => .inl, u.put hne hn, fun x e => by cases e; exact .inr rfl⟩⟩
  have same : ∀ {v}, Sees S v → ∀ H' v', Out.ok H v = .ok H' v' → ∃ S', (∀ b, S b → S' b) ∧ Unseen P S' H' a c ∧ Sees S' v' :=
    fun hv H' v' e1 => by cases e1; exact ⟨S, fun _ h => h, u, hv⟩
  have conf : ∀ H' v, Out.confused = .ok H' v → ∃ S', (∀ b, S b → S' b) ∧ Unseen P S' H' a c ∧ Sees S' v := fun _ _ e => by cases e
  cases h with
  | imm => exact ⟨.imm, same (.imm _)⟩
  | ctor hb => obtain ⟨h1, h2, h3⟩ := new hb (n := ⟨1, _, _, _⟩) (.args' he); exact ⟨by simp only [Out.at, ← h2]; exact .ctor h1, h3⟩
  | frame hb => obtain ⟨h1, h2, h3⟩ := new hb (n := ⟨1, _, _, _⟩) (.args' he); exact ⟨by simp only [Out.at, ← h2]; exact .frame h1, h3⟩
  | reuseNew h1 h2 hb =>
    obtain ⟨h3, h4, h5⟩ := new hb (n := ⟨1, _, _, _⟩) (.args' fun x hx => he x (List.mem_cons_of_mem _ hx))
   ; exact ⟨by simp only [Out.at, ← h4]; exact .reuseNew h1 h2 h3, h5⟩
  | @reuse x t ys l b c' h1 h2 h3 h4 h5 =>
    have hb : S b := he x (by simp [Expr.vars]) b h1
    refine ⟨?_, fun H' v e1 => by
      cases e1
      exact ⟨S, fun _ h => h, u.less (u.ne hb) fun y e1 => by cases e1; exact .args' fun x hx => he x (List.mem_cons_of_mem _ hx), fun x e1 => by cases e1; exact hb⟩⟩
    simp only [Out.at]
    rw [← Heap.set_comm _ (Ne.symm (u.ne hb))]
    exact .reuse h1 (by rw [u.get hb]; exact h2) h3 h4 h5
  | @proj i x b c' v h1 h2 h3 =>
    have hb : S b := he x (by simp [Expr.vars]) b h1
    exact ⟨.proj h1 (by rw [u.get hb]; exact h2) h3, same (u.shut b c' hb h2 _ (List.mem_iff_getElem?.2 ⟨i, h3⟩))⟩
  | @elem dd x i b c' n v h1 h2 h3 h4 =>
    have hb : S b := he x (by simp [Expr.vars]) b h1
    exact ⟨.elem h1 (by rw [u.get hb]; exact h2) h3 h4, same (u.shut b c' hb h2 _ (List.mem_iff_getElem?.2 ⟨n, h4⟩))⟩
  | @elemElse dd x i b c' H1 h1 h2 h3 h4 =>
    have hb : S b := he x (by simp [Expr.vars]) b h1
    obtain ⟨h5, h6⟩ := u.more h4 (.arg' fun x hx => he x (by simp [Expr.vars, hx])) d
    exact ⟨.elemElse h1 (by rw [u.get hb]; exact h2) h3 h5, fun H' v e1 => by
      cases e1; exact ⟨S, fun _ h => h, h6, .arg' fun x hx => he x (by simp [Expr.vars, hx])⟩⟩
  | @scalar k x b c' h1 h2 =>
    exact ⟨.scalar h1 (by rw [u.get (he x (by simp [Expr.vars]) b h1)]; exact h2), same (.imm _)⟩
  | scalarImm h1 => exact ⟨.scalarImm h1, same (.imm _)⟩
  | const => exact ⟨.const, same (u.const _)⟩
  | interp => exact ⟨.interp, same (u.interp _)⟩
  | pap hb => obtain ⟨h1, h2, h3⟩ := new hb (n := ⟨1, _, _, _⟩) (.args' he); exact ⟨by simp only [Out.at, ← h2]; exact .pap h1, h3⟩
  | papOnce => exact ⟨.papOnce, same (u.const _)⟩
  | leaf hb => obtain ⟨h1, h2, h3⟩ := new hb (n := ⟨1, _, [], _⟩) (fun _ h => by cases h); exact ⟨by simp only [Out.at, ← h2]; exact .leaf h1, h3⟩
  | leafOnce => exact ⟨.leafOnce, same (u.const _)⟩
  | boxed h1 hb h2 =>
    obtain ⟨h3, h4, h5⟩ := new hb (n := ⟨1, _, [], _⟩) (fun _ h => by cases h); exact ⟨by simp only [Out.at, ← h4]; exact .boxed h1 h3 h2, h5⟩
  | @unbox l k x b c' h1 h2 h3 => exact ⟨.unbox h1 (by rw [u.get (he x (by simp [Expr.vars]) b h1)]; exact h2) h3, same (.imm _)⟩
  | num => exact ⟨.num, same (.imm _)⟩
  | small h1 => exact ⟨.small h1, same (.imm _)⟩
  | @isShared x b c' h1 h2 => exact ⟨.isShared h1 (by rw [u.get (he x (by simp [Expr.vars]) b h1)]; exact h2), same (.imm _)⟩
  | @projNone i x b c' h1 h2 h3 => exact ⟨.projNone h1 (by rw [u.get (he x (by simp [Expr.vars]) b h1)]; exact h2) h3, conf⟩
  | projImm h1 => exact ⟨.projImm h1, conf⟩
  | elemImm h1 => exact ⟨.elemImm h1, conf⟩
  | scalarNone h1 => exact ⟨.scalarNone h1, conf⟩
  | boxedPtr h1 => exact ⟨.boxedPtr h1, conf⟩
  | @unboxOther l k x b c' h1 h2 h3 => exact ⟨.unboxOther h1 (by rw [u.get (he x (by simp [Expr.vars]) b h1)]; exact h2) h3, conf⟩
  | unboxImm h1 => exact ⟨.unboxImm h1, conf⟩
  | smallPtr h1 => exact ⟨.smallPtr h1, conf⟩
  | isSharedImm h1 => exact ⟨.isSharedImm h1, conf⟩
  | reuseBad | reuseNone | reuseOther | projDead | elemElseDead | elemDead | scalarDead | papHeld | unboxDead | isSharedDead => exact absurd rfl hnb

theorem drop_frame {vs r} (h : Drop H vs r) : ∀ {H'}, r = some H' → Unseen P S H a c → (∀ v, v ∈ vs → Sees S v) → ∀ d,
    Drop (H.set a (some d)) vs (some (H'.set a (some d))) ∧ Unseen P S H' a c := by
  induction h with
  | nil H => intro H' e1 u _ d; cases e1; exact ⟨.nil _, u⟩
  | imm _ ih => intro H' e1 u hv d; obtain ⟨h1, h2⟩ := ih e1 u (fun v h => hv v (List.mem_cons_of_mem _ h)) d; exact ⟨.imm h1, h2⟩
  | dead _ => intro H' e1; cases e1
  | @pers H b vs y r hb h0 _ ih =>
    intro H' e1 u hv d
    obtain ⟨h1, h2⟩ := ih e1 u (fun v h => hv v (List.mem_cons_of_mem _ h)) d
    exact ⟨.pers (by rw [u.get (hv _ (List.mem_cons_self ..) b rfl)]; exact hb) h0 h1, h2⟩
  | @dec H b vs y k r hb h0 _ ih =>
    intro H' e1 u hv d
    have hs := hv _ (List.mem_cons_self ..) b rfl
    obtain ⟨h1, h2⟩ := ih e1 (u.less (u.ne hs) fun z e2 => by cases e2; exact u.shut b y hs hb) (fun v h => hv v (List.mem_cons_of_mem _ h)) d
    exact ⟨.dec (by rw [u.get hs]; exact hb) h0 (by rw [Heap.set_comm _ (Ne.symm (u.ne hs))]; exact h1), h2⟩
  | @free H b vs y r hb h0 _ ih =>
    intro H' e1 u hv d
    have hs := hv _ (List.mem_cons_self ..) b rfl
    obtain ⟨h1, h2⟩ := ih e1 (u.less (u.ne hs) fun z e2 => by cases e2) (fun v h => (List.mem_append.1 h).elim (u.shut b y hs hb v)
      fun h => hv v (List.mem_cons_of_mem _ h)) d
    exact ⟨.free (by rw [u.get hs]; exact hb) h0 (by rw [Heap.set_comm _ (Ne.symm (u.ne hs))]; exact h1), h2⟩

/-- What is said of a run whose object `a` nobody sees. -/
def Frames (P : Prog) (n : Nat) : Conf → Out → Prop
  | .call f H vs, r => r ≠ .bad → ∀ S a c, Unseen P S H a c → (∀ v, v ∈ vs → Sees S v) → ∀ d, Run P n (.call f (H.set a (some d)) vs) (r.at a d) ∧
      ∀ H' v, r = .ok H' v → ∃ S', (∀ b, S b → S' b) ∧ Unseen P S' H' a c ∧ Sees S' v
  | .code g H e is t, r => r ≠ .bad → ∀ S a c, Unseen P S H a c → (∀ x, Sees S (e x)) → ∀ d, Run P n (.code g (H.set a (some d)) e is t) (r.at a d) ∧
      ∀ H' v, r = .ok H' v → ∃ S', (∀ b, S b → S' b) ∧ Unseen P S' H' a c ∧ Sees S' v

theorem heldV_sees {ps vs} (hv : ∀ v, v ∈ vs → Sees S v) : ∀ v, v ∈ heldV ps vs → Sees S v := fun v h => hv v (heldV_mem h)

theorem tagOf_frame (u : Unseen P S H a c) {v} (hv : Sees S v) (d) : tagOf (H.set a (some d)) v = tagOf H v := by
  cases v with
  | imm n => rfl
  | ptr b => simp only [tagOf, u.get (hv b rfl)]

/-- **The frame.** A run does the same whatever is in an object that it can't get to, and leaves that as it is. -/
theorem frame (hL : Reached P) {n cf r} (hr : Run P n cf r) : Frames P n cf r := by
  have conf : ∀ {S : Nat → Prop} {a : Nat} {c : Cell} {r : Out}, (∀ H' v, r ≠ .ok H' v) →
      ∀ H' v, r = .ok H' v → ∃ S', (∀ b, S b → S' b) ∧ Unseen P S' H' a c ∧ Sees S' v := fun h H' v e => absurd e (h H' v)
  have wider : ∀ {S S1 : Nat → Prop} {a : Nat} {c : Cell} {r : Out}, (∀ b, S b → S1 b) →
      (∀ H' v, r = .ok H' v → ∃ S', (∀ b, S1 b → S' b) ∧ Unseen P S' H' a c ∧ Sees S' v) →
      ∀ H' v, r = .ok H' v → ∃ S', (∀ b, S b → S' b) ∧ Unseen P S' H' a c ∧ Sees S' v := fun h1 h H' v e => by
    obtain ⟨S2, h2, h3⟩ := h H' v e; exact ⟨S2, fun b hb => h2 b (h1 b hb), h3⟩
  induction hr with
  | @stop cf => cases cf <;> exact fun _ _ _ _ _ _ _ => ⟨.stop, conf (by simp)⟩
  | dangling | unheld | bad | callBad | applyDangling | setBad | setTagBad | ssetBad | incBad | decBad | delBad | caseBad => exact fun h => absurd rfl h
  | fn hg hl ha _ ih =>
    intro hb S a c u hv d
    obtain ⟨h1, h2⟩ := ih hb S a c u (.bindAll (fun _ => .imm 0) hv) d
    exact ⟨.fn hg hl ha h1, h2⟩
  | misgiven h1 => exact fun _ _ _ _ _ _ _ => ⟨.misgiven h1, conf (by simp)⟩
  | miscounted h1 => exact fun _ _ _ _ _ _ _ => ⟨.miscounted h1, conf (by simp)⟩
  | extern hf ha hl hh hx =>
    intro _ S a c u hv d
    obtain ⟨h1, h2⟩ := hL.extern hx u hv d
    refine ⟨.extern hf ha hl (fun b hb => ?_) h1, fun _ _ e => by cases e; exact h2⟩
    rw [u.get (heldV_sees hv _ hb b rfl)]; exact hh b hb
  | confused hx => intro _ S a c u hv d; exact ⟨.confused (eval_frame u (fun x _ => hv x) hx (by simp) d).1, conf (by simp)⟩
  | bind hx ho _ ih =>
    intro hb S a c u hv d
    obtain ⟨h1, h2⟩ := eval_frame u (fun x _ => hv x) hx (by simp) d
    obtain ⟨S1, h2, h3, h4⟩ := h2 _ _ rfl
    obtain ⟨h5, h6⟩ := ih hb S1 a c h3 (.upd (fun x => (hv x).mono h2) h4) d
    exact ⟨.bind h1 ho h5, wider h2 h6⟩
  | callConfused _ ih => intro _ S a c u hv d; exact ⟨.callConfused (ih (by simp) S a c u (.args hv _) d).1, conf (by simp)⟩
  | callMore _ ih => intro _ S a c u hv d; exact ⟨.callMore (ih (by simp) S a c u (.args hv _) d).1, conf (by simp)⟩
  | call _ ho _ ih1 ih2 =>
    intro hb S a c u hv d
    obtain ⟨h1, h2⟩ := ih1 (by simp) S a c u (.args hv _) d
    obtain ⟨S1, h2, h3, h4⟩ := h2 _ _ rfl
    obtain ⟨h5, h6⟩ := ih2 hb S1 a c h3 (.upd (fun x => (hv x).mono h2) h4) d
    exact ⟨.call h1 ho h5, wider h2 h6⟩
  | callMistyped _ hp ih => intro _ S a c u hv d; exact ⟨.callMistyped (ih (by simp) S a c u (.args hv _) d).1 hp, conf (by simp)⟩
  | apply hx ho _ ih =>
    intro hb S a c u hv d
    obtain ⟨h1, S1, h2, h3, h4⟩ := hL.apply hx u (.args hv _) d
    obtain ⟨h5, h6⟩ := ih hb S1 a c h3 (.upd (fun x => (hv x).mono h2) h4) d
    exact ⟨.apply h1 ho h5, wider h2 h6⟩
  | applyMistyped hx hp => intro _ S a c u hv d; exact ⟨.applyMistyped (hL.apply hx u (.args hv _) d).1 hp, conf (by simp)⟩
  | mistyped hx hp => intro _ S a c u hv d; exact ⟨.mistyped (eval_frame u (fun x _ => hv x) hx (by simp) d).1 hp, conf (by simp)⟩
  | jdecl _ ih => intro hb S a c u hv d; obtain ⟨h1, h2⟩ := ih hb S a c u hv d; exact ⟨.jdecl h1, h2⟩
  | @set _ fn H e x i y is t b y' r hx hc h1 hi _ ih =>
    intro hb0 S a c u hv d
    have hb := hv x b hx
    have u' := u.less (u.ne hb) (n := some { y' with fields := y'.fields.set i (e.arg y) }) fun z e2 => by
      cases e2
      intro v hm
      rcases List.mem_or_eq_of_mem_set hm with h2 | h2
      · exact u.shut b y' hb hc v h2
      · subst h2; exact .arg hv y
    obtain ⟨h3, h4⟩ := ih hb0 S a c u' hv d
    exact ⟨.set hx (by rw [u.get hb]; exact hc) h1 hi (by rw [Heap.set_comm _ (Ne.symm (u.ne hb))]; exact h3), h4⟩
  | @setConfused fn H e x i y is t h1 =>
    intro _ S a c u hv d
    exact ⟨.setConfused fun b x' h2 h3 => h1 b x' h2 (by rw [u.get (hv x b h2)] at h3; exact h3), conf (by simp)⟩
  | @setTag _ fn H e x k is t b y' r hx hc h1 _ ih =>
    intro hb0 S a c u hv d
    have hb := hv x b hx
    obtain ⟨h3, h4⟩ := ih hb0 S a c (u.less (u.ne hb) fun z e2 => by cases e2; exact u.shut b y' hb hc) hv d
    exact ⟨.setTag hx (by rw [u.get hb]; exact hc) h1 (by rw [Heap.set_comm _ (Ne.symm (u.ne hb))]; exact h3), h4⟩
  | setTagImm h1 => exact fun _ _ _ _ _ _ _ => ⟨.setTagImm h1, conf (by simp)⟩
  | @sset _ fn H e x k y is t b y' n w r hx hc h1 h2 h5 _ ih =>
    intro hb0 S a c u hv d
    have hb := hv x b hx
    obtain ⟨h3, h4⟩ := ih hb0 S a c (u.less (u.ne hb) fun z e2 => by cases e2; exact u.shut b y' hb hc) hv d
    exact ⟨.sset hx (by rw [u.get hb]; exact hc) h1 h2 h5 (by rw [Heap.set_comm _ (Ne.symm (u.ne hb))]; exact h3), h4⟩
  | ssetConfused h1 => exact fun _ _ _ _ _ _ _ => ⟨.ssetConfused h1, conf (by simp)⟩
  | ssetImm h1 => exact fun _ _ _ _ _ _ _ => ⟨.ssetImm h1, conf (by simp)⟩
  | incImm hx _ ih => intro hb S a c u hv d; obtain ⟨h1, h2⟩ := ih hb S a c u hv d; exact ⟨.incImm hx h1, h2⟩
  | @incPers _ fn H e x n is t b y' r hx hc h0 _ ih =>
    intro hb S a c u hv d
    obtain ⟨h1, h2⟩ := ih hb S a c u hv d
    exact ⟨.incPers hx (by rw [u.get (hv x b hx)]; exact hc) h0 h1, h2⟩
  | @inc _ fn H e x n is t b y' r hx hc h0 _ ih =>
    intro hb0 S a c u hv d
    have hb := hv x b hx
    obtain ⟨h3, h4⟩ := ih hb0 S a c (u.less (u.ne hb) fun z e2 => by cases e2; exact u.shut b y' hb hc) hv d
    exact ⟨.inc hx (by rw [u.get hb]; exact hc) h0 (by rw [Heap.set_comm _ (Ne.symm (u.ne hb))]; exact h3), h4⟩
  | @dec _ fn H e x n is t H1 r hd _ ih =>
    intro hb S a c u hv d
    obtain ⟨h1, u'⟩ := drop_frame hd rfl u (fun v h => by rw [List.eq_of_mem_replicate h]; exact hv x) d
    obtain ⟨h3, h4⟩ := ih hb S a c u' hv d
    exact ⟨.dec h1 h3, h4⟩
  | delImm hx _ ih => intro hb S a c u hv d; obtain ⟨h1, h2⟩ := ih hb S a c u hv d; exact ⟨.delImm hx h1, h2⟩
  | @del _ fn H e x is t b y' r hx hc h0 _ ih =>
    intro hb0 S a c u hv d
    have hb := hv x b hx
    obtain ⟨h3, h4⟩ := ih hb0 S a c (u.less (u.ne hb) fun z e2 => by cases e2) hv d
    exact ⟨.del hx (by rw [u.get hb]; exact hc) h0 (by rw [Heap.set_comm _ (Ne.symm (u.ne hb))]; exact h3), h4⟩
  | ret ho => intro _ S a c u hv d; exact ⟨.ret ho, fun _ _ e => by cases e; exact ⟨S, fun _ h => h, u, .arg hv _⟩⟩
  | retConfused h1 h2 => exact fun _ _ _ _ _ _ _ => ⟨.retConfused h1 h2, conf (by simp)⟩
  | unreachable => exact fun _ _ _ _ _ _ _ => ⟨.unreachable, conf (by simp)⟩
  | jmp hb hl _ ih =>
    intro hb0 S a c u hv d
    obtain ⟨h1, h2⟩ := ih hb0 S a c u (.bindAll hv (.args hv _)) d
    exact ⟨.jmp hb hl h1, h2⟩
  | lost h1 => exact fun _ _ _ _ _ _ _ => ⟨.lost h1, conf (by simp)⟩
  | caseCtor ht hp _ ih =>
    intro hb S a c u hv d
    obtain ⟨h1, h2⟩ := ih hb S a c u hv d
    exact ⟨.caseCtor ((tagOf_frame u (hv _) d).trans ht) hp h1, h2⟩
  | caseDefault ht hp _ ih =>
    intro hb S a c u hv d
    obtain ⟨h1, h2⟩ := ih hb S a c u hv d
    exact ⟨.caseDefault ((tagOf_frame u (hv _) d).trans ht) hp h1, h2⟩
  | caseNone ht hp => intro _ S a c u hv d; exact ⟨.caseNone ((tagOf_frame u (hv _) d).trans ht) hp, conf (by simp)⟩
  | caseKind ht hp hk => intro _ S a c u hv d; exact ⟨.caseKind ((tagOf_frame u (hv _) d).trans ht) hp hk, conf (by simp)⟩

end

end Own
