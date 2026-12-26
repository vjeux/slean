import Own.State

/-! # Every state has an outcome

A theorem about all runs says nothing of a state in which nothing can be done: the only run from there is one that is stopped at once.
There is no such state. From any, with any code, a run goes on for as long as one likes, or it ends, or it goes `bad` or `confused`. -/

namespace Own

/-- From some address on there is nothing. -/
def Bounded (H : Heap) : Prop := ∃ top, ∀ a, top ≤ a → H a = none

/-- What `goes_on` needs of the world: code compiled elsewhere returns something. (Where it does not, a run waits for it for ever.) -/
structure Answers (P : Prog) : Prop where
  sig : ∀ f g, P.fns f = some g → P.sig f = g.sig
  extern : ∀ f H vs, P.fns f = none → Bounded H → ∃ H' v, P.extern f H vs H' v ∧ Bounded H'
  apply : ∀ H vs, Bounded H → ∃ H' v, P.apply H vs H' v ∧ Bounded H'

/-- A run that is stopped after `n` functions and join points or more, or one that is not stopped. -/
def RunsOn (P : Prog) (n : Nat) (c : Conf) : Prop :=
  ∃ m r, Run P m c r ∧ (r = .more → n ≤ m) ∧ ∀ H v, r = .ok H v → Bounded H

theorem Bounded.free {H} (h : Bounded H) : ∃ a, H a = none := by obtain ⟨top, h⟩ := h; exact ⟨top, h top (Nat.le_refl _)⟩

theorem Bounded.set {H} (h : Bounded H) (a : Nat) (c : Option Cell) : Bounded (H.set a c) := by
  obtain ⟨top, h⟩ := h
  refine ⟨max top (a + 1), fun b hb => ?_⟩
  rw [Heap.set_ne _ _ (by omega)]; exact h b (by omega)

/-! ## Releasing comes to an end -/

/-- How many objects there are below `top`. -/
def objects (H : Heap) : Nat → Nat
  | 0 => 0
  | n + 1 => objects H n + if (H n).isSome then 1 else 0

theorem objects_same {H : Heap} {a c c'} (h : H a = some c) : ∀ top, objects (H.set a (some c')) top = objects H top
  | 0 => rfl
  | n + 1 => by
    simp only [objects, objects_same h n]
    by_cases e : n = a
    · subst e; simp [h]
    · rw [Heap.set_ne _ _ e]

theorem objects_less {H : Heap} {a c} (h : H a = some c) : ∀ top, objects (H.set a none) top + (if a < top then 1 else 0) = objects H top
  | 0 => rfl
  | n + 1 => by
    have ih := objects_less h n
    simp only [objects]
    by_cases e : n = a
    · subst e; simp [h] at ih ⊢; exact ih
    · rw [Heap.set_ne _ _ e]
      by_cases h1 : a < n
      · have h2 : a < n + 1 := by omega
        simp only [h1, h2, ite_true] at ih ⊢; omega
      · have h2 : ¬ a < n + 1 := by omega
        simp only [h1, h2, ite_false] at ih ⊢; omega

theorem drop_total (top : Nat) (H : Heap) (vs : List V) (h : ∀ a, top ≤ a → H a = none) :
    ∃ r, Drop H vs r ∧ ∀ H', r = some H' → Bounded H' := by
  match vs with
  | [] => exact ⟨_, .nil H, fun H' e => by cases e; exact ⟨top, h⟩⟩
  | .imm n :: vs =>
    obtain ⟨r, h1, h2⟩ := drop_total top H vs h
    exact ⟨r, .imm h1, h2⟩
  | .ptr a :: vs =>
    cases hc : H a with
    | none => exact ⟨none, .dead hc, fun _ e => by cases e⟩
    | some c =>
      have ha : a < top := by
        rcases Nat.lt_or_ge a top with h1 | h1
        · exact h1
        · rw [h a h1] at hc; cases hc
      have keep : ∀ c' b, top ≤ b → H.set a c' b = none := fun c' b hb => by
        rw [Heap.set_ne _ _ (by omega)]; exact h b hb
      match hk : c.count with
      | 0 =>
        obtain ⟨r, h1, h2⟩ := drop_total top H vs h
        exact ⟨r, .pers hc hk h1, h2⟩
      | 1 =>
        have hl : objects (H.set a none) top < objects H top := by
          have := objects_less hc top; simp only [ha, ite_true] at this; omega
        obtain ⟨r, h1, h2⟩ := drop_total top (H.set a none) (c.fields ++ vs) (keep _)
        exact ⟨r, .free hc hk h1, h2⟩
      | k + 2 =>
        have hl := objects_same (c' := { c with count := k + 1 }) hc top
        obtain ⟨r, h1, h2⟩ := drop_total top (H.set a (some { c with count := k + 1 })) vs (keep _)
        exact ⟨r, .dec hc hk h1, h2⟩
termination_by (objects H top, vs.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.left _ _ hl
  · rw [hl]; exact Prod.Lex.right _ (by simp)

/-! ## An expression has a value, or goes wrong -/

theorem eval_total {P : Prog} {H : Heap} (e : Env) (ex : Expr) (h : Bounded H) (hc : ∀ f ys, ex ≠ .call f ys) (ha : ∀ y ys, ex ≠ .ap y ys) :
    (∃ H' v, Eval P H e ex (.ok H' v) ∧ Bounded H') ∨ Eval P H e ex .bad ∨ Eval P H e ex .confused := by
  obtain ⟨a, free⟩ := h.free
  cases ex with
  | ctor t r ys => cases r with
    | false => exact .inl ⟨_, _, .imm, h⟩
    | true => exact .inl ⟨_, _, .ctor (w := fun _ => 0) free, h.set ..⟩
  | frame x t ys => exact .inl ⟨_, _, .frame (w := fun _ => 0) free, h.set ..⟩
  | reuse x t ys l =>
    cases hx : e x with
    | imm n => cases hl : l.cell with
      | false => exact .inl ⟨_, _, .reuseNew (w := fun _ => 0) hx hl free, h.set ..⟩
      | true => exact .inr (.inl (.reuseNone hx hl))
    | ptr b =>
      by_cases hb : ∃ c, H b = some c ∧ c.count = 1 ∧ c.tag.2 = t.2
      · obtain ⟨c, h1, h2, h3⟩ := hb
        by_cases hl : l.as c t (ys.map e.arg)
        · exact .inl ⟨_, _, .reuse hx h1 h2 h3 hl, h.set ..⟩
        · exact .inr (.inl (.reuseOther hx h1 hl))
      · exact .inr (.inl (.reuseBad hx fun c h1 h2 h3 => hb ⟨c, h1, h2, h3⟩))
  | proj i x =>
    cases hx : e x with
    | imm n => exact .inr (.inr (.projImm hx))
    | ptr b => cases hb : H b with
      | none => exact .inr (.inl (.projDead hx hb))
      | some c => cases hf : c.fields[i]? with
        | none => exact .inr (.inr (.projNone hx hb hf))
        | some v => exact .inl ⟨_, _, .proj hx hb hf, h⟩
  | elem d x i =>
    cases hx : e x with
    | imm n => exact .inr (.inr (.elemImm hx))
    | ptr b => cases hb : H b with
      | none => exact .inr (.inl (.elemDead hx hb))
      | some c =>
        by_cases hf : ∃ n v, e.arg i = .imm n ∧ c.fields[n]? = some v
        · obtain ⟨n, v, h1, h2⟩ := hf; exact .inl ⟨_, _, .elem hx hb h1 h2, h⟩
        · have hf : ∀ n, e.arg i = .imm n → c.fields[n]? = none := fun n h1 => by
            cases h2 : c.fields[n]? with
            | none => rfl
            | some v => exact absurd ⟨n, v, h1, h2⟩ hf
          cases ho : oneMore H (e.arg d) with
          | none => exact .inr (.inl (.elemElseDead hx hb hf ho))
          | some H' =>
            refine .inl ⟨_, _, .elemElse hx hb hf ho, ?_⟩
            unfold oneMore at ho
            split at ho
            · cases ho; exact h
            · obtain ⟨c, _, h2⟩ := Option.map_eq_some_iff.1 ho
              subst h2; split
              · exact h
              · exact h.set ..
  | scalar k x =>
    cases hx : e x with
    | imm n => cases k with
      | zero => exact .inl ⟨_, _, .scalarImm hx, h⟩
      | succ k => exact .inr (.inr (.scalarNone hx))
    | ptr b => cases hb : H b with
      | none => exact .inr (.inl (.scalarDead hx hb))
      | some c => exact .inl ⟨_, _, .scalar hx hb, h⟩
  | const f => exact .inl ⟨_, _, .const, h⟩
  | interp f => exact .inl ⟨_, _, .interp, h⟩
  | call f ys => exact absurd rfl (hc f ys)
  | pap f ys => exact .inl ⟨_, _, .pap free, h.set ..⟩
  | ap y ys => exact absurd rfl (ha y ys)
  | leaf s => exact .inl ⟨_, _, .leaf (t := (0, 0)) free, h.set ..⟩
  | boxed l k x => cases hx : e x with
    | imm n => exact .inl ⟨_, _, .boxed (w := fun _ => n) hx free rfl, h.set ..⟩
    | ptr b => exact .inr (.inr (.boxedPtr hx))
  | unbox l k x => cases hx : e x with
    | imm n => exact .inr (.inr (.unboxImm hx))
    | ptr b => cases hb : H b with
      | none => exact .inr (.inl (.unboxDead hx hb))
      | some c =>
        by_cases ht : c.tag = (0, l) ∧ c.fields = []
        · exact .inl ⟨_, _, .unbox hx hb ht, h⟩
        · exact .inr (.inr (.unboxOther hx hb ht))
  | num n => exact .inl ⟨_, _, .num, h⟩
  | small x => cases hx : e x with
    | imm n => exact .inl ⟨_, _, .small hx, h⟩
    | ptr b => exact .inr (.inr (.smallPtr hx))
  | isShared x => cases hx : e x with
    | imm n => exact .inr (.inr (.isSharedImm hx))
    | ptr b => cases hb : H b with
      | none => exact .inr (.inl (.isSharedDead hx hb))
      | some c => exact .inl ⟨_, _, .isShared hx hb, h⟩

/-! ## Code -/

theorem pick_smaller {t : Nat} : ∀ {as : List Alt} {a}, pick t as = some a → (∀ k r b, a = .ctor k r b → sizeOf b < sizeOf as) ∧
    ∀ b, a = .default b → sizeOf b < sizeOf as
  | [], _, h => by simp [pick] at h
  | a' :: as, a, h => by
    have more : pick t as = some a → (∀ k r b, a = .ctor k r b → sizeOf b < sizeOf (a' :: as)) ∧
        ∀ b, a = .default b → sizeOf b < sizeOf (a' :: as) := fun h => by
      obtain ⟨h1, h2⟩ := pick_smaller h
      exact ⟨fun k r b e => by have := h1 k r b e; simp; omega, fun b e => by have := h2 b e; simp; omega⟩
    have this : a' = a → (∀ k r b, a = .ctor k r b → sizeOf b < sizeOf (a' :: as)) ∧
        ∀ b, a = .default b → sizeOf b < sizeOf (a' :: as) := fun e => by
      subst e; exact ⟨fun k r b e => by subst e; simp; omega, fun b e => by subst e; simp; omega⟩
    cases a' with
    | ctor k r b =>
      simp only [pick] at h
      split at h
      · exact this (Option.some.inj h)
      · exact more h
    | default b =>
      simp only [pick] at h
      cases hp : pick t as with
      | some a1 => rw [hp] at h; exact more (hp.trans h)
      | none => rw [hp] at h; exact this (Option.some.inj h)

theorem RunsOn.lift {P : Prog} {n c c'} (h : RunsOn P n c) (f : ∀ m r, Run P m c r → Run P m c' r) : RunsOn P n c' := by
  obtain ⟨m, r, h1, h2⟩ := h; exact ⟨m, r, f m r h1, h2⟩

theorem RunsOn.end' {P : Prog} {n c r} (h : Run P 0 c r) (h1 : r = .bad ∨ r = .confused) : RunsOn P n c :=
  ⟨0, r, h, fun e => by subst e; simp at h1, fun H v e => by subst e; simp at h1⟩

theorem code_goes {P : Prog} (hP : Answers P) {n : Nat} (ih : ∀ g H e is t, Bounded H → RunsOn P n (.code g H e is t))
    (hcall : ∀ f H vs, Bounded H → RunsOn P (n + 1) (.call f H vs)) (g : Fn) (is : List Instr) (t : Term) (H : Heap) (e : Env)
    (h : Bounded H) : RunsOn P (n + 1) (.code g H e is t) := by
  match is with
  | [] => match t with
    | .ret a =>
      by_cases ha : isPtr (e.arg a) = true → g.sig.ret = true
      · exact ⟨0, _, .ret ha, by simp, fun H' v he => by cases he; exact h⟩
      · simp only [Classical.not_imp, Bool.not_eq_true] at ha
        exact .end' (.retConfused ha.1 ha.2) (.inr rfl)
    | .unreachable => exact .end' .unreachable (.inr rfl)
    | .jmp j ys =>
      by_cases hb : ∃ b, (blocksB g.body).find? (·.j == j) = some b ∧ b.params.length = ys.length
      · obtain ⟨b, h1, h2⟩ := hb
        obtain ⟨m, r, h3, h4, h5⟩ := ih g H (bindAll e b.params (ys.map e.arg)) b.body.is b.body.tm h
        exact ⟨m + 1, r, .jmp h1 h2 h3, fun e => Nat.succ_le_succ (h4 e), h5⟩
      · exact .end' (.lost fun b h1 h2 => hb ⟨b, h1, h2⟩) (.inr rfl)
    | .case x as =>
      cases ht : tagOf H (e x) with
      | none =>
        cases hx : e x with
        | imm k => rw [hx] at ht; simp [tagOf] at ht
        | ptr a =>
          rw [hx] at ht
          exact .end' (.caseBad hx (by simpa [tagOf] using ht)) (.inl rfl)
      | some k =>
        obtain ⟨k, p⟩ := k
        cases hp : pick k.1 as with
        | none => exact .end' (.caseNone ht hp) (.inr rfl)
        | some a =>
          have hs := pick_smaller hp
          cases a with
          | default b =>
            have hs := hs.2 b rfl
            cases b with
            | mk is t => exact (code_goes hP ih hcall g is t H e h).lift fun _ _ h => .caseDefault ht hp h
          | ctor k' r b =>
            have hs := hs.1 k' r b rfl
            by_cases hk : (k, p) = (k', r)
            · cases hk
              cases b with
              | mk is t => exact (code_goes hP ih hcall g is t H e h).lift fun _ _ h => .caseCtor ht hp h
            · exact .end' (.caseKind ht hp hk) (.inr rfl)
  | i :: is =>
    have next : ∀ H e, Bounded H → RunsOn P (n + 1) (.code g H e is t) := fun H e h => code_goes hP ih hcall g is t H e h
    match i with
    | .vdecl x o ex =>
      by_cases hc : ∃ f ys, ex = .call f ys
      · obtain ⟨f, ys, rfl⟩ := hc
        obtain ⟨m, r, h1, h2, h3⟩ := hcall f H (ys.map e.arg) h
        cases r with
        | bad => exact ⟨m, _, .callBad h1, by simp, by simp⟩
        | confused => exact ⟨m, _, .callConfused h1, by simp, by simp⟩
        | more => exact ⟨m, _, .callMore h1, h2, by simp⟩
        | ok H' v =>
          by_cases ho : isPtr v = true → o = true
          · obtain ⟨m', r, h4, h5, h6⟩ := next H' (upd e x v) (h3 H' v rfl)
            exact ⟨m + m', r, .call h1 ho h4, fun e => by have := h5 e; omega, h6⟩
          · simp only [Classical.not_imp, Bool.not_eq_true] at ho
            obtain ⟨h4, rfl⟩ := ho
            exact ⟨m, _, .callMistyped h1 h4, by simp, by simp⟩
      by_cases ha : ∃ y ys, ex = .ap y ys
      · obtain ⟨y, ys, rfl⟩ := ha
        obtain ⟨H', v, h1, h2⟩ := hP.apply H ((Arg.var y :: ys).map e.arg) h
        by_cases ho : isPtr v = true → o = true
        · exact (next H' (upd e x v) h2).lift fun _ _ h => .apply h1 ho h
        · simp only [Classical.not_imp, Bool.not_eq_true] at ho
          obtain ⟨h4, rfl⟩ := ho
          exact .end' (.applyMistyped h1 h4) (.inr rfl)
      rcases eval_total (P := P) e ex h (fun f ys h => hc ⟨f, ys, h⟩) (fun y ys h => ha ⟨y, ys, h⟩) with ⟨H', v, h1, h2⟩ | h1 | h1
      · by_cases ho : isPtr v = true → o = true
        · exact (next H' (upd e x v) h2).lift fun _ _ h => .bind h1 ho h
        · simp only [Classical.not_imp, Bool.not_eq_true] at ho
          obtain ⟨h4, rfl⟩ := ho
          exact .end' (.mistyped h1 h4) (.inr rfl)
      · exact .end' (.bad h1) (.inl rfl)
      · exact .end' (.confused h1) (.inr rfl)
    | .jdecl j ps b => exact (next H e h).lift fun _ _ h => .jdecl h
    | .set x i y =>
      by_cases hf : ∀ a c, e x = .ptr a → H a = some c → c.fields.length ≤ i
      · exact .end' (.setConfused hf) (.inr rfl)
      cases hx : e x with
      | imm k => exact absurd (fun a c h1 => by rw [hx] at h1; cases h1) hf
      | ptr a =>
        by_cases hb : ∃ c, H a = some c ∧ c.count = 1
        · obtain ⟨c, h1, h2⟩ := hb
          have hi : i < c.fields.length := by
            rcases Nat.lt_or_ge i c.fields.length with h3 | h3
            · exact h3
            · exact absurd (fun a' c' h4 h5 => by rw [hx] at h4; cases h4; rw [h1] at h5; cases h5; exact h3) hf
          exact (next _ e (h.set ..)).lift fun _ _ h => .set hx h1 h2 hi h
        · exact .end' (.setBad hx fun c h1 h2 => hb ⟨c, h1, h2⟩) (.inl rfl)
    | .setTag x k => cases hx : e x with
      | imm k => exact .end' (.setTagImm hx) (.inr rfl)
      | ptr a =>
        by_cases hb : ∃ c, H a = some c ∧ c.count = 1
        · obtain ⟨c, h1, h2⟩ := hb; exact (next _ e (h.set ..)).lift fun _ _ h => .setTag hx h1 h2 h
        · exact .end' (.setTagBad hx fun c h1 h2 => hb ⟨c, h1, h2⟩) (.inl rfl)
    | .sset x k y => cases hx : e x with
      | imm k => exact .end' (.ssetImm hx) (.inr rfl)
      | ptr a => cases hy : e y with
        | ptr b => exact .end' (.ssetConfused hy) (.inr rfl)
        | imm v =>
          by_cases hb : ∃ c, H a = some c ∧ c.count = 1
          · obtain ⟨c, h1, h2⟩ := hb; exact (next _ e (h.set ..)).lift fun _ _ h => .sset hx h1 h2 hy wrote_upd h
          · exact .end' (.ssetBad hx fun c h1 h2 => hb ⟨c, h1, h2⟩) (.inl rfl)
    | .inc x k => cases hx : e x with
      | imm m => exact (next H e h).lift fun _ _ h => .incImm hx h
      | ptr a => cases hc : H a with
        | none => exact .end' (.incBad hx hc) (.inl rfl)
        | some c =>
          by_cases h0 : c.count = 0
          · exact (next H e h).lift fun _ _ h => .incPers hx hc h0 h
          · exact (next _ e (h.set ..)).lift fun _ _ h => .inc hx hc h0 h
    | .dec x k =>
      obtain ⟨top, h1⟩ := h
      obtain ⟨r, h2, h3⟩ := drop_total top H (List.replicate k (e x)) h1
      cases r with
      | none => exact .end' (.decBad h2) (.inl rfl)
      | some H' => exact (next H' e (h3 H' rfl)).lift fun _ _ h => .dec h2 h
    | .del x => cases hx : e x with
      | imm m => exact (next H e h).lift fun _ _ h => .delImm hx h
      | ptr a =>
        by_cases hb : ∃ c, H a = some c ∧ c.count = 1
        · obtain ⟨c, h1, h2⟩ := hb; exact (next _ e (h.set ..)).lift fun _ _ h => .del hx h1 h2 h
        · exact .end' (.delBad hx fun c h1 h2 => hb ⟨c, h1, h2⟩) (.inl rfl)
termination_by sizeOf is + sizeOf t
decreasing_by all_goals simp_wf; first | omega | (simp at hs; omega)

theorem call_goes {P : Prog} (hP : Answers P) {n : Nat} (ih : ∀ g H e is t, Bounded H → RunsOn P n (.code g H e is t))
    (f : String) (H : Heap) (vs : List V) (h : Bounded H) : RunsOn P (n + 1) (.call f H vs) := by
  by_cases hl : (P.sig f).params.length = vs.length
  case neg => exact .end' (.miscounted hl) (.inr rfl)
  cases ha : argsOk (P.sig f).params vs with
  | false => exact .end' (.misgiven ha) (.inr rfl)
  | true => cases hf : P.fns f with
    | some g =>
      obtain ⟨m, r, h1, h2, h3⟩ := ih g H (bindAll (fun _ => .imm 0) g.sig.params vs) g.body.is g.body.tm h
      exact ⟨m + 1, r, .fn hf (by rw [← hP.sig f g hf]; exact hl) ha h1, fun e => Nat.succ_le_succ (h2 e), h3⟩
    | none =>
      by_cases hh : HeldIn H (heldV (P.sig f).params vs)
      case neg => exact .end' (.unheld hf ha hl hh) (.inl rfl)
      obtain ⟨H', v, h1, h2⟩ := hP.extern f H vs hf h
      exact ⟨0, _, .extern hf ha hl hh h1, by simp, fun _ _ e => by cases e; exact h2⟩

/-- **Every state has an outcome.** From a call of any function, or any code, checked or not, there is a run of any length, or one
that ends, or one that goes `bad` or `confused`. -/
theorem goes_on {P : Prog} (hP : Answers P) (n : Nat) (c : Conf) (h : Bounded (match c with | .code _ H _ _ _ => H | .call _ H _ => H)) :
    ∃ m r, Run P m c r ∧ (r = .more → n ≤ m) := by
  have key : ∀ n, (∀ g H e is t, Bounded H → RunsOn P n (.code g H e is t)) ∧ ∀ f H vs, Bounded H → RunsOn P n (.call f H vs) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ _ _ _ _ => ⟨0, _, .stop, fun _ => Nat.le_refl _, by simp⟩, fun _ _ _ _ => ⟨0, _, .stop, fun _ => Nat.le_refl _, by simp⟩⟩
    | succ n ih =>
      have hc := call_goes hP ih.1
      exact ⟨fun g H e is t h => code_goes hP ih.1 hc g is t H e h, hc⟩
  cases c with
  | code g H e is t => obtain ⟨m, r, h1, h2, _⟩ := (key n).1 g H e is t h; exact ⟨m, r, h1, h2⟩
  | call f H vs => obtain ⟨m, r, h1, h2, _⟩ := (key n).2 f H vs h; exact ⟨m, r, h1, h2⟩

end Own

#print axioms Own.goes_on
