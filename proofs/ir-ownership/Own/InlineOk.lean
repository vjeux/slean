import Own.InlineStep

/-! # Calls replaced by the callee's code change nothing a program does -/

namespace Own
open Tie Inl

section
variable {P Q : Prog} {c : Inl} {g : Fn} {n N : Nat} {H H1 : Heap} {F : Nat → List V} {W : Outside} {e e' e0 : Env}
  {is js is0 : List Instr} {t u t0 : Term} {r : Out} {pl : Option Place} {m m' : Ties} {i : Instr}

/-- A place where the new code has the callee's. -/
theorem walk_place {p o ys} (hj : ∀ j js', js = j :: js' → isJ j = false) (hi : isJ i = false) (hp : placeOf c pl i = some (p, o, ys))
    (hw : c.walk (n + 1) pl m (i :: is) t js u = true) :
    ∃ g m', c.fnAt (some p) = some g ∧ within p.m m = true ∧ p.num = !(o && g.sig.ret) ∧ Rest c p is t ∧
      given' m [] g.sig.params ys = some m' ∧ c.walk n (some p) m' g.body.is g.body.tm js u = true := by
  have key : placeOk c (c.walk n) m p o ys is t js u = true := by
    cases js with
    | nil => cases i <;> simp [isJ] at hi <;> rw [walk] at hw <;>
        first | (intros; rename_i h; cases h; done) | (rw [hp] at hw; exact hw)
    | cons j js =>
      have h1 := hj j js rfl
      cases i <;> simp [isJ] at hi <;> cases j <;> simp [isJ] at h1 <;> rw [walk] at hw <;>
        first | (intros; rename_i h; cases h; done) | (rw [hp] at hw; exact hw)
  unfold placeOk at key
  split at key
  · cases key
  rename_i g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at key
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := key
  split at h4
  · rename_i m' hm
    refine ⟨g, m', hg, h1, h2, ?_, hm, h4⟩
    unfold Rest
    unfold restOk at h3
    split at h3
    · rename_i hk
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h3
      obtain ⟨h3, h5⟩ := h3
      split at h5
      · rename_i y; simp only [hk]; exact ⟨h3, by rw [of_decide_eq_true h5]⟩
      · cases h5
    · rename_i k hk
      split at h3
      · rename_i b' hb
        split at h3
        · rename_i q hq
          simp only [hk]
          exact ⟨b', q, !o, n, hb, hq, fun h => by rw [h2]; simp only [Bool.not_eq_true'] at h; rw [h]; rfl, h3⟩
        · cases h3
      · cases h3
  · cases h4

theorem Chk.jmp {j ys b} (h : Chk P g H F W e [] (.jmp j ys)) (hb : (blocksB g.body).find? (·.j == j) = some b) :
    Onward P g H F W H (bindAll e b.params (ys.map e.arg)) b.body.is b.body.tm := by
  obtain ⟨cert, top, α, p, hg, hs, hq⟩ := h
  simp only [chkI, chkT] at hq
  obtain ⟨q, F1, L, α', h1, a1, s1⟩ := jump_ok hs hq hb
  exact ⟨F1, _, ⟨cert, top, α', q, hg, s1, cert_mem hg.certified h1 hb⟩, fun _ _ hp => hp.step hs a1⟩

theorem Chk.ret {a} (h : Chk P g H F W e [] (.ret a)) : Post H F W H (e.arg a) ∧ HeldRet g.sig.held H (e.arg a) := by
  obtain ⟨cert, top, α, p, hg, hs, hq⟩ := h
  simp only [chkI, chkT] at hq
  exact ret_ok hs hq

theorem Chk.ctor {x as k q b} (h : Chk P g H F W e [] (.case x as)) (ht : tagOf H (e x) = some (k, q))
    (hp : pick k.1 as = some (.ctor k q b)) : Onward P g H F W H e b.is b.tm := by
  obtain ⟨cert, top, α, p, hg, hs, hq⟩ := h
  simp only [chkI, chkT] at hq
  obtain ⟨w, h1, hq⟩ := bind_ok hq
  split at hq
  · obtain ⟨_, hm⟩ := pick_ctor hp
    obtain ⟨o, h2, h3⟩ := chkA_ctor hq hm
    obtain ⟨q', F1, e1, s1, a1⟩ := enter_ctor hs (var_ok hs h1) h2 ht
    have h4 := h3 q' e1
    rw [chkB_mk] at h4
    exact goes0 hg hs s1 a1 h4
  · cases hq

theorem Chk.default {x as k q b} (h : Chk P g H F W e [] (.case x as)) (ht : tagOf H (e x) = some (k, q))
    (hp : pick k.1 as = some (.default b)) : Onward P g H F W H e b.is b.tm := by
  obtain ⟨cert, top, α, p, hg, hs, hq⟩ := h
  simp only [chkI, chkT] at hq
  obtain ⟨w, h1, hq⟩ := bind_ok hq
  split at hq
  · have hn : k.1 ∉ named as := fun hn => by
      obtain ⟨k', r, b, h2⟩ := pick_named hn; rw [hp] at h2; cases h2
    obtain ⟨o, h2, h3⟩ := chkA_default hq (pick_default hp)
    obtain ⟨q', F1, e1, s1, a1⟩ := enter_default hs (var_ok hs h1) h2 ht hn
    have h4 := h3 q' e1
    rw [chkB_mk] at h4
    exact goes0 hg hs s1 a1 h4
  · cases hq

/-- `f` is in `Q` as the check allows: `P`'s, with the code of functions of `P` in the place of some calls. -/
structure Inlined (P Q : Prog) (f : String) (c : Inl) : Prop where
  old : P.fns f = some c.old
  new : Q.fns f = some c.new
  callees : ∀ g fn, (g, fn) ∈ c.fns → P.fns g = some fn
  ok : ∃ n, c.ok n = true

theorem Inlined.fn {f p} (h : Inlined P Q f c) (hg : c.fnAt (some p) = some g) : P.fns p.g = some g := by
  simp only [fnAt, Option.map_eq_some_iff] at hg
  obtain ⟨⟨g', fn⟩, h1, h2⟩ := hg
  have h3 := List.find?_some h1
  simp only [beq_iff_eq] at h3
  rw [← h3, ← h2]; exact h.callees _ _ (List.mem_of_find?_eq_some h1)

/-- What has to be shown of `n` steps of the new code at `js; u`. -/
def Shows (P : Prog) (c : Inl) (n : Nat) (H : Heap) (e' : Env) (js : List Instr) (u : Term) (r : Out) (first : Prop → Prop) : Prop :=
  ∀ fuel pl m is t g F W e e0 is0 t0, first (Apart c pl is js) → c.fnAt pl = some g → c.walk fuel pl m is t js u = true → Tied m e e' →
    Chk P g H F W e is t → Behind P c H F W e' e0 is0 t0 pl → Does P c g n H e is t e0 is0 t0 r pl

/-- What the old code does first: it passes declarations, and goes into a callee that the new code is in already. -/
theorem first_old {f} (hP : ProgOk P) (hf : Inlined P Q f c) (base : Shows P c n H e' js u r id) :
    Shows P c n H e' js u r fun _ => True := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hw; simp [walk] at hw
  | succ fuel ih =>
    intro pl m is t g F W e e0 is0 t0 _ hg hw hm hc hb
    cases is with
    | nil => exact base _ pl m [] t g F W e e0 is0 t0 (fun _ _ h => by cases h) hg hw hm hc hb
    | cons i is =>
      cases hi : isJ i with
      | true =>
        cases i <;> simp [isJ] at hi
        rw [walk_oldJ] at hw
        exact (ih pl m is t g F W e e0 is0 t0 trivial hg hw hm hc.jdecl hb).lift0 fun _ _ h => .jdecl h
      | false =>
        by_cases hj : ∃ j js', js = j :: js' ∧ isJ j = true
        · exact base _ pl m _ t g F W e e0 is0 t0 (fun _ _ h => by cases h; exact ⟨hi, .inl hj⟩) hg hw hm hc hb
        cases hp : placeOf c pl i with
        | none => exact base _ pl m _ t g F W e e0 is0 t0 (fun _ _ h => by cases h; exact ⟨hi, .inr hp⟩) hg hw hm hc hb
        | some q =>
          obtain ⟨p, o, ys⟩ := q
          obtain ⟨g1, m1, h1, h2, h3, h4, h5, h6⟩ := walk_place (fun j js' h => by
            cases h7 : isJ j with
            | false => rfl
            | true => exact absurd ⟨j, js', h, h7⟩ hj) hi hp hw
          -- it's a call that the function itself makes
          obtain ⟨x, rfl, rfl, hx⟩ : ∃ x, i = .vdecl x o (.call p.g ys) ∧ pl = none ∧ c.places.find? (·.x == x) = some p := by
            cases i <;> try (simp [placeOf] at hp; done)
            rename_i x o' ex
            cases ex <;> try (simp [placeOf] at hp; done)
            cases pl with
            | some _ => simp [placeOf] at hp
            | none =>
              simp only [placeOf] at hp
              obtain ⟨p', h7, h8⟩ := Option.bind_eq_some_iff.1 hp
              split at h8
              · rename_i h9; cases h8; exact ⟨x, by rw [h9], rfl, h7⟩
              · cases h8
          have hpx : p.x = x := by have := List.find?_some hx; simpa using this
          subst hpx
          simp only [fnAt, Option.some.injEq] at hg; subst hg
          have hfn := hf.fn h1
          have hsig := hP.sig _ _ hfn
          obtain ⟨F1, top1, W1, hl, hpre, hk⟩ := hc.call
          rw [hsig] at hl hpre
          obtain ⟨h7, h8⟩ := given_ok hm (m0 := []) (ec := fun _ => .imm 0) (fun _ h => by cases h) h5
          obtain ⟨cert, hg1⟩ := hP.fns _ _ hfn
          obtain ⟨q, α, s1, h9⟩ := fn_start hg1.certified hl h8 hpre
          have hret : p.num = false → o = true ∧ g1.sig.ret = true := fun h => by
            rw [h3] at h; simpa using h
          have := ih (some p) m1 g1.body.is g1.body.tm g1 F1 W1 _ e is t trivial h1 h6 h7 ⟨cert, _, _, _, hg1, s1, h9⟩
            ⟨hx, hm.within h2, ⟨h4, fun h g hg => by rw [h1] at hg; cases hg; exact (hret h).2⟩, fun H' v hp hh hv => by
              obtain ⟨F2, W2, h10, _⟩ := hk H' v ⟨hp, by rw [hsig]; exact hh _ h1⟩ fun h => (hret (hv h)).1
              exact ⟨F2, W2, h10⟩⟩
          have call : ∀ {k r}, Run P k (.code g1 H (bindAll (fun _ => .imm 0) g1.sig.params (ys.map e.arg)) g1.body.is g1.body.tm) r →
              Run P (k + 1) (.call p.g H (ys.map e.arg)) r := fun h => .fn hfn hl (by rw [hsig]; exact h8) h
          rcases this with ⟨h10, k, h11, h12⟩ | ⟨n1, n2, H', v, h10, h11, h12, h13⟩
          · refine ⟨k + 1, old_mono h11 (Nat.le_succ k), ?_⟩
            cases r with
            | ok H' v => exact absurd rfl (h10 H' v)
            | bad => exact .callBad (call h12)
            | confused => exact .callConfused (call h12)
            | more => exact .callMore (call h12)
          · exact ⟨n1 + 1 + n2, h10, .call (call h11) (fun h => (hret (h12 h)).1) h13⟩

theorem joint_ok {k k' l b b'} (h : c.joint pl k k' = some (l, b, b')) : l ∈ c.joints ∧ l.at_ = pl.map (·.x) ∧ l.j = k ∧ l.j' = k' ∧
    (∀ g, c.fnAt pl = some g → (blocksB g.body).find? (·.j == k) = some b) ∧ (blocksB c.new.body).find? (·.j == k') = some b' := by
  simp only [joint, Option.bind_eq_bind, Option.pure_def] at h
  obtain ⟨l', h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨g, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b1, h3, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b1', h4, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3⟩ := h
  subst e1; subst e2; subst e3
  have h5 := List.find?_some h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h5
  exact ⟨List.mem_of_find?_eq_some h1, h5.1.1, h5.1.2, h5.2, fun g' h6 => by rw [h2] at h6; cases h6; exact h3, h4⟩

/-- Where join points are said to be one, their codes are. -/
theorem joints_ok {k k' l b b'} (hc : c.ok N = true) (h : c.joint pl k k' = some (l, b, b'))
    (hpl : ∀ p, pl = some p → c.places.find? (·.x == p.x) = some p) :
    ∃ m1, joined pl l.m b.params b'.params = some m1 ∧ c.walk N pl m1 b.body.is b.body.tm b'.body.is b'.body.tm = true := by
  obtain ⟨h1, h2, h3, h4, _⟩ := joint_ok h
  simp only [Inl.ok, Bool.and_eq_true, List.all_eq_true] at hc
  have h5 := hc.2 l h1
  simp only [jointOk, h2, h3, h4] at h5
  have e : c.placeAt (pl.map (·.x)) = some pl := by
    cases pl with
    | none => rfl
    | some p => simp only [placeAt, Option.map_some, hpl p rfl]
  rw [e] at h5
  simp only [h] at h5
  split at h5
  · cases h5
  · rename_i m1 h6; exact ⟨m1, h6, h5⟩

/-- **Every run of the new code is one of the old,** which has at least one step for `many` of the new one's, if the calls in it are. -/
theorem runs {f} (hP : ProgOk P) (hw : SameWorld P Q) (hf : Inlined P Q f c) (hcalls : ∀ k, k ≤ N → ∀ h, CallOk P Q id h k) {n C r}
    (hr : Run Q n C r) : ∀ {H e' js u}, C = .code c.new H e' js u → n ≤ N → Shows P c n H e' js u r fun _ => True := by
  obtain ⟨M, hok⟩ := hf.ok
  have hret : c.new.sig = c.old.sig := by
    simp only [Inl.ok, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1.1
  -- a step of both, and then the rest
  have next : ∀ {n pl m' g H1 e e1 e' e1' i is t js u e0 is0 t0 r fuel F W H}, Shows P c n H1 e1' js u r (fun _ => True) →
      c.fnAt pl = some g → c.walk fuel pl m' is t js u = true → Tied m' e1 e1' → Onward P g H F W H1 e1 is t →
      Behind P c H F W e' e0 is0 t0 pl → (∀ p, pl = some p → Tied p.m e0 e' → Tied p.m e0 e1') →
      (∀ m r', Run P m (.code g H1 e1 is t) r' → Run P m (.code g H e (i :: is) t) r') →
      Does P c g n H e (i :: is) t e0 is0 t0 r pl := by
    intro n pl m' g H1 e e1 e' e1' i is t js u e0 is0 t0 r fuel F W H ih hg hw ht ⟨F1, W1, hc, hp⟩ hb hf' step
    exact (ih fuel pl m' is t g F1 W1 e1 e0 is0 t0 trivial hg hw ht hc (hb.goes hp hf')).lift0 step
  -- a run that ends without a value
  have stop : ∀ {n pl g e is t e0 is0 t0 r H}, (∀ H' v, r ≠ .ok H' v) → Run P n (.code g H e is t) r →
      Does P c g n H e is t e0 is0 t0 r pl := fun h1 h2 => Does.end' h1 (by unfold many reach; omega) h2
  have here : ∀ {pl : Option Place} {e0 e' v w}, fresh pl v = true → ∀ p, pl = some p → Tied p.m e0 e' → Tied p.m e0 (upd e' v w) :=
    fun hv p hp h => h.fresh (by rw [← hp]; exact hv)
  have num : ∀ {o : IsObj} {v : V}, (isPtr v = true → o = true) → (!o) = true → isPtr v = false := fun ho h => by
    cases hv : isPtr _ with
    | false => rfl
    | true => rw [ho hv] at h; cases h
  induction hr with
  | @stop C => intro H e' js u e hle; exact first_old hP hf fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => stop (by simp) .stop
  | fn => intro _ _ _ _ e; cases e
  | dangling => intro _ _ _ _ e; cases e
  | misgiven => intro _ _ _ _ e; cases e
  | miscounted => intro _ _ _ _ e; cases e
  | extern => intro _ _ _ _ e; cases e
  | unheld => intro _ _ _ _ e; cases e
  | bad hx =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, ex, rfl, h3, _, _⟩ := tied_let h1
    exact stop (by simp) (.bad (eval_tied hw hm h3 hx))
  | confused hx =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, ex, rfl, h3, _, _⟩ := tied_let h1
    exact stop (by simp) (.confused (eval_tied hw hm h3 hx))
  | mistyped hx hv =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, ex, rfl, h3, _, _⟩ := tied_let h1
    exact stop (by simp) (.mistyped (eval_tied hw hm h3 hx) hv)
  | bind hx ho _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, ex, rfl, h3, h4, rfl⟩ := tied_let h1
    have hx := eval_tied hw hm h3 hx
    exact next (ih rfl hle) hg h2 (hm.bind (num ho)) (hc.bind hx ho) hb (here h4) fun _ _ h => .bind hx ho h
  | callBad hrun _ =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, ex, rfl, h3, h4, rfl⟩ := tied_let h1
    obtain ⟨ys, rfl, h5⟩ := tied_call h3
    obtain ⟨F1, top1, W1, hl, hpre, _⟩ := hc.call
    rw [hm.args h5] at hrun
    obtain ⟨k, h6, h7⟩ := hcalls _ hle _ hl hpre hrun
    exact Does.end' (by simp) h6 (.callBad h7)
  | callConfused hrun _ =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, ex, rfl, h3, h4, rfl⟩ := tied_let h1
    obtain ⟨ys, rfl, h5⟩ := tied_call h3
    obtain ⟨F1, top1, W1, hl, hpre, _⟩ := hc.call
    rw [hm.args h5] at hrun
    obtain ⟨k, h6, h7⟩ := hcalls _ hle _ hl hpre hrun
    exact Does.end' (by simp) h6 (.callConfused h7)
  | callMore hrun _ =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, ex, rfl, h3, h4, rfl⟩ := tied_let h1
    obtain ⟨ys, rfl, h5⟩ := tied_call h3
    obtain ⟨F1, top1, W1, hl, hpre, _⟩ := hc.call
    rw [hm.args h5] at hrun
    obtain ⟨k, h6, h7⟩ := hcalls _ hle _ hl hpre hrun
    exact Does.end' (by simp) h6 (.callMore h7)
  | callMistyped hrun hv _ =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, ex, rfl, h3, h4, rfl⟩ := tied_let h1
    obtain ⟨ys, rfl, h5⟩ := tied_call h3
    obtain ⟨F1, top1, W1, hl, hpre, _⟩ := hc.call
    rw [hm.args h5] at hrun
    obtain ⟨k, h6, h7⟩ := hcalls _ hle _ hl hpre hrun
    exact Does.end' (by simp) h6 (.callMistyped h7 hv)
  | call hrun ho _ _ ih2 =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, ex, rfl, h3, h4, rfl⟩ := tied_let h1
    obtain ⟨ys, rfl, h5⟩ := tied_call h3
    obtain ⟨F1, top1, W1, hl, hpre, hk⟩ := hc.call
    rw [hm.args h5] at hrun
    obtain ⟨k, h6, h7⟩ := hcalls _ (by omega) _ hl hpre hrun
    obtain ⟨F2, W2, h8, h9⟩ := hk _ _ ((safe hP h7 F1 top1 W1 hl hpre).2 _ _ rfl) ho
    have := ih2 rfl (by omega) fuel pl _ is t g F2 W2 _ e0 is0 t0 trivial hg h2 (hm.bind (num ho)) h8 (hb.goes h9 (here h4))
    rw [Nat.add_comm]
    exact this.lift _ fun k' _ h => ⟨k + k', by unfold many reach at *; omega, .call h7 ho h⟩
  | @apply _ _ H1 _ _ _ _ _ _ H2 v1 _ _ hx ho _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, ex, rfl, h3, h4, rfl⟩ := tied_let h1
    obtain ⟨y, ys, rfl, h5, h6⟩ := tied_ap h3
    rw [show Q.apply = P.apply by rw [hw]] at hx
    have h7 := hm.args h6; have h8 := hm.var h5
    simp only [List.map_cons, Env.arg, h7, h8] at hx
    replace hx : P.apply H1 ((Arg.var y :: ys).map e.arg) H2 v1 := by simpa only [List.map_cons, Env.arg] using hx
    exact next (ih rfl hle) hg h2 (hm.bind (num ho)) (hc.ap hP.world hx ho) hb (here h4) fun _ _ h => .apply hx ho h
  | applyDangling hd hn =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, ex, rfl, h3, h4, rfl⟩ := tied_let h1
    obtain ⟨y, ys, rfl, h5, h6⟩ := tied_ap h3
    refine stop (by simp) (.applyDangling ?_ hn)
    have h7 := hm.args h6; have h8 := hm.var h5
    simpa only [List.map_cons, Env.arg, h7, h8] using hd
  | @applyMistyped _ _ _ _ _ _ _ _ H2 _ hx hv =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, ex, rfl, h3, h4, rfl⟩ := tied_let h1
    obtain ⟨y, ys, rfl, h5, h6⟩ := tied_ap h3
    rw [show Q.apply = P.apply by rw [hw]] at hx
    refine stop (by simp) (.applyMistyped (H' := H2) ?_ hv)
    have h7 := hm.args h6; have h8 := hm.var h5
    simpa only [List.map_cons, Env.arg, h7, h8] using hx
  | jdecl _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    rw [walk_newJ ha] at hw'
    exact ih rfl hle fuel pl m is t g F W e e0 is0 t0 trivial hg hw' hm hc hb
  | set hx hv h0 hi _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, y, rfl, h3, h4, rfl⟩ := tied_set h1
    rw [hm.var h3] at hx; rw [hm.arg h4] at ih
    obtain ⟨cert, top, α, p, hgo, hs, hq⟩ := hc
    obtain ⟨q, h5, hq⟩ := chk_step hq
    obtain ⟨F1, s1, a1⟩ := set_ok hs h5 hx hv hi
    exact next (ih rfl hle) hg h2 hm (goes0 hgo hs s1 a1 hq) hb (fun _ _ h => h) fun _ _ h => .set hx hv h0 hi h
  | setBad hx hv =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, y, rfl, h3, h4, rfl⟩ := tied_set h1
    rw [hm.var h3] at hx
    exact stop (by simp) (.setBad hx hv)
  | setConfused hx =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, y, rfl, h3, h4, rfl⟩ := tied_set h1
    rw [hm.var h3] at hx
    exact stop (by simp) (.setConfused hx)
  | setTag hx hv h0 _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, rfl, h3, rfl⟩ := tied_setTag h1
    rw [hm.var h3] at hx
    obtain ⟨cert, top, α, p, hgo, hs, hq⟩ := hc
    obtain ⟨q, h5, hq⟩ := chk_step hq
    obtain ⟨F1, s1, a1⟩ := setTag_ok hs h5 hx hv
    exact next (ih rfl hle) hg h2 hm (goes0 hgo hs s1 a1 hq) hb (fun _ _ h => h) fun _ _ h => .setTag hx hv h0 h
  | setTagBad hx hv =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, rfl, h3, rfl⟩ := tied_setTag h1
    rw [hm.var h3] at hx
    exact stop (by simp) (.setTagBad hx hv)
  | setTagImm hx =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, rfl, h3, rfl⟩ := tied_setTag h1
    rw [hm.var h3] at hx
    exact stop (by simp) (.setTagImm hx)
  | sset hx hv h0 hy hn _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, y, rfl, h3, h4, rfl⟩ := tied_sset h1
    rw [hm.var h3] at hx; rw [hm.var h4] at hy
    obtain ⟨cert, top, α, p, hgo, hs, hq⟩ := hc
    obtain ⟨q, h5, hq⟩ := chk_step hq
    obtain ⟨F1, s1, a1⟩ := sset_ok hs h5 hx hv
    exact next (ih rfl hle) hg h2 hm (goes0 hgo hs s1 a1 hq) hb (fun _ _ h => h) fun _ _ h => .sset hx hv h0 hy hn h
  | ssetBad hx hv =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, y, rfl, h3, h4, rfl⟩ := tied_sset h1
    rw [hm.var h3] at hx
    exact stop (by simp) (.ssetBad hx hv)
  | ssetConfused hx =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, y, rfl, h3, h4, rfl⟩ := tied_sset h1
    rw [hm.var h4] at hx
    exact stop (by simp) (.ssetConfused hx)
  | ssetImm hx =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, y, rfl, h3, h4, rfl⟩ := tied_sset h1
    rw [hm.var h3] at hx
    exact stop (by simp) (.ssetImm hx)
  | incImm hx _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, rfl, h3, rfl⟩ := tied_inc h1
    rw [hm.var h3] at hx
    obtain ⟨cert, top, α, p, hgo, hs, hq⟩ := hc
    obtain ⟨q, h5, hq⟩ := chk_step hq
    obtain ⟨F1, s1, a1⟩ := (inc_step hs h5).1 _ hx
    exact next (ih rfl hle) hg h2 hm (goes0 hgo hs s1 a1 hq) hb (fun _ _ h => h) fun _ _ h => .incImm hx h
  | incPers hx hv h0 _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, rfl, h3, rfl⟩ := tied_inc h1
    rw [hm.var h3] at hx
    obtain ⟨cert, top, α, p, hgo, hs, hq⟩ := hc
    obtain ⟨q, h5, hq⟩ := chk_step hq
    obtain ⟨d, hd, h6, _⟩ := (inc_step hs h5).2 _ hx
    rw [hv] at hd; cases hd
    obtain ⟨F1, s1, a1⟩ := h6 h0
    exact next (ih rfl hle) hg h2 hm (goes0 hgo hs s1 a1 hq) hb (fun _ _ h => h) fun _ _ h => .incPers hx hv h0 h
  | inc hx hv h0 _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, rfl, h3, rfl⟩ := tied_inc h1
    rw [hm.var h3] at hx
    obtain ⟨cert, top, α, p, hgo, hs, hq⟩ := hc
    obtain ⟨q, h5, hq⟩ := chk_step hq
    obtain ⟨d, hd, _, h6⟩ := (inc_step hs h5).2 _ hx
    rw [hv] at hd; cases hd
    obtain ⟨F1, s1, a1⟩ := h6 h0
    exact next (ih rfl hle) hg h2 hm (goes0 hgo hs s1 a1 hq) hb (fun _ _ h => h) fun _ _ h => .inc hx hv h0 h
  | incBad hx hv =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, rfl, h3, rfl⟩ := tied_inc h1
    rw [hm.var h3] at hx
    exact stop (by simp) (.incBad hx hv)
  | dec hd _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, rfl, h3, rfl⟩ := tied_dec h1
    rw [hm.var h3] at hd
    obtain ⟨cert, top, α, p, hgo, hs, hq⟩ := hc
    obtain ⟨q, h5, hq⟩ := chk_step hq
    obtain ⟨H1, F1, e1, s1, a1⟩ := dec_step hs h5 hd
    cases e1
    exact next (ih rfl hle) hg h2 hm (goes0 hgo hs s1 a1 hq) hb (fun _ _ h => h) fun _ _ h => .dec hd h
  | decBad hd =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, rfl, h3, rfl⟩ := tied_dec h1
    rw [hm.var h3] at hd
    exact stop (by simp) (.decBad hd)
  | delImm hx _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, rfl, h3, rfl⟩ := tied_del h1
    rw [hm.var h3] at hx
    obtain ⟨cert, top, α, p, hgo, hs, hq⟩ := hc
    obtain ⟨q, h5, hq⟩ := chk_step hq
    exact next (ih rfl hle) hg h2 hm (goes0 hgo hs ((del_step hs h5).1 _ hx) (.refl ..) hq) hb (fun _ _ h => h) fun _ _ h => .delImm hx h
  | del hx hv h0 _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, rfl, h3, rfl⟩ := tied_del h1
    rw [hm.var h3] at hx
    obtain ⟨cert, top, α, p, hgo, hs, hq⟩ := hc
    obtain ⟨q, h5, hq⟩ := chk_step hq
    obtain ⟨_, F1, s1, a1⟩ := (del_step hs h5).2 _ hx
    exact next (ih rfl hle) hg h2 hm (goes0 hgo hs s1 a1 hq) hb (fun _ _ h => h) fun _ _ h => .del hx hv h0 h
  | delBad hx hv =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    obtain ⟨i, is, m', rfl, h1, h2⟩ := walk_cons ha rfl hw'
    obtain ⟨x, rfl, h3, rfl⟩ := tied_del h1
    rw [hm.var h3] at hx
    exact stop (by simp) (.delBad hx hv)
  | @ret _ H1 _ _ hv =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    cases walk_nil ha hw'
    -- (the new code returns: the old one does too, or its callee does, whose value the caller returns)
    cases t with
    | ret a =>
      simp only [walk] at hw'
      cases pl with
      | none =>
        simp only [retTo] at hw'
        simp only [fnAt, Option.some.injEq] at hg; subst hg
        rw [hm.arg hw'] at hv ⊢
        exact ⟨0, Nat.le_refl _, .ret (by rw [← hret]; exact hv)⟩
      | some p =>
        obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := hb
        cases hk : p.k with
        | some k => simp [retTo, hk] at hw'
        | none =>
          simp only [retTo, hk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hw'
          simp only [Rest, hk] at h3
          obtain ⟨rfl, rfl⟩ := h3
          rw [hm.arg hw'.2] at hv ⊢
          have h6 : isPtr (e.arg a) = true → p.num = false := fun h => by
            rcases hw'.1 with h7 | h7
            · exact h7
            · rw [hm.num h7] at h; cases h
          refine .inr ⟨0, 0, _, e.arg a, by omega, .ret fun h => h4 (h6 h) g hg, h6, ?_⟩
          have h8 : Env.arg (upd e0 p.x (e.arg a)) (.var p.x) = e.arg a := by simp [Env.arg]
          have := Run.ret (P := P) (fn := c.old) (H := H1) (e := upd e0 p.x (e.arg a)) (a := .var p.x) (by
            rw [h8, ← hret]; exact hv)
          rw [h8] at this; exact this
    | _ => simp [walk] at hw'
  | retConfused h1 h2 =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    cases walk_nil ha hw'
    cases t with
    | ret a =>
      simp only [walk] at hw'
      cases pl with
      | none =>
        simp only [retTo] at hw'
        simp only [fnAt, Option.some.injEq] at hg; subst hg
        rw [hm.arg hw'] at h1
        exact stop (by simp) (.retConfused h1 (by rw [← hret]; exact h2))
      | some p =>
        obtain ⟨h1', h2', ⟨h3, h4⟩, h5⟩ := hb
        cases hk : p.k with
        | some k => simp [retTo, hk] at hw'
        | none =>
          simp only [retTo, hk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hw'
          simp only [Rest, hk] at h3
          obtain ⟨rfl, rfl⟩ := h3
          rw [hm.arg hw'.2] at h1
          have h6 : isPtr (e.arg a) = true → p.num = false := fun h => by
            rcases hw'.1 with h7 | h7
            · exact h7
            · rw [hm.num h7] at h; cases h
          refine .inr ⟨0, 0, _, e.arg a, by omega, .ret fun h => h4 (h6 h) g hg, h6, .retConfused ?_ (by rw [← hret]; exact h2)⟩
          simpa [Env.arg] using h1
    | _ => simp [walk] at hw'
  | unreachable =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    cases walk_nil ha hw'
    cases t with
    | unreachable => exact stop (by simp) .unreachable
    | ret a => cases pl with
      | none => simp [walk, retTo] at hw'
      | some p => cases hk : p.k <;> simp [walk, retTo, hk] at hw'
    | _ => simp [walk] at hw'
  | @jmp _ _ H e' j' zs b' r hb' hl _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    cases walk_nil ha hw'
    cases t with
    | jmp j ys =>
      -- both go to one join point
      simp only [walk, jumpTo] at hw'
      split at hw'
      · rename_i l b b1 hj
        obtain ⟨_, _, _, _, h1, h2⟩ := joint_ok hj
        rw [hb'] at h2; cases h2
        have h1 := h1 g hg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
        obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hw'
        have hl' : b.params.length = ys.length := by rw [h6, hl, areArgs_len h3]
        obtain ⟨m1, h7, h8⟩ := joints_ok hok hj fun p hp => by subst hp; exact hb.1
        obtain ⟨h9, h10⟩ := joined_ok (hm.within h4) h7 (numsFor_ok hm h5 hl') (by simpa using hl')
        obtain ⟨F1, W1, hc1, h11⟩ := hc.jmp h1
        rw [← hm.args h3] at h9 h10 hc1
        have := ih rfl (by omega) M pl m1 b.body.is b.body.tm g F1 W1 _ e0 is0 t0 trivial hg h8 h9 hc1
          (hb.goes h11 fun p hp h => h10 p e0 hp h)
        exact this.lift 1 fun k _ h => ⟨k + 1, by unfold many reach; omega, .jmp h1 hl' (by rw [← hm.args h3]; exact h)⟩
      · cases hw'
    | ret a =>
      -- the callee returns, and the caller goes on in the new code's join point
      simp only [walk] at hw'
      cases pl with
      | none => simp [retTo] at hw'
      | some p =>
        obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := hb
        cases hk : p.k with
        | none => simp [retTo, hk] at hw'
        | some k =>
          simp only [retTo, hk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hw'
          obtain ⟨h6, hw'⟩ := hw'
          split at hw'
          · rename_i k' z he
            cases he
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
            obtain ⟨rfl, h7⟩ := hw'
            simp only [Rest, hk] at h3
            obtain ⟨b1, q, num', fuel', h8, h9, h10, h11⟩ := h3
            rw [hb'] at h8; cases h8
            have h12 : isPtr (e.arg a) = true → p.num = false := fun h => by
              rcases h6 with h13 | h13
              · exact h13
              · rw [hm.num h13] at h; cases h
            obtain ⟨F1, W1, hc1⟩ := h5 _ _ hc.ret.1 (fun g' h => by rw [hg] at h; cases h; exact hc.ret.2) h12
            have hz := hm.arg h7
            have := ih rfl (by omega) fuel' none _ is0 t0 c.old F1 W1 (upd e0 p.x (e.arg a)) e0 is0 t0 trivial rfl h11 (by
              rw [h9]
              simp only [List.map_cons, List.map_nil, bindAll, hz]
              exact h2.bind fun h => by
                cases h13 : isPtr (e.arg a) with
                | false => rfl
                | true => rw [h12 h13] at h10; exact absurd (h10 h) (by simp)) hc1 trivial
            obtain ⟨k1, h13, h14⟩ := this
            exact .inr ⟨0, k1, _, e.arg a, by unfold many reach at *; omega, .ret fun h => h4 (h12 h) g hg, h12, h14⟩
          · cases hw'
    | _ => simp [walk] at hw'
  | @lost _ _ e' j' zs hn =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    cases walk_nil ha hw'
    cases t with
    | jmp j ys =>
      -- (the old jump is lost, too)
      simp only [walk, jumpTo] at hw'
      split at hw'
      · rename_i l b b1 hj
        obtain ⟨_, _, _, _, h1, h2⟩ := joint_ok hj
        have h1 := h1 g hg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
        obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hw'
        refine stop (by simp) (.lost fun b2 h7 h8 => hn b1 h2 ?_)
        rw [h1] at h7; cases h7
        rw [← h6, h8, areArgs_len h3]
      · cases hw'
    | ret a =>
      -- (the join point with the rest of the caller is there, and takes what the callee returns)
      simp only [walk] at hw'
      cases pl with
      | none => simp [retTo] at hw'
      | some p =>
        obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := hb
        cases hk : p.k with
        | none => simp [retTo, hk] at hw'
        | some k =>
          simp only [retTo, hk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hw'
          obtain ⟨h6, hw'⟩ := hw'
          split at hw'
          · rename_i k' z he
            cases he
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
            obtain ⟨rfl, h7⟩ := hw'
            simp only [Rest, hk] at h3
            obtain ⟨b1, q, num', fuel', h8, h9, h10, h11⟩ := h3
            exact absurd (by rw [h9]; rfl) (hn b1 h8)
          · cases hw'
    | _ => simp [walk] at hw'
  | caseBad hx hv =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    cases walk_nil ha hw'
    cases t with
    | case x as =>
      simp only [walk, Bool.and_eq_true] at hw'
      rw [hm.var hw'.1] at hx
      exact stop (by simp) (.caseBad hx hv)
    | ret a => cases pl with
      | none => simp [walk, retTo] at hw'
      | some p => cases hk : p.k <;> simp [walk, retTo, hk] at hw'
    | _ => simp [walk] at hw'
  | caseCtor ht hp _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    cases walk_nil ha hw'
    cases t with
    | case x as =>
      simp only [walk, Bool.and_eq_true] at hw'
      rw [hm.var hw'.1] at ht
      obtain ⟨b, h3, h4⟩ := (pick_tied hw'.2).2.1 _ _ _ hp
      obtain ⟨F1, W1, hc1, h5⟩ := hc.ctor ht h3
      exact (ih rfl hle fuel pl m b.is b.tm g F1 W1 e e0 is0 t0 trivial hg h4 hm hc1 (hb.goes h5 fun _ _ h => h)).lift0
        fun _ _ h => .caseCtor ht h3 h
    | ret a => cases pl with
      | none => simp [walk, retTo] at hw'
      | some p => cases hk : p.k <;> simp [walk, retTo, hk] at hw'
    | _ => simp [walk] at hw'
  | caseDefault ht hp _ ih =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    cases walk_nil ha hw'
    cases t with
    | case x as =>
      simp only [walk, Bool.and_eq_true] at hw'
      rw [hm.var hw'.1] at ht
      obtain ⟨b, h3, h4⟩ := (pick_tied hw'.2).2.2 _ hp
      obtain ⟨F1, W1, hc1, h5⟩ := hc.default ht h3
      exact (ih rfl hle fuel pl m b.is b.tm g F1 W1 e e0 is0 t0 trivial hg h4 hm hc1 (hb.goes h5 fun _ _ h => h)).lift0
        fun _ _ h => .caseDefault ht h3 h
    | ret a => cases pl with
      | none => simp [walk, retTo] at hw'
      | some p => cases hk : p.k <;> simp [walk, retTo, hk] at hw'
    | _ => simp [walk] at hw'
  | caseNone ht hp =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    cases walk_nil ha hw'
    cases t with
    | case x as =>
      simp only [walk, Bool.and_eq_true] at hw'
      rw [hm.var hw'.1] at ht
      exact stop (by simp) (.caseNone ht ((pick_tied hw'.2).1 hp))
    | ret a => cases pl with
      | none => simp [walk, retTo] at hw'
      | some p => cases hk : p.k <;> simp [walk, retTo, hk] at hw'
    | _ => simp [walk] at hw'
  | caseKind ht hp hn =>
    intro H e' js u e hle; cases e
    refine first_old hP hf fun fuel pl m is t g F W e e0 is0 t0 ha hg hw' hm hc hb => ?_
    cases fuel with | zero => simp [walk] at hw' | succ fuel =>
    cases walk_nil ha hw'
    cases t with
    | case x as =>
      simp only [walk, Bool.and_eq_true] at hw'
      rw [hm.var hw'.1] at ht
      obtain ⟨b, h3, _⟩ := (pick_tied hw'.2).2.1 _ _ _ hp
      exact stop (by simp) (.caseKind ht h3 hn)
    | ret a => cases pl with
      | none => simp [walk, retTo] at hw'
      | some p => cases hk : p.k <;> simp [walk, retTo, hk] at hw'
    | _ => simp [walk] at hw'

/-- A call of a function that has calls replaced is one of the old function's, if every call in fewer steps is. -/
theorem inlined_ok {f} (hP : ProgOk P) (hw : SameWorld P Q) (hf : Inlined P Q f c) (hcalls : ∀ k, k < n → ∀ h, CallOk P Q id h k) :
    CallOk P Q id f n := by
  intro H vs r F top W hl hpre hrun
  have hsig : Q.sig = P.sig := by rw [hw]
  obtain ⟨M, hok⟩ := hf.ok
  have hs := hP.sig _ _ hf.old
  have hok' := hok
  simp only [Inl.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨hret, h1⟩, _⟩ := hok'
  cases hrun with
  | stop => exact ⟨0, Nat.le_refl _, .stop⟩
  | @fn N _ _ _ g _ h2 h3 ha hrun =>
    rw [hf.new] at h2; cases h2
    rw [hsig] at ha
    have ha' := ha
    rw [hs] at ha hl hpre
    split at h1
    · rename_i m hm
      obtain ⟨h4, _⟩ := joined_ok (e := fun _ => .imm 0) (e' := fun _ => .imm 0) (fun _ h => by cases h) hm ha hl
      obtain ⟨cert, hg⟩ := hP.fns _ _ hf.old
      obtain ⟨p, α, s1, h5⟩ := fn_start hg.certified hl ha hpre
      rw [hret] at hrun
      obtain ⟨k, h6, h7⟩ := runs hP hw hf (N := N) (fun k hk h => hcalls k (by omega) h) hrun rfl (Nat.le_refl _) M none m _ _ c.old F W
        _ (fun _ => .imm 0) [] .unreachable trivial rfl h1 h4 ⟨cert, top, α, p, hg, s1, h5⟩ trivial
      exact ⟨k + 1, old_succ h6, .fn hf.old hl ha' h7⟩
    · cases h1
  | dangling ha hl hf hn => rw [hsig] at ha hl; exact ⟨0, Nat.le_refl _, .dangling ha hl hf hn⟩
  | misgiven ha => rw [hsig] at ha; exact ⟨0, Nat.le_refl _, .misgiven ha⟩
  | miscounted hl => rw [hsig] at hl; exact ⟨0, Nat.le_refl _, .miscounted hl⟩
  | extern h2 => rw [hf.new] at h2; cases h2
  | unheld h2 => rw [hf.new] at h2; cases h2

/-- **Inlining changes nothing a program does.** `P`: certified code; `Q`: the same, with the code of functions of `P` in the place of
calls as the check allows, in any number of functions. Whatever a call does in `Q`, from a heap whose references are all counted, it
does in `P`: the same result, the same heap, and an end where `P` ends, since `P` has a step for each `many` of `Q`. (What that says of a run without an
end, of a panic and of what a program writes: spec 048 DEC-16.) -/
theorem inline_ok (hP : ProgOk P) (hw : SameWorld P Q) (hc : ∀ f, Q.fns f = P.fns f ∨ ∃ c, Inlined P Q f c)
    {n f H vs r F top W} (hpre : Pre P H F top W (P.sig f).params vs) (hl : (P.sig f).params.length = vs.length)
    (hrun : Run Q n (.call f H vs) r) : ∃ m, n ≤ many * m ∧ Run P m (.call f H vs) r := by
  refine calls_ok (of := id) ⟨hw, hP.world, fun hl hpre _ h => (safe hP h _ _ _ hl hpre).2 _ _ rfl, fun f => ?_⟩ n f hl hpre hrun
  rcases hc f with h | ⟨c, h⟩
  · exact .inl ⟨rfl, h, hP.sig f, hP.fns f, fun _ _ _ _ _ => rfl⟩
  · exact .inr fun n hcalls => inlined_ok hP hw h hcalls

/-- And what `P`'s certificate promises holds of `Q`: no run of it touches an object that is not there, or frees or changes one
something else holds, and what it returns held once is. -/
theorem inline_safe (hP : ProgOk P) (hw : SameWorld P Q) (hc : ∀ f, Q.fns f = P.fns f ∨ ∃ c, Inlined P Q f c)
    {n f H vs r F top W} (hpre : Pre P H F top W (P.sig f).params vs) (hl : (P.sig f).params.length = vs.length)
    (hrun : Run Q n (.call f H vs) r) : r ≠ .bad ∧ ∀ H' v, r = .ok H' v → Post H F W H' v ∧ HeldRet (P.sig f).held H' v := by
  obtain ⟨m, _, h⟩ := inline_ok hP hw hc hpre hl hrun
  exact safe hP h F top W hl hpre

end
end Own

#print axioms Own.inline_ok
#print axioms Own.inline_safe
