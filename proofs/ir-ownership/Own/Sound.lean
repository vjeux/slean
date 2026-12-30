import Own.Jump

/-! # The theorem

If the checker says yes to every function of a program, no run of it touches an object that is not there,
releases one that is not there, or changes one that something else holds. -/

namespace Own

section
variable {P : Prog} {H H' : Heap} {F F' : Nat → List V} {W : Outside} {top top' : Nat} {gv gv' : List V}
  {α : Nat → V} {e : Env} {p q : St}

theorem Post.step (h : Sat P H F top W gv α e p) {H1 F1 v} {L : Nat → Nat} (a : Adv W H F H1 F1)
    (hp : Post H1 F1 ⟨fun a => W.rest a + L a, W.priv⟩ H' v) : Post H F W H' v := by
  obtain ⟨F', top', L', h1, h2, h3, h4⟩ := hp
  refine ⟨F', top', fun a => L a + L' a, h1.congr fun a => ?_, h2, h.trans' a h3.outside, h4⟩
  dsimp only; omega

theorem Post.step0 (h : Sat P H F top W gv α e p) {H1 F1 v} (a : Adv W H F H1 F1) (hp : Post H1 F1 W H' v) :
    Post H F W H' v := by
  obtain ⟨F', top', L', h1, h2, h3, h4⟩ := hp
  exact ⟨F', top', L', h1, h2, h.trans' a h3, h4⟩

/-- What a function that promises its result held once leaves: a count of 1, if it is an object. -/
def HeldRet (held : Bool) (H : Heap) (v : V) : Prop := held = true → ∀ a, v = .ptr a → ∃ c, H a = some c ∧ c.count = 1

/-- What is given held once: the function holds its one reference, and none of its fields is lent; or it is a tagged scalar. -/
theorem take_held_ok (h : Sat P H F top W (v :: gv) α e p) (hh : ∀ a, v = .ptr a → ∃ c, H a = some c ∧ c.count = 1) :
    Sat P H F top W gv (upd α p.objs.length v) e (p.push { own := 1, opened := true }) := by
  have hF : ∀ a c, v = .ptr a → H a = some c → F a = c.fields := fun a c hv hc => by
    by_cases hne : F a = c.fields
    · exact hne
    rcases h.full a c hc hne with ⟨h2, _⟩ | ⟨s, h2, h3⟩
    · exact absurd (by rw [← hv]; exact List.mem_cons_self ..) (h.priv a h2).2.2.2.1
    · obtain ⟨_, _, _, _, _, _, _, _, hz⟩ := h.opened_one h2 h3
      have := cnt_pos.2 (show V.ptr a ∈ v :: gv by rw [hv]; exact List.mem_cons_self ..)
      omega
  refine (push_ok (gv' := gv) h (v := v) (h.inv.congr fun a => ?_) (fun _ _ h => h) (fun _ _ => rfl)
    (fun a c h1 h2 => by rw [h1] at h2; cases h2) (fun a ha => ?_) (fun a c hp _ _ e => ?_)
    ⟨by simp, by simp, by simp, by simp, fun _ => ⟨by decide, fun a ha => by
        have hv : v = .ptr a := by simpa using ha
        obtain ⟨c, hc, h1⟩ := hh a hv
        exact ⟨c, hc, h1, by rw [Lent.nil]; exact hF a c hv hc⟩⟩,
      by simp, by simp [lookup], by simp, by simp, by simp⟩).1
  · simp only [cnt]; omega
  · obtain ⟨h1, _, _, h4, _⟩ := h.priv a ha
    simp only [List.mem_cons, not_or] at h4
    exact ⟨h4.2, fun e => absurd e.symm h4.1, h1⟩
  · exact (h.priv a hp).2.2.2.1 (by rw [e]; exact List.mem_cons_self ..)

/-- What a call returned held once: the function holds its one reference. -/
theorem take_once_ok (h : Sat P H F top W (v :: gv) α e p) (hh : ∀ a, v = .ptr a → ∃ c, H a = some c ∧ c.count = 1) :
    Sat P H F top W gv (upd α p.objs.length v) e (p.push { own := 1, once := true }) := by
  refine (push_ok (gv' := gv) h (v := v) (h.inv.congr fun a => ?_) (fun _ _ h => h) (fun _ _ => rfl)
    (fun a c h1 h2 => by rw [h1] at h2; cases h2) (fun a ha => ?_) (fun a c hp _ _ e => ?_)
    ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp [lookup], by simp, by simp,
      fun _ => ⟨by decide, fun a ha => hh a (by simpa using ha)⟩⟩).1
  · simp only [cnt]; omega
  · obtain ⟨h1, _, _, h4, _⟩ := h.priv a ha
    simp only [List.mem_cons, not_or] at h4
    exact ⟨h4.2, fun e => absurd e.symm h4.1, h1⟩
  · exact (h.priv a hp).2.2.2.1 (by rw [e]; exact List.mem_cons_self ..)

/-- What a call leaves, bound: held once, where the callee promised so. -/
theorem result_held_ok {obj held} (h : Sat P H F top W [v] α e p) (hv : isPtr v = true → obj = true)
    (hh : HeldRet held H v) :
    ∃ α', Sat P H F top W [] α' e (result p obj { own := 1, once := held }).1 ∧
      VRel H α' (result p obj { own := 1, once := held }).1.objs.length
        (result p obj { own := 1, once := held }).2 v ∧
      Grows α p α' (result p obj { own := 1, once := held }).1 := by
  cases hd : held with
  | false => exact result_ok h hv
  | true =>
    have hh := hh hd
    cases ho : obj with
    | true => simp only [result, ite_true]; exact ⟨_, take_once_ok h hh, by simp [VRel], .push rfl⟩
    | false => exact result_ok (obj := false) h (by rw [← ho]; exact hv)

/-! ## Entry and return -/

/-- What the function knows of its arguments when it starts. -/
theorem start_ok {ps vs} (h : Sat P H F top W (ownedV ps vs) α e p) (hl : ps.length = vs.length)
    (ha : argsOk ps vs = true) (hb : ∀ a, V.ptr a ∈ borrowedV ps vs → Prot H F W.rest a)
    (hfu : ∀ a c, H a = some c → F a ≠ c.fields → V.ptr a ∉ borrowedV ps vs)
    (hpr : ∀ a, W.priv a → V.ptr a ∉ looseV ps vs)
    (hh : ∀ a, V.ptr a ∈ heldV ps vs → ∃ c, H a = some c ∧ c.count = 1) :
    ∃ α', Sat P H F top W [] α' (bindAll e ps vs) (start p ps) := by
  induction ps generalizing p e α vs with
  | nil => cases vs with
    | nil => exact ⟨α, h⟩
    | cons _ _ => cases hl
  | cons a ps ih =>
    cases vs with
    | nil => cases hl
    | cons v vs =>
      simp only [argsOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha
      obtain ⟨ha, ha'⟩ := ha
      have hl : ps.length = vs.length := by simpa using hl
      simp only [start, bindAll]
      cases ho : a.obj with
      | false =>
        have hv : isPtr v = false := by rcases ha with ha | ha
                                        · exact ha
                                        · rw [ho] at ha; cases ha
        simp only [ownedV, borrowedV, looseV, heldV, ho, Bool.false_and, Bool.false_eq_true, ite_false] at h hb hfu hpr hh ⊢
        exact ih (bind_env h (w := .imm none) hv) hl ha' hb hfu hpr hh
      | true =>
        cases hbo : a.borrow with
        | false =>
          simp only [ownedV, borrowedV, looseV, heldV, ho, hbo, Bool.true_and, Bool.not_false, Bool.false_and,
            Bool.false_eq_true, ite_true, ite_false] at h hb hfu hpr hh ⊢
          cases hhe : a.held with
          | false =>
            simp only [hhe, Bool.false_eq_true, ite_false] at hh ⊢
            exact ih (bind_env (take_ok h) (by simp [VRel])) hl ha' hb hfu hpr hh
          | true =>
            simp only [hhe, ite_true] at hh ⊢
            exact ih (bind_env (take_held_ok h fun b hv => hh b (by rw [← hv]; exact List.mem_cons_self ..)) (by simp [VRel]))
              hl ha' hb hfu hpr fun b hw => hh b (List.mem_cons_of_mem _ hw)
        | true =>
          simp only [ownedV, borrowedV, looseV, heldV, ho, hbo, Bool.true_and, Bool.not_true, Bool.false_eq_true, ite_true,
            ite_false, Bool.false_and] at h hb hfu hpr hh ⊢
          refine ih (bind_env (push_zero h (v := v) (o := { outer := true, untouched := a.untouched }) rfl ?_ ?_ ?_)
            (by simp [VRel])) hl ha' (fun a ha => hb a (List.mem_cons_of_mem _ ha))
            (fun a c hc hne h2 => hfu a c hc hne (List.mem_cons_of_mem _ h2)) (fun b h1 h2 => hpr b h1 ?_) hh
          · intro b h1 e
            cases hun : a.untouched with
            | true => rfl
            | false => exact absurd (by simp [hun, e]) (hpr b h1)
          · intro b c _ hc hne e; exact hfu b c hc hne (by rw [e]; exact List.mem_cons_self ..)
          rotate_left
          · cases hun : a.untouched with
            | true => simpa [hun] using h2
            | false => simp only [Bool.not_false, ite_true]; exact List.mem_cons_of_mem _ h2
          · refine ⟨by simp, by simp, fun _ a ha => ?_, by simp, by simp, by simp, by simp [lookup], by simp, by simp, by simp⟩
            simp at ha; exact hb a (by rw [ha]; exact List.mem_cons_self ..)

theorem ret_ok {c : Ctx} {a} (h : Sat P H F top W [] α e p) (hq : retOk c p a = .ok ()) :
    Post H F W H (e.arg a) ∧ HeldRet c.held H (e.arg a) := by
  simp only [retOk] at hq
  obtain ⟨w, h1, hq⟩ := bind_ok hq
  obtain ⟨u, hu, hq⟩ := bind_ok hq
  obtain ⟨p1, h2, hq⟩ := bind_ok hq
  have hw := arg_ok h h1
  have hr : HeldRet c.held H (e.arg a) := by
    intro hc b hb
    simp only [heldIf, hc, Bool.true_and] at hu
    split at hu
    · cases hu
    · rename_i ho; exact heldOnce_ok h hw (by simpa using ho) hb
  refine ⟨?_, hr⟩
  obtain ⟨s0, _, o0⟩ := noFlags_ok h
  obtain ⟨F1, s1, a1, m1⟩ := consume_ok s0 (by rw [o0]; exact hw) h2
  split at hq
  · cases hq
  split at hq
  · rename_i hn
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hn
    refine ⟨F1, top, held p1 α, s1.inv, fun a c hc hne => ?_, a1, fun a ha => ?_⟩
    · rcases s1.full a c hc hne with h3 | ⟨t, h3, _⟩
      · exact h3.1
      · have := hn t (s1.opened_lt h3); rw [h3] at this; cases this
    · obtain ⟨h3, _, _, h4, _⟩ := s1.priv a ha
      exact ⟨h3, fun e => h4 (by rw [e]; exact List.mem_cons_self ..)⟩
  · cases hq

/-! ## Alternatives -/

theorem named_mem {k r b} : ∀ {as : List Alt}, Alt.ctor k r b ∈ as → k.1 ∈ named as
  | .ctor .. :: as, h => by
    rcases List.mem_cons.1 h with e | h
    · cases e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (named_mem h)
  | .default _ :: as, h => by
    rcases List.mem_cons.1 h with e | h
    · cases e
    · exact named_mem (as := as) h

theorem pick_ctor {t k r b} : ∀ {as : List Alt}, pick t as = some (.ctor k r b) → k.1 = t ∧ Alt.ctor k r b ∈ as
  | [], h => by cases h
  | .ctor k' r' b' :: as, h => by
    simp only [pick] at h
    split at h
    · rename_i e; cases h; exact ⟨e, List.mem_cons_self ..⟩
    · obtain ⟨h1, h2⟩ := pick_ctor h; exact ⟨h1, List.mem_cons_of_mem _ h2⟩
  | .default b' :: as, h => by
    simp only [pick] at h
    cases h1 : pick t as with
    | none => rw [h1] at h; cases h
    | some a =>
      rw [h1] at h; cases h
      obtain ⟨h2, h3⟩ := pick_ctor h1; exact ⟨h2, List.mem_cons_of_mem _ h3⟩

theorem pick_named {t} : ∀ {as : List Alt}, t ∈ named as → ∃ k r b, pick t as = some (.ctor k r b)
  | [], h => by cases h
  | .ctor k r b :: as, h => by
    simp only [pick]; split
    · exact ⟨k, r, b, rfl⟩
    · rename_i e
      rcases List.mem_cons.1 h with e' | h
      · exact absurd e'.symm e
      · exact pick_named h
  | .default _ :: as, h => by
    obtain ⟨k, r, b, h1⟩ := pick_named (as := as) h
    exact ⟨k, r, b, by simp [pick, h1]⟩

theorem pick_default {t b} : ∀ {as : List Alt}, pick t as = some (.default b) → Alt.default b ∈ as
  | [], h => by cases h
  | .ctor k' r' b' :: as, h => by
    simp only [pick] at h
    split at h
    · cases h
    · exact List.mem_cons_of_mem _ (pick_default h)
  | .default b' :: as, h => by
    simp only [pick] at h
    cases h1 : pick t as with
    | none => rw [h1] at h; cases h; exact List.mem_cons_self ..
    | some a => rw [h1] at h; cases h; exact List.mem_cons_of_mem _ (pick_default h1)

theorem chkA_ctor {c x w names k r b} : ∀ {as}, chkA c p x w names as = .ok () → Alt.ctor k r b ∈ as →
    ∃ o, enter p x w names (some (k, r)) = .ok o ∧ ∀ q, o = some q → chkB c q b = .ok ()
  | [], _, h => by cases h
  | .ctor k' r' b' :: as, hq, h => by
    simp only [chkA] at hq
    obtain ⟨o, h1, hq⟩ := bind_ok hq
    rcases List.mem_cons.1 h with e | h
    · cases e
      refine ⟨o, h1, fun q e => ?_⟩
      subst e
      obtain ⟨_, h2, _⟩ := bind_ok hq; exact h2
    · refine chkA_ctor (as := as) ?_ h
      split at hq
      · obtain ⟨_, _, h2⟩ := bind_ok hq; exact h2
      · exact hq
  | .default b' :: as, hq, h => by
    simp only [chkA] at hq
    obtain ⟨o, h1, hq⟩ := bind_ok hq
    rcases List.mem_cons.1 h with e | h
    · cases e
    · refine chkA_ctor (as := as) ?_ h
      split at hq
      · obtain ⟨_, _, h2⟩ := bind_ok hq; exact h2
      · exact hq

theorem chkA_default {c x w names b} : ∀ {as}, chkA c p x w names as = .ok () → Alt.default b ∈ as →
    ∃ o, enter p x w names none = .ok o ∧ ∀ q, o = some q → chkB c q b = .ok ()
  | [], _, h => by cases h
  | .ctor k' r' b' :: as, hq, h => by
    simp only [chkA] at hq
    obtain ⟨o, h1, hq⟩ := bind_ok hq
    rcases List.mem_cons.1 h with e | h
    · cases e
    · refine chkA_default (as := as) ?_ h
      split at hq
      · obtain ⟨_, _, h2⟩ := bind_ok hq; exact h2
      · exact hq
  | .default b' :: as, hq, h => by
    simp only [chkA] at hq
    obtain ⟨o, h1, hq⟩ := bind_ok hq
    rcases List.mem_cons.1 h with e | h
    · cases e
      refine ⟨o, h1, fun q e => ?_⟩
      subst e
      obtain ⟨_, h2, _⟩ := bind_ok hq; exact h2
    · refine chkA_default (as := as) ?_ h
      split at hq
      · obtain ⟨_, _, h2⟩ := bind_ok hq; exact h2
      · exact hq

end

/-! ## The program -/

/-- The parameters a closure is applied with: all of them given away. -/
def given (vs : List V) : List Param := vs.map fun _ => ⟨0, false, true, false, false⟩

/-- What is assumed of code compiled elsewhere: given what its signature says it may count on, it leaves
what the signature says it must, and what it returns is held once where the signature says so. -/
structure WorldOk (P : Prog) : Prop where
  extern : ∀ {f H vs H' v F top W}, P.fns f = none → (P.sig f).params.length = vs.length → P.extern f H vs H' v →
    Pre P H F top W (P.sig f).params vs → Post H F W H' v ∧ HeldRet (P.sig f).held H' v
  apply : ∀ {H vs H' v F top W}, P.apply H vs H' v → Pre P H F top W (given vs) vs → Post H F W H' v

/-- What the checker has said yes to: function `g`, knowing its callees by the signatures they have. -/
structure FnOk (P : Prog) (g : Fn) (cert : List (Nat × St)) : Prop where
  certified : certified g cert = .ok ()
  callees : ∀ f σ, (f, σ) ∈ g.callees → P.sig f = σ

structure ProgOk (P : Prog) : Prop where
  world : WorldOk P
  sig : ∀ f g, P.fns f = some g → P.sig f = g.sig
  fns : ∀ f g, P.fns f = some g → ∃ cert, FnOk P g cert

/-- What a run is shown to do. -/
def Safe (P : Prog) : Conf → Out → Prop
  | .call f H vs, r => ∀ F top W, (P.sig f).params.length = vs.length → Pre P H F top W (P.sig f).params vs →
      r ≠ .bad ∧ ∀ H' v, r = .ok H' v → Post H F W H' v ∧ HeldRet (P.sig f).held H' v
  | .code g H e is t, r => ∀ cert F top W α p, FnOk P g cert → Sat P H F top W [] α e p →
      chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p is t = .ok () →
      r ≠ .bad ∧ ∀ H' v, r = .ok H' v → Post H F W H' v ∧ HeldRet g.sig.held H' v

theorem findSig_mem {f σ} : ∀ {l : List (String × Sig)}, findSig f l = some σ → (f, σ) ∈ l
  | [], h => by cases h
  | (g, σ') :: l, h => by
    simp only [findSig, findSig.lookupS] at h
    split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (findSig_mem (l := l) h)

theorem chkB_mk {c p b} : chkB c p b = chkI c p b.is b.tm := by cases b; simp [chkB, Body.is, Body.tm]

theorem ownedV_given (vs) : ownedV (given vs) vs = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [given, List.map_cons, ownedV] at ih ⊢; simp [ih]

theorem heldV_given (vs) : heldV (given vs) vs = [] := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [given, List.map_cons, heldV] at ih ⊢; simp [ih]

theorem borrowedV_given (vs) : borrowedV (given vs) vs = [] := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [given, List.map_cons, borrowedV] at ih ⊢; simp [ih]

/-! ## A `let` in code that the check has accepted -/

section
variable {P : Prog} {H H' : Heap} {F : Nat → List V} {W : Outside} {top : Nat} {α : Nat → V} {e : Env} {p q : St} {sigs : List (String × Sig)}

theorem chk_let {x o ex} (hq : step sigs findSig p (.vdecl x o ex) = .ok q) :
    ∃ q1 w, expr sigs findSig (tidy p) o ex = .ok (q1, w) ∧ q = q1.bind x w := by
  simp only [step] at hq
  obtain ⟨⟨q1, w⟩, h1, hq⟩ := bind_ok hq
  cases hq; exact ⟨q1, w, h1, rfl⟩

/-- A call: what the callee is given, and the state after it, whatever it does that its signature allows. -/
theorem chk_call {x o f ys} (hs : ∀ f σ, findSig f sigs = some σ → P.sig f = σ) (h : Sat P H F top W [] α e p)
    (hq : step sigs findSig p (.vdecl x o (.call f ys)) = .ok q) :
    ∃ F1 W1, (P.sig f).params.length = (ys.map e.arg).length ∧ Pre P H F1 top W1 (P.sig f).params (ys.map e.arg) ∧
      ∀ H' v, Post H F1 W1 H' v ∧ HeldRet (P.sig f).held H' v → (isPtr v = true → o = true) →
        ∃ F2 top2, ∃ L : Nat → Nat, ∃ α', Sat P H' F2 top2 ⟨fun a => W.rest a + L a, W.priv⟩ [] α' (upd e x v) q ∧
          Adv W H F H' F2 ∧ Grows α p α' q := by
  obtain ⟨q1, w, h1, e1⟩ := chk_let hq
  subst e1
  simp only [expr] at h1
  split at h1
  · cases h1
  · rename_i σ hσ
    have hσ := hs f σ hσ
    subst hσ
    obtain ⟨p1, h2, h1⟩ := bind_ok h1
    obtain ⟨ws, h3, h1⟩ := bind_ok h1
    generalize hks : heldStill (tidy p) p1 (P.sig f) ws = ks at h1
    split at h1
    · cases h1
    obtain ⟨rfl, rfl⟩ : q1 = (result (reopen p1 ks) o { own := 1, once := (P.sig f).held }).1 ∧
        w = (result (reopen p1 ks) o { own := 1, once := (P.sig f).held }).2 := by
      rw [Except.ok.inj h1]; exact ⟨rfl, rfl⟩
    obtain ⟨hl, F1, s1, a1, f1, d1, hlen, hpre, hk, hn⟩ := call_ok (tidy_ok h).1 h2 h3
    rw [hks] at hpre hk hn
    refine ⟨F1, _, by simpa using hl, hpre, fun H' v ⟨hp, hhr⟩ hv => ?_⟩
    obtain ⟨F2, top2, L, s2, a2, hsame⟩ := after_ok s1 f1 d1 (fun t ht => ⟨(hk t ht).1, (hk t ht).2.1⟩) hp
    obtain ⟨F3, s3, a3⟩ := reopen_ok s2 hn fun t ht => by
      obtain ⟨h4, h5, h6, h7⟩ := hk t ht
      exact ⟨h4, h5, h6, fun a ha => by rw [hsame t a ht ha]; exact (h7 a ha).2⟩
    obtain ⟨α', s4, hw, hg⟩ := result_held_ok s3 hv hhr
    refine ⟨F3, top2, L, α', bind_env s4 hw, h.trans' a1 (s1.trans' a2 a3.outside), ?_, fun r hr => hg.2 r ?_⟩
    · have := hg.1; simp only [reopen_len, hlen, tidy_len, St.objs_bind] at this ⊢; exact this
    · simp only [reopen_len, hlen, tidy_len]; exact hr

/-- A closure applied. -/
theorem chk_apply {x o y ys} (h : Sat P H F top W [] α e p) (hq : step sigs findSig p (.vdecl x o (.ap y ys)) = .ok q) :
    ∃ F1 W1, Pre P H F1 top W1 (given ((Arg.var y :: ys).map e.arg)) ((Arg.var y :: ys).map e.arg) ∧
      ∀ H' v, Post H F1 W1 H' v → (isPtr v = true → o = true) →
        ∃ F2 top2, ∃ L : Nat → Nat, ∃ α', Sat P H' F2 top2 ⟨fun a => W.rest a + L a, W.priv⟩ [] α' (upd e x v) q ∧
          Adv W H F H' F2 ∧ Grows α p α' q := by
  obtain ⟨q1, w, h2, e1⟩ := chk_let hq
  subst e1
  simp only [expr] at h2
  obtain ⟨ws, h3, h2⟩ := bind_ok h2
  obtain ⟨p1, h4, h2⟩ := bind_ok h2
  obtain ⟨rfl, rfl⟩ : q1 = (result (tidy p1) o { own := 1 }).1 ∧ w = (result (tidy p1) o { own := 1 }).2 := by
    rw [Except.ok.inj h2]; exact ⟨rfl, rfl⟩
  have h0 := (tidy_ok h).1
  have hws := args_ok h0 h3
  obtain ⟨s0, f0, o0⟩ := noFlags_ok h0
  obtain ⟨F1, s1, a1, m1⟩ := consumeAll_ok (by rw [o0]; exact hws) s0 h4
  obtain ⟨s2, m2⟩ := tidy_ok s1
  have s2 := s2.gv_congr (gv' := ownedV (given ((Arg.var y :: ys).map e.arg)) ((Arg.var y :: ys).map e.arg))
    fun a => by rw [ownedV_given]; simp
  have hpre := s2.pre (tidy_nodeps p1) (ks := []) (fun a ha => by rw [borrowedV_given] at ha; cases ha)
    (fun a ha => by have := looseV_sub ha; rw [borrowedV_given] at this; cases this) (fun _ hs => by cases hs)
    (fun v hv => by rw [heldV_given] at hv; cases hv)
  refine ⟨F1, _, hpre, fun H' v hp hv => ?_⟩
  obtain ⟨F2, top2, L, s3, a3, _⟩ := after_ok s2 ((f0.same m1).same m2) (tidy_nodeps p1) (fun _ hs => by cases hs) hp
  obtain ⟨α', s4, hw, hg⟩ := result_ok s3 hv
  have hl : (tidy p1).objs.length = p.objs.length := by rw [m2.len, m1.len, o0, tidy_len]
  refine ⟨F2, top2, L, α', bind_env s4 hw, h.trans' a1 a3, ?_, fun r hr => hg.2 r (by rw [hl]; exact hr)⟩
  have := hg.1; rw [hl] at this; simpa only [St.objs_bind] using this

theorem argsOk_given (vs : List V) : argsOk (given vs) vs = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [given, List.map_cons, argsOk] at ih ⊢; simp [ih]

end

/-- What is shown of code that runs in up to `N` steps. -/
def SafeIn (P : Prog) (N n : Nat) : Conf → Out → Prop
  | .call .., _ => True
  | .code g H e is t, r => n ≤ N → Safe P (.code g H e is t) r

/-- Code that the check has accepted does what it's shown to do, if the calls that it makes do. -/
theorem safe_code {P : Prog} (hW : WorldOk P) {N} (hcalls : ∀ k, k ≤ N → ∀ f H vs r, Run P k (.call f H vs) r → Safe P (.call f H vs) r)
    {n c r} (hr : Run P n c r) : SafeIn P N n c r := by
  -- a step that leaves `H1` and state `q`, and then the rest of the run
  have next : ∀ {g : Fn} {cert H F top W α e p i is t H1 F1 α1 e1 q r} {L : Nat → Nat} {top1},
      FnOk P g cert → Sat P H F top W [] α e p →
      Safe P (.code g H1 e1 is t) r →
      chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p (i :: is) t = .ok () →
      step g.callees findSig p i = .ok q →
      Sat P H1 F1 top1 ⟨fun a => W.rest a + L a, W.priv⟩ [] α1 e1 q → Adv W H F H1 F1 →
      r ≠ .bad ∧ ∀ H' v, r = .ok H' v → Post H F W H' v ∧ HeldRet g.sig.held H' v := by
    intro g cert H F top W α e p i is t H1 F1 α1 e1 q r L top1 hg h ih hq h1 s1 a1
    simp only [chkI] at hq
    obtain ⟨q', h2, hq⟩ := bind_ok hq
    rw [h1] at h2; cases h2
    obtain ⟨h3, h4⟩ := ih cert F1 top1 _ α1 q hg s1 hq
    exact ⟨h3, fun H' v e => ⟨(h4 H' v e).1.step h a1, (h4 H' v e).2⟩⟩
  have next0 : ∀ {g : Fn} {cert H F top W α e p i is t H1 F1 α1 e1 q r top1},
      FnOk P g cert → Sat P H F top W [] α e p →
      Safe P (.code g H1 e1 is t) r →
      chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p (i :: is) t = .ok () →
      step g.callees findSig p i = .ok q → Sat P H1 F1 top1 W [] α1 e1 q → Adv W H F H1 F1 →
      r ≠ .bad ∧ ∀ H' v, r = .ok H' v → Post H F W H' v ∧ HeldRet g.sig.held H' v := by
    intro g cert H F top W α e p i is t H1 F1 α1 e1 q r top1 hg h ih hq h1 s1 a1
    exact next (L := fun _ => 0) hg h ih hq h1 s1 a1
  -- the first step of a checked body
  have first : ∀ {g : Fn} {cert p i is t},
      chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p (i :: is) t = .ok () →
      ∃ q, step g.callees findSig p i = .ok q := by
    intro g cert p i is t hq
    simp only [chkI] at hq
    obtain ⟨q, h1, _⟩ := bind_ok hq; exact ⟨q, h1⟩
  induction hr with
  | @stop c =>
    cases c with
    | call => trivial
    | code => intro _ _ _ _ _ _ _ _ _ _; exact ⟨by simp, fun _ _ e => by cases e⟩
  | callMore => intro _ _ _ _ _ _ _ _ _ _; exact ⟨by simp, fun _ _ e => by cases e⟩
  | fn | dangling | misgiven | miscounted | extern | unheld => trivial
  | bad hx =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨q1, w, h2, _⟩ := chk_let h1
    exact absurd rfl (eval_ok (tidy_ok h).1 (tidy_nodeps p) (fun f σ hσ => hg.callees f σ (findSig_mem hσ)) h2 hx).1
  | confused => intro _ _ _ _ _ _ _ _ _ _; exact ⟨by simp, fun _ _ e => by cases e⟩
  | bind hx ho _ ih =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨q1, w, h2, e1⟩ := chk_let h1
    subst e1
    obtain ⟨F1, top1, α1, L, s1, a1, hw, _⟩ := (eval_ok (tidy_ok h).1 (tidy_nodeps p) (fun f σ hσ => hg.callees f σ (findSig_mem hσ)) h2 hx).2 _ _ rfl ho
    exact next hg h (ih hle) hq h1 (bind_env s1 hw) a1
  | callBad hrun =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨F1, W1, hl, hpre, _⟩ := chk_call (fun f σ hσ => hg.callees f σ (findSig_mem hσ)) h h1
    exact absurd rfl (hcalls _ hle _ _ _ _ hrun F1 top _ hl hpre).1
  | callConfused => intro _ _ _ _ _ _ _ _ _ _; exact ⟨by simp, fun _ _ e => by cases e⟩
  | call hrun ho _ _ ih2 =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨F1, W1, hl, hpre, hk⟩ := chk_call (fun f σ hσ => hg.callees f σ (findSig_mem hσ)) h h1
    obtain ⟨F2, top2, L, α', s2, a2, _⟩ := hk _ _ ((hcalls _ (by omega) _ _ _ _ hrun F1 top _ hl hpre).2 _ _ rfl) ho
    exact next hg h (ih2 (by omega)) hq h1 s2 a2
  | callMistyped => intro _ _ _ _ _ _ _ _ _ _; exact ⟨by simp, fun _ _ e => by cases e⟩
  | apply hx ho _ ih =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨F1, W1, hpre, hk⟩ := chk_apply h h1
    obtain ⟨F2, top2, L, α', s2, a2, _⟩ := hk _ _ (hW.apply hx hpre) ho
    exact next hg h (ih hle) hq h1 s2 a2
  | applyDangling hf hn =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨F1, W1, hpre, _⟩ := chk_apply h h1
    obtain ⟨c, hc⟩ := hpre.closed (by simp [given]) (argsOk_given _) hf
    rw [hn] at hc; cases hc
  | applyMistyped => intro _ _ _ _ _ _ _ _ _ _; exact ⟨by simp, fun _ _ e => by cases e⟩
  | mistyped => intro _ _ _ _ _ _ _ _ _ _; exact ⟨by simp, fun _ _ e => by cases e⟩
  | jdecl _ ih =>
    intro hle cert F top W α p hg h hq
    exact next0 hg h (ih hle) hq (by simp [step]) h (.refl ..)
  | set hx hc _ hi _ ih =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨F1, s1, a1⟩ := set_ok h h1 hx hc hi
    exact next0 hg h (ih hle) hq h1 s1 a1
  | setBad hx hc =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    simp only [step] at h1
    obtain ⟨s, h2, _⟩ := bind_ok h1
    obtain ⟨_, _, c, h4, h5⟩ := own1_ok h h2 hx
    exact absurd h5 (hc c h4)
  | setConfused => intro _ _ _ _ _ _ _ _ _ _; exact ⟨by simp, fun _ _ e => by cases e⟩
  | setTag hx hc _ _ ih =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨F1, s1, a1⟩ := setTag_ok h h1 hx hc
    exact next0 hg h (ih hle) hq h1 s1 a1
  | setTagBad hx hc =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    simp only [step] at h1
    obtain ⟨s, h2, _⟩ := bind_ok h1
    obtain ⟨_, _, c, h4, h5⟩ := own1_ok h h2 hx
    exact absurd h5 (hc c h4)
  | sset hx hc _ _ _ _ ih =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨F1, s1, a1⟩ := sset_ok h h1 hx hc
    exact next0 hg h (ih hle) hq h1 s1 a1
  | ssetConfused | setTagImm | ssetImm | lost => intro _ _ _ _ _ _ _ _ _ _; exact ⟨by simp, fun _ _ e => by cases e⟩
  | ssetBad hx hc =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    simp only [step] at h1
    obtain ⟨s, h2, _⟩ := bind_ok h1
    obtain ⟨_, _, c, h4, h5⟩ := own1_ok h h2 hx
    exact absurd h5 (hc c h4)
  | incImm hx _ ih =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨F1, s1, a1⟩ := (inc_step h h1).1 _ hx
    exact next0 hg h (ih hle) hq h1 s1 a1
  | incPers hx hc h0 _ ih =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨c, hc', h2, _⟩ := (inc_step h h1).2 _ hx
    rw [hc] at hc'; cases hc'
    obtain ⟨F1, s1, a1⟩ := h2 h0
    exact next0 hg h (ih hle) hq h1 s1 a1
  | inc hx hc h0 _ ih =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨c, hc', _, h2⟩ := (inc_step h h1).2 _ hx
    rw [hc] at hc'; cases hc'
    obtain ⟨F1, s1, a1⟩ := h2 h0
    exact next0 hg h (ih hle) hq h1 s1 a1
  | incBad hx hc =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨c, hc', _⟩ := (inc_step h h1).2 _ hx
    rw [hc] at hc'; cases hc'
  | dec hd _ ih =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨H1, F1, e1, s1, a1⟩ := dec_step h h1 hd
    cases e1
    exact next0 hg h (ih hle) hq h1 s1 a1
  | decBad hd =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨H1, F1, e1, _⟩ := dec_step h h1 hd
    cases e1
  | delImm hx _ ih =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    exact next0 hg h (ih hle) hq h1 ((del_step h h1).1 _ hx) (.refl ..)
  | del hx _ _ _ ih =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨_, F1, s1, a1⟩ := (del_step h h1).2 _ hx
    exact next0 hg h (ih hle) hq h1 s1 a1
  | delBad hx hc =>
    intro hle cert F top W α p hg h hq
    obtain ⟨q, h1⟩ := first hq
    obtain ⟨⟨c, h2, h3⟩, _⟩ := (del_step h h1).2 _ hx
    exact absurd h3 (hc c h2)
  | ret =>
    intro hle cert F top W α p hg h hq
    simp only [chkI, chkT] at hq
    refine ⟨by simp, fun H' v e => ?_⟩
    cases e; exact ret_ok h hq
  | retConfused => intro _ _ _ _ _ _ _ _ _ _; exact ⟨by simp, fun _ _ e => by cases e⟩
  | unreachable => intro _ _ _ _ _ _ _ _ _ _; exact ⟨by simp, fun _ _ e => by cases e⟩
  | @jmp _ g H e j ys b r hb _ _ ih =>
    intro hle cert F top W α p hg h hq
    simp only [chkI, chkT] at hq
    obtain ⟨q, F1, L, α', h1, a1, s1⟩ := jump_ok h hq hb
    have hc := hg.certified
    simp only [certified] at hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    have hb' : chkB ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ q b.body = .ok () := by
      have : ∀ l : List (Nat × St), (l.forM fun (j, q) => match (blocksB g.body).find? (·.j == j) with
          | none => Except.error s!"no block {j}"
          | some b => chkB ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ q b.body) = Except.ok () → (j, q) ∈ l →
          chkB ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ q b.body = .ok () := by
        intro l
        induction l with
        | nil => intro _ h; cases h
        | cons a l ihl =>
          intro h1 h2
          rw [List.forM_eq_forM, List.forM_cons] at h1
          obtain ⟨_, h3, h4⟩ := bind_ok h1
          rcases List.mem_cons.1 h2 with e | h2
          · subst e; simp only [hb] at h3; exact h3
          · exact ihl (by rw [List.forM_eq_forM]; exact h4) h2
      exact this cert hc h1
    rw [chkB_mk] at hb'
    obtain ⟨h2, h3⟩ := ih (by omega) cert F1 top _ α' q hg s1 hb'
    exact ⟨h2, fun H' v e => ⟨(h3 H' v e).1.step h a1, (h3 H' v e).2⟩⟩
  | caseBad hx hc =>
    intro hle cert F top W α p hg h hq
    simp only [chkI, chkT] at hq
    obtain ⟨w, h1, hq⟩ := bind_ok hq
    have hw := var_ok h h1
    rw [hx] at hw
    split at hq
    · rename_i hal
      cases w with
      | imm k => cases k <;> simp [VRel, isPtr] at hw
      | flag s => simp [VRel] at hw
      | gone => simp [aliveV] at hal
      | ref s =>
        obtain ⟨c, hc'⟩ := h.live (aliveV_sound hal rfl) hw.2.symm
        rw [hc] at hc'; cases hc'
    · cases hq
  | caseCtor ht hp _ ih =>
    intro hle cert F top W α p hg h hq
    simp only [chkI, chkT] at hq
    obtain ⟨w, h1, hq⟩ := bind_ok hq
    split at hq
    · obtain ⟨_, hm⟩ := pick_ctor hp
      obtain ⟨o, h2, h3⟩ := chkA_ctor hq hm
      obtain ⟨q, F1, e1, s1, a1⟩ := enter_ctor h (var_ok h h1) h2 ht
      have h4 := h3 q e1
      rw [chkB_mk] at h4
      obtain ⟨h5, h6⟩ := ih hle cert F1 top W α q hg s1 h4
      exact ⟨h5, fun H' v e => ⟨(h6 H' v e).1.step0 h a1, (h6 H' v e).2⟩⟩
    · cases hq
  | @caseDefault _ g H e x as t r b _ ht hp _ ih =>
    intro hle cert F top W α p hg h hq
    simp only [chkI, chkT] at hq
    obtain ⟨w, h1, hq⟩ := bind_ok hq
    split at hq
    · have hn : t.1 ∉ named as := fun hn => by
        obtain ⟨k, r, b, h2⟩ := pick_named hn; rw [hp] at h2; cases h2
      obtain ⟨o, h2, h3⟩ := chkA_default hq (pick_default hp)
      obtain ⟨q, F1, e1, s1, a1⟩ := enter_default h (var_ok h h1) h2 ht hn
      have h4 := h3 q e1
      rw [chkB_mk] at h4
      obtain ⟨h5, h6⟩ := ih hle cert F1 top W α q hg s1 h4
      exact ⟨h5, fun H' v e => ⟨(h6 H' v e).1.step0 h a1, (h6 H' v e).2⟩⟩
    · cases hq
  | caseNone => intro _ _ _ _ _ _ _ _ _ _; exact ⟨by simp, fun _ _ e => by cases e⟩
  | caseKind => intro _ _ _ _ _ _ _ _ _ _; exact ⟨by simp, fun _ _ e => by cases e⟩

/-- A call does what it's shown to do, of a function that has been checked or has no code here, if all calls in fewer steps do. -/
theorem safe_call {P : Prog} (hW : WorldOk P) {n f H vs r} (hf : ∀ g, P.fns f = some g → P.sig f = g.sig ∧ ∃ cert, FnOk P g cert)
    (hcalls : ∀ k, k < n → ∀ f H vs r, Run P k (.call f H vs) r → Safe P (.call f H vs) r) (hr : Run P n (.call f H vs) r) :
    Safe P (.call f H vs) r := by
  intro F top W hl' hpre
  cases hr with
  | stop | misgiven | miscounted => exact ⟨by simp, fun _ _ e => by cases e⟩
  | @fn n _ _ _ g _ hg hl ha hr =>
    obtain ⟨hsig, cert, hg⟩ := hf g hg
    rw [hsig] at hpre ha
    have hc := hg.certified
    simp only [certified] at hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, h1, _⟩ := bind_ok hc
    have s0 : Sat P H F top W (ownedV g.sig.params vs) (fun _ => .imm 0) (fun _ => .imm 0) {} := by
      refine ⟨hpre.inv.congr fun a => by simp [held, sumTo],
        fun a c hc hne => .inl ⟨(hpre.full a c hc hne).1, fun s hs => by simp at hs⟩, ?_, ?_, hpre.const, fun a ha => ?_⟩
      · intro x w hx; simp [lookup] at hx
      · intro s hs; simp at hs
      · obtain ⟨h2, h3, h4, h5, _⟩ := hpre.priv a ha
        exact ⟨h2, h3, h4, h5, fun s hs => by simp at hs⟩
    obtain ⟨α', s1⟩ := start_ok s0 hl ha hpre.borrowed (fun a c hc hne => (hpre.full a c hc hne).2)
      (fun a ha => (hpre.priv a ha).2.2.2.2) hpre.held
    rw [chkB_mk] at h1
    rw [hsig]
    exact safe_code hW (fun k hk => hcalls k (Nat.lt_succ_of_le hk)) hr (Nat.le_refl _) cert F top W α' _ hg s1 h1
  | dangling ha hl hf hn =>
    obtain ⟨c, hc⟩ := hpre.closed hl ha hf
    rw [hn] at hc; cases hc
  | extern hf ha _ _ hx =>
    refine ⟨by simp, fun H' v e => ?_⟩
    cases e; exact hW.extern hf hl' hx hpre
  | unheld _ _ _ hh => exact absurd hpre.held hh

theorem safe {P : Prog} (hP : ProgOk P) {n c r} (hr : Run P n c r) : Safe P c r := by
  have calls : ∀ n f H vs r, Run P n (.call f H vs) r → Safe P (.call f H vs) r := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih => exact fun f H vs r hr => safe_call hP.world (fun g hg => ⟨hP.sig f g hg, hP.fns f g hg⟩) ih hr
  cases c with
  | call => exact calls _ _ _ _ _ hr
  | code => exact safe_code hP.world (fun k _ => calls k) hr (Nat.le_refl _)

/-- A heap in which every reference is counted: those in its objects' fields, and `held`. -/
def Counted (H : Heap) (held : Nat → Nat) : Prop :=
  ∃ top, HInv H (fun a => match H a with | some c => c.fields | none => []) top held

/-- **The ownership theorem.** In a program whose functions the checker says yes to, a call that is given
what the function's signature asks for never touches an object that is not there, never releases one that
is not there, and never changes one that something else holds; it leaves every object that something
else holds with the fields it had; and what it returns is held once where its signature promises that. A constant's object is persistent (`hc`), or, in code compiled just in time, one that the
interpreter holds (`hi`): the function counts what it takes of it. -/
theorem never_bad {P : Prog} (hP : ProgOk P) {n f H vs r} {rest : Nat → Nat} (hr : Run P n (.call f H vs) r)
    (hl : (P.sig f).params.length = vs.length)
    (hH : Counted H fun a => rest a + cnt a (ownedV (P.sig f).params vs))
    (hb : ∀ a, V.ptr a ∈ borrowedV (P.sig f).params vs → 0 < rest a)
    (hc : ∀ g a, P.const g = .ptr a → ∃ c, H a = some c ∧ c.count = 0)
    (hi : ∀ g a, P.interp g = .ptr a → 0 < rest a)
    (hh : ∀ a, V.ptr a ∈ heldV (P.sig f).params vs → ∃ c, H a = some c ∧ c.count = 1) :
    r ≠ .bad ∧ ∀ H' v, r = .ok H' v → HeldRet (P.sig f).held H' v ∧ ∀ a c, 0 < rest a → H a = some c →
      ∃ c', H' a = some c' ∧ c'.tag = c.tag ∧ c'.fields = c.fields := by
  obtain ⟨top, hH⟩ := hH
  have := safe hP hr _ top ⟨rest, fun _ => False⟩ hl
    ⟨hH, fun a c hc hne => absurd (by simp [hc]) hne, fun a ha => ⟨a, .inl (hb a ha), .refl a⟩,
      ⟨hc, fun g a h => ⟨hi g a h, id⟩⟩, fun _ h => h.elim, hh⟩
  refine ⟨this.1, fun H' v e => ⟨(this.2 H' v e).2, fun a c h1 h2 => ?_⟩⟩
  obtain ⟨F', _, _, _, _, h3, _⟩ := (this.2 H' v e).1
  obtain ⟨_, c', h4, h5, h6, _⟩ := h3.keep a ⟨a, .inl h1, .refl a⟩ c h2
  exact ⟨c', h4, h5, h6⟩

/-- **What a promise is worth.** An object that nothing in the heap refers to, and that the call is given only at
parameters whose function leaves it untouched, is the same after the call: the same count, fields and numbers. Nothing
refers to it then either, and it is not what the call returns; so who held it once before holds it once. (`hg`: it is no
constant's, which the function may count.) -/
theorem left_untouched {P : Prog} (hP : ProgOk P) {n f H vs H' v} {rest : Nat → Nat}
    (hr : Run P n (.call f H vs) (.ok H' v)) (hl : (P.sig f).params.length = vs.length)
    (hH : Counted H fun a => rest a + cnt a (ownedV (P.sig f).params vs))
    (hb : ∀ a, V.ptr a ∈ borrowedV (P.sig f).params vs → 0 < rest a)
    (hc : ∀ g a, P.const g = .ptr a → ∃ c, H a = some c ∧ c.count = 0)
    (hi : ∀ g a, P.interp g = .ptr a → 0 < rest a)
    (hh : ∀ a, V.ptr a ∈ heldV (P.sig f).params vs → ∃ c, H a = some c ∧ c.count = 1)
    {a c} (hg : ∀ g, P.interp g ≠ .ptr a) (ha : H a = some c) (h0 : c.count ≠ 0) (h1 : 0 < rest a) (hn : ∀ b d, H b = some d → V.ptr a ∉ d.fields)
    (ho : V.ptr a ∉ ownedV (P.sig f).params vs) (hu : V.ptr a ∉ looseV (P.sig f).params vs) :
    H' a = some c ∧ v ≠ .ptr a ∧ ∀ b d, H' b = some d → V.ptr a ∉ d.fields := by
  obtain ⟨top, hH⟩ := hH
  have none : refs (fun a => match H a with | some c => c.fields | none => []) top a = 0 := by
    refine Nat.eq_zero_of_not_pos fun h => ?_
    obtain ⟨b, _, h⟩ := sumTo_pos h
    replace h := cnt_pos.1 h
    dsimp only at h
    split at h
    · exact hn _ _ (by assumption) h
    · cases h
  obtain ⟨F', top', L, i, full, adv, priv⟩ := (safe hP hr _ top ⟨rest, fun b => b = a⟩ hl
    ⟨hH, fun a c hc hne => absurd (by simp [hc]) hne, fun a ha => ⟨a, .inl (hb a ha), .refl a⟩,
      ⟨hc, fun g b h => ⟨hi g b h, fun e => hg g (e ▸ h)⟩⟩, fun b e => by subst e; exact ⟨none, h1, ⟨c, ha, h0⟩, ho, hu⟩, hh⟩).2 H' v rfl |>.1
  have same : H' a = some c := (adv.priv a rfl).trans ha
  refine ⟨same, (priv a rfl).2, fun b d hb' hm => ?_⟩
  by_cases e : b = a
  · subst e; rw [same] at hb'; cases hb'; exact hn _ _ ha hm
  · have h2 : F' b = d.fields := by
      by_cases h : F' b = d.fields
      · exact h
      · exact absurd (full b d hb' h) e
    have h3 : b < top' := by
      rcases Nat.lt_or_ge b top' with h | h
      · exact h
      · rw [i.bound b h] at hb'; cases hb'
    have := refs_pos (F := F') h3 (h2 ▸ hm)
    exact absurd (priv a rfl).1 (by omega)

end Own

#print axioms Own.never_bad
#print axioms Own.left_untouched
