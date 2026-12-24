import Own.Sound
import Own.Alone

/-! # A program with some of its functions changed

`Q` is `P` with some functions changed, each of which may call any other, changed or not. What has to be shown of a changed one:
that a call of it is one of the old function's, where all calls that `Q` makes in fewer steps are ones that `P` makes too
(`Replaced.fns`). Then every call that `Q` makes is one that `P` makes (`calls_ok`). A step: a function or a join point entered. -/

namespace Own

section
variable {P Q : Prog}

theorem eval_world (hw : SameWorld P Q) {H e ex r} (h : Eval Q H e ex r) : Eval P H e ex r := by
  have h1 : ∀ x, Q.const x = P.const x := fun x => by rw [hw]
  have h2 : ∀ x, Q.lit x = P.lit x := fun x => by rw [hw]
  cases h with
  | const => rw [h1]; exact .const
  | interp => rw [show Q.interp = P.interp by rw [hw]]; exact .interp
  | papOnce => rw [h1]; exact .papOnce
  | papHeld h => exact .papHeld (by rw [show P.sig = Q.sig by rw [hw]]; exact h)
  | leafOnce => rw [h1]; exact .leafOnce
  | pap h => rw [h2]; exact .pap h
  | leaf h => rw [h2]; exact .leaf h
  | imm => exact .imm
  | ctor h => exact .ctor h
  | frame h => exact .frame h
  | reuseNew a b c => exact .reuseNew a b c
  | reuse a b c d e => exact .reuse a b c d e
  | reuseBad a b => exact .reuseBad a b
  | reuseNone a b => exact .reuseNone a b
  | reuseOther a b c => exact .reuseOther a b c
  | proj a b c => exact .proj a b c
  | projDead a b => exact .projDead a b
  | projNone a b c => exact .projNone a b c
  | projImm a => exact .projImm a
  | elem a b c d => exact .elem a b c d
  | elemElse a b c d => exact .elemElse a b c d
  | elemElseDead a b c d => exact .elemElseDead a b c d
  | elemDead a b => exact .elemDead a b
  | elemImm a => exact .elemImm a
  | scalar a b => exact .scalar a b
  | scalarImm a => exact .scalarImm a
  | scalarNone a => exact .scalarNone a
  | scalarDead a b => exact .scalarDead a b
  | boxed a b => exact .boxed a b
  | boxedPtr a => exact .boxedPtr a
  | num => exact .num
  | small a => exact .small a
  | smallPtr a => exact .smallPtr a
  | isShared a b => exact .isShared a b
  | isSharedDead a b => exact .isSharedDead a b
  | isSharedImm a => exact .isSharedImm a

/-! ## What the first check says of code it has accepted -/

section
variable {g : Fn} {cert : List (Nat × St)} {H : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {e : Env} {p : St}

theorem chk_step {i is t} (hq : chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p (i :: is) t = .ok ()) :
    ∃ q, step g.callees findSig p i = .ok q ∧ chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ q is t = .ok () := by
  simp only [chkI] at hq
  exact bind_ok hq

theorem chk_let {x o ex q} (hq : step g.callees findSig p (.vdecl x o ex) = .ok q) :
    ∃ q1 w, expr g.callees findSig (tidy p) o ex = .ok (q1, w) ∧ q = q1.bind x w := by
  simp only [step] at hq
  obtain ⟨⟨q1, w⟩, h1, hq⟩ := bind_ok hq
  cases hq; exact ⟨q1, w, h1, rfl⟩

/-- What checked code calls is among its callees. -/
theorem chk_callee {x o f ys q} (hq : step g.callees findSig p (.vdecl x o (.call f ys)) = .ok q) : ∃ σ, (f, σ) ∈ g.callees := by
  obtain ⟨q1, w, h1, _⟩ := chk_let hq
  simp only [expr] at h1
  split at h1
  · cases h1
  · rename_i σ hσ; exact ⟨σ, findSig_mem hσ⟩

/-- A call of `f` in checked code. -/
theorem chk_call {x o f ys q} (hg : FnOk P g cert) (h : Sat P H F top W [] α e p)
    (hq : step g.callees findSig p (.vdecl x o (.call f ys)) = .ok q) :
    ∃ F1 W1, (P.sig f).params.length = (ys.map e.arg).length ∧ Pre P H F1 top W1 (P.sig f).params (ys.map e.arg) ∧
      ∀ H' v, Post H F1 W1 H' v ∧ HeldRet (P.sig f).held H' v → (isPtr v = true → o = true) →
        ∃ F2 top2 W2 α', Sat P H' F2 top2 W2 [] α' (upd e x v) q := by
  obtain ⟨q1, w, h1, e1⟩ := chk_let hq
  subst e1
  simp only [expr] at h1
  split at h1
  · cases h1
  · rename_i σ hσ
    have hσ := hg.callees f σ (findSig_mem hσ)
    subst hσ
    obtain ⟨p1, h2, h1⟩ := bind_ok h1
    obtain ⟨ws, h3, h1⟩ := bind_ok h1
    generalize hks : heldStill (tidy p) p1 (P.sig f) ws = ks at h1
    split at h1
    · cases h1
    obtain ⟨rfl, rfl⟩ : q1 = (result (reopen p1 ks) o (if (P.sig f).held then { own := 1, opened := true } else { own := 1 })).1 ∧
        w = (result (reopen p1 ks) o (if (P.sig f).held then { own := 1, opened := true } else { own := 1 })).2 := by
      rw [Except.ok.inj h1]; exact ⟨rfl, rfl⟩
    obtain ⟨hl, F1, s1, _, f1, d1, _, hpre, hk, hn⟩ := call_ok (tidy_ok h).1 h2 h3
    rw [hks] at hpre hk hn
    refine ⟨F1, _, by simpa using hl, hpre, fun H' v ⟨hp, hhr⟩ hv => ?_⟩
    obtain ⟨F2, top2, L, s2, _, hsame⟩ := after_ok s1 f1 d1 (fun t ht => ⟨(hk t ht).1, (hk t ht).2.1⟩) hp
    obtain ⟨F3, s3, _⟩ := reopen_ok s2 hn fun t ht => by
      obtain ⟨h4, h5, h6, h7⟩ := hk t ht
      exact ⟨h4, h5, h6, fun a ha => by rw [hsame t a ht ha]; exact (h7 a ha).2⟩
    obtain ⟨α', s4, hw, _⟩ := result_held_ok s3 hv hhr
    exact ⟨F3, top2, _, α', bind_env s4 hw⟩

/-- A closure applied in checked code. -/
theorem chk_apply {x o y ys q} (h : Sat P H F top W [] α e p) (hq : step g.callees findSig p (.vdecl x o (.ap y ys)) = .ok q) :
    ∃ F1 W1, Pre P H F1 top W1 (given ((Arg.var y :: ys).map e.arg)) ((Arg.var y :: ys).map e.arg) ∧
      ∀ H' v, Post H F1 W1 H' v → (isPtr v = true → o = true) →
        ∃ F2 top2 W2 α', Sat P H' F2 top2 W2 [] α' (upd e x v) q := by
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
  obtain ⟨F1, s1, _, m1⟩ := consumeAll_ok (by rw [o0]; exact hws) s0 h4
  obtain ⟨s2, m2⟩ := tidy_ok s1
  have s2 := s2.gv_congr (gv' := ownedV (given ((Arg.var y :: ys).map e.arg)) ((Arg.var y :: ys).map e.arg))
    fun a => by rw [ownedV_given]; simp
  have hpre := s2.pre (tidy_nodeps p1) (ks := []) (fun a ha => by rw [borrowedV_given] at ha; cases ha)
    (fun a ha => by have := looseV_sub ha; rw [borrowedV_given] at this; cases this) (fun _ hs => by cases hs)
    (fun v hv => by rw [heldV_given] at hv; cases hv)
  refine ⟨F1, _, hpre, fun H' v hp hv => ?_⟩
  obtain ⟨F2, top2, L, s3, _⟩ := after_ok s2 ((f0.same m1).same m2) (tidy_nodeps p1) (fun _ hs => by cases hs) hp
  obtain ⟨α', s4, hw, _⟩ := result_ok s3 hv
  exact ⟨F2, top2, _, α', bind_env s4 hw⟩

theorem cert_mem {g : Fn} {cert : List (Nat × St)} {j q b} (hc : certified g cert = .ok ()) (hm : (j, q) ∈ cert)
    (hb : (blocksB g.body).find? (·.j == j) = some b) : chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ q b.body.is b.body.tm = .ok () := by
  simp only [certified] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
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
  have := this cert hc hm
  rw [chkB_mk] at this; exact this

/-- A call begins in the state that the check begins with. -/
theorem fn_start {vs} (hc : certified g cert = .ok ()) (hl : g.sig.params.length = vs.length)
    (ha : argsOk g.sig.params vs = true) (hpre : Pre P H F top W g.sig.params vs) :
    ∃ p α, Sat P H F top W [] α (bindAll (fun _ => .imm 0) g.sig.params vs) p ∧
      chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p g.body.is g.body.tm = .ok () := by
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
  obtain ⟨α, s1⟩ := start_ok s0 hl ha hpre.borrowed (fun a c hc hne => (hpre.full a c hc hne).2)
    (fun a ha => (hpre.priv a ha).2.2.2.2) hpre.held
  rw [chkB_mk] at h1
  exact ⟨_, α, s1, h1⟩

end

/-! ## The two programs -/

/-- A call of `f` that `Q` makes in `n` steps, given what `f`'s signature asks, `P` makes of `of f`: with the same result and the
same heap, in as many steps or more. -/
def CallOk (P Q : Prog) (of : String → String) (f : String) (n : Nat) : Prop :=
  ∀ {H vs r F top W}, (P.sig f).params.length = vs.length → Pre P H F top W (P.sig f).params vs → Run Q n (.call f H vs) r →
    Old P n (.call (of f) H vs) r

/-- `f` is in both programs as it was, checked, and calls every function by its own name. -/
structure Unchanged (P Q : Prog) (of : String → String) (f : String) : Prop where
  name : of f = f
  fn : Q.fns f = P.fns f
  sig : ∀ g, P.fns f = some g → P.sig f = g.sig
  ok : ∀ g, P.fns f = some g → ∃ cert, FnOk P g cert
  callees : ∀ g, P.fns f = some g → ∀ h σ, (h, σ) ∈ g.callees → of h = h

/-- `Q` is `P` with some functions changed. `of`: which function of `P` one of `Q` stands for (a copy may have a name of its own). -/
structure Replaced (P Q : Prog) (of : String → String) : Prop where
  world : SameWorld P Q
  world_ok : WorldOk P
  /-- What such a call returns is what the signature promises. -/
  post : ∀ {f n m H vs H' v F top W}, (P.sig f).params.length = vs.length → Pre P H F top W (P.sig f).params vs →
    Run Q n (.call f H vs) (.ok H' v) → Run P m (.call (of f) H vs) (.ok H' v) → Post H F W H' v ∧ HeldRet (P.sig f).held H' v
  /-- A changed function: a call of it in `n` steps is one of `P`'s, if every call in fewer is. -/
  fns : ∀ f, Unchanged P Q of f ∨ ∀ n, (∀ k, k < n → ∀ h, CallOk P Q of h k) → CallOk P Q of f n

/-- What is shown of code that is in both programs, in up to `N` steps. -/
def UnchangedDoes (P : Prog) (of : String → String) (N n : Nat) : Conf → Out → Prop
  | .call .., _ => True
  | .code g H e is t, r => n ≤ N → (∀ h σ, (h, σ) ∈ g.callees → of h = h) → ∀ cert F top W α p, FnOk P g cert →
      Sat P H F top W [] α e p → chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ p is t = .ok () → Old P n (.code g H e is t) r

/-- Code that is in both programs does in `P` what it does in `Q`, if the calls that it makes do. -/
theorem unchanged_does {of : String → String} (hR : Replaced P Q of) {N} (hcalls : ∀ k, k ≤ N → ∀ h, CallOk P Q of h k) {n c r}
    (hr : Run Q n c r) : UnchangedDoes P of N n c r := by
  induction hr with
  | @stop c => cases c with
    | call => trivial
    | code => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .stop⟩
  | fn => trivial
  | dangling => trivial
  | misgiven | miscounted => trivial
  | extern => trivial
  | bad hx => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .bad (eval_world hR.world hx)⟩
  | confused hx => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .confused (eval_world hR.world hx)⟩
  | mistyped hx hv => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .mistyped (eval_world hR.world hx) hv⟩
  | bind hx ho _ ih =>
    intro hle hnm cert F top W α p hg h hq
    have hx := eval_world hR.world hx
    obtain ⟨q, h1, hq⟩ := chk_step hq
    obtain ⟨q1, w, h2, e1⟩ := chk_let h1
    subst e1
    obtain ⟨F1, top1, α1, _, s1, _, hw, _⟩ := (eval_ok (tidy_ok h).1 (tidy_nodeps p) (fun f σ hσ => hg.callees f σ (findSig_mem hσ)) h2 hx).2 _ _ rfl ho
    obtain ⟨m, h3, h4⟩ := ih hle hnm cert F1 top1 _ α1 _ hg (bind_env s1 hw) hq
    exact ⟨m, h3, .bind hx ho h4⟩
  | @callBad _ _ _ _ _ _ _ _ _ _ hrun _ =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, _⟩ := chk_step hq
    obtain ⟨F1, W1, hl, hpre, _⟩ := chk_call hg h h1
    obtain ⟨σ, hσ⟩ := chk_callee h1
    obtain ⟨m, h3, h4⟩ := hcalls _ hle _ hl hpre hrun
    rw [hnm _ σ hσ] at h4
    exact ⟨m, h3, .callBad h4⟩
  | callConfused hrun _ =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, _⟩ := chk_step hq
    obtain ⟨F1, W1, hl, hpre, _⟩ := chk_call hg h h1
    obtain ⟨σ, hσ⟩ := chk_callee h1
    obtain ⟨m, h3, h4⟩ := hcalls _ hle _ hl hpre hrun
    rw [hnm _ σ hσ] at h4
    exact ⟨m, h3, .callConfused h4⟩
  | callMore hrun _ =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, _⟩ := chk_step hq
    obtain ⟨F1, W1, hl, hpre, _⟩ := chk_call hg h h1
    obtain ⟨σ, hσ⟩ := chk_callee h1
    obtain ⟨m, h3, h4⟩ := hcalls _ hle _ hl hpre hrun
    rw [hnm _ σ hσ] at h4
    exact ⟨m, h3, .callMore h4⟩
  | callMistyped hrun hv _ =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, _⟩ := chk_step hq
    obtain ⟨F1, W1, hl, hpre, _⟩ := chk_call hg h h1
    obtain ⟨σ, hσ⟩ := chk_callee h1
    obtain ⟨m, h3, h4⟩ := hcalls _ hle _ hl hpre hrun
    rw [hnm _ σ hσ] at h4
    exact ⟨m, h3, .callMistyped h4 hv⟩
  | call hrun ho _ _ ih2 =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, hq⟩ := chk_step hq
    obtain ⟨F1, W1, hl, hpre, hk⟩ := chk_call hg h h1
    obtain ⟨σ, hσ⟩ := chk_callee h1
    obtain ⟨m, h3, h4⟩ := hcalls _ (by omega) _ hl hpre hrun
    obtain ⟨F2, top2, W2, α', s2⟩ := hk _ _ (hR.post hl hpre hrun h4) ho
    obtain ⟨m', h5, h6⟩ := ih2 (by omega) hnm cert F2 top2 W2 α' q hg s2 hq
    rw [hnm _ σ hσ] at h4
    exact ⟨m + m', Nat.add_le_add h3 h5, .call h4 ho h6⟩
  | apply hx ho _ ih =>
    intro hle hnm cert F top W α p hg h hq
    rw [show Q.apply = P.apply by rw [hR.world]] at hx
    obtain ⟨q, h1, hq⟩ := chk_step hq
    obtain ⟨F1, W1, hpre, hk⟩ := chk_apply h h1
    obtain ⟨F2, top2, W2, α', s2⟩ := hk _ _ (hR.world_ok.apply hx hpre) ho
    obtain ⟨m, h3, h4⟩ := ih hle hnm cert F2 top2 W2 α' q hg s2 hq
    exact ⟨m, h3, .apply hx ho h4⟩
  | applyDangling hf hn => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .applyDangling hf hn⟩
  | applyMistyped hx hv =>
    intro _ _ _ _ _ _ _ _ _ _ _
    rw [show Q.apply = P.apply by rw [hR.world]] at hx
    exact ⟨0, Nat.le_refl _, .applyMistyped hx hv⟩
  | jdecl _ ih =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, hq⟩ := chk_step hq
    simp only [step] at h1; cases h1
    obtain ⟨m, h3, h4⟩ := ih hle hnm cert F top W α _ hg h hq
    exact ⟨m, h3, .jdecl h4⟩
  | set hx hc h0 hi _ ih =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, hq⟩ := chk_step hq
    obtain ⟨F1, s1, _⟩ := set_ok h h1 hx hc hi
    obtain ⟨m, h3, h4⟩ := ih hle hnm cert F1 top W α q hg s1 hq
    exact ⟨m, h3, .set hx hc h0 hi h4⟩
  | setBad hx hc => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .setBad hx hc⟩
  | setConfused hx => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .setConfused hx⟩
  | setTag hx hc h0 _ ih =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, hq⟩ := chk_step hq
    obtain ⟨F1, s1, _⟩ := setTag_ok h h1 hx hc
    obtain ⟨m, h3, h4⟩ := ih hle hnm cert F1 top W α q hg s1 hq
    exact ⟨m, h3, .setTag hx hc h0 h4⟩
  | setTagBad hx hc => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .setTagBad hx hc⟩
  | sset hx hc h0 hy _ ih =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, hq⟩ := chk_step hq
    obtain ⟨F1, s1, _⟩ := sset_ok h h1 hx hc
    obtain ⟨m, h3, h4⟩ := ih hle hnm cert F1 top W α q hg s1 hq
    exact ⟨m, h3, .sset hx hc h0 hy h4⟩
  | ssetBad hx hc => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .ssetBad hx hc⟩
  | ssetConfused hx => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .ssetConfused hx⟩
  | setTagImm hx => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .setTagImm hx⟩
  | ssetImm hx => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .ssetImm hx⟩
  | lost hb => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .lost hb⟩
  | incImm hx _ ih =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, hq⟩ := chk_step hq
    obtain ⟨F1, s1, _⟩ := (inc_step h h1).1 _ hx
    obtain ⟨m, h3, h4⟩ := ih hle hnm cert F1 top W α q hg s1 hq
    exact ⟨m, h3, .incImm hx h4⟩
  | incPers hx hc h0 _ ih =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, hq⟩ := chk_step hq
    obtain ⟨c, hc', h2, _⟩ := (inc_step h h1).2 _ hx
    rw [hc] at hc'; cases hc'
    obtain ⟨F1, s1, _⟩ := h2 h0
    obtain ⟨m, h3, h4⟩ := ih hle hnm cert F1 top W α q hg s1 hq
    exact ⟨m, h3, .incPers hx hc h0 h4⟩
  | inc hx hc h0 _ ih =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, hq⟩ := chk_step hq
    obtain ⟨c, hc', _, h2⟩ := (inc_step h h1).2 _ hx
    rw [hc] at hc'; cases hc'
    obtain ⟨F1, s1, _⟩ := h2 h0
    obtain ⟨m, h3, h4⟩ := ih hle hnm cert F1 top W α q hg s1 hq
    exact ⟨m, h3, .inc hx hc h0 h4⟩
  | incBad hx hc => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .incBad hx hc⟩
  | dec hd _ ih =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, hq⟩ := chk_step hq
    obtain ⟨H1, F1, e1, s1, _⟩ := dec_step h h1 hd
    cases e1
    obtain ⟨m, h3, h4⟩ := ih hle hnm cert F1 top W α q hg s1 hq
    exact ⟨m, h3, .dec hd h4⟩
  | decBad hd => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .decBad hd⟩
  | delImm hx _ ih =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, hq⟩ := chk_step hq
    obtain ⟨m, h3, h4⟩ := ih hle hnm cert F top W α q hg ((del_step h h1).1 _ hx) hq
    exact ⟨m, h3, .delImm hx h4⟩
  | del hx hc h0 _ ih =>
    intro hle hnm cert F top W α p hg h hq
    obtain ⟨q, h1, hq⟩ := chk_step hq
    obtain ⟨_, F1, s1, _⟩ := (del_step h h1).2 _ hx
    obtain ⟨m, h3, h4⟩ := ih hle hnm cert F1 top W α q hg s1 hq
    exact ⟨m, h3, .del hx hc h0 h4⟩
  | delBad hx hc => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .delBad hx hc⟩
  | ret hv => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .ret hv⟩
  | retConfused h1 h2 => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .retConfused h1 h2⟩
  | unreachable => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .unreachable⟩
  | jmp hb hl _ ih =>
    intro hle hnm cert F top W α p hg h hq
    simp only [chkI, chkT] at hq
    obtain ⟨q, L, α', h1, s1⟩ := jump_ok h hq hb
    obtain ⟨m, h3, h4⟩ := ih (by omega) hnm cert F top _ α' q hg s1 (cert_mem hg.certified h1 hb)
    exact ⟨m + 1, Nat.succ_le_succ h3, .jmp hb hl h4⟩
  | caseBad hx hc => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .caseBad hx hc⟩
  | caseCtor ht hp _ ih =>
    intro hle hnm cert F top W α p hg h hq
    simp only [chkI, chkT] at hq
    obtain ⟨w, h1, hq⟩ := bind_ok hq
    split at hq
    · obtain ⟨_, hm⟩ := pick_ctor hp
      obtain ⟨o, h2, h3⟩ := chkA_ctor hq hm
      obtain ⟨q, F1, e1, s1, _⟩ := enter_ctor h (var_ok h h1) h2 ht
      have h4 := h3 q e1
      rw [chkB_mk] at h4
      obtain ⟨m, h5, h6⟩ := ih hle hnm cert F1 top W α q hg s1 h4
      exact ⟨m, h5, .caseCtor ht hp h6⟩
    · cases hq
  | @caseDefault _ g H e x as t r b _ ht hp _ ih =>
    intro hle hnm cert F top W α p hg h hq
    simp only [chkI, chkT] at hq
    obtain ⟨w, h1, hq⟩ := bind_ok hq
    split at hq
    · have hn : t.1 ∉ named as := fun hn => by
        obtain ⟨k, r, b, h2⟩ := pick_named hn; rw [hp] at h2; cases h2
      obtain ⟨o, h2, h3⟩ := chkA_default hq (pick_default hp)
      obtain ⟨q, F1, e1, s1, _⟩ := enter_default h (var_ok h h1) h2 ht hn
      have h4 := h3 q e1
      rw [chkB_mk] at h4
      obtain ⟨m, h5, h6⟩ := ih hle hnm cert F1 top W α q hg s1 h4
      exact ⟨m, h5, .caseDefault ht hp h6⟩
    · cases hq
  | caseNone h1 h2 => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .caseNone h1 h2⟩
  | caseKind h1 h2 h3 => intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨0, Nat.le_refl _, .caseKind h1 h2 h3⟩

/-- **Every call of `Q` is one of `P`:** what it returns or where it goes wrong, the heap that it leaves, and no fewer steps, so that
`Q` ends where `P` does. -/
theorem calls_ok {of : String → String} (hR : Replaced P Q of) (n : Nat) : ∀ f, CallOk P Q of f n := by
  have hsig : Q.sig = P.sig := by rw [hR.world]
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro f
    rcases hR.fns f with hk | h
    case inr => exact h n ih
    intro H vs r F top W hl' hpre hrun
    rw [hk.name]
    cases hrun with
    | stop => exact ⟨0, Nat.le_refl _, .stop⟩
    | @fn N _ _ _ g _ hf hl ha hrun =>
      rw [hk.fn] at hf
      rw [hsig] at ha
      have hs := hk.sig g hf
      have ha' := ha
      rw [hs] at hpre ha
      obtain ⟨cert, hg⟩ := hk.ok g hf
      obtain ⟨p, α, s1, h1⟩ := fn_start hg.certified hl ha hpre
      obtain ⟨m, h2, h3⟩ := unchanged_does hR (N := N) (fun k hk h => ih k (by omega) h) hrun (Nat.le_refl _) (hk.callees g hf) cert F top W α p hg s1 h1
      exact ⟨m + 1, Nat.succ_le_succ h2, .fn hf hl ha' h3⟩
    | dangling ha hl hf hn => rw [hsig] at ha hl; exact ⟨0, Nat.le_refl _, .dangling ha hl hf hn⟩
    | misgiven ha => rw [hsig] at ha; exact ⟨0, Nat.le_refl _, .misgiven ha⟩
    | miscounted hl => rw [hsig] at hl; exact ⟨0, Nat.le_refl _, .miscounted hl⟩
    | extern hf ha hl hx =>
      rw [hk.fn] at hf
      rw [hsig] at ha hl
      rw [show Q.extern = P.extern by rw [hR.world]] at hx
      exact ⟨0, Nat.le_refl _, .extern hf ha hl hx⟩

end
end Own

#print axioms Own.calls_ok
