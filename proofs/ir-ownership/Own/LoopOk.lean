import Own.Meet
import Own.Replace

/-! # Copies of the loop, and what is asked of a changed function -/

namespace Own

section
variable {P Q : Prog} {H Hv H' : Heap} {F : Nat → List V} {top : Nat} {W : Outside} {α : Nat → V} {e e' : Env} {s : Two}

/-! ## Back to the start of the loop -/

theorem numbersFor_ok (h : Sat P H F top W gv α e p) : ∀ {ps : List Param} {ws : List Val} {vs}, numbersFor p ps ws = true →
    VRels H α p.objs.length ws vs → ps.length = ws.length ∧ argsOk ps vs = true
  | [], [], _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, h, _ => by simp [numbersFor] at h
  | _ :: _, [], _, h, _ => by simp [numbersFor] at h
  | q :: ps, w :: ws, _, hn, .cons h1 h2 => by
    simp only [numbersFor, Bool.and_eq_true, Bool.or_eq_true] at hn
    obtain ⟨h3, h4⟩ := numbersFor_ok h hn.2 h2
    refine ⟨by simp [h3], ?_⟩
    simp only [argsOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨?_, h4⟩
    rcases hn.1 with h5 | h5
    · exact .inr h5
    · left
      cases w with
      | imm k => cases k with | none => exact h1 | some k => rw [show _ = V.imm k from h1]; rfl
      | flag s => obtain ⟨_, h6 | ⟨h6, _⟩⟩ := h1 <;> rw [h6] <;> rfl
      | ref r =>
        obtain ⟨m, h6, _⟩ := (h.objs r h1.1).imm h5
        rw [h1.2, h6]; rfl
      | gone => cases h5

theorem no_env (h : Sat P H F top W gv α e p) (e0) : Sat P H F top W gv α e0 { p with env := [] } := by
  have hal : ∀ {t}, Alive { p with env := [] } t → Alive p t := fun {t} h1 => by
    induction h1 with
    | base h2 => exact .base h2
    | lent h2 _ ih => exact .lent h2 ih
  refine ⟨h.inv, h.full, fun x w hx => by simp [lookup] at hx, fun t ht => ?_, h.const, h.priv⟩
  have ok := h.objs t ht
  exact ok.ghost rfl rfl rfl rfl rfl hal (Nat.le_refl _) (fun _ h => h)
    (fun l hl => by obtain ⟨h1, h2⟩ := ok.lend l hl; exact ⟨h1, fun h3 => h2 (hal h3)⟩) ok.opened

theorem find_zip {β} {ps : List Param} {zs : List β} {u : Nat} {a : Param × β} (h : (ps.zip zs).find? (·.1.x == u) = some a) :
    a.1.x = u ∧ a ∈ ps.zip zs := by
  have := List.find?_some h
  exact ⟨by simpa using this, List.mem_of_find?_eq_some h⟩

theorem loopTo_ok (hr : RelX P s H H' e e') {c : Both} {l ys zs} (h : loopTo c s l ys zs = .ok ())
    (hnd : (c.sig.params.map (·.x)).Nodup) (hloop : ∀ l en, (l, en) ∈ c.loops → ∀ b, c.news.find? (·.j == l) = some b →
      (b.params.map (·.x)).Nodup ∧ en.due = [] ∧ en.ok = true ∧ quiet en.p = true) :
    ∃ en b, (l, en) ∈ c.loops ∧ c.news.find? (·.j == l) = some b ∧ zs.length = b.params.length ∧ c.sig.params.length = ys.length ∧
      argsOk c.sig.params (ys.map e.arg) = true ∧
      RelX P en H H' (bindAll (fun _ => .imm 0) c.sig.params (ys.map e.arg)) (bindAll e' b.params (zs.map e'.arg)) := by
  obtain ⟨Hv, F, top, W, α, hr⟩ := hr
  unfold loopTo at h
  split at h
  · rename_i en b hen hb
    split at h
    · rename_i hc
      obtain ⟨hdue, hlen⟩ := hc
      obtain ⟨vs, h1, h⟩ := bind_ok h
      obtain ⟨⟨s1, ws⟩, h2, h⟩ := bind_ok h
      simp only at h
      split at h
      · rename_i hc
        obtain ⟨h3, h4, h5, h6⟩ := hc
        clear h
        obtain ⟨hHv, _⟩ := noDue_ok hr hdue
        subst hHv
        have hen := lookup_mem hen
        obtain ⟨l1, l2, l3, l4⟩ := hloop l en hen b hb
        have hws := args_ok hr.sat h1
        obtain ⟨g1, g2⟩ := numbersFor_ok hr.sat h3 hws
        have fit : Fit P s H H' e e' F top W α := ⟨hr.sat, hr.names, hr.waits, fun r i hm => hr.sat.opened_lt (hr.opened r i hm)⟩
        obtain ⟨F1, α1, f1, hw1, hg1, hwait⟩ := fitAll_ok fit hws h2 g1
        generalize hp : bindParams { s1.p with env := [] } c.sig.params ws = p2 at h4 h5 h6
        generalize guess p2 en.p = m at h4 h5 h6
        have hobjs : p2.objs = s1.p.objs := by rw [← hp, bindParams_len]
        have s2 : Sat P H F1 top W [] α1 (bindAll (fun _ => .imm 0) c.sig.params (ys.map e.arg)) p2 := by
          rw [← hp]; exact bindParams_ok (no_env f1.sat _) hw1
        obtain ⟨L, s3⟩ := entails_ok s2 h4
        simp only [entails, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h4
        obtain ⟨⟨⟨⟨⟨m1, _⟩, m2⟩, _⟩, _⟩, _⟩ := h4
        have hm : ∀ {t r : Nat}, m[t]? = some r → m.getD t 0 = r ∧ t < en.p.objs.length ∧ r < s1.p.objs.length := by
          intro t r ht
          refine ⟨by simp [ht], ?_, by rw [← hobjs]; exact m2 r (List.mem_iff_getElem?.2 ⟨t, ht⟩)⟩
          rcases Nat.lt_or_ge t m.length with h | h
          · omega
          · rw [List.getElem?_eq_none h] at ht; cases ht
        refine ⟨en, b, hen, hb, hlen, by have := hws.length; simp at this; omega, g2, H, F1, top, ⟨fun a => W.rest a + L a, W.priv⟩,
          fun t => α1 (m.getD t 0), ?_⟩
        refine ⟨s3, quiet_sound l4, ?_, ?_, (by rw [l2]; intro _ _ h; cases h), ?_, ?_⟩
        · intro k u hk
          have h7 := List.all_eq_true.1 h5 (k, u) hk
          simp only at h7
          split at h7
          · rename_i pz z hz
            obtain ⟨z1, z2⟩ := find_zip hz
            simp only at z1 z2
            have hu : bindAll e' b.params (zs.map e'.arg) u = e'.arg z := by rw [← z1]; exact bindAll_arg l1 z2
            split at h7
            · split at h7
              · rename_i t r ht
                obtain ⟨m3, m4, m5⟩ := hm ht
                refine ⟨?_, fun r' h8 => by cases h8; exact m4⟩
                rw [hu, argVal_ok f1.sat f1.names h7 (v := α1 r) ⟨m5, rfl⟩]
                simp only [den, m3]
              · cases h7
            · split at h7
              · rename_i x' py y hy
                obtain ⟨y1, y2⟩ := find_zip hy
                simp only [Bool.and_eq_true, beq_iff_eq] at h7
                refine ⟨?_, fun r' h8 => by cases h8⟩
                rw [hu, argIs_ok hr.sat hr.names h7.2]
                simp only [den, ← y1]
                exact (bindAll_arg hnd y2).symm
              · cases h7
            · cases h7
          · cases h7
        · rw [l2]; exact (raise_zero fun _ _ _ _ => rfl).symm
        · refine f1.waits.mono fun r i a hm1 ha => ?_
          rw [hwait] at hm1
          have h7 := List.all_eq_true.1 h6 (r, i) hm1
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h7
          obtain ⟨⟨t, i'⟩, h8, h9, h10⟩ := h7
          simp only at h9 h10
          subst h9
          exact ⟨t, h8, by rw [(hm h10).1]; exact ha⟩
        · intro r i hm1
          exact List.all_eq_true.1 l3 (r, i) hm1
      · cases h
    · cases h
  · cases h

/-! ## The whole -/

/-- In `Q`, function `me`, `old` in `P`, is `new`, as the check accepts it. -/
structure Changed (P Q : Prog) (me : String) (gr : Granted) (old new : Fn) (pl : Places) : Prop where
  was : P.fns me = some old
  now : Q.fns me = some new
  /-- What the check takes for granted of functions compiled elsewhere. -/
  alone : ∀ f, f ∈ gr.cs → P.fns f = none ∧ Q.fns f = none ∧ Local P.toWorld f
  unseeing : ∀ f, f ∈ gr.blind → P.fns f = none ∧ Q.fns f = none ∧ Unseeing P.toWorld f
  checked : sameCode me gr old new pl = .ok ()

theorem loopsOk_mem {c : Both} {old : Fn} : ∀ {loops : List (Nat × Two)}, loopsOk c old loops = .ok () → ∀ {l en}, (l, en) ∈ loops →
    ∃ b, c.news.find? (·.j == l) = some b ∧ ((b.params.map (·.x)).Nodup ∧ en.due = [] ∧ en.ok = true ∧ quiet en.p = true) ∧
      both c reach en old.body.is old.body.tm b.body.is b.body.tm = .ok ()
  | [], _, _, _, h => by cases h
  | (l', en') :: loops, h, l, en, hm => by
    simp only [loopsOk] at h
    split at h
    · rename_i b hb
      split at h
      · cases h
      · rename_i hc
        obtain ⟨_, h1, h⟩ := bind_ok h
        rcases List.mem_cons.1 hm with e1 | hm
        · cases e1; exact ⟨b, hb, Classical.not_not.1 hc, h1⟩
        · exact loopsOk_mem h hm
    · cases h

theorem meetsOk_mem {c : Both} : ∀ {meets : List ((Nat × Nat) × Two)}, meetsOk c meets = .ok () → ∀ {j l en}, ((j, l), en) ∈ meets →
    ∃ b b', c.olds.find? (·.j == j) = some b ∧ c.news.find? (·.j == l) = some b' ∧ (en.ok = true ∧ quiet en.p = true) ∧
      both c reach en b.body.is b.body.tm b'.body.is b'.body.tm = .ok ()
  | [], _, _, _, _, h => by cases h
  | ((j', l'), en') :: meets, h, j, l, en, hm => by
    simp only [meetsOk] at h
    split at h
    · rename_i b hb
      split at h
      · rename_i b' hb'
        split at h
        · cases h
        · rename_i hc
          obtain ⟨_, h1, h⟩ := bind_ok h
          rcases List.mem_cons.1 hm with e1 | hm
          · cases e1; exact ⟨b, b', hb, hb', Classical.not_not.1 hc, h1⟩
          · exact meetsOk_mem h hm
      · cases h
    · cases h

theorem start_quiet {ps : List Param} {p : St} : (start p ps).objs.length ≥ p.objs.length := by
  induction ps generalizing p with
  | nil => exact Nat.le_refl _
  | cons q ps ih =>
    simp only [start]; split
    · refine Nat.le_trans ?_ ih; simp
    · exact Nat.le_trans (by simp) ih

theorem namesOf_ok (h : Sat P H F top W gv α e s.p) : ∀ {ps : List Param}, Names α e e s.p (namesOf ps s.p)
  | [], _, _, hm => by simp [namesOf] at hm
  | q :: ps, k, u, hm => by
    simp only [namesOf, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨h1, h2⟩ | hm
    · subst h2
      split at h1
      · rename_i r hl
        subst h1
        obtain ⟨h3, h4⟩ := h.env _ _ hl
        exact ⟨h4, fun r' h5 => by cases h5; exact h3⟩
      · subst h1; exact ⟨rfl, fun r h => by cases h⟩
    · exact namesOf_ok h k u hm

section
variable {me : String} {gr : Granted} {old new : Fn} {pl : Places}

/-- What the check has asked before it compares. -/
theorem Changed.parts (hc : Changed P Q me gr old new pl) : (new.sig = old.sig ∧ (old.sig.params.map (·.x)).Nodup) ∧
    quiet (start {} old.sig.params) = true ∧
    both (bothFor me gr old new pl) reach { p := start {} old.sig.params, names := namesOf old.sig.params (start {} old.sig.params) }
      old.body.is old.body.tm new.body.is new.body.tm = .ok () ∧
    loopsOk (bothFor me gr old new pl) old pl.loops = .ok () ∧ meetsOk (bothFor me gr old new pl) pl.meets = .ok () := by
  have hck := hc.checked
  simp only [sameCode] at hck
  split at hck
  · cases hck
  · rename_i h1
    obtain ⟨_, _, hck⟩ := bind_ok hck
    obtain ⟨_, _, hck⟩ := bind_ok hck
    split at hck
    · cases hck
    · rename_i h2
      obtain ⟨_, h3, h4⟩ := bind_ok hck
      obtain ⟨_, h4, h5⟩ := bind_ok h4
      exact ⟨Classical.not_not.1 h1, Classical.not_not.1 h2, h3, h4, h5⟩

theorem Changed.callees (hP : ProgOk P) (hc : Changed P Q me gr old new pl) :
    ∀ f σ, findSig f (bothFor me gr old new pl).sigs = some σ → P.sig f = σ := by
  obtain ⟨_, h⟩ := hP.fns me old hc.was
  exact fun f σ hf => h.callees f σ (findSig_mem hf)

/-- What the runs of the new body in `N` steps have in the old one, from where the check goes on for `fuel` steps. -/
def OldHas (P Q : Prog) (C : CallsDo) (me : String) (gr : Granted) (old new : Fn) (pl : Places) (N : Nat) : Prop :=
  ∀ fuel s is t js u H H' e e' r, both (bothFor me gr old new pl) fuel s is t js u = .ok () → RelX P s H H' e e' →
    Code Q C new N H' e' js u r → Old P fuel N (.code old H e is t) r

/-- A call that enters the function: the new code's runs are the old one's. -/
theorem enter_same (hP : ProgOk P) (hc : Changed P Q me gr old new pl) {C : CallsDo} {N}
    (ih : OldHas P Q C me gr old new pl N) (hpre : Pre P H F top W old.sig.params vs) (hl : old.sig.params.length = vs.length) (ha' : argsOk old.sig.params vs = true)
    {r} (hr : Code Q C new N H (bindAll (fun _ => .imm 0) new.sig.params vs) new.body.is new.body.tm r) : Old P 0 (N + 1) (.call me H vs) r := by
  have hs := hP.sig me old hc.was
  obtain ⟨⟨h1, _⟩, h2, h3, _⟩ := hc.parts
  rw [h1] at hr
  have s0 : Sat P H F top W (ownedV old.sig.params vs) (fun _ => .imm 0) (fun _ => .imm 0) {} := by
    refine ⟨hpre.inv.congr fun a => by simp [held, sumTo],
      fun a c hc hne => .inl ⟨(hpre.full a c hc hne).1, fun s hs => by simp at hs⟩, ?_, ?_, hpre.const, fun a ha => ?_⟩
    · intro x w hx; simp [lookup] at hx
    · intro s hs; simp at hs
    · obtain ⟨h2, h3, h4, h5, _⟩ := hpre.priv a ha
      exact ⟨h2, h3, h4, h5, fun s hs => by simp at hs⟩
  obtain ⟨α', s1⟩ := start_ok s0 hl ha' hpre.borrowed (fun a c hc hne => (hpre.full a c hc hne).2)
    (fun a ha => (hpre.priv a ha).2.2.2.2) hpre.held
  have rel : RelX P { p := start {} old.sig.params, names := namesOf old.sig.params (start {} old.sig.params) } H H
      (bindAll (fun _ => .imm 0) old.sig.params vs) (bindAll (fun _ => .imm 0) old.sig.params vs) :=
    ⟨H, F, top, W, α', s1, quiet_sound h2, namesOf_ok (s := { p := start {} old.sig.params }) s1, (raise_zero fun _ _ _ _ => rfl).symm,
      (by intro _ _ h; cases h), .refl, (by intro _ _ h; cases h)⟩
  obtain ⟨m, h4, h5⟩ := ih _ _ _ _ _ _ _ _ _ _ _ h3 rel hr
  exact ⟨m + 1, old_enter h4 (Nat.le_refl _), .fn hc.was hl (by rw [hs]; exact ha') h5⟩

/-- A call of the function: the new one's runs are the old one's. -/
theorem call_same (hP : ProgOk P) (hw : SameWorld P Q) (hc : Changed P Q me gr old new pl) {N}
    (ih : ∀ K, K < N → OldHas P Q (Calls Q) me gr old new pl K) (hpre : Pre P H F top W old.sig.params vs) (hl : old.sig.params.length = vs.length)
    {r} (hrun : Run Q N (.call me H vs) r) : Old P 0 N (.call me H vs) r := by
  have hsig : Q.sig me = P.sig me := by rw [show Q.sig = P.sig from congrArg World.sig hw]
  have hs := hP.sig me old hc.was
  cases hrun with
  | stop => exact ⟨0, Nat.zero_le _, .stop⟩
  | @fn _ _ _ _ g r hg _ ha hr =>
    rw [hc.now] at hg; cases hg
    rw [hsig] at ha
    exact enter_same hP hc (ih _ (Nat.lt_succ_self _)) hpre hl (by rw [← hs]; exact ha) (hr.code rfl)
  | dangling ha hl hf hn => rw [hsig] at ha hl; exact ⟨0, Nat.zero_le _, .dangling ha hl hf hn⟩
  | misgiven ha => rw [hsig] at ha; exact ⟨0, Nat.zero_le _, .misgiven ha⟩
  | miscounted hl => rw [hsig] at hl; exact ⟨0, Nat.zero_le _, .miscounted hl⟩
  | extern hf | unheld hf => rw [hc.now] at hf; cases hf

theorem loopCall_ok {c : Both} {is t js u l ys zs} (h : loopCall c is t js u = some (l, ys, zs)) :
    ∃ x, is = [.vdecl x c.sig.ret (.call c.me ys)] ∧ t = .ret (.var x) ∧ js = [] ∧ u = .jmp l zs := by
  unfold loopCall at h
  split at h
  · split at h
    · rename_i h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      cases h; exact ⟨_, rfl, rfl, rfl, rfl⟩
    · cases h
  · cases h

/-- The old code calls itself last, and the new one goes back to a copy of its loop. -/
theorem loop_ok (hP : ProgOk P) (hc : Changed P Q me gr old new pl) {C : CallsDo} {N} (ih : ∀ K, K < N → OldHas P Q C me gr old new pl K)
    (hr : RelX P s H H' e e') {l ys zs x r} (h : loopTo (bothFor me gr old new pl) s l ys zs = .ok ())
    (hrun : Code Q C new N H' e' [] (.jmp l zs) r) :
    Old P 0 N (.code old H e [.vdecl x old.sig.ret (.call me ys)] (.ret (.var x))) r := by
  obtain ⟨⟨h1, hnd⟩, _, _, hck, _⟩ := hc.parts
  obtain ⟨en, b, h2, h3, h4, h5, h6, h7⟩ := loopTo_ok hr h hnd fun l en hm b hb => by
    obtain ⟨b', h2, h3, _⟩ := loopsOk_mem hck hm
    have : b' = b := by
      have h2 : (bothFor me gr old new pl).news.find? (·.j == l) = some b' := h2
      rw [hb] at h2; exact (Option.some.inj h2).symm
    subst this; exact h3
  obtain ⟨b', h8, _, h9⟩ := loopsOk_mem hck h2
  rw [h3] at h8; cases h8
  cases hrun with
  | stop => exact ⟨0, Nat.zero_le _, .stop⟩
  | lost hb => exact absurd h4.symm (hb b h3)
  | @jmp _ _ _ _ _ b' _ hb _ hr1 =>
    have : b' = b := by
      have h3 : (blocksB new.body).find? (·.j == _) = some b := h3
      rw [hb] at h3; exact Option.some.inj h3
    subst this
    obtain ⟨m, h10, h11⟩ := ih _ (Nat.lt_succ_self _) _ _ _ _ _ _ _ _ _ _ _ h9 h7 hr1
    refine old_call ⟨m + 1, old_enter h10 (Nat.le_refl _), .fn hc.was (by simpa [bothFor] using h5) (by rw [hP.sig me old hc.was]; exact h6) h11⟩ ?_
    intro H1 v e1 hv; exact ret_typed h11 rfl e1 hv

end
end
end Own
