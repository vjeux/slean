import Own.Beside

/-! # One instruction after the other -/

namespace Own

/-- An instruction done: the heap and the variables after it. `R`: what calls do. -/
inductive Onwards (P : Prog) (R : Nat → String → Heap → List V → Out → Prop) : Nat → Heap → Env → Instr → Heap → Env → Prop where
  | bind {H e x o ex H' v} : Eval P H e ex (.ok H' v) → (isPtr v = true → o = true) → Onwards P R 0 H e (.vdecl x o ex) H' (upd e x v)
  | call {H e x o f ys H' v m} : R m f H (ys.map (Env.arg e)) (.ok H' v) → (isPtr v = true → o = true) →
      Onwards P R m H e (.vdecl x o (.call f ys)) H' (upd e x v)
  | apply {H e x o y ys H' v} : P.apply H ((Arg.var y :: ys).map (Env.arg e)) H' v → (isPtr v = true → o = true) →
      Onwards P R 0 H e (.vdecl x o (.ap y ys)) H' (upd e x v)
  | jdecl {H e j ps b} : Onwards P R 0 H e (.jdecl j ps b) H e
  | set {H e x i y a c} : e x = .ptr a → H a = some c → c.count = 1 → i < c.fields.length →
      Onwards P R 0 H e (.set x i y) (H.set a (some { c with fields := c.fields.set i (Env.arg e y) })) e
  | setTag {H e x k a c} : e x = .ptr a → H a = some c → c.count = 1 → Onwards P R 0 H e (.setTag x k) (H.set a (some { c with tag := (k, c.tag.2) })) e
  | sset {H e x k y a c n w} : e x = .ptr a → H a = some c → c.count = 1 → e y = .imm n → Wrote c.nums k n w →
      Onwards P R 0 H e (.sset x k y) (H.set a (some { c with nums := w })) e
  | incImm {H e x n m} : e x = .imm m → Onwards P R 0 H e (.inc x n) H e
  | incPers {H e x n a c} : e x = .ptr a → H a = some c → c.count = 0 → Onwards P R 0 H e (.inc x n) H e
  | inc {H e x n a c} : e x = .ptr a → H a = some c → c.count ≠ 0 → Onwards P R 0 H e (.inc x n) (H.set a (some { c with count := c.count + n })) e
  | dec {H e x n H'} : Drop H (List.replicate n (e x)) (some H') → Onwards P R 0 H e (.dec x n) H' e
  | delImm {H e x m} : e x = .imm m → Onwards P R 0 H e (.del x) H e
  | del {H e x a c} : e x = .ptr a → H a = some c → c.count = 1 → Onwards P R 0 H e (.del x) (H.set a none) e

/-- A run that ends at an instruction: it's stopped, or finds a value of another type than the code says. -/
inductive Halts (P : Prog) (R : Nat → String → Heap → List V → Out → Prop) : Nat → Heap → Env → Instr → Out → Prop where
  | stop {H e i} : Halts P R 0 H e i .more
  | confused {H e x o ex} : Eval P H e ex .confused → Halts P R 0 H e (.vdecl x o ex) .confused
  | mistyped {H e x ex H' v} : Eval P H e ex (.ok H' v) → isPtr v = true → Halts P R 0 H e (.vdecl x false ex) .confused
  | callConfused {H e x o f ys n} : R n f H (ys.map (Env.arg e)) .confused → Halts P R n H e (.vdecl x o (.call f ys)) .confused
  | callMore {H e x o f ys n} : R n f H (ys.map (Env.arg e)) .more → Halts P R n H e (.vdecl x o (.call f ys)) .more
  | callMistyped {H e x f ys H' v n} : R n f H (ys.map (Env.arg e)) (.ok H' v) → isPtr v = true → Halts P R n H e (.vdecl x false (.call f ys)) .confused
  | applyMistyped {H e x y ys H' v} : P.apply H ((Arg.var y :: ys).map (Env.arg e)) H' v → isPtr v = true → Halts P R 0 H e (.vdecl x false (.ap y ys)) .confused
  | setConfused {H e x i y} : (∀ a c, e x = .ptr a → H a = some c → c.fields.length ≤ i) → Halts P R 0 H e (.set x i y) .confused
  | setTagImm {H e x k n} : e x = .imm n → Halts P R 0 H e (.setTag x k) .confused
  | ssetConfused {H e x k y a} : e y = .ptr a → Halts P R 0 H e (.sset x k y) .confused
  | ssetImm {H e x k y n} : e x = .imm n → Halts P R 0 H e (.sset x k y) .confused

/-- What calls do in a run of `P`. -/
def Calls (P : Prog) : Nat → String → Heap → List V → Out → Prop := fun n f H vs r => Run P n (.call f H vs) r

section
variable {P : Prog} {H H1 : Heap} {e e1 : Env} {g : Fn} {i : Instr} {is : List Instr} {t : Term} {r : Out}

theorem Onwards.run {m n} (h : Onwards P (Calls P) m H e i H1 e1) (hr : Run P n (.code g H1 e1 is t) r) : Run P (m + n) (.code g H e (i :: is) t) r := by
  cases h with
  | bind h1 h2 => rw [Nat.zero_add]; exact .bind h1 h2 hr
  | call h1 h2 => exact .call h1 h2 hr
  | apply h1 h2 => rw [Nat.zero_add]; exact .apply h1 h2 hr
  | jdecl => rw [Nat.zero_add]; exact .jdecl hr
  | set h1 h2 h3 h4 => rw [Nat.zero_add]; exact .set h1 h2 h3 h4 hr
  | setTag h1 h2 h3 => rw [Nat.zero_add]; exact .setTag h1 h2 h3 hr
  | sset h1 h2 h3 h4 h5 => rw [Nat.zero_add]; exact .sset h1 h2 h3 h4 h5 hr
  | incImm h1 => rw [Nat.zero_add]; exact .incImm h1 hr
  | incPers h1 h2 h3 => rw [Nat.zero_add]; exact .incPers h1 h2 h3 hr
  | inc h1 h2 h3 => rw [Nat.zero_add]; exact .inc h1 h2 h3 hr
  | dec h1 => rw [Nat.zero_add]; exact .dec h1 hr
  | delImm h1 => rw [Nat.zero_add]; exact .delImm h1 hr
  | del h1 h2 h3 => rw [Nat.zero_add]; exact .del h1 h2 h3 hr

theorem Halts.run {n} (h : Halts P (Calls P) n H e i r) : Run P n (.code g H e (i :: is) t) r := by
  cases h with
  | stop => exact .stop
  | confused h1 => exact .confused h1
  | mistyped h1 h2 => exact .mistyped h1 h2
  | callConfused h1 => exact .callConfused h1
  | callMore h1 => exact .callMore h1
  | callMistyped h1 h2 => exact .callMistyped h1 h2
  | applyMistyped h1 h2 => exact .applyMistyped h1 h2
  | setConfused h1 => exact .setConfused h1
  | setTagImm h1 => exact .setTagImm h1
  | ssetConfused h1 => exact .ssetConfused h1
  | ssetImm h1 => exact .ssetImm h1

/-- A run of code is its first instruction and the rest, or ends at that. -/
theorem run_first {n} (h : Run P n (.code g H e (i :: is) t) r) (hb : r ≠ .bad) :
    (∃ m n' H1 e1, n = m + n' ∧ Onwards P (Calls P) m H e i H1 e1 ∧ Run P n' (.code g H1 e1 is t) r) ∨ Halts P (Calls P) n H e i r := by
  cases h with
  | stop => exact .inr .stop
  | bad | callBad | applyDangling | setBad | setTagBad | ssetBad | incBad | decBad | delBad => exact absurd rfl hb
  | confused h1 => exact .inr (.confused h1)
  | mistyped h1 h2 => exact .inr (.mistyped h1 h2)
  | callConfused h1 => exact .inr (.callConfused h1)
  | callMore h1 => exact .inr (.callMore h1)
  | callMistyped h1 h2 => exact .inr (.callMistyped h1 h2)
  | applyMistyped h1 h2 => exact .inr (.applyMistyped h1 h2)
  | setConfused h1 => exact .inr (.setConfused h1)
  | setTagImm h1 => exact .inr (.setTagImm h1)
  | ssetConfused h1 => exact .inr (.ssetConfused h1)
  | ssetImm h1 => exact .inr (.ssetImm h1)
  | bind h1 h2 hr => exact .inl ⟨0, _, _, _, (Nat.zero_add _).symm, .bind h1 h2, hr⟩
  | call h1 h2 hr => exact .inl ⟨_, _, _, _, rfl, .call h1 h2, hr⟩
  | apply h1 h2 hr => exact .inl ⟨0, _, _, _, (Nat.zero_add _).symm, .apply h1 h2, hr⟩
  | jdecl hr => exact .inl ⟨0, _, _, _, (Nat.zero_add _).symm, .jdecl, hr⟩
  | set h1 h2 h3 h4 hr => exact .inl ⟨0, _, _, _, (Nat.zero_add _).symm, .set h1 h2 h3 h4, hr⟩
  | setTag h1 h2 h3 hr => exact .inl ⟨0, _, _, _, (Nat.zero_add _).symm, .setTag h1 h2 h3, hr⟩
  | sset h1 h2 h3 h4 h5 hr => exact .inl ⟨0, _, _, _, (Nat.zero_add _).symm, .sset h1 h2 h3 h4 h5, hr⟩
  | incImm h1 hr => exact .inl ⟨0, _, _, _, (Nat.zero_add _).symm, .incImm h1, hr⟩
  | incPers h1 h2 h3 hr => exact .inl ⟨0, _, _, _, (Nat.zero_add _).symm, .incPers h1 h2 h3, hr⟩
  | inc h1 h2 h3 hr => exact .inl ⟨0, _, _, _, (Nat.zero_add _).symm, .inc h1 h2 h3, hr⟩
  | dec h1 hr => exact .inl ⟨0, _, _, _, (Nat.zero_add _).symm, .dec h1, hr⟩
  | delImm h1 hr => exact .inl ⟨0, _, _, _, (Nat.zero_add _).symm, .delImm h1, hr⟩
  | del h1 h2 h3 hr => exact .inl ⟨0, _, _, _, (Nat.zero_add _).symm, .del h1 h2 h3, hr⟩

variable {F : Nat → List V} {W : Outside} {top : Nat} {α : Nat → V} {p q : St} {cert : List (Nat × St)}

/-- What the check says of the state after an instruction is so. -/
theorem goes_ok (hP : ProgOk P) (hg : FnOk P g cert) (h : Sat P H F top W [] α e p) (hq : step g.callees findSig p i = .ok q) {m}
    (hs : Onwards P (Calls P) m H e i H1 e1) :
    ∃ F1 top1 α1, ∃ L : Nat → Nat, Sat P H1 F1 top1 ⟨fun a => W.rest a + L a, W.priv⟩ [] α1 e1 q ∧ Adv W H F H1 F1 := by
  have sig := fun f σ hσ => hg.callees f σ (findSig_mem hσ)
  have same : ∀ {H1 : Heap} {F1 : Nat → List V} {top1 α1 e1}, Sat P H1 F1 top1 W [] α1 e1 q → Adv W H F H1 F1 → ∃ F1 top1 α1, ∃ L : Nat → Nat,
      Sat P H1 F1 top1 ⟨fun a => W.rest a + L a, W.priv⟩ [] α1 e1 q ∧ Adv W H F H1 F1 := fun h1 h2 => ⟨_, _, _, fun _ => 0, h1, h2⟩
  cases hs with
  | bind h1 h2 =>
    obtain ⟨q1, w, h3, e1⟩ := chk_let hq
    subst e1
    obtain ⟨F1, top1, α1, L, s1, a1, hw, _⟩ := (eval_ok (tidy_ok h).1 (tidy_nodeps p) sig h3 h1).2 _ _ rfl h2
    exact ⟨F1, top1, α1, L, bind_env s1 hw, a1⟩
  | call h1 h2 =>
    obtain ⟨F1, W1, hl, hpre, hk⟩ := chk_call sig h hq
    obtain ⟨F2, top2, L, α', s2, a2, _⟩ := hk _ _ ((safe hP h1 F1 top W1 hl hpre).2 _ _ rfl) h2
    exact ⟨F2, top2, α', L, s2, a2⟩
  | apply h1 h2 =>
    obtain ⟨F1, W1, hpre, hk⟩ := chk_apply h hq
    obtain ⟨F2, top2, L, α', s2, a2, _⟩ := hk _ _ (hP.world.apply h1 hpre) h2
    exact ⟨F2, top2, α', L, s2, a2⟩
  | jdecl => simp only [step] at hq; cases hq; exact same h (.refl ..)
  | set h1 h2 _ h4 => obtain ⟨F1, s1, a1⟩ := set_ok h hq h1 h2 h4; exact same s1 a1
  | setTag h1 h2 _ => obtain ⟨F1, s1, a1⟩ := setTag_ok h hq h1 h2; exact same s1 a1
  | sset h1 h2 _ _ _ => obtain ⟨F1, s1, a1⟩ := sset_ok h hq h1 h2; exact same s1 a1
  | incImm h1 => obtain ⟨F1, s1, a1⟩ := (inc_step h hq).1 _ h1; exact same s1 a1
  | incPers h1 h2 h3 =>
    obtain ⟨c, h4, h5, _⟩ := (inc_step h hq).2 _ h1
    rw [h2] at h4; cases h4
    obtain ⟨F1, s1, a1⟩ := h5 h3; exact same s1 a1
  | inc h1 h2 h3 =>
    obtain ⟨c, h4, _, h5⟩ := (inc_step h hq).2 _ h1
    rw [h2] at h4; cases h4
    obtain ⟨F1, s1, a1⟩ := h5 h3; exact same s1 a1
  | dec h1 => obtain ⟨H2, F1, e1, s1, a1⟩ := dec_step h hq h1; cases e1; exact same s1 a1
  | delImm h1 => exact same ((del_step h hq).1 _ h1) (.refl ..)
  | del h1 _ _ => obtain ⟨_, F1, s1, a1⟩ := (del_step h hq).2 _ h1; exact same s1 a1

/-- What the check has said yes to of a join point's code. -/
theorem FnOk.block (hg : FnOk P g cert) {j b} (hj : (j, q) ∈ cert) (hb : (blocksB g.body).find? (·.j == j) = some b) :
    chkI ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ q b.body.is b.body.tm = .ok () := by
  have hc := hg.certified
  simp only [Own.certified] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  rw [← chkB_mk]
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
  exact this cert hc hj

end

end Own
