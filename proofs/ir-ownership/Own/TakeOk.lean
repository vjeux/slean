import Own.Took

/-! # Taking a field out changes no result -/

namespace Own

section
variable {P Q : Prog} {K : Nat} {H H1 : Heap} {F : Nat → List V} {W : Outside} {top : Nat} {α : Nat → V} {e e0 e1 : Env} {p q : St} {g g' : Fn}
  {cert : List (Nat × St)} {T : Marks} {Z ρ : List Nat} {ins : Instr} {r : Out} {m n : Nat} {c : Cell} {a : Nat}

theorem FnOk.nodup (hg : FnOk Q g' cert) : ((blocksB g'.body).map (·.j)).Nodup := by
  have hc := hg.certified
  simp only [Own.certified] at hc
  obtain ⟨_, h1, _⟩ := bind_ok hc
  simp only [distinct] at h1
  split at h1
  · assumption
  · cases h1

theorem clean_inc {F now y is t} (h : cleanI F now (.inc y 1 :: is) t = true) : F.contains y = false ∧ cleanI F none is t = true := by
  simp only [cleanI, Bool.and_eq_true] at h
  refine ⟨?_, h.2⟩
  rcases Bool.or_eq_true_iff.1 h.1 with h2 | h2
  · simpa [Instr.vars] using h2
  · simp only [frees, Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at h2; obtain ⟨⟨_, h3⟩, h4⟩ := h2; rw [← h4] at h3; cases h3

theorem clean_counts {F t rest} : ∀ {ts now}, cleanI F now (counts ts ++ rest) t = true → ∀ t', t' ∈ ts → F.contains t'.1 = false
  | [], _, _, _, h => by cases h
  | t1 :: ts, now, h, t', h' => by
    simp only [counts, List.map_cons, List.cons_append] at h
    obtain ⟨h1, h2⟩ := clean_inc h
    rcases List.mem_cons.1 h' with e | h'
    · subst e; exact h1
    · exact clean_counts h2 t' h'

/-- Counting does the same in both. -/
theorem counts_run (hP : ProgOk Q) (hg : FnOk Q g' cert) {σ : Aside} {j is t nn} : ∀ {ts : List (Nat × Nat × List (Nat × Nat))} {n H F top W α p r e0 now}, Run Q n (.code g' H e (counts ts) (.jmp j [])) r → r ≠ .bad →
    Sat Q H F top W [] α e p → chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p (counts ts) (.jmp j []) = .ok () →
    cleanI T.flags now (counts ts ++ is) t = true → Near (σ.off ++ T.flags) now H e e0 → (∀ t', t' ∈ ts → σ.off.contains t'.1 = false) →
    (∀ {H' F' top' W' α' p' now'}, Run Q n (.code g' H' e [] (.jmp j [])) r → Sat Q H' F' top' W' [] α' e p' → chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p' [] (.jmp j []) = .ok () →
      cleanI T.flags now' is t = true → Near (σ.off ++ T.flags) now' H' e e0 → With P (TakenAt P Q K) K nn n (.code g H' e0 is t) r) →
    With P (TakenAt P Q K) K nn n (.code g H e0 (counts ts ++ is) t) r
  | [], n, H, F, top, W, α, p, r, e0, now, hr, _, h, hq, hc, hn, _, hk => hk hr h hq hc hn
  | t1 :: ts, n, H, F, top, W, α, p, r, e0, now, hr, hb, h, hq, hc, hn, hoff, hk => by
    simp only [counts, List.map_cons, List.cons_append] at hr hq hc ⊢
    simp only [chkI] at hq
    obtain ⟨q, h1, hq⟩ := bind_ok hq
    obtain ⟨hy, hc⟩ := clean_inc hc
    have hey := hn.rest _ (not_off (hoff _ (List.mem_cons_self ..)) hy)
    have hoff := fun t' ht' => hoff t' (List.mem_cons_of_mem _ ht')
    rcases run_first hr hb with ⟨m, n', H1, e1, h2, h3, h4⟩ | h2
    · obtain ⟨F1, top1, α1, L, s1, _⟩ := goes_ok hP hg h h1 h3
      have key : ∀ {H1}, m = 0 → Onwards P (CallsC P (TakenAt P Q K)) 0 H e0 (.inc t1.1 1) H1 e0 → Run Q n' (.code g' H1 e (counts ts) (.jmp j [])) r → Sat Q H1 F1 top1 ⟨fun a => W.rest a + L a, W.priv⟩ [] α1 e q →
          With P (TakenAt P Q K) K nn n (.code g H e0 (.inc t1.1 1 :: (counts ts ++ is)) t) r := by
        intro H1 hm h5 h4 s1
        have hn' : n' = n := by omega
        subst hn'
        have h6 := counts_run hP hg h4 hb s1 hq hc (hn.none H1) hoff hk
        refine h6.map id (fun m' r' h7 => ?_) fun _ h => h
        have := RunC.goes h5 h7; rwa [Nat.zero_add] at this
      cases h3 with
      | incImm h5 => exact key rfl (.incImm (hey.trans h5)) h4 s1
      | incPers h5 h6 h7 => exact key rfl (.incPers (hey.trans h5) h6 h7) h4 s1
      | inc h5 h6 h7 => exact key rfl (.inc (hey.trans h5) h6 h7) h4 s1
    · cases h2 with
      | stop => exact .same ⟨0, .stop, Nat.zero_le _⟩

/-! ## The arrays' names -/

theorem apartFrom_ok {xs x j' s'} (h : apartFrom T ρ xs = true) (hx : x ∈ xs) (hj : j' ∈ ρ) (hs : lookup j' T.slots = some s') : x ≠ s'.g ∧ x ≠ s'.e := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h x hx) j' hj
  simpa [hs] using h1

/-- The arguments hold the same in both codes. -/
theorem args_names (hnm : NewNames T ρ e e0) : ∀ {ys ys0 : List Arg}, eqArgs T ρ ys ys0 = true → (∀ x, x ∈ ys0.flatMap argVar → e0 x = e x) → ys0.map e0.arg = ys.map e.arg
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [eqArgs] at h
  | _ :: _, [], h, _ => by simp [eqArgs] at h
  | y :: ys, y0 :: ys0, h, hc => by
    simp only [eqArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons]
    rw [args_names hnm h.2 fun x hx => hc x (by simp only [List.flatMap_cons, List.mem_append]; exact .inr hx)]
    congr 1
    rcases h.1 with h1 | h1
    · subst h1; exact arg_congr fun x hx => hc x (by simp only [List.flatMap_cons, List.mem_append]; exact .inl hx)
    · simp only [renamed, List.any_eq_true] at h1
      obtain ⟨j', hj', h1⟩ := h1
      split at h1
      · rename_i s' hs'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact (hnm j' hj' s' hs').symm
      · cases h1

theorem eqN_ok {i' i : Instr} (h : eqN T ρ i' i = true) : i = i' ∨ ∃ z o f ys ys0, i' = .vdecl z o (.call f ys) ∧ i = .vdecl z o (.call f ys0) ∧ eqArgs T ρ ys ys0 = true := by
  unfold eqN at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
    exact .inr ⟨_, _, _, _, _, rfl, rfl, h⟩
  · exact .inl (eqI_ok h).symm

theorem eqN_binds {i' i : Instr} (h : eqN T ρ i' i = true) : i.binds = i'.binds := by
  rcases eqN_ok h with rfl | ⟨_, _, _, _, _, rfl, rfl, _⟩ <;> rfl

theorem clean_let {Y : List Nat} {z o ex} (hc : (((Instr.vdecl z o ex).vars.all fun y => !Y.contains y) || (now.isSome && frees (.vdecl z o ex) == now)) = true) (hn : Near Y now H e e0) :
    ∀ x, x ∈ ex.vars → e0 x = e x := by
  refine clean_vars (h := ?_) hn
  rcases Bool.or_eq_true_iff.1 hc with h1 | h1
  · exact h1
  · cases now <;> simp [frees] at h1

variable {R : Nat → String → Heap → List V → Out → Prop}

/-- An instruction of the new code does what the old code's does. -/
theorem Onwards.names {Y : List Nat} {i' i : Instr} {now} (h : Onwards P R m H e i' H1 e1) (heq : eqN T ρ i' i = true) (hc : ((i.vars.all fun y => !Y.contains y) || (now.isSome && frees i == now)) = true)
    (hn : Near Y now H e e0) (hnm : NewNames T ρ e e0) : ∃ e2, Onwards P R m H e0 i H1 e2 ∧ ∀ H2, Near Y i.binds H2 e1 e2 := by
  rcases eqN_ok heq with rfl | ⟨z, o, f, ys, ys0, rfl, rfl, h1⟩
  · exact h.clean hc hn
  · have he := args_names hnm h1 (clean_let hc hn)
    cases h with
    | bind h2 => cases h2
    | call h2 h3 => exact ⟨_, .call (by rw [he]; exact h2) h3, fun _ => hn.upd ..⟩

theorem Halts.names {Y : List Nat} {i' i : Instr} {now} (h : Halts P R m H e i' r) (heq : eqN T ρ i' i = true) (hc : ((i.vars.all fun y => !Y.contains y) || (now.isSome && frees i == now)) = true)
    (hn : Near Y now H e e0) (hnm : NewNames T ρ e e0) : Halts P R m H e0 i r := by
  rcases eqN_ok heq with rfl | ⟨z, o, f, ys, ys0, rfl, rfl, h1⟩
  · exact h.clean hc hn
  · have he := args_names hnm h1 (clean_let hc hn)
    cases h with
    | stop => exact .stop
    | confused h2 => cases h2
    | mistyped h2 => cases h2
    | callConfused h2 => exact .callConfused (by rw [he]; exact h2)
    | callMore h2 => exact .callMore (by rw [he]; exact h2)
    | @callMistyped _ _ _ _ _ H' _ _ h2 h3 => exact .callMistyped (H' := H') (by rw [he]; exact h2) h3

theorem Onwards.other {i : Instr} (h : Onwards P R m H e i H1 e1) {y} (hy : i.binds ≠ some y) : e1 y = e y := by
  cases h <;> first | rfl | exact upd_ne _ _ fun h1 => hy (by rw [h1]; rfl)

/-- The names hold the same after an instruction that binds none of them. -/
theorem NewNames.step {i' i : Instr} {m' H2 H3 e2} {P' : Prog} {R'} (hnm : NewNames T ρ e e0) (h : Onwards P R m H e i' H1 e1) (h' : Onwards P' R' m' H2 e0 i H3 e2) (hb : i.binds = i'.binds)
    (ha : apartFrom T ρ i'.binds.toList = true) : NewNames T ρ e1 e2 := fun j' hj' s' hs' => by
  have h1 : ∀ x, i'.binds = some x → x ≠ s'.g ∧ x ≠ s'.e := fun x hx => apartFrom_ok ha (by rw [hx]; exact List.mem_singleton.2 rfl) hj' hs'
  rw [h.other fun hx => (h1 _ hx).2 rfl, h'.other fun hx => (h1 _ (hb ▸ hx)).1 rfl]
  exact hnm j' hj' s' hs'

theorem NewNames.bindAll {ps vs} (hnm : NewNames T ρ e e0) (ha : apartFrom T ρ (ps.map (·.x)) = true) : NewNames T ρ (Own.bindAll e ps vs) (Own.bindAll e0 ps vs) := fun j' hj' s' hs' => by
  have h1 : ∀ q, q ∈ ps → q.x ≠ s'.g ∧ q.x ≠ s'.e := fun q hq => apartFrom_ok ha (List.mem_map_of_mem hq) hj' hs'
  rw [bindAll_ne fun q hq => (h1 q hq).2, bindAll_ne fun q hq => (h1 q hq).1]
  exact hnm j' hj' s' hs'

/-- **The place.** -/
theorem place_ok (hP : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) {f} (hf : P.fns f = some g) (hf' : Q.fns f = some g') (k : Taken P Q K g g' cert T Z)
    {j ps b is' t' s is t now} {σ : Aside} (hj : lookup j T.fields = some s) (ih : ∀ N, N < m → CodeWith P Q K g g' cert T N b.is b.tm)
    (hr : Run Q m (.code g' H e (.jdecl j ps b :: is') t') r) (hb : r ≠ .bad) (h : Sat Q H F top W [] α e p)
    (hq : chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p (.jdecl j ps b :: is') t' = .ok ()) (ht : tookI T ρ σ (.jdecl j ps b :: is') t' is t = true)
    (hsp : spotsI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ T.fields p (.jdecl j ps b :: is') t' = true) (hc : cleanI T.flags now is t = true) (hn : Near (σ.off ++ T.flags) now H e e0) (hnm : NewNames T ρ e e0)
    (hbl : ∀ b', b' ∈ blocksI (.jdecl j ps b :: is') ++ blocksT t' → b' ∈ blocksB g'.body) : With P (TakenAt P Q K) K (sitesI T (.jdecl j ps b :: is') t') m (.code g H e0 is t) r := by
  have hsites : sitesI T (.jdecl j ps b :: is') t' = 1 + sitesB T b + sitesI T is' t' := by simp only [sitesI, hj]
  unfold tookI at ht
  simp only [hj] at ht
  split at ht
  case h_2 => simp at ht
  rename_i rest hrest
  simp only [Bool.and_eq_true, List.isEmpty_iff] at ht
  obtain ⟨⟨rfl, ⟨hask, hap⟩, hσ, hoff⟩, htook⟩ := ht
  have hoff : ∀ x, x ∈ s.x :: s.takes.map (·.1) → σ.off.contains x = false := fun x hx => by simpa using List.all_eq_true.1 hoff x hx
  have hoffT : ∀ t', t' ∈ s.takes → σ.off.contains t'.1 = false := fun t' ht' => hoff _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (·.1)) ht'))
  obtain ⟨f0, o, rfl, ⟨hf0, hx0⟩, rfl⟩ := asksWho_ok hask
  have hnm1 : ∀ {v}, NewNames T ρ (upd e f0 v) e0 := fun {v} j' hj' s' hs' => by
    have h1 := apartFrom_ok (List.all_eq_true.1 hap _ (List.mem_singleton.2 rfl)) (x := f0) (by simp [Instr.binds]) hj' hs'
    rw [upd_ne _ _ (Ne.symm h1.2)]; exact hnm j' hj' s' hs'
  have := behind_ok hrest; subst this
  have hfind : (blocksB g'.body).find? (·.j == j) = some ⟨j, [], b⟩ :=
    find_mem k.ok.nodup (hbl ⟨j, [], b⟩ (by simp only [blocksI, List.cons_append, List.mem_cons, true_or]))
  have hTm := lookup_mem hj
  obtain ⟨_, _, _, _, _, ⟨hsok, _⟩, _, _⟩ := k.parts
  have hsite := hsok j s hTm
  simp only [siteOk, Bool.and_eq_true, decide_eq_true_eq] at hsite
  obtain ⟨⟨hnd, _⟩, hentry⟩ := hsite
  -- what's known before it
  simp only [spotsI, hj, Bool.and_eq_true] at hsp
  have hready := hsp.1
  simp only [ready] at hready
  split at hready
  case h_2 => cases hready
  rename_i o' ho'
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, List.all_eq_true] at hready
  obtain ⟨⟨hal, t1, ht1⟩, hfields⟩ := hready
  have hal := alive_sound hal
  have field : ∀ t', t' ∈ s.takes → ∃ a c, e s.x = .ptr a ∧ H a = some c ∧ c.fields[t'.2.1]? = some (e t'.1) := by
    intro t' ht'
    have h1 := hfields t' ht'
    split at h1
    · rename_i r1 r2 h2 h3
      simp only [beq_iff_eq] at h1; subst h1
      obtain ⟨a, c, v, h4, h5, h6, h7, _⟩ := (h.objs o' hal.lt).slot hal _ _ h3
      refine ⟨a, c, by rw [(h.env _ _ ho').2]; exact h4, h5, ?_⟩
      rw [h6, h7.2, (h.env _ _ h2).2]
    · cases h1
  obtain ⟨a, c, hx, hca, _⟩ := field t1 ht1
  have hval : ∀ t', t' ∈ s.takes → c.fields[t'.2.1]? = some (e t'.1) := fun t' ht' => by
    obtain ⟨a', c', h1, h2, h3⟩ := field t' ht'
    rw [hx] at h1; cases h1; rw [hca] at h2; cases h2; exact h3
  have hstop : RunC P (TakenAt P Q K) 0 (.code g H e0 (counts s.takes ++ rest) t) .more := .stop
  simp only [chkI] at hq
  obtain ⟨p0, h0, hq⟩ := bind_ok hq
  simp only [step] at h0; cases h0
  obtain ⟨q1, h1, hq⟩ := bind_ok hq
  rcases run_first hr hb with ⟨m1, m2, H1, e1, h2, h3, h4⟩ | h2
  case inr => cases h2; exact .same ⟨0, hstop, Nat.zero_le _⟩
  cases h3
  rcases run_first h4 hb with ⟨m3, m4, H1, e1, h5, h6, h7⟩ | h5
  case inr =>
    cases h5 with
    | stop => have : m = 0 := by omega
              subst this; exact .same ⟨0, hstop, Nat.zero_le _⟩
    | confused h8 => cases h8 with | isSharedImm h8 => rw [hx] at h8; cases h8
    | mistyped h8 h9 => cases h8; cases h9
  obtain ⟨F1, top1, α1, L1, s1, _⟩ := goes_ok hP k.ok h h1 h6
  cases h6 with
  | bind h8 _ =>
    cases h8 with
    | isShared h8 h9 =>
      rw [hx] at h8; cases h8; rw [hca] at h9; cases h9
      -- the variables behind the question
      have hne : ∀ {y}, T.flags.contains y = false → y ≠ f0 := fun hy e1 => by subst e1; rw [hf0] at hy; cases hy
      have hx1 : ∀ {v}, (upd e f0 v) s.x = .ptr a := by intro v; rw [upd_ne _ _ (hne hx0)]; exact hx
      have hval1 : ∀ {v} t', t' ∈ s.takes → c.fields[t'.2.1]? = some ((upd e f0 v) t'.1) := by
        intro v t' ht'; rw [upd_ne _ _ (hne (clean_counts hc t' ht'))]; exact hval t' ht'
      have hc0 : cleanI T.flags none (counts s.takes ++ rest) t = true := by
        cases htk : s.takes with
        | nil => rw [htk] at ht1; cases ht1
        | cons t2 ts =>
          rw [htk] at hc
          simp only [counts, List.map_cons, List.cons_append] at hc ⊢
          obtain ⟨h10, h11⟩ := clean_inc hc
          simp only [cleanI, Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨.inl (by simpa [Instr.vars] using h10), h11⟩
      have hn1 : ∀ {v}, Near (σ.off ++ T.flags) none H (upd e f0 v) e0 := fun {v} => ⟨fun y hy => by rw [upd_ne _ _ (hne (of_off hy).2)]; exact hn.rest y hy, fun _ h => by cases h⟩
      -- the join point
      have enter : ∀ {H' F' top' W' α' p' N e1}, Sat Q H' F' top' W' [] α' e1 p' → chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p' [] (.jmp j []) = .ok () →
          Run Q N (.code g' H' e1 [] (.jmp j [])) r → (N = 0 ∧ r = .more) ∨ ∃ N' qj F'' α'', ∃ L : Nat → Nat, N = N' + 1 ∧ Run Q N' (.code g' H' e1 b.is b.tm) r ∧ (j, qj) ∈ cert ∧
            Sat Q H' F'' top' ⟨fun a => W'.rest a + L a, W'.priv⟩ [] α'' e1 qj := by
        intro H' F' top' W' α' p' N e1 h10 h11 h12
        simp only [chkI, chkT] at h11
        cases h12 with
        | stop => exact .inl ⟨rfl, rfl⟩
        | jmp h13 _ h14 =>
          rw [hfind] at h13; cases h13
          obtain ⟨qj, F'', L, α'', h15, _, h16⟩ := jump_ok h10 h11 hfind
          exact .inr ⟨_, qj, F'', α'', L, rfl, by simpa [bindAll] using h14, h15, by simpa [bindAll] using h16⟩
        | lost h13 => exact absurd rfl (h13 _ hfind)
      simp only [chkT] at hq
      obtain ⟨w, h10, hq⟩ := bind_ok hq
      split at hq
      case isFalse => cases hq
      have hm3 : m = m4 := by omega
      by_cases hone : c.count = 1
      · -- nobody else holds it
        simp only [hone, ite_true] at h7 s1
        cases h7 with
        | stop => subst hm3; exact .same ⟨0, hstop, Nat.zero_le _⟩
        | caseBad h11 => simp at h11
        | caseCtor h11 h12 h13 =>
          simp only [upd_same, tagOf, Option.some.injEq, Prod.mk.injEq] at h11
          obtain ⟨rfl, rfl⟩ := h11
          simp only [pick, ite_true, Option.some.injEq, Alt.ctor.injEq] at h12
          obtain ⟨_, _, rfl⟩ := h12
          obtain ⟨o1, h14, h15⟩ := chkA_ctor hq (List.mem_cons_self ..)
          obtain ⟨q2, F2, e2, s2, _⟩ := enter_ctor s1 (var_ok s1 h10) h14 (by simp [tagOf])
          subst e2
          have h16 := h15 q2 rfl
          simp only [chkB] at h16
          simp only [Body.is, Body.tm] at h13
          rcases clears_run hP k.ok h13 hb s2 h16 hx1 hca (fun t' ht' => (List.getElem?_eq_some_iff.1 (hval t' ht')).1) with ⟨h17, h18⟩ | ⟨F3, top3, α3, p3, c3, L3, ⟨us, h17, h18⟩, h19, h20, h21⟩
          · subst h18; exact .same ⟨0, hstop, by omega⟩
          · have h18 := h18.trans (zeros_perm h17 hnd)
            subst h18
            rcases enter h20 h21 h19 with ⟨h22, h23⟩ | ⟨N, qj, F4, α4, L4, h22, h23, h24, h25⟩
            · subst h23; exact .same ⟨0, hstop, by omega⟩
            · have hset := List.all_eq_true.1 hentry _ h24
              simp only [bne_self_eq_false, Bool.false_or] at hset
              have h26 := fills hP hL hW hf hf' k hj hfind h24 hset hσ htook hx0 hoff hTm (ih N (by omega)) s.takes [] rfl hnd hca hone hx1 hval1 h23 hb h25 hc0 hn1 hnm1
              refine h26.map id (fun _ _ h => h) fun m' h27 => ?_
              have h27 : N ≤ (K + 1) * m' + sitesB T b := h27
              rw [hsites]; simp only [id]; omega
        | caseDefault h11 h12 _ => simp [upd_same, tagOf] at h11; obtain ⟨rfl, rfl⟩ := h11; simp [pick] at h12
        | caseNone h11 h12 => simp [upd_same, tagOf] at h11; obtain ⟨rfl, rfl⟩ := h11; simp [pick] at h12
        | caseKind h11 h12 h13 =>
          simp only [upd_same, tagOf, Option.some.injEq, Prod.mk.injEq] at h11
          obtain ⟨rfl, rfl⟩ := h11
          simp only [pick, ite_true, Option.some.injEq, Alt.ctor.injEq] at h12
          obtain ⟨rfl, rfl, _⟩ := h12; exact absurd rfl h13
      · -- somebody else does
        simp only [hone, ite_false] at h7 s1
        cases h7 with
        | stop => subst hm3; exact .same ⟨0, hstop, Nat.zero_le _⟩
        | caseBad h11 => simp at h11
        | caseCtor h11 h12 h13 =>
          simp only [upd_same, tagOf, Option.some.injEq, Prod.mk.injEq] at h11
          obtain ⟨rfl, rfl⟩ := h11
          simp only [pick, Nat.zero_ne_one, ite_false, ite_true, Option.some.injEq, Alt.ctor.injEq] at h12
          obtain ⟨_, _, rfl⟩ := h12
          obtain ⟨o1, h14, h15⟩ := chkA_ctor hq (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          obtain ⟨q2, F2, e2, s2, _⟩ := enter_ctor s1 (var_ok s1 h10) h14 (by simp [tagOf])
          subst e2
          have h16 := h15 q2 rfl
          simp only [chkB] at h16
          simp only [Body.is, Body.tm] at h13
          have h17 := counts_run (P := P) (K := K) (g := g) (nn := sitesI T (.jdecl j [] b :: [.vdecl f0 o (.isShared s.x)])
              (.case f0 [.ctor (0, 0) false (.mk (clears s.x s.takes) (.jmp j [])), .ctor (1, 0) false (.mk (counts s.takes) (.jmp j []))])) hP k.ok h13 hb s2 h16 hc0 hn1 hoffT
            fun h20 h21 h22 h23 h24 => by
              rcases enter h21 h22 h20 with ⟨h25, h26⟩ | ⟨N, qj, F4, α4, L4, h25, h26, h27, h28⟩
              · subst h26; exact .same ⟨0, .stop, by omega⟩
              · obtain ⟨_, _, _, _, _, _, _, hspots⟩ := k.parts
                have h29 := ih N (by omega) h26 hb h28 (k.ok.block h27 hfind) (by rw [tookB_mk hσ] at htook; exact htook) (by rw [← spotsB_mk]; exact hspots j qj _ h27 hfind) h23 h24 hnm1 (.closed hσ)
                  (fun b' hb' => blocksB_sub (List.mem_of_find?_eq_some hfind) (by rw [blocksB_mk]; exact hb'))
                refine h29.map id (fun _ _ h => h) fun m' h30 => ?_
                rw [hsites, sitesB_mk]; simp only [id]; omega
          rw [show m = _ from hm3]; exact h17
        | caseDefault h11 h12 _ => simp [upd_same, tagOf] at h11; obtain ⟨rfl, rfl⟩ := h11; simp [pick] at h12
        | caseNone h11 h12 => simp [upd_same, tagOf] at h11; obtain ⟨rfl, rfl⟩ := h11; simp [pick] at h12
        | caseKind h11 h12 h13 =>
          simp only [upd_same, tagOf, Option.some.injEq, Prod.mk.injEq] at h11
          obtain ⟨rfl, rfl⟩ := h11
          simp only [pick, Nat.zero_ne_one, ite_false, ite_true, Option.some.injEq, Alt.ctor.injEq] at h12
          obtain ⟨rfl, rfl, _⟩ := h12; exact absurd rfl h13

/-! ## Calls of functions that are compiled elsewhere -/

/-- A run of such a call is stopped, or what the function does. -/
theorem extern_run {f vs N r} (hn : Q.fns f = none) (ha : argsOk (Q.sig f).params vs = true) (hl : (Q.sig f).params.length = vs.length) (h : Run Q N (.call f H vs) r) (hb : r ≠ .bad) :
    N = 0 ∧ (r = .more ∨ ∃ H' v, r = .ok H' v ∧ Q.extern f H vs H' v) := by
  cases h with
  | stop => exact ⟨rfl, .inl rfl⟩
  | dangling | unheld => exact absurd rfl hb
  | fn h1 => rw [hn] at h1; cases h1
  | misgiven h1 => rw [ha] at h1; cases h1
  | miscounted h1 => exact absurd hl h1
  | extern _ _ _ _ h1 => exact ⟨rfl, .inr ⟨_, _, rfl, h1⟩⟩

theorem extern_let {f ys N r z o is t} (hn : Q.fns f = none) (ha : argsOk (Q.sig f).params (ys.map e.arg) = true) (hl : (Q.sig f).params.length = (ys.map e.arg).length)
    (h : Run Q N (.code g' H e (.vdecl z o (.call f ys) :: is) t) r) (hb : r ≠ .bad) :
    (N = 0 ∧ r = .more) ∨ ∃ H' v, Q.extern f H (ys.map e.arg) H' v ∧ ((isPtr v = true ∧ o = false) ∨
      Onwards Q (Calls Q) 0 H e (.vdecl z o (.call f ys)) H' (upd e z v) ∧ Run Q N (.code g' H' (upd e z v) is t) r) := by
  rcases run_first h hb with ⟨m1, m2, H1, e1, h2, h3, h4⟩ | h2
  · cases h3 with
    | bind h5 => cases h5
    | call h5 h6 =>
      obtain ⟨rfl, h7 | ⟨H', v, h7, h8⟩⟩ := extern_run hn ha hl h5 (by simp)
      · cases h7
      · cases h7; exact .inr ⟨_, _, h8, .inr ⟨.call h5 h6, by rw [h2, Nat.zero_add]; exact h4⟩⟩
  · cases h2 with
    | stop => exact .inl ⟨rfl, rfl⟩
    | confused h5 => cases h5
    | mistyped h5 => cases h5
    | callConfused h5 =>
      obtain ⟨_, h7 | ⟨H', v, h7, h8⟩⟩ := extern_run hn ha hl h5 (by simp) <;> cases h7
    | callMore h5 => obtain ⟨rfl, _⟩ := extern_run hn ha hl h5 (by simp); exact .inl ⟨rfl, rfl⟩
    | callMistyped h5 h6 =>
      obtain ⟨_, h7 | ⟨H', v, h7, h8⟩⟩ := extern_run hn ha hl h5 (by simp) <;> cases h7
      exact .inr ⟨_, _, h8, .inl ⟨h6, rfl⟩⟩

theorem argsOk_imm : ∀ {ps : List Param} {vs : List V}, (∀ v, v ∈ vs → isPtr v = false) → argsOk ps vs = true
  | [], _, _ => by simp [argsOk]
  | _ :: _, [], _ => by simp [argsOk]
  | p :: ps, v :: vs, h => by
    simp only [argsOk, h v (List.mem_cons_self ..), Bool.not_false, Bool.true_or, Bool.true_and]
    exact argsOk_imm fun v hv => h v (List.mem_cons_of_mem _ hv)

/-- What's released leaves an object as it is that one doesn't get to from there. -/
theorem drop_keeps {vs r} (h : Drop H vs r) : ∀ {H'}, r = some H' → (∀ z, From H vs z → z ≠ a) → H' a = H a := by
  have more : ∀ {H : Heap} {v vs z}, From H vs z → From H (v :: vs) z := fun h => by
    induction h with
    | root h1 => exact .root (List.mem_cons_of_mem _ h1)
    | step _ h1 h2 ih => exact .step ih h1 h2
  induction h with
  | nil H => intro H' e1 _; cases e1; rfl
  | imm _ ih => intro H' e1 hf; exact ih e1 fun z hz => hf z (more hz)
  | dead _ => intro H' e1; cases e1
  | pers _ _ _ ih => intro H' e1 hf; exact ih e1 fun z hz => hf z (more hz)
  | @dec H b vs c k r hb h0 _ ih =>
    intro H' e1 hf
    have hba : b ≠ a := hf b (.root (List.mem_cons_self ..))
    rw [ih e1 fun z hz => hf z ?_, Heap.set_ne _ _ (Ne.symm hba)]
    induction hz with
    | root h1 => exact .root (List.mem_cons_of_mem _ h1)
    | @step x y d _ h1 h2 ih2 =>
      by_cases e2 : x = b
      · subst e2; rw [Heap.set_same] at h1; cases h1; exact .step ih2 hb h2
      · rw [Heap.set_ne _ _ e2] at h1; exact .step ih2 h1 h2
  | @free H b vs c r hb h0 _ ih =>
    intro H' e1 hf
    have hba : b ≠ a := hf b (.root (List.mem_cons_self ..))
    rw [ih e1 fun z hz => hf z ?_, Heap.set_ne _ _ (Ne.symm hba)]
    induction hz with
    | root h1 =>
      rcases List.mem_append.1 h1 with h1 | h1
      · exact .step (.root (List.mem_cons_self ..)) hb h1
      · exact .root (List.mem_cons_of_mem _ h1)
    | @step x y d _ h1 h2 ih2 =>
      by_cases e2 : x = b
      · subst e2; rw [Heap.set_same] at h1; cases h1
      · rw [Heap.set_ne _ _ e2] at h1; exact .step ih2 h1 h2

/-- What one gets to from what an object holds that's given away, and that nobody else holds, is there, and isn't that object. -/
theorem Pre.below {ps vs W1 F1 old} (h : Pre Q H F1 top W1 ps vs) (hm : V.ptr a ∈ ownedV ps vs) (hc : H a = some c) (h1 : c.count = 1) (ho : old ∈ c.fields) :
    ∀ z, From H [old] z → z ≠ a ∧ ∃ d, H z = some d := by
  have hr : refs F1 top a = 0 := by
    have h2 := cnt_pos.2 hm
    obtain ⟨c', h3, h4⟩ := h.inv.acc a (by omega)
    rw [hc] at h3; cases h3
    omega
  have hw : F1 a = c.fields := Classical.byContradiction fun hne => by
    obtain ⟨h2, _⟩ := h.full a c hc hne
    exact (h.priv a h2).2.2.2.1 hm
  have next : ∀ {b z}, V.ptr z ∈ F1 b → (z ≠ a ∧ ∀ d, H z = some d → F1 z = d.fields) ∧ ∃ d, H z = some d := fun {b z} hz => by
    have h2 := h.inv.refs_of_mem hz
    refine ⟨⟨fun e1 => by subst e1; omega, fun d hd => Classical.byContradiction fun hne => ?_⟩, h.inv.field hz⟩
    obtain ⟨h3, _⟩ := h.full z d hd hne
    have := (h.priv z h3).1; omega
  suffices h2 : ∀ z, From H [old] z → (z ≠ a ∧ ∀ d, H z = some d → F1 z = d.fields) ∧ ∃ d, H z = some d from fun z hz => ⟨(h2 z hz).1.1, (h2 z hz).2⟩
  intro z hz
  induction hz with
  | root h2 => cases List.mem_singleton.1 h2; exact next (b := a) (by rw [hw]; exact ho)
  | step _ h2 h3 ih => rw [← ih.1.2 _ h2] at h3; exact next h3

/-- What `arraysOk` says of the arguments that the functions are given at a place. -/
theorem size_args {sigs A f σ a} (h : arraysOk sigs A = true) (hf : f ∈ A.size) (hs : findSig f sigs = some σ) : argsOk σ.params [.imm 0, .ptr a] = true := by
  simp only [arraysOk, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1.1 f hf
  simp only [hs] at h1
  split at h1
  · rename_i h2; rw [h2]; simp [argsOk, isPtr, h1]
  · cases h1

theorem less_args {sigs A f σ u i} (h : arraysOk sigs A = true) (hf : f ∈ A.less) (hs : findSig f sigs = some σ) : argsOk σ.params [u, .imm i] = true := by
  simp only [arraysOk, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1.2 f hf
  simp only [hs] at h1
  split at h1
  · rename_i h2; rw [h2]; simp [argsOk, isPtr, h1]
  · cases h1

theorem set_args {sigs A f σ a i} {vs : List V} (h : arraysOk sigs A = true) (hf : f ∈ A.sets) (hs : findSig f sigs = some σ) (hv : ∀ v, v ∈ vs → isPtr v = false) :
    argsOk σ.params (.imm 0 :: .ptr a :: .imm i :: vs) = true ∧ V.ptr a ∈ ownedV σ.params (.imm 0 :: .ptr a :: .imm i :: vs) := by
  simp only [arraysOk, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.2 f hf
  simp only [hs] at h1
  split at h1
  · rename_i q0 q1 q2 qs h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    rw [h2]
    refine ⟨by simp [argsOk, isPtr, h1.1.1, argsOk_imm hv], ?_⟩
    simp only [ownedV, h1.1.1, h1.1.2, Bool.not_false, Bool.and_self, ite_true]
    split <;> simp
  · cases h1

/-- A `case` on an answer. -/
theorem case_two {N x b0 b1} {v : Nat} (hv : e x = .imm v) (h2 : v = 0 ∨ v = 1) (h : Sat Q H F top W [] α e p)
    (hq : chkT ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p (.case x [.ctor (0, 0) false b0, .ctor (1, 0) false b1]) = .ok ())
    (hr : Run Q N (.code g' H e [] (.case x [.ctor (0, 0) false b0, .ctor (1, 0) false b1])) r) :
    (N = 0 ∧ r = .more) ∨ ∃ b q F', (v = 0 ∧ b = b0 ∨ v = 1 ∧ b = b1) ∧ Sat Q H F' top W [] α e q ∧
      chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ q b.is b.tm = .ok () ∧ Run Q N (.code g' H e b.is b.tm) r := by
  simp only [chkT] at hq
  obtain ⟨w, h3, hq⟩ := bind_ok hq
  split at hq
  case isFalse => cases hq
  have hp : pick v [.ctor (0, 0) false b0, .ctor (1, 0) false b1] = some (.ctor (v, 0) false (if v = 0 then b0 else b1)) := by
    rcases h2 with rfl | rfl <;> simp [pick]
  have go : ∀ {k r'} , tagOf H (e x) = some (k, r') → k = (v, 0) ∧ r' = false := fun h4 => by
    rw [hv] at h4; simp only [tagOf, Option.some.injEq, Prod.mk.injEq] at h4; exact ⟨h4.1.symm, h4.2.symm⟩
  cases hr with
  | stop => exact .inl ⟨rfl, rfl⟩
  | caseBad h4 => rw [hv] at h4; cases h4
  | caseCtor h4 h5 h6 =>
    obtain ⟨rfl, rfl⟩ := go h4
    rw [hp] at h5
    simp only [Option.some.injEq, Alt.ctor.injEq, true_and] at h5
    subst h5
    have hm : Alt.ctor (v, 0) false (if v = 0 then b0 else b1) ∈ [Alt.ctor (0, 0) false b0, .ctor (1, 0) false b1] := by rcases h2 with rfl | rfl <;> simp
    obtain ⟨_, h7, h8⟩ := chkA_ctor hq hm
    obtain ⟨q, F', rfl, s1, _⟩ := enter_ctor h (var_ok h h3) h7 h4
    have h9 := h8 q rfl
    rw [chkB_mk] at h9
    refine .inr ⟨_, q, F', ?_, s1, h9, h6⟩
    rcases h2 with rfl | rfl <;> simp
  | caseDefault h4 h5 _ => obtain ⟨rfl, rfl⟩ := go h4; rw [hp] at h5; cases h5
  | caseNone h4 h5 => obtain ⟨rfl, rfl⟩ := go h4; rw [hp] at h5; cases h5
  | caseKind h4 h5 h6 =>
    obtain ⟨rfl, rfl⟩ := go h4; rw [hp] at h5
    simp only [Option.some.injEq, Alt.ctor.injEq] at h5
    obtain ⟨rfl, rfl, _⟩ := h5; exact absurd rfl h6

/-- **The place where a slot is emptied.** -/
theorem room_ok
 (hP : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) {f} (hf : P.fns f = some g) (hf' : Q.fns f = some g') (k : Taken P Q K g g' cert T Z)
    {j ps b is' t' s is t now} {σ : Aside} (hj0 : lookup j T.fields = none) (hj : lookup j T.slots = some s) (ih : ∀ N, N < m → CodeWith P Q K g g' cert T N b.is b.tm)
    (hr : Run Q m (.code g' H e (.jdecl j ps b :: is') t') r) (hb : r ≠ .bad) (h : Sat Q H F top W [] α e p)
    (hq : chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p (.jdecl j ps b :: is') t' = .ok ()) (ht : tookI T ρ σ (.jdecl j ps b :: is') t' is t = true)
    (hn : Near (σ.off ++ T.flags) now H e e0) (hnm : NewNames T ρ e e0)
    (hbl : ∀ b', b' ∈ blocksI (.jdecl j ps b :: is') ++ blocksT t' → b' ∈ blocksB g'.body) : With P (TakenAt P Q K) K (sitesI T (.jdecl j ps b :: is') t') m (.code g H e0 is t) r := by
  have hsites : sitesI T (.jdecl j ps b :: is') t' = 1 + sitesB T b + sitesI T is' t' := by simp only [sitesI, hj0, hj]
  have hM : (TakenAt P Q K).slots g s.g s.k is t H e0 :=
    ⟨f, g', cert, T, Z, ρ, σ, j, s, ps, b, is', t', e, F, top, W, α, p, hf, hf', k, ⟨hj0, hj, rfl, rfl, hbl ⟨j, ps, b⟩ (by simp only [blocksI, List.cons_append, List.mem_cons, true_or]), ht⟩,
      ⟨hn.none _, hnm⟩, h, hq⟩
  unfold tookI at ht
  simp only [hj0, hj, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hover, hask⟩, hcl, hcd, hoff⟩, htook⟩ := ht
  have hoff : σ.off.contains s.g = false ∧ σ.off.contains s.k = false := by simpa using hoff
  obtain ⟨f0, n, c, z, h', size, less, set, o0, o1, o2, o3, us, rfl, rfl, hsz, hls, hst, hfl, hg0, hk0, hap, hus⟩ := asksRoom_ok hask
  obtain ⟨q0, rfl, hq0⟩ : ∃ q0, ps = [q0] ∧ q0.x = s.e := by
    unfold takesOver at hover
    split at hover
    · rename_i q0; simp only [Bool.and_eq_true, decide_eq_true_eq] at hover; exact ⟨q0, rfl, hover.1.1⟩
    · cases hover
  have hfind : (blocksB g'.body).find? (·.j == j) = some ⟨j, [q0], b⟩ :=
    find_mem k.ok.nodup (hbl ⟨j, [q0], b⟩ (by simp only [blocksI, List.cons_append, List.mem_cons, true_or]))
  have hstop : RunC P (TakenAt P Q K) 0 (.code g H e0 is t) .more := .stop
  obtain ⟨_, _, _, _, _, ⟨_, _, harr⟩, _, hspots⟩ := k.parts
  have hbm := List.mem_of_find?_eq_some hfind
  have hgg : e0 s.g = e s.g := hn.rest _ (not_off hoff.1 hg0)
  have hgk : e0 s.k = e s.k := hn.rest _ (not_off hoff.2 hk0)
  -- the variables that are bound here are none of the old code's, nor the names of other arrays
  let Same : Env → Prop := fun e1 => (∀ y, T.flags.contains y = false → e1 y = e y) ∧ ∀ j', j' ∈ ρ → ∀ s', lookup j' T.slots = some s' → e1 s'.e = e s'.e
  have sameU : ∀ {e1 x v}, Same e1 → x ∈ [f0, n, c, z, h', s.e] → Same (upd e1 x v) := fun {e1 x v} h1 hx =>
    ⟨fun y hy => by rw [upd_ne _ _ fun e2 => by subst e2; rw [hfl _ hx] at hy; cases hy]; exact h1.1 y hy,
      fun j' hj' s' hs' => by rw [upd_ne _ _ (Ne.symm (apartFrom_ok hap hx hj' hs').2)]; exact h1.2 j' hj' s' hs'⟩
  have same0 : Same e := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  -- the join point, entered with the array
  have hnear : ∀ {e1 H'}, Same e1 → Near (σ.off ++ T.flags) none H' (upd e1 s.e (e s.g)) e0 := fun {e1 H'} h1 =>
    ⟨fun y hy => by rw [(sameU h1 (x := s.e) (by simp)).1 y (of_off hy).2]; exact hn.rest y hy, fun _ h => by cases h⟩
  have hnames : ∀ {e1}, Same e1 → NewNames T (j :: ρ) (upd e1 s.e (e s.g)) e0 := fun {e1} h1 j' hj' s' hs' => by
    rcases List.mem_cons.1 hj' with rfl | hj'
    · rw [hj] at hs'; cases hs'; rw [upd_same]; exact hgg.symm
    · rw [(sameU h1 (x := s.e) (by simp)).2 j' hj' s' hs']; exact hnm j' hj' s' hs'
  have enter : ∀ {H' F' top' W' α' p' N e1 y}, Sat Q H' F' top' W' [] α' e1 p' → chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p' [] (.jmp j [.var y]) = .ok () →
      Run Q N (.code g' H' e1 [] (.jmp j [.var y])) r → (N = 0 ∧ r = .more) ∨ ∃ N' qj F'' α'', ∃ L : Nat → Nat, N = N' + 1 ∧ Run Q N' (.code g' H' (upd e1 s.e (e1 y)) b.is b.tm) r ∧ (j, qj) ∈ cert ∧
        Sat Q H' F'' top' ⟨fun a => W'.rest a + L a, W'.priv⟩ [] α'' (upd e1 s.e (e1 y)) qj := by
    intro H' F' top' W' α' p' N e1 y h10 h11 h12
    simp only [chkI, chkT] at h11
    cases h12 with
    | stop => exact .inl ⟨rfl, rfl⟩
    | jmp h13 _ h14 =>
      rw [hfind] at h13; cases h13
      obtain ⟨qj, F'', L, α'', h15, _, h16⟩ := jump_ok h10 h11 hfind
      exact .inr ⟨_, qj, F'', α'', L, rfl, by simpa [bindAll, hq0, Env.arg] using h14, h15, by simpa [bindAll, hq0, Env.arg] using h16⟩
    | lost h13 => exact absurd rfl (h13 _ hfind)
  -- the ways on which nothing is done
  have through : ∀ {F' top' W' α' p' N e1}, N ≤ m → Same e1 → Sat Q H F' top' W' [] α' e1 p' →
      chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p' [] (.jmp j [.var s.g]) = .ok () → Run Q N (.code g' H e1 [] (.jmp j [.var s.g])) r →
      With P (TakenAt P Q K) K (1 + sitesB T b + sitesI T (roomI s.g f0 o0) (roomT s.g s.k j f0 n c z h' size less set o1 o2 o3 us)) N (.code g H e0 is t) r := by
    intro F' top' W' α' p' N e1 hN h1 h2 h3 h4
    rcases enter h2 h3 h4 with ⟨rfl, rfl⟩ | ⟨N', qj, F'', α'', L, rfl, h5, h6, h7⟩
    · exact .same ⟨0, hstop, Nat.zero_le _⟩
    · rw [h1.1 _ hg0] at h5 h7
      have h8 := ih N' (by omega) h5 hb h7 (k.ok.block h6 hfind) (by rw [tookB_mk hcd] at htook; exact htook) (by rw [← spotsB_mk]; exact hspots j qj _ h6 hfind) hcl (hnear h1) (hnames h1) (.closed hcd)
        (fun b' hb' => blocksB_sub hbm (by rw [blocksB_mk]; exact hb'))
      refine h8.map id (fun _ _ h => h) fun m' h9 => ?_
      rw [sitesB_mk]; simp only [id]; omega
  have sig := fun f σ hσ => k.ok.callees f σ (findSig_mem (f := f) (σ := σ) hσ)
  rw [hsites]
  simp only [chkI, step] at hq
  obtain ⟨p0, h0, hq⟩ := bind_ok hq
  cases h0
  simp only [roomI, chkI] at hq
  obtain ⟨q1, hq1, hq⟩ := bind_ok hq
  rcases run_first hr hb with ⟨m1, m2, H1, e1, h2, h3, h4⟩ | h2
  case inr => cases h2; exact .same ⟨0, hstop, Nat.zero_le _⟩
  cases h3
  rcases run_first h4 hb with ⟨m3, m4, H1, e1, h5, h6, h7⟩ | h5
  case inr =>
    cases h5 with
    | stop => exact .same ⟨0, hstop, by omega⟩
    | confused h8 =>
      cases h8 with
      | isSharedImm h8 =>
        have : m = 0 := by omega
        subst this
        exact .same ⟨0, .noArray hM (hgg.trans h8), Nat.zero_le _⟩
    | mistyped h8 h9 => cases h8; cases h9
  obtain ⟨F1, top1, α1, L1, s1, _⟩ := goes_ok hP k.ok h hq1 h6
  cases h6 with
  | bind h8 _ =>
    cases h8 with
    | @isShared _ a cl h8 h9 =>
      have hm : m = m4 := by omega
      subst hm
      have same1 : ∀ {v}, Same (upd e f0 v) := sameU same0 (by simp)
      rcases case_two (v := if cl.count = 1 then 0 else 1) (upd_same ..) (by split <;> simp) s1 hq h7 with ⟨rfl, rfl⟩ | ⟨b1, q2, F2, hb1, s2, h16, h13⟩
      · exact .same ⟨0, hstop, Nat.zero_le _⟩
      by_cases hone : cl.count = 1
      case neg =>
        -- somebody else holds it
        simp only [hone, ite_false, Nat.one_ne_zero, false_and, false_or, true_and] at hb1
        subst hb1
        exact through (Nat.le_refl _) same1 s2 h16 h13
      -- nobody else does
      simp only [hone, ite_true, Nat.zero_ne_one, false_and, or_false, true_and] at hb1
      subst hb1
      simp only [Body.is, Body.tm] at h13 h16
      simp only [hone, ite_true] at h13 s2
      have hge1 : (upd e f0 (.imm 0)) s.g = .ptr a := by rw [same1.1 _ hg0]; exact h8
      simp only [chkI] at h16
      obtain ⟨q3, hq3, h16⟩ := bind_ok h16
      -- how long it is
      obtain ⟨_, _, hlen, _, _⟩ := chk_call sig s2 hq3
      obtain ⟨_, _, _, hσ, _⟩ := call_sat sig s2 hq3
      have hargs : [Arg.erased, .var s.g].map (Env.arg (upd e f0 (.imm 0))) = [.imm 0, .ptr a] := by simp only [List.map_cons, List.map_nil, Env.arg, hge1]
      rcases extern_let (k.arrays.elsewhere (.inl hsz)) (by rw [hargs]; exact size_args harr hsz hσ) hlen h13 hb with ⟨rfl, rfl⟩ | ⟨H2, v, hx2, h20⟩
      · exact .same ⟨0, hstop, Nat.zero_le _⟩
      rw [hargs] at hx2
      obtain ⟨h21, rfl⟩ := k.arrays.size hsz hx2 h9
      have h21 := h21.symm; subst h21
      rcases h20 with ⟨h20, _⟩ | ⟨hon, h13⟩
      · cases h20
      obtain ⟨F3, top3, α3, L3, s3, _⟩ := goes_ok hP k.ok s2 hq3 hon
      have same2 : Same (upd (upd e f0 (.imm 0)) n (.imm cl.fields.length)) := sameU same1 (by simp)
      obtain ⟨q4, hq4, h16⟩ := bind_ok h16
      -- whether the index lies in it
      obtain ⟨_, _, hlen, _, _⟩ := chk_call sig s3 hq4
      obtain ⟨_, _, _, hσ, _⟩ := call_sat sig s3 hq4
      have hargs : [Arg.var s.k, .var n].map (Env.arg (upd (upd e f0 (.imm 0)) n (.imm cl.fields.length))) = [e s.k, .imm cl.fields.length] := by
        simp only [List.map_cons, List.map_nil, Env.arg, upd_same, same2.1 _ hk0]
      rcases extern_let (k.arrays.elsewhere (.inr (.inl hls))) (by rw [hargs]; exact less_args harr hls hσ) hlen h13 hb with ⟨rfl, rfl⟩ | ⟨H3, v, hx3, h20⟩
      · exact .same ⟨0, hstop, Nat.zero_le _⟩
      rw [hargs] at hx3
      obtain ⟨h21, hv0⟩ := k.arrays.less hls hx3
      have h21 := h21.symm; subst h21
      obtain ⟨v, rfl, hv⟩ : ∃ v', v = .imm v' ∧ (v' = 0 ∨ v' = 1 ∧ ∃ i, e s.k = .imm i ∧ i < cl.fields.length) := by
        rcases hv0 with rfl | ⟨rfl, hv⟩
        · exact ⟨0, rfl, .inl rfl⟩
        · exact ⟨1, rfl, .inr ⟨rfl, hv⟩⟩
      rcases h20 with ⟨h20, _⟩ | ⟨hon, h13⟩
      · cases h20
      obtain ⟨F4, top4, α4, L4, s4, _⟩ := goes_ok hP k.ok s3 hq4 hon
      have same3 : ∀ {v}, Same (upd (upd (upd e f0 (.imm 0)) n (.imm cl.fields.length)) c v) := sameU same2 (by simp)
      rcases case_two (upd_same ..) (hv.imp_right And.left) s4 h16 h13 with ⟨rfl, rfl⟩ | ⟨b1, q5, F5, hb1, s5, h16, h13⟩
      · exact .same ⟨0, hstop, Nat.zero_le _⟩
      rcases hv with rfl | ⟨rfl, i, hki, hlt⟩
      · -- it doesn't
        simp only [Nat.zero_ne_one, false_and, or_false, true_and] at hb1
        subst hb1
        exact through (Nat.le_refl _) same3 s5 h16 h13
      -- it does
      simp only [Nat.one_ne_zero, false_and, false_or, true_and] at hb1
      subst hb1
      simp only [Body.is, Body.tm, chkI] at h13 h16
      obtain ⟨q6, hq6, h16⟩ := bind_ok h16
      rcases run_first h13 hb with ⟨m5, m6, H4, e4, h21, h22, h23⟩ | h21
      case inr =>
        cases h21 with
        | stop => exact .same ⟨0, hstop, Nat.zero_le _⟩
        | confused h22 => cases h22
        | mistyped h22 h23 => cases h22; cases h23
      obtain ⟨F6, top6, α6, L6, s6, _⟩ := goes_ok hP k.ok s5 hq6 h22
      cases h22 with
      | bind h24 _ =>
        cases h24
        have hm : m = m6 := by omega
        subst hm
        generalize he4 : upd (upd (upd (upd e f0 (.imm 0)) n (.imm cl.fields.length)) c (.imm 1)) z (.imm 0) = e4 at h23 s6
        have same4 : Same e4 := by rw [← he4]; exact sameU same3 (by simp)
        have hez : e4 z = .imm 0 := by rw [← he4, upd_same]
        obtain ⟨q7, hq7, h16⟩ := bind_ok h16
        obtain ⟨F7, W7, hlen, hpre, _⟩ := chk_call sig s6 hq7
        obtain ⟨_, _, _, hσ, _⟩ := call_sat sig s6 hq7
        have hargs : (Arg.erased :: .var s.g :: .var s.k :: .var z :: us).map (Env.arg e4) = .imm 0 :: .ptr a :: .imm i :: .imm 0 :: us.map (Env.arg e4) := by
          simp only [List.map_cons, Env.arg, hez, same4.1 _ hg0, same4.1 _ hk0, h8, hki]
        obtain ⟨h25, h26⟩ := set_args (a := a) (i := i) (vs := .imm 0 :: us.map (Env.arg e4)) harr hst hσ fun v hv => by
          rcases List.mem_cons.1 hv with rfl | hv
          · rfl
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv; rw [hus y hy]; rfl
        rcases extern_let (k.arrays.elsewhere (.inr (.inr (.inl hst)))) (by rw [hargs]; exact h25) hlen h23 hb with ⟨rfl, rfl⟩ | ⟨H5, v, hx5, h20⟩
        · exact .same ⟨0, hstop, Nat.zero_le _⟩
        rw [hargs] at hx5 hpre
        have hold : cl.fields[i]? = some (cl.fields[i]'hlt) := List.getElem?_eq_getElem _
        generalize cl.fields[i]'hlt = old at hold
        obtain ⟨rfl, hd⟩ := (k.arrays.set hst h9 hone hold).1 hx5
        rcases h20 with ⟨_, h20⟩ | ⟨hon, h13⟩
        · cases h20
        obtain ⟨F8, top8, α8, L8, s8, _⟩ := goes_ok hP k.ok s6 hq7 hon
        have same5 : Same (upd e4 h' (.ptr a)) := sameU same4 (by simp)
        rcases enter s8 (by simp only [chkI]; exact h16) h13 with ⟨rfl, rfl⟩ | ⟨N, qj, F9, α9, L9, rfl, h27, h28, h29⟩
        · exact .same ⟨0, hstop, Nat.zero_le _⟩
        rw [upd_same] at h27 h29
        have hnear5 := hnear (H' := H) same5
        have hnames5 := hnames same5
        rw [h8] at hnear5 hnames5
        have below := hpre.below h26 h9 hone (List.mem_of_getElem? hold)
        have hfrom : ∀ z, From (H.set a (some (cl.put i (.imm 0)))) [old] z → From H [old] z := fun z hz => by
          induction hz with
          | root h30 => exact .root h30
          | step _ h30 h31 ih => rw [Heap.set_ne _ _ (below _ ih).1] at h30; exact .step ih h30 h31
        have hca : H5 a = some (cl.put i (.imm 0)) := by rw [drop_keeps hd rfl fun z hz => (below z (hfrom z hz)).1, Heap.set_same]
        have h30 := fillsS hP hL hW k hj hfind h28 hcd htook (ih N (by omega)) h9 hone (upd_same ..)
          (by rw [(sameU same5 (x := s.e) (by simp)).1 _ hk0]; exact hki) hold hd hca below ⟨_, hpre.inv.bound⟩ h27 hb h29 hcl hnear5 hnames5 (hgg.trans h8) (hgk.trans hki) hM
        refine h30.map id (fun _ _ h => h) fun m' h31 => ?_
        have h31 : N ≤ (K + 1) * m' + sitesB T b := h31
        simp only [id]; omega

/-! ## Lengths that are asked for before a call -/

theorem lengthOf_ok {A i l} (h : lengthOf A i = some l) : l.f ∈ A.lens.map (·.1) ∧ ∃ o, i = .vdecl l.n o (.call l.f l.args) := by
  unfold lengthOf at h
  split at h
  · split at h
    · split at h
      · rename_i h1; cases h
        simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h1
        obtain ⟨⟨k, h2, h3⟩, h1⟩ := h1
        exact ⟨List.mem_map.2 ⟨k, h2, h3⟩, _, by simp only [Length.args]; rw [← h1]⟩
      · cases h
    · cases h
  · cases h

theorem args_len (l : Length) (e : Env) : l.args.map (Env.arg e) = List.replicate l.us (.imm 0) ++ [e l.x] := by simp [Length.args, Env.arg]

/-- What `arraysOk` says of who tells a length. -/
theorem lens_args {sigs A f σ} (h : arraysOk sigs A = true) (hf : f ∈ A.lens.map (·.1)) (hs : findSig f sigs = some σ) : σ.params.getLast?.any (·.obj) = true ∧ ∀ q, q ∈ σ.params → q.held = false := by
  simp only [arraysOk, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.2 f hf
  simp only [hs, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h1
  exact h1

theorem argsOk_last : ∀ {ps : List Param} {k : Nat} {v}, ps.length = k + 1 → ps.getLast?.any (·.obj) = true → argsOk ps (List.replicate k (.imm 0) ++ [v]) = true
  | [], _, _, h, _ => by cases h
  | [q], 0, v, _, h => by
    have h : q.obj = true := by simpa using h
    simp [argsOk, h]
  | [q], k + 1, _, h, _ => by simp at h
  | q :: q2 :: ps, 0, v, h, _ => by simp at h
  | q :: q2 :: ps, k + 1, v, h, h2 => by
    have h3 := argsOk_last (ps := q2 :: ps) (k := k) (v := v) (by simpa using h) (by simpa using h2)
    rw [List.replicate_succ, List.cons_append]
    simp only [argsOk, isPtr, Bool.not_false, Bool.true_or, Bool.true_and]
    exact h3

theorem heldV_none : ∀ {ps : List Param} {vs : List V}, (∀ q, q ∈ ps → q.held = false) → heldV ps vs = []
  | [], _, _ => by simp [heldV]
  | _ :: _, [], _ => by simp [heldV]
  | p :: ps, v :: vs, h => by
    simp only [heldV, h p (List.mem_cons_self ..), Bool.and_false, Bool.false_eq_true, ite_false]
    exact heldV_none fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Who's asked for the length of an object that's there, or of a number, changes nothing, and says the same of any that's like it. -/
theorem says_of (hD : ArraysDo Q A) {f us x H' v} (hf : f ∈ A.lens.map (·.1)) (hx : ∀ a, x = .ptr a → ∃ c, H a = some c) (h : Q.extern f H (us ++ [x]) H' v) :
    H' = H ∧ Says Q f H x v ∧ isPtr v = false := by
  obtain ⟨len, other, h1, h2, h3⟩ := hD.lens hf
  cases x with
  | ptr a =>
    obtain ⟨c, hc⟩ := hx a rfl
    obtain ⟨rfl, rfl⟩ := (h2 hc).1 h
    exact ⟨rfl, ⟨fun b hb => by cases hb; exact ⟨c, hc, fun _ _ _ _ ha hc' => (h2 hc').2 ⟨rfl, by rw [h1 _ _ ha]⟩⟩, fun _ hb => by cases hb⟩, rfl⟩
  | imm n =>
    obtain ⟨rfl, rfl⟩ := h3.1 h
    exact ⟨rfl, ⟨fun _ hb => (by cases hb), fun _ hb _ _ => (by cases hb; exact h3.2 ⟨rfl, rfl⟩)⟩, rfl⟩

theorem LenIs.alike {f c c' v} (h : LenIs Q f c v) (ha : c.Alike c') : LenIs Q f c' v := fun {_ _ _ _} hb hc =>
  h ⟨hb.1.trans ha.1, hb.2.1.trans ha.2.1, hb.2.2.trans ha.2.2⟩ hc

/-- An object that nobody counts stays as it is. -/
def Stays (H H1 : Heap) : Prop := ∀ a c, H a = some c → c.count = 0 → ∃ c', H1 a = some c' ∧ c'.count = 0 ∧ c.Alike c'

theorem Uncounted.stays {x} (h : Uncounted H x) (hk : Stays H H1) : Uncounted H1 x := fun b hb => by
  obtain ⟨c, h1, h2⟩ := h b hb; obtain ⟨c', h3, h4, _⟩ := hk b c h1 h2; exact ⟨c', h3, h4⟩

theorem Says.stays {f x v} (h : Says Q f H x v) (hu : Uncounted H x) (hk : Stays H H1) : Says Q f H1 x v := by
  refine ⟨fun a ha => ?_, h.2⟩
  obtain ⟨c, h1, h2⟩ := h.1 a ha
  obtain ⟨c0, h3, h4⟩ := hu a ha
  rw [h1] at h3; cases h3
  obtain ⟨c', h5, _, h6⟩ := hk a c h1 h4
  exact ⟨c', h5, h2.alike h6⟩

/-- The old code asks for a length: it's told what the new code knows. -/
theorem len_old (hw : Elsewhere P Q) (hD0 : ArraysDo P T.arrays) {l : Length} {o is t m r} (hf : l.f ∈ T.arrays.lens.map (·.1)) (hl : (Q.sig l.f).params.length = l.us + 1)
    (ho : (Q.sig l.f).params.getLast?.any (·.obj) = true) (hh : ∀ q, q ∈ (Q.sig l.f).params → q.held = false) {v} (hv : Says Q l.f H (e0 l.x) v)
    (hr : RunC P M m (.code g H (upd e0 l.n v) is t) r) : RunC P M m (.code g H e0 (.vdecl l.n o (.call l.f l.args) :: is) t) r := by
  have h1 : Q.extern l.f H (List.replicate l.us (.imm 0) ++ [e0 l.x]) H v := by
    cases hx : e0 l.x with
    | ptr a => obtain ⟨c, hc, h1⟩ := hv.1 a hx; exact h1 ⟨rfl, rfl, rfl⟩ hc
    | imm n => exact hv.2 n hx ..
  obtain ⟨E, _, _, _, h2⟩ := hw.extern h1 0
  obtain ⟨h3, h4, h5⟩ := says_of hD0 hf (fun a ha => by obtain ⟨c, hc, _⟩ := hv.1 a ha; exact ⟨c, hc⟩) h2
  rw [h3] at h2
  have hsig := congrFun hw.sig l.f
  have h6 : RunC P M 0 (.call l.f H (l.args.map (Env.arg e0))) (.ok H v) := by
    rw [args_len]
    exact .extern (hD0.elsewhere (.inr (.inr (.inr hf)))) (by rw [← hsig]; exact argsOk_last hl ho) (by rw [← hsig, hl]; simp)
      (fun b hb => by rw [← hsig, heldV_none hh] at hb; cases hb) h2
  have h7 := RunC.goes (Onwards.call (P := P) (R := fun n f H vs r => RunC P M n (.call f H vs) r) (x := l.n) (o := o) h6 fun h => by rw [h5] at h; cases h) hr
  rwa [Nat.zero_add] at h7

theorem skip_cases {A} {σ σ' : Aside} {i} (h : σ.skip A i = some σ') :
    (∃ x, i = .dec x 1 ∧ x ∈ σ.kept ∧ σ' = { σ with kept := σ.kept.filter (· ≠ x), ahead := σ.ahead.filter (·.x ≠ x), gone := x :: ((σ.ahead.filter (·.x = x)).map (·.n) ++ σ.gone) }) ∨
      ∃ l o, i = .vdecl l.n o (.call l.f l.args) ∧ l ∈ σ.ahead ∧ σ' = { σ with ahead := σ.ahead.filter (· ≠ l) } := by
  have other : (match lengthOf A i with | some l => if l ∈ σ.ahead then some { σ with ahead := σ.ahead.filter (· ≠ l) } else none | none => none) = some σ' →
      ∃ l o, i = .vdecl l.n o (.call l.f l.args) ∧ l ∈ σ.ahead ∧ σ' = { σ with ahead := σ.ahead.filter (· ≠ l) } := fun h => by
    split at h
    · rename_i l hl
      split at h
      · rename_i h1; cases h
        obtain ⟨_, o, h2⟩ := lengthOf_ok hl
        exact ⟨l, o, h2, h1, rfl⟩
      · cases h
    · cases h
  cases i with
  | dec x n =>
    simp only [Aside.skip] at h
    split at h
    · rename_i h1; obtain ⟨rfl, h1⟩ := h1; cases h; exact .inl ⟨x, rfl, h1, rfl⟩
    · cases h
  | _ => simp only [Aside.skip] at h; exact .inr (other h)

theorem mem_off {σ : Aside} {y} : y ∈ σ.off ↔ (∃ l, l ∈ σ.early ∧ l.n = y) ∨ y ∈ σ.kept ∨ (∃ l, l ∈ σ.ahead ∧ l.n = y) ∨ y ∈ σ.gone := by
  simp only [Aside.off, List.mem_append, List.mem_map]

theorem not_mem_off {xs : List Nat} {y} (h : xs.contains y = false) : y ∉ xs := fun h1 => by rw [List.contains_iff_mem.2 h1] at h; cases h
theorem off_not_mem {xs : List Nat} {y} (h : y ∉ xs) : xs.contains y = false := by
  cases h1 : xs.contains y with
  | false => rfl
  | true => exact absurd (List.contains_iff_mem.1 h1) h

/-- **What only the old code has**, it does for nothing: it asks for lengths that the new code knows, and lets go of what nobody counts. -/
theorem skips_run (hw : Elsewhere P Q) (hD0 : ArraysDo P T.arrays) {t} : ∀ {is : List Instr} {σ : Aside} {now e0}, σ.Is Q T ρ H e e0 → Near (σ.off ++ T.flags) now H e e0 → NewNames T ρ e e0 →
    cleanI T.flags now is t = true → ∃ e1 now1, (skips T.arrays σ is).1.Is Q T ρ H e e1 ∧ Near ((skips T.arrays σ is).1.off ++ T.flags) now1 H e e1 ∧ NewNames T ρ e e1 ∧
      cleanI T.flags now1 (skips T.arrays σ is).2 t = true ∧ ∀ {M m r}, RunC P M m (.code g H e1 (skips T.arrays σ is).2 t) r → RunC P M m (.code g H e0 is t) r
  | [], σ, now, e0, hσ, hn, hnm, hc => ⟨e0, now, hσ, hn, hnm, hc, fun h => h⟩
  | i :: is, σ, now, e0, hσ, hn, hnm, hc => by
    unfold skips
    split
    · rename_i σ' hs
      simp only [cleanI, Bool.and_eq_true] at hc
      rcases skip_cases hs with ⟨x, rfl, hx, rfl⟩ | ⟨l, o, rfl, hl, rfl⟩
      · obtain ⟨hu, _⟩ := hσ.kept x hx
        have hoff : ∀ y, y ∈ σ.off → y ∈ ({ σ with kept := σ.kept.filter (· ≠ x), ahead := σ.ahead.filter (·.x ≠ x), gone := x :: ((σ.ahead.filter (·.x = x)).map (·.n) ++ σ.gone) } : Aside).off := fun y hy => by
          rw [mem_off] at hy ⊢
          rcases hy with h | h | h | h
          · exact .inl h
          · by_cases e1 : y = x
            · subst e1; exact .inr (.inr (.inr (List.mem_cons_self ..)))
            · exact .inr (.inl (List.mem_filter.2 ⟨h, by simpa using e1⟩))
          · obtain ⟨l, h5, h6⟩ := h
            by_cases e1 : l.x = x
            · exact .inr (.inr (.inr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨l, List.mem_filter.2 ⟨h5, by simpa using e1⟩, h6⟩)))))
            · exact .inr (.inr (.inl ⟨l, List.mem_filter.2 ⟨h5, by simpa using e1⟩, h6⟩))
          · exact .inr (.inr (.inr (List.mem_cons_of_mem _ (List.mem_append_right _ h))))
        have h5 : Aside.Is Q T ρ { σ with kept := σ.kept.filter (· ≠ x), ahead := σ.ahead.filter (·.x ≠ x), gone := x :: ((σ.ahead.filter (·.x = x)).map (·.n) ++ σ.gone) } H e e0 := by
          refine { early := hσ.early, kept := fun y hy => ?_, ahead := fun l hl => ?_, lens := fun l hl => ?_ }
          · obtain ⟨h6, h9⟩ := hσ.kept y (List.mem_filter.1 hy).1
            exact ⟨h6, fun l hl => h9 l (List.mem_filter.1 hl).1⟩
          · obtain ⟨h6, h7⟩ := List.mem_filter.1 hl
            exact List.mem_filter.2 ⟨hσ.ahead l h6, h7⟩
          · have h6 := hσ.lens l (by
              rcases List.mem_append.1 hl with h | h
              · exact List.mem_append_left _ h
              · exact List.mem_append_right _ (List.mem_filter.1 h).1)
            exact ⟨h6.1, h6.2.1, fun h7 => h6.2.2.1 (List.mem_filter.1 h7).1, h6.2.2.2⟩
        obtain ⟨e1, now1, h6, h7, h8, h9, h10⟩ := skips_run hw hD0 h5 (now := none)
          ⟨fun y hy => hn.rest y (not_off (off_not_mem fun h => not_mem_off (of_off hy).1 (hoff y h)) (of_off hy).2), fun _ h => by cases h⟩ hnm hc.2
        refine ⟨e1, now1, h6, h7, h8, h9, fun {M m r} h11 => ?_⟩
        have h12 := RunC.goes (M := M) (m := 0) (Onwards.dec (P := P) (x := x) (n := 1) (e := e0) (H' := H) (by
          simp only [List.replicate_one]; exact (drop_nobodys hu).2 rfl)) (h10 h11)
        rwa [Nat.zero_add] at h12
      · obtain ⟨hu, h4⟩ := hσ.kept l.x (hσ.ahead l hl)
        obtain ⟨hf, hap, hnk, hnx, hlen, hobj, hheld⟩ := hσ.lens l (List.mem_append_right _ hl)
        have h4 := h4 l hl rfl
        have h5 : Aside.Is Q T ρ { σ with ahead := σ.ahead.filter (· ≠ l) } H e (upd e0 l.n (e l.n)) := by
          refine { early := hσ.early, kept := fun y hy => ?_, ahead := fun k hk => hσ.ahead k (List.mem_filter.1 hk).1, lens := fun k hk => hσ.lens k ?_ }
          · obtain ⟨h6, h9⟩ := hσ.kept y hy
            have hyn : y ≠ l.n := fun e1 => by subst e1; exact hnk hy
            rw [upd_ne _ _ hyn]
            exact ⟨h6, fun k hk => h9 k (List.mem_filter.1 hk).1⟩
          · rcases List.mem_append.1 hk with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (List.mem_filter.1 h).1
        have h6 : Near (({ σ with ahead := σ.ahead.filter (· ≠ l) } : Aside).off ++ T.flags) (some l.n) H e (upd e0 l.n (e l.n)) := by
          refine ⟨fun y hy => ?_, fun y hy => ?_⟩
          · by_cases e1 : y = l.n
            · subst e1; rw [upd_same]
            · rw [upd_ne _ _ e1]
              refine hn.rest y (not_off (off_not_mem fun h => not_mem_off (of_off hy).1 ?_) (of_off hy).2)
              rw [mem_off] at h ⊢
              rcases h with h | h | ⟨k, h, h7⟩ | h
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr (.inl ⟨k, List.mem_filter.2 ⟨h, by simpa using fun e2 : k = l => e1 (by rw [← h7, e2])⟩, h7⟩))
              · exact .inr (.inr (.inr h))
          · cases hy; exact .inl (upd_same ..)
        have h7 : NewNames T ρ e (upd e0 l.n (e l.n)) := fun j' hj' s' hs' => by
          rw [upd_ne _ _ (Ne.symm (apartFrom_ok hap (List.mem_singleton.2 rfl) hj' hs').1)]; exact hnm j' hj' s' hs'
        obtain ⟨e1, now1, h8, h9, h10, h11, h12⟩ := skips_run hw hD0 h5 h6 h7 hc.2
        exact ⟨e1, now1, h8, h9, h10, h11, fun h13 => len_old hw hD0 hf hlen hobj hheld h4 (h12 h13)⟩
    · exact ⟨e0, now, hσ, hn, hnm, hc, fun h => h⟩

/-- The two codes' instructions are alike, and have nothing to do with what's apart. -/
structure Pair (T : Marks) (ρ : List Nat) (σ : Aside) (i' i : Instr) : Prop where
  eq : eqN T ρ i' i = true
  names : apartFrom T ρ i'.binds.toList = true
  vars : ∀ x, x ∈ i.vars → σ.off.contains x = false
  binds : ∀ x, i'.binds = some x → σ.off.contains x = false

/-- What's given to a function that takes such a thing is given to a function. -/
theorem wants_gives {A : Arrays} {l i} (h : A.wants l i = true) : gives l.x i = true := by
  unfold Arrays.wants at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.contains_iff_mem.2 (List.mem_of_find?_eq_some h.1)
  · cases h

theorem pair_cases {σ σ' : Aside} {i' is is0} (h : pair T ρ σ i' is = some (σ', is0)) :
    (σ.early = [] ∧ σ' = σ ∧ ∃ i0, is = i0 :: is0 ∧ Pair T ρ σ i' i0) ∨
      ∃ l ls c, σ.early = l :: ls ∧ is = .inc l.x 1 :: c :: is0 ∧ Pair T ρ σ i' c ∧ T.arrays.wants l c = true ∧ i'.binds ≠ some l.x ∧ (σ.off.contains l.x = false ∧ apartFrom T ρ [l.x] = true) ∧
        (∀ k, k ∈ σ.early → k.x = l.x) ∧ σ' = { early := [], kept := l.x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone } := by
  have same : ∀ {i0}, ((eqN T ρ i' i0 = true ∧ apartFrom T ρ i'.binds.toList = true) ∧ ∀ x, x ∈ i0.vars ++ i'.binds.toList → σ.off.contains x = false) → Pair T ρ σ i' i0 := fun h => by
    exact ⟨h.1.1, h.1.2, fun x hx => h.2 x (List.mem_append_left _ hx), fun x hx => h.2 x (List.mem_append_right _ (by rw [hx]; exact List.mem_singleton.2 rfl))⟩
  unfold pair at h
  split at h
  · cases h
  · rename_i i is
    simp only at h
    split at h
    · rename_i he
      split at h
      · rename_i h1; cases h
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h1
        exact .inl ⟨he, rfl, _, rfl, same h1⟩
      · cases h
    · rename_i l ls x n c is he
      split at h
      · rename_i h1; cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h1
        obtain ⟨h1, ⟨⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩, h6⟩, h5⟩ := h1
        refine .inr ⟨l, ls, c, he, rfl, same h1, (h5 l (by rw [he]; exact List.mem_cons_self ..)).2, fun e1 => ?_, ⟨h4, h6⟩, fun k hk => (h5 k hk).1, rfl⟩
        rw [e1] at h3; simp at h3
      · cases h
    · cases h

theorem Adv.stays {F1 E} (h : Adv W H F H1 F1) : Stays H (H1.and E) := fun a c hc h0 => by
  obtain ⟨_, c', h1, h2, h3, h4, h5⟩ := h.keep a ⟨a, .inr ⟨c, hc, h0⟩, .refl _⟩ c hc
  exact ⟨c', Heap.and_some h1, h4.2 h0, h2, by rw [h3], h5⟩

/-- What's so stays so behind an instruction that has nothing to do with it. -/
theorem Aside.Is.step {σ : Aside} {i' : Instr} {e2} (h : σ.Is Q T ρ H e e0) (hearly : σ.early = []) (hk : Stays H H1)
    (h1 : ∀ y, i'.binds ≠ some y → e1 y = e y) (h2 : ∀ y, i'.binds ≠ some y → e2 y = e0 y) (hoff : ∀ x, i'.binds = some x → σ.off.contains x = false) : σ.Is Q T ρ H1 e1 e2 := by
  have hne : ∀ y, y ∈ σ.off → i'.binds ≠ some y := fun y hy e3 => not_mem_off (hoff y e3) hy
  refine { early := fun l hl => (by rw [hearly] at hl; cases hl), kept := fun x hx => ?_, ahead := h.ahead, lens := h.lens }
  obtain ⟨h5, h6⟩ := h.kept x hx
  rw [h2 x (hne x (mem_off.2 (.inr (.inl hx))))]
  exact ⟨h5.stays hk, fun l hl hlx => by rw [h1 l.n (hne _ (mem_off.2 (.inr (.inr (.inl ⟨l, hl, rfl⟩)))))]; exact (h6 l hl hlx).stays h5 hk⟩

/-- And behind the call that a length was asked for early for: in the old code's variable is `w`, which nobody counts, and as long. -/
theorem Aside.Is.call {σ : Aside} {i' : Instr} {e2 : Env} {l : Length} (h : σ.Is Q T ρ H e e0) (hall : ∀ k, k ∈ σ.early → k.x = l.x) (hlx : σ.off.contains l.x = false) (hk : Stays H H1)
    (h1 : ∀ y, i'.binds ≠ some y → e1 y = e y) (h2 : ∀ y, i'.binds ≠ some y → y ≠ l.x → e2 y = e0 y) (hoff : ∀ x, i'.binds = some x → σ.off.contains x = false)
    (hu : Uncounted H1 (e2 l.x)) (hw : ∀ k, k ∈ σ.early → Says Q k.f H1 (e2 l.x) (e k.n)) :
    Aside.Is Q T ρ { early := [], kept := l.x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone } H1 e1 e2 := by
  have hne : ∀ y, y ∈ σ.off → i'.binds ≠ some y := fun y hy e3 => not_mem_off (hoff y e3) hy
  have hnk : ∀ x, x ∈ σ.kept → x ≠ l.x := fun x hx e3 => not_mem_off hlx (mem_off.2 (.inr (.inl (e3 ▸ hx))))
  refine { early := fun l hl => (by cases hl), kept := fun x hx1 => ?_, ahead := fun k hk1 => ?_, lens := fun k hk1 => ?_ }
  · rcases List.mem_cons.1 hx1 with rfl | hx1
    · refine ⟨hu, fun k hk1 hkx => ?_⟩
      rcases List.mem_append.1 hk1 with hk1 | hk1
      · rw [h1 k.n (hne _ (mem_off.2 (.inl ⟨k, hk1, rfl⟩)))]; exact hw k hk1
      · exact absurd hkx (hnk _ (h.ahead k hk1))
    · obtain ⟨h5, h6⟩ := h.kept x hx1
      rw [h2 x (hne x (mem_off.2 (.inr (.inl hx1)))) (hnk x hx1)]
      refine ⟨h5.stays hk, fun k hk1 hkx => ?_⟩
      rcases List.mem_append.1 hk1 with hk1 | hk1
      · exact absurd ((hkx.symm.trans (hall k hk1))) (hnk x hx1)
      · rw [h1 k.n (hne _ (mem_off.2 (.inr (.inr (.inl ⟨k, hk1, rfl⟩)))))]; exact (h6 k hk1 hkx).stays h5 hk
  · rcases List.mem_append.1 hk1 with hk1 | hk1
    · rw [hall k hk1]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (h.ahead k hk1)
  · have hk1 : k ∈ σ.early ++ σ.ahead := by simpa using hk1
    obtain ⟨h3, h4, h5, h6, h7⟩ := h.lens k hk1
    refine ⟨h3, h4, fun h8 => ?_, h6, h7⟩
    rcases List.mem_cons.1 h8 with h8 | h8
    · refine not_mem_off hlx (h8 ▸ mem_off.2 ?_)
      rcases List.mem_append.1 hk1 with hk1 | hk1
      · exact .inl ⟨k, hk1, rfl⟩
      · exact .inr (.inr (.inl ⟨k, hk1, rfl⟩))
    · exact h5 h8

/-- What the check says of an instruction that isn't a place of the first two kinds: the new code asks for a length early; or the old one has the same instruction, but for names; or it counts
what the call is given, and has the same call. -/
theorem tookI_cons {σ : Aside} {is' t' is t} (h : tookI T ρ σ (ins :: is') t' is t = true) (hno : ∀ j ps b, ins = .jdecl j ps b → lookup j T.fields = none ∧ lookup j T.slots = none) :
    sitesI T (ins :: is') t' = sitesI T is' t' ∧ (∀ b, b ∈ blocksI is' ++ blocksT t' → b ∈ blocksI (ins :: is') ++ blocksT t') ∧
      ((∃ l, lengthOf T.arrays ins = some l ∧ countsNext l.x is = true ∧ (∀ k, k ∈ σ.early → k.x = l.x) ∧ σ.off.contains l.x = false ∧ σ.off.contains l.n = false ∧ l.n ≠ l.x ∧
          apartFrom T ρ [l.n] = true ∧ tookI T ρ { σ with early := l :: σ.early } is' t' is t = true) ∨
        (σ.early = [] ∧ ∃ i0 is0, is = i0 :: is0 ∧ (Pair T ρ σ ins i0 ∨ ∃ j ps b b0, ins = .jdecl j ps b ∧ i0 = .jdecl j ps b0) ∧ apartFrom T ρ ins.binds.toList = true ∧
          (∀ x, ins.binds = some x → σ.off.contains x = false) ∧ tookB T ρ σ (.mk is' t') (.mk is0 t) = true) ∨
        ∃ l c is0, l ∈ σ.early ∧ is = .inc l.x 1 :: c :: is0 ∧ Pair T ρ σ ins c ∧ T.arrays.wants l c = true ∧ ins.binds ≠ some l.x ∧ (σ.off.contains l.x = false ∧ apartFrom T ρ [l.x] = true) ∧ (∀ k, k ∈ σ.early → k.x = l.x) ∧
          tookB T ρ { early := [], kept := l.x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone } (.mk is' t') (.mk is0 t) = true ∧
          pair T ρ σ ins (.inc l.x 1 :: c :: is0) = some ({ early := [], kept := l.x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone }, is0)) := by
  have paired : ∀ {σ' is0}, pair T ρ σ ins is = some (σ', is0) → tookI T ρ (skips T.arrays σ' is0).1 is' t' (skips T.arrays σ' is0).2 t = true →
      (σ.early = [] ∧ ∃ i0 is0, is = i0 :: is0 ∧ (Pair T ρ σ ins i0 ∨ ∃ j ps b b0, ins = .jdecl j ps b ∧ i0 = .jdecl j ps b0) ∧ apartFrom T ρ ins.binds.toList = true ∧
          (∀ x, ins.binds = some x → σ.off.contains x = false) ∧ tookB T ρ σ (.mk is' t') (.mk is0 t) = true) ∨
        ∃ l c is0, l ∈ σ.early ∧ is = .inc l.x 1 :: c :: is0 ∧ Pair T ρ σ ins c ∧ T.arrays.wants l c = true ∧ ins.binds ≠ some l.x ∧ (σ.off.contains l.x = false ∧ apartFrom T ρ [l.x] = true) ∧ (∀ k, k ∈ σ.early → k.x = l.x) ∧
          tookB T ρ { early := [], kept := l.x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone } (.mk is' t') (.mk is0 t) = true ∧
          pair T ρ σ ins (.inc l.x 1 :: c :: is0) = some ({ early := [], kept := l.x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone }, is0) := fun {σ' is0} h1 h2 => by
    rcases pair_cases h1 with ⟨h3, rfl, i, rfl, h4⟩ | ⟨l, ls, c, h3, rfl, h4, h5, h6, h7, h8, rfl⟩
    · exact .inl ⟨h3, i, is0, rfl, .inl h4, h4.names, h4.binds, by simpa only [tookB] using h2⟩
    · exact .inr ⟨l, c, is0, by rw [h3]; exact List.mem_cons_self .., rfl, h4, h5, h6, h7, h8, by simpa only [tookB] using h2, h1⟩
  cases ins with
  | jdecl j ps b =>
    obtain ⟨hj, hj'⟩ := hno j ps b rfl
    unfold tookI at h
    simp only [hj, hj'] at h
    split at h
    · rename_i j0 ps0 b0 is0
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, _, h3⟩, _⟩, h2⟩ := h
      exact ⟨by simp [sitesI, hj, hj'], fun b' hb => by simp only [blocksI, List.mem_append, List.mem_cons] at hb ⊢; exact hb.imp_left .inr,
        .inr (.inl ⟨h3, _, is0, rfl, .inr ⟨j, ps, b, b0, rfl, rfl⟩, rfl, fun x hx => (by cases hx), by simpa only [tookB] using h2⟩)⟩
    · cases h
  | _ =>
    refine ⟨by simp [sitesI], fun b' hb => by simpa [blocksI] using hb, ?_⟩
    unfold tookI at h
    split at h
    · rename_i l hl
      split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true', List.all_eq_true] at h
        obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩, h7⟩ := h
        exact .inl ⟨l, hl, h1, h2, h3, h4, h5, h6, h7⟩
      · split at h
        · rename_i h1; exact .inr (paired h1 h)
        · cases h
    · split at h
      · rename_i h1; exact .inr (paired h1 h)
      · cases h

theorem run_args {f vs m H1 v} (h : Run Q m (.call f H vs) (.ok H1 v)) : argsOk (Q.sig f).params vs = true := by
  cases h with
  | fn h1 h2 h3 => exact h3
  | extern _ h2 => exact h2

/-- Who counts an object changes nothing of what one gets to. -/
theorem from_counted {H : Heap} {a c vs n} (hc : H a = some c) {z} (h : From (H.set a (some { c with count := n })) vs z) : From H vs z := by
  induction h with
  | root h1 => exact .root h1
  | @step x y d _ h1 h2 ih =>
    by_cases e1 : x = a
    · subst e1; rw [Heap.set_same] at h1; cases h1; exact .step ih hc h2
    · rw [Heap.set_ne _ _ e1] at h1; exact .step ih h1 h2

theorem clean_off {σ : Aside} {i' i : Instr} {now} (h : Pair T ρ σ i' i) (hc : ((i.vars.all fun y => !T.flags.contains y) || (now.isSome && frees i == now)) = true) :
    ((i.vars.all fun y => !(σ.off ++ T.flags).contains y) || (now.isSome && frees i == now)) = true := by
  rcases Bool.or_eq_true_iff.1 hc with h1 | h1
  · refine Bool.or_eq_true_iff.2 (.inl (List.all_eq_true.2 fun y hy => ?_))
    rw [not_off (h.vars y hy) (by simpa using List.all_eq_true.1 h1 y hy)]; rfl
  · exact Bool.or_eq_true_iff.2 (.inr h1)

/-- What's left of the code, with what only the old one still does before it. -/
theorem rest_run (hw : Elsewhere P Q) (k : Taken P Q K g g' cert T Z) {is' t'} (ih : CodeWith P Q K g g' cert T m is' t') {σ : Aside} {is t now}
    (hr : Run Q m (.code g' H e is' t') r) (hb : r ≠ .bad) (h : Sat Q H F top W [] α e p) (hq : chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p is' t' = .ok ())
    (ht : tookB T ρ σ (.mk is' t') (.mk is t) = true) (hsp : spotsI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ T.fields p is' t' = true)
    (hc : cleanI T.flags now is t = true) (hn : Near (σ.off ++ T.flags) now H e e0) (hnm : NewNames T ρ e e0) (hσ : σ.Is Q T ρ H e e0)
    (hbl : ∀ b, b ∈ blocksI is' ++ blocksT t' → b ∈ blocksB g'.body) : With P (TakenAt P Q K) K (sitesI T is' t') m (.code g H e0 is t) r := by
  obtain ⟨e1, now1, h1, h2, h3, h4, h5⟩ := skips_run hw k.arrays0 (g := g) hσ hn hnm hc
  exact (ih hr hb h hq (by simpa only [tookB] using ht) hsp h4 h2 h3 h1 hbl).map id (fun _ _ h => h5 h) fun _ h => h

/-- Both codes give such a call the same. -/
theorem wants_call {σ : Aside} {i' i : Instr} {l now} (hp : Pair T ρ σ i' i) (hw : T.arrays.wants l i = true)
    (hcl : ((i.vars.all fun y => !(σ.off ++ T.flags).contains y) || (now.isSome && frees i == now)) = true) (hn : Near (σ.off ++ T.flags) now H e e0) (hnm : NewNames T ρ e e0) :
    ∃ z o f ys ys0, i' = .vdecl z o (.call f ys) ∧ i = .vdecl z o (.call f ys0) ∧ ys0.map e0.arg = ys.map e.arg := by
  have hgives := wants_gives hw
  rcases eqN_ok hp.eq with rfl | ⟨z, o, f1, ys, ys0, rfl, rfl, h2⟩
  · unfold gives at hgives
    split at hgives
    · exact ⟨_, _, _, _, _, rfl, rfl, args_congr (clean_let hcl hn)⟩
    · cases hgives
  · exact ⟨z, o, f1, ys, ys0, rfl, rfl, args_names hnm h2 (clean_let hcl hn)⟩

/-- **The call.** The new code gives what `x` holds away; the old one counts it first, and has a copy of it from the call on. -/
theorem kept_ok (hP : ProgOk Q) (hW : Wide Q.toWorld) (hw : Elsewhere P Q) {f} (hf : P.fns f = some g) (hf' : Q.fns f = some g') (k : Taken P Q K g g' cert T Z)
    {is' t' l c is0 t now} {σ : Aside} (hcalls : ∀ k, k ≤ m → CallWith P Q K k) (ih : ∀ m2, m2 ≤ m → CodeWith P Q K g g' cert T m2 is' t')
    (hr : Run Q m (.code g' H e (ins :: is') t') r) (hb : r ≠ .bad) (h : Sat Q H F top W [] α e p) (h1 : step g'.callees findSig p ins = .ok q)
    (hq : chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ q is' t' = .ok ())
    (hsp : spotsI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ T.fields q is' t' = true)
    (hl : l ∈ σ.early) (hpair : Pair T ρ σ ins c) (hwants : T.arrays.wants l c = true) (hbx : ins.binds ≠ some l.x) (hox : σ.off.contains l.x = false) (hxn : apartFrom T ρ [l.x] = true)
    (hall : ∀ k, k ∈ σ.early → k.x = l.x)
    (ht : tookB T ρ { early := [], kept := l.x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone } (.mk is' t') (.mk is0 t) = true)
    (hp : pair T ρ σ ins (.inc l.x 1 :: c :: is0) = some ({ early := [], kept := l.x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone }, is0))
    (hc : cleanI T.flags now (.inc l.x 1 :: c :: is0) t = true) (hn : Near (σ.off ++ T.flags) now H e e0) (hnm : NewNames T ρ e e0) (hσ : σ.Is Q T ρ H e e0)
    (hbl : ∀ b, b ∈ blocksI is' ++ blocksT t' → b ∈ blocksB g'.body) :
    With P (TakenAt P Q K) K (sitesI T is' t') m (.code g H e0 (.inc l.x 1 :: c :: is0) t) r := by
  have hgives := wants_gives hwants
  obtain ⟨hfx, hc⟩ := clean_inc hc
  have hx0 : e0 l.x = e l.x := hn.rest _ (not_off hox hfx)
  have hc0 := hc
  simp only [cleanI, Bool.and_eq_true] at hc
  have hn0 := hn.none H
  have hcl := clean_off hpair hc.1
  obtain ⟨z, o, f1, ys, ys0, rfl, rfl, hargs⟩ := wants_call hpair hwants hcl hn0 hnm
  have hM : (TakenAt P Q K).kept g l.x (.vdecl z o (.call f1 ys0)) is0 t H e0 :=
    ⟨f, g', cert, T, Z, ρ, σ, _, _, is', t', e, F, top, W, α, p, q, hf, hf', k, ⟨hp, ht, hc0⟩, ⟨hn0, hnm, hσ⟩, h, h1, hq⟩
  -- it's one of the call's arguments, so all one gets to from it is there
  have hmem : e l.x ∈ ys.map e.arg := by
    rw [← hargs]; simp only [gives] at hgives
    exact List.mem_map.2 ⟨.var l.x, List.contains_iff_mem.1 hgives, hx0⟩
  -- either nobody counts it, and the old code's count does nothing, or it's counted
  have hcase : (Uncounted H (e l.x) ∧ ∀ {R}, Onwards P R 0 H e0 (.inc l.x 1) H e0) ∨ ∃ a d, e l.x = .ptr a ∧ H a = some d ∧ d.count ≠ 0 := by
    cases hx : e l.x with
    | imm n => exact .inl ⟨fun b hb => (by cases hb), .incImm (hx0.trans hx)⟩
    | ptr a =>
      obtain ⟨d, hd, _⟩ := (hσ.early l hl).1 a hx
      by_cases h0 : d.count = 0
      · exact .inl ⟨fun b hb => (by cases hb; exact ⟨d, hd, h0⟩), .incPers (hx0.trans hx) hd h0⟩
      · exact .inr ⟨a, d, rfl, hd, h0⟩
  obtain ⟨F1, W1, hlen, hpre, _⟩ := chk_call (fun f σ hσ => k.ok.callees f σ (findSig_mem (f := f) (σ := σ) hσ)) h h1
  -- the heap once it's counted
  have hone : ∀ {a d n}, H a = some d → d.count = n + 1 → (H.set a (some { d with count := d.count + 1 })).set a (some { ({ d with count := d.count + 1 } : Cell) with count := n + 1 }) = H := fun {a d n} hd hn1 => by
    rw [Heap.set_set, show ({ ({ d with count := d.count + 1 } : Cell) with count := n + 1 } : Cell) = d by cases d; simp_all]
    exact Heap.set_self hd
  rcases run_first hr hb with ⟨m1, m2, H1, e1, h2, h3, h4⟩ | h2
  case inr =>
    obtain ⟨m', h3, h4⟩ := halts_old hw k.ok h h1 hcalls h2
    have h3 := h3.names hpair.eq hcl hn0 hnm
    refine .same ⟨m', ?_, by omega⟩
    rcases hcase with ⟨_, hinc⟩ | ⟨a, d, hx, hd, h0⟩
    · have h5 := RunC.goes hinc (RunC.halts (g := g) (is := is0) (t := t) h3)
      rwa [Nat.zero_add] at h5
    · obtain ⟨n, hn1⟩ : ∃ n, d.count = n + 1 := ⟨d.count - 1, by omega⟩
      have h5 := RunC.goes (Onwards.inc (P := P) (n := 1) (hx0.trans hx) hd h0)
        (RunC.keptHalts (k := n) (by rw [hone hd hn1]; exact hM) (hx0.trans hx) (Heap.set_same ..) (by show d.count + 1 = n + 2; omega) (by rw [hone hd hn1]; exact h3))
      rwa [Nat.zero_add] at h5
  obtain ⟨F2, top1, α1, L, s1, hadv⟩ := goes_ok hP k.ok h h1 h3
  refine .after fun C => ?_
  obtain ⟨_, B, hB⟩ := more hW h4 hb ⟨top1, s1.inv.bound⟩
  obtain ⟨E1, m1', h5, h6, h7, h8, h9⟩ := goes_old hw k.ok h h1 (fun k hk => hcalls k (by omega)) h3 (max C (max top1 B))
  obtain ⟨e2, h10, h11⟩ := h8.names hpair.eq hcl hn0 hnm
  have hnm1 := hnm.step h8 h10 (eqN_binds hpair.eq) hpair.names
  have hsub : ∀ {y}, (Aside.off { early := [], kept := l.x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone }).contains y = false → σ.off.contains y = false ∧ y ≠ l.x := fun {y} hy =>
    ⟨off_not_mem fun h12 => not_mem_off hy (by
      rw [mem_off] at h12 ⊢
      rcases h12 with ⟨k, h13, h14⟩ | h12 | ⟨k, h13, h14⟩ | h12
      · exact .inr (.inr (.inl ⟨k, List.mem_append_left _ h13, h14⟩))
      · exact .inr (.inl (List.mem_cons_of_mem _ h12))
      · exact .inr (.inr (.inl ⟨k, List.mem_append_right _ h13, h14⟩))
      · exact .inr (.inr (.inr h12))),
    fun e3 => not_mem_off hy (mem_off.2 (.inr (.inl (e3 ▸ List.mem_cons_self ..))))⟩
  -- the rest, with `E` more objects, and `w` in the old code's variable
  have go : ∀ {E : Heap} {w : V}, Above (max C (max top1 B)) E → Static E → Bounded E → Uncounted (H1.and E) w → (∀ k, k ∈ σ.early → Says Q k.f (H1.and E) w (e k.n)) →
      With P (TakenAt P Q K) K (sitesI T is' t') m2 (.code g (H1.and E) (upd e2 l.x w) is0 t) (r.and E) := by
    intro E w hE1 hE2 hE3 hu hlen
    obtain ⟨top2, s2⟩ := s1.more hE2 hE3 fun a c hc => hE1 a (by have := s1.inv.lt hc; omega)
    refine rest_run hw k (ih m2 (by omega)) (hB E (hE1.mono (by omega))) (Out.and_bad hb) s2 hq ht hsp hc.2 ⟨fun y hy => ?_, fun y hy => ?_⟩ (fun j' hj' s' hs' => ?_) ?_ hbl
    · obtain ⟨h12, h13⟩ := hsub (of_off hy).1
      rw [upd_ne _ _ h13]; exact (h11 (H1.and E)).rest y (not_off h12 (of_off hy).2)
    · have h13 : y ≠ l.x := fun e3 => hbx (by rw [← e3]; exact hy)
      rw [upd_ne _ _ h13]; exact (h11 (H1.and E)).now y hy
    · rw [upd_ne _ _ (Ne.symm (apartFrom_ok hxn (List.mem_singleton.2 rfl) hj' hs').1)]; exact hnm1 j' hj' s' hs'
    · refine hσ.call hall hox hadv.stays (fun y hy => h8.other hy) (fun y hy hyx => ?_) hpair.binds (by rw [upd_same]; exact hu) (by rw [upd_same]; exact hlen)
      rw [upd_ne _ _ hyx]; exact h10.other fun e3 => hy (by rw [← eqN_binds hpair.eq]; exact e3)
  rcases hcase with ⟨hu, hinc⟩ | ⟨a, d, hx, hd, h0⟩
  · -- nobody counts it: it's the same
    have h15 := go h5 h6 h7 (hu.stays hadv.stays) fun k hk => by rw [← hall k hk] at hu ⊢; exact (hσ.early k hk).stays hu hadv.stays
    have h16 : upd e2 l.x (e l.x) = e2 := by
      funext y; by_cases e3 : y = l.x
      · subst e3; rw [upd_same, h10.other fun e4 => hbx (by rw [← eqN_binds hpair.eq]; exact e4)]; exact hx0.symm
      · exact upd_ne _ _ e3
    rw [h16] at h15
    refine ⟨E1, h5.mono (by omega), h6, h7, h15.map (m1' + ·) (fun m' r' h17 => ?_) fun m' h => by rw [Nat.mul_add]; omega⟩
    have h18 := RunC.goes hinc (RunC.goes h10 h17)
    rwa [Nat.zero_add] at h18
  · -- the old code goes on with a copy
    obtain ⟨n, hn1⟩ : ∃ n, d.count = n + 1 := ⟨d.count - 1, by omega⟩
    let H2 := H.set a (some { d with count := d.count + 1 })
    have ha2 : H2 a = some { d with count := d.count + 1 } := Heap.set_same ..
    obtain ⟨t1, ht1⟩ := h7
    let M := max (max C (max top1 B)) (max top t1)
    have hHM : ∀ b, M ≤ b → H b = none := fun b hb => h.inv.bound b (by omega)
    have hH2 : ∀ b, M ≤ b → H2 b = none := fun b hb => by
      have h12 := hHM b hb
      have h13 : b ≠ a := fun e3 => by rw [e3, hd] at h12; cases h12
      exact (Heap.set_ne H _ h13).trans h12
    have hH1 : ∀ b, M ≤ b → (H1.and E1) b = none := fun b hb => by rw [Heap.and_none (s1.inv.bound b (by omega))]; exact ht1 b (by omega)
    have hok : argsOk (Q.sig f1).params (ys.map e.arg) = true := by
      cases h3 with
      | call h14 _ => exact run_args h14
      | bind h14 => cases h14
    have there : ∀ z, From H2 [.ptr a] z → ∃ c, H2 z = some c := fun z hz => by
      have h12 := from_counted hd hz
      have h13 : From H (ys.map e.arg) z := by
        clear hz
        induction h12 with
        | root h13 => cases List.mem_singleton.1 h13; exact .root (hx ▸ hmem)
        | step _ h13 h14 ih => exact .step ih h13 h14
      obtain ⟨c, hc⟩ := hpre.closed hlen hok h13
      by_cases e3 : z = a
      · subst e3; exact ⟨_, ha2⟩
      · exact ⟨c, (Heap.set_ne H _ e3).trans hc⟩
    have hE2 : Above M (copy H2 a M) := copy_above
    have far : ∀ {X : Heap}, (∀ b, M ≤ b → X b = none) → ∀ z z', X z = some z' → copy H2 a M z = none := fun hX z z' hz => hE2 z (by
      rcases Nat.lt_or_ge z M with h3 | h3
      · exact h3
      · rw [hX z h3] at hz; cases hz)
    have hcp : copy H2 a M (a + M) = some ⟨0, d.tag, d.fields.map (shift M), d.nums⟩ := copy_at (c := { d with count := d.count + 1 }) (.root (List.mem_singleton.2 rfl)) ha2
    have hbd : Bounded (copy H2 a M) := copy_bounded ⟨M, hH2⟩
    have hcp1 : (H1.and (E1.and (copy H2 a M))) (a + M) = some ⟨0, d.tag, d.fields.map (shift M), d.nums⟩ := by
      rw [← Heap.and_assoc, Heap.and_none (hH1 _ (Nat.le_add_left ..))]; exact hcp
    have h15 := go (E := E1.and (copy H2 a M)) (w := .ptr (a + M)) (h5.and (hE2.mono (by omega))) (h6.and (copy_static there)) (Bounded.and ⟨t1, ht1⟩ hbd)
      (fun b hb => by cases hb; exact ⟨_, hcp1, rfl⟩) fun k hk => ⟨fun b hb => by
        cases hb
        obtain ⟨d1, h16, h17⟩ := (hσ.early k hk).1 a (by rw [hall k hk]; exact hx)
        rw [hd] at h16; cases h16
        exact ⟨_, hcp1, h17.alike ⟨rfl, by simp, rfl⟩⟩, fun n hb => by cases hb⟩
    refine ⟨E1.and (copy H2 a M), (h5.mono (by omega)).and (hE2.mono (by omega)), h6.and (copy_static there), Bounded.and ⟨t1, ht1⟩ hbd,
      h15.map (m1' + ·) (fun m' r' h17 => ?_) fun m' h => by rw [Nat.mul_add]; omega⟩
    rw [← Heap.and_assoc] at h17
    have h18 := RunC.goes (Onwards.inc (P := P) (n := 1) (hx0.trans hx) hd h0)
      (RunC.kept (k := n) (by rw [hone hd hn1]; exact hM) (hx0.trans hx) ha2 (by show d.count + 1 = n + 2; omega) (by rw [hone hd hn1]; exact h10) (copy_static there) hbd (far hH2) (far hH1) (copy_same there hH2)
        (by rw [hcp]; simp) h17)
    rwa [Nat.zero_add] at h18

/-- **A length that's asked for early.** The old code does nothing yet. -/
theorem early_ok (hP : ProgOk Q) (k : Taken P Q K g g' cert T Z) {is' t' l is t now} {σ : Aside} (ih : ∀ m2, m2 ≤ m → CodeWith P Q K g g' cert T m2 is' t')
    (hr : Run Q m (.code g' H e (ins :: is') t') r) (hb : r ≠ .bad) (h : Sat Q H F top W [] α e p) (h1 : step g'.callees findSig p ins = .ok q)
    (hq : chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ q is' t' = .ok ())
    (hsp : spotsI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ T.fields q is' t' = true)
    (hl : lengthOf T.arrays ins = some l) (hcnt : countsNext l.x is = true) (hall : ∀ k, k ∈ σ.early → k.x = l.x) (hon : σ.off.contains l.n = false)
    (hnx : l.n ≠ l.x) (hap : apartFrom T ρ [l.n] = true) (ht : tookI T ρ { σ with early := l :: σ.early } is' t' is t = true)
    (hc : cleanI T.flags now is t = true) (hn : Near (σ.off ++ T.flags) now H e e0) (hnm : NewNames T ρ e e0) (hσ : σ.Is Q T ρ H e e0)
    (hbl : ∀ b, b ∈ blocksI is' ++ blocksT t' → b ∈ blocksB g'.body) : With P (TakenAt P Q K) K (sitesI T is' t') m (.code g H e0 is t) r := by
  obtain ⟨hf, o, rfl⟩ := lengthOf_ok hl
  obtain ⟨_, _, _, _, _, ⟨_, _, harr⟩, _, _⟩ := k.parts
  have sig := fun f σ hσ => k.ok.callees f σ (findSig_mem (f := f) (σ := σ) hσ)
  obtain ⟨F1, W1, hsl, hpre, _⟩ := chk_call sig h h1
  obtain ⟨_, _, _, hsig, _⟩ := call_sat sig h h1
  obtain ⟨hobj, hheld⟩ := lens_args harr hf hsig
  rw [args_len] at hsl hpre
  have hsl1 : (Q.sig l.f).params.length = l.us + 1 := by rw [hsl]; simp
  have hok := argsOk_last (v := e l.x) hsl1 hobj
  rcases extern_let (k.arrays.elsewhere (.inr (.inr (.inr hf)))) (by rw [args_len]; exact hok) (by rw [args_len]; exact hsl) hr hb with ⟨rfl, rfl⟩ | ⟨H', v, h2, h3⟩
  · exact .same ⟨0, .stop, Nat.zero_le _⟩
  rw [args_len] at h2
  obtain ⟨rfl, hlen, hv⟩ := says_of k.arrays hf (fun a ha => hpre.closed hsl hok (.root (List.mem_append_right _ (List.mem_singleton.2 ha.symm)))) h2
  rcases h3 with ⟨h4, _⟩ | ⟨h4, h5⟩
  · rw [hv] at h4; cases h4
  obtain ⟨F2, top1, α1, L, s1, _⟩ := goes_ok hP k.ok h h1 h4
  have hc0 : cleanI T.flags none is t = true := by
    cases is with
    | nil => cases hcnt
    | cons i is1 =>
      cases i <;> simp only [countsNext, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcnt
      obtain ⟨rfl, rfl⟩ := hcnt
      obtain ⟨h6, h7⟩ := clean_inc hc
      simp only [cleanI, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨.inl (by simpa [Instr.vars] using h6), h7⟩
  have hne : ∀ y, y ∈ σ.off → y ≠ l.n := fun y hy e1 => not_mem_off hon (e1 ▸ hy)
  refine ih m (Nat.le_refl _) h5 hb s1 hq ht hsp hc0 ⟨fun y hy => ?_, fun _ h => by cases h⟩ (fun j' hj' s' hs' => ?_) { early := fun k hk => ?_, kept := fun x hx1 => ?_, ahead := hσ.ahead, lens := fun k hk => ?_ } hbl
  · obtain ⟨h6, h7⟩ := of_off hy
    have h8 : y ≠ l.n := fun e1 => not_mem_off h6 (mem_off.2 (.inl ⟨l, List.mem_cons_self .., e1.symm⟩))
    rw [upd_ne _ _ h8]
    refine hn.rest y (not_off (off_not_mem fun h9 => not_mem_off h6 ?_) h7)
    rw [mem_off] at h9 ⊢
    rcases h9 with ⟨k, h9, h10⟩ | h9
    · exact .inl ⟨k, List.mem_cons_of_mem _ h9, h10⟩
    · exact .inr h9
  · rw [upd_ne _ _ (Ne.symm (apartFrom_ok hap (List.mem_singleton.2 rfl) hj' hs').2)]; exact hnm j' hj' s' hs'
  · have h6 : k.x = l.x := by
      rcases List.mem_cons.1 hk with rfl | hk
      · rfl
      · exact hall k hk
    rw [h6, upd_ne _ _ (Ne.symm hnx)]
    rcases List.mem_cons.1 hk with rfl | hk
    · rw [upd_same]; exact hlen
    · rw [upd_ne _ _ (hne _ (mem_off.2 (.inl ⟨k, hk, rfl⟩))), ← h6]; exact hσ.early k hk
  · obtain ⟨h6, h7⟩ := hσ.kept x hx1
    exact ⟨h6, fun k hk hkx => by rw [upd_ne _ _ (hne _ (mem_off.2 (.inr (.inr (.inl ⟨k, hk, rfl⟩)))))]; exact h7 k hk hkx⟩
  · rcases List.mem_append.1 hk with hk | hk
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact ⟨hf, hap, fun h6 => hne _ (mem_off.2 (.inr (.inl h6))) rfl, hnx, hsl1, hobj, hheld⟩
      · exact hσ.lens k (List.mem_append_left _ hk)
    · exact hσ.lens k (List.mem_append_right _ hk)

theorem clean_both {xs ys zs : List Nat} (h1 : (xs.all fun y => !ys.contains y) = true) (h2 : (xs.all fun y => !zs.contains y) = true) : (xs.all fun y => !(ys ++ zs).contains y) = true := by
  simp only [List.all_eq_true, Bool.not_eq_true'] at *
  exact fun x hx => not_off (h1 x hx) (h2 x hx)

theorem tookB_parts {σ : Aside} {b' b : Body} (h : tookB T ρ σ b' b = true) : tookB T ρ σ (.mk b'.is b'.tm) (.mk b.is b.tm) = true := by cases b; cases b'; exact h

/-- **One step of the code**, where what's left does what's shown, and so do calls. -/
theorem code_step (hP : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) (hw : Elsewhere P Q) {f} (hf : P.fns f = some g) (hf' : Q.fns f = some g') (k : Taken P Q K g g' cert T Z)
    {is' t'} (hcalls : ∀ k, k ≤ m → CallWith P Q K k) (ih : ∀ m' is'' t'', Less2 m' is'' t'' m is' t' → CodeWith P Q K g g' cert T m' is'' t'') : CodeWith P Q K g g' cert T m is' t' := by
  intro ρ σ is t H F top W α e e0 p r now hr hb h hq ht hsp hc hn hnm hσ hbl
  obtain ⟨hsig, htb, _, _, hcl, _, _, hspots⟩ := k.parts
  match is' with
  | ins :: is' =>
    by_cases hsite : ∃ j ps b s, ins = .jdecl j ps b ∧ lookup j T.fields = some s
    · obtain ⟨j, ps, b, s, rfl, hj⟩ := hsite
      exact place_ok hP hL hW hf hf' k hj (fun N hN => ih N _ _ (.inl hN)) hr hb h hq ht hsp hc hn hnm hbl
    by_cases hroom : ∃ j ps b s, ins = .jdecl j ps b ∧ lookup j T.slots = some s
    · obtain ⟨j, ps, b, s, rfl, hj⟩ := hroom
      have hj0 : lookup j T.fields = none := by
        cases hj0 : lookup j T.fields with
        | none => rfl
        | some s => exact absurd ⟨j, ps, b, s, rfl, hj0⟩ hsite
      exact room_ok hP hL hW hf hf' k hj0 hj (fun N hN => ih N _ _ (.inl hN)) hr hb h hq ht hn hnm hbl
    · obtain ⟨hsites, hsub, hi⟩ := tookI_cons ht fun j ps b e1 => by
        constructor
        · cases hj : lookup j T.fields with
          | none => rfl
          | some s => exact absurd ⟨j, ps, b, s, e1, hj⟩ hsite
        · cases hj : lookup j T.slots with
          | none => rfl
          | some s => exact absurd ⟨j, ps, b, s, e1, hj⟩ hroom
      rw [hsites]
      have ih1 : ∀ m2, m2 ≤ m → CodeWith P Q K g g' cert T m2 is' t' := fun m2 h2 => ih m2 is' t' (.inr ⟨h2, by simp only [List.cons.sizeOf_spec]; omega⟩)
      have hbl1 := fun b hb => hbl b (hsub b hb)
      simp only [chkI] at hq
      obtain ⟨q, h1, hq⟩ := bind_ok hq
      unfold spotsI at hsp
      simp only [h1, Bool.and_eq_true] at hsp
      rcases hi with ⟨l, h2, h3, h4, _, h6, h7, h8, h9⟩ | ⟨hearly, i0, is0, rfl, hi, hap, hbinds, ht⟩ | ⟨l, c, is0, h2, rfl, h3, h4, h5, ⟨h6, h7⟩, h8, h9, h10⟩
      · exact early_ok hP k ih1 hr hb h h1 hq hsp.2 h2 h3 h4 h6 h7 h8 h9 hc hn hnm hσ hbl1
      case inr.inr => exact kept_ok hP hW hw hf hf' k hcalls ih1 hr hb h h1 hq hsp.2 h2 h3 h4 h5 h6 h7 h8 h9 h10 hc hn hnm hσ hbl1
      simp only [cleanI, Bool.and_eq_true] at hc
      rcases run_first hr hb with ⟨m1, m2, H1, e1, h2, h3, h4⟩ | h2
      · obtain ⟨F1, top1, α1, L, s1, hadv⟩ := goes_ok hP k.ok h h1 h3
        refine .after fun C => ?_
        -- what's left does the same where there are more objects
        obtain ⟨_, B, hB⟩ := more hW h4 hb ⟨top1, s1.inv.bound⟩
        obtain ⟨E1, m1', h5, h6, h7, h8, h9⟩ := goes_old hw k.ok h h1 (fun k hk => hcalls k (by omega)) h3 (max C (max top1 B))
        refine ⟨E1, h5.mono (by omega), h6, h7, ?_⟩
        obtain ⟨top2, s2⟩ := s1.more h6 h7 fun a c hc => h5 a (by have := s1.inv.lt hc; omega)
        have hk : Stays H (H1.and E1) := hadv.stays
        obtain ⟨e2, h10, h11, hnm1, hσ1⟩ : ∃ e2, Onwards P (CallsC P (TakenAt P Q K)) m1' H e0 i0 (H1.and E1) e2 ∧ (∀ H2, Near (σ.off ++ T.flags) i0.binds H2 e1 e2) ∧ NewNames T ρ e1 e2 ∧
            σ.Is Q T ρ (H1.and E1) e1 e2 := by
          rcases hi with hi | ⟨j, ps, b, b0, rfl, rfl⟩
          · obtain ⟨e2, h10, h11⟩ := h8.names hi.eq (clean_off hi hc.1) hn hnm
            exact ⟨e2, h10, h11, hnm.step h8 h10 (eqN_binds hi.eq) hap, hσ.step hearly hk (fun y hy => h8.other hy) (fun y hy => h10.other (by rw [eqN_binds hi.eq]; exact hy)) hbinds⟩
          · generalize H1.and E1 = H2 at h8 hk ⊢
            cases h8; exact ⟨e0, .jdecl, fun _ => hn.none _, hnm, hσ.step (i' := .jdecl j ps b) hearly hk (fun _ _ => rfl) (fun _ _ => rfl) hbinds⟩
        have h12 := rest_run hw k (ih1 m2 (by omega)) (hB E1 (h5.mono (by omega))) (Out.and_bad hb) s2 hq ht hsp.2 hc.2 (h11 _) hnm1 hσ1 hbl1
        refine h12.map (m1' + ·) (fun m' r' h => .goes h10 h) fun m' h => ?_
        rw [Nat.mul_add]; omega
      · obtain ⟨m', h3, h4⟩ := halts_old hw k.ok h h1 hcalls h2
        have h3 : Halts P (CallsC P (TakenAt P Q K)) m' H e0 i0 r := by
          rcases hi with hi | ⟨j, ps, b, b0, rfl, rfl⟩
          · exact h3.names hi.eq (clean_off hi hc.1) hn hnm
          · cases h3; exact .stop
        exact .same ⟨m', .halts h3, by omega⟩
  | [] =>
    unfold tookI at ht
    simp only [Bool.and_eq_true, List.isEmpty_iff] at ht
    obtain ⟨rfl, ht⟩ := ht
    simp only [cleanI] at hc
    simp only [chkI] at hq
    simp only [spotsI] at hsp
    match t' with
    | .ret y =>
      unfold tookT at ht
      split at ht
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; obtain ⟨⟨rfl, ht⟩, _⟩ := ht
        simp only [cleanT] at hc
        have he := arg_congr (clean_vars (clean_both ht hc) hn)
        cases hr with
        | stop => exact .same ⟨0, .stop, Nat.zero_le _⟩
        | ret h1 => refine .same ⟨0, ?_, Nat.zero_le _⟩; rw [← he] at h1 ⊢; exact .ret (hsig ▸ h1)
        | retConfused h1 h2 => refine .same ⟨0, ?_, Nat.zero_le _⟩; rw [← he] at h1; exact .retConfused h1 (hsig ▸ h2)
      · cases ht
    | .unreachable =>
      unfold tookT at ht
      split at ht
      · cases hr with
        | stop => exact .same ⟨0, .stop, Nat.zero_le _⟩
        | unreachable => exact .same ⟨0, .unreachable, Nat.zero_le _⟩
      · cases ht
    | .jmp j ys =>
      unfold tookT at ht
      split at ht
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ht
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hj, hj'⟩, hbeh⟩, hys, hoff⟩, _⟩ := ht
        simp only [cleanT] at hc
        simp only [chkT] at hq
        have he := args_congr (clean_vars (clean_both hys hc) hn)
        have hnj : ∀ y, ((T.aside j).off ++ T.flags).contains y = false → e0 y = e y := fun y hy => hn.rest y
          (not_off (off_not_mem fun h1 => not_mem_off (of_off hy).1 (List.contains_iff_mem.1 (List.all_eq_true.1 hoff y h1))) (of_off hy).2)
        have hpair := tookB_find hj hj' htb
        have hnmj : NewNames T (T.behind j) e e0 := fun j' hj2 => hnm j' (List.contains_iff_mem.1 (List.all_eq_true.1 hbeh j' hj2))
        cases hr with
        | stop => exact .same ⟨0, .stop, Nat.zero_le _⟩
        | @jmp N _ _ _ _ _ b' _ h1 h2 h3 =>
          have hj1 : b'.j = j := by simpa using List.find?_some h1
          obtain ⟨b, h4, h5, h9, h6⟩ : ∃ b, (blocksB g.body).find? (·.j == j) = some b ∧ b'.params = b.params ∧ apartFrom T (T.behind j) (b'.params.map (·.x)) = true ∧
              tookB T (T.behind j) (T.aside j) b'.body b.body = true := by
            rw [h1] at hpair
            cases h4 : (blocksB g.body).find? (·.j == j) with
            | none => rw [h4] at hpair; exact hpair.elim
            | some b => rw [h4] at hpair; simp only [Paired, hj1] at hpair; exact ⟨b, rfl, hpair⟩
          obtain ⟨qj, F1, L, α', h7, _, s1⟩ := jump_ok h hq h1
          have h8 := rest_run hw k (ih N _ _ (.inl (Nat.lt_succ_self _))) h3 hb s1 (k.ok.block h7 h1) (tookB_parts h6) (by rw [← spotsB_mk]; exact hspots j qj _ h7 h1)
            (by rw [← cleanB_mk]; exact hcl b (List.mem_of_find?_eq_some h4)) ⟨Near.bindAll hnj, fun _ h => by cases h⟩ (hnmj.bindAll h9) (.closed (aside_closed T j))
            (fun b2 hb2 => blocksB_sub (List.mem_of_find?_eq_some h1) (by rw [blocksB_mk]; exact hb2))
          refine h8.map (· + 1) (fun m' r' h => .jmp h4 (h5 ▸ h2) (by rw [he, ← h5]; exact h)) fun m' h => ?_
          have := k.few.2 b' (List.mem_of_find?_eq_some h1)
          rw [sitesB_mk] at this
          rw [Nat.mul_add]; omega
        | lost h1 =>
          refine .same ⟨0, .lost fun b h2 => ?_, Nat.zero_le _⟩
          cases h3 : (blocksB g'.body).find? (·.j == j) with
          | none => rw [h2, h3] at hpair; exact hpair.elim
          | some b' => rw [h2, h3] at hpair; rw [← hpair.1]; exact h1 b' h3
      · cases ht
    | .case x as' =>
      unfold tookT at ht
      split at ht
      · rename_i x0 as
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ht
        obtain ⟨⟨rfl, hox⟩, htA⟩ := ht
        simp only [cleanT, Bool.and_eq_true, Bool.not_eq_true'] at hc
        have he := hn.rest x (not_off hox hc.1)
        obtain ⟨hcA, hcD⟩ := cleanA_mem hc.2
        simp only [chkT] at hq
        obtain ⟨w, h1, hq⟩ := bind_ok hq
        simp only [spotsT, h1] at hsp
        obtain ⟨hsC, hsD⟩ := spotsA_mem hsp
        simp only [sitesI, sitesT]
        have hbl' : ∀ b, b ∈ blocksA as' → b ∈ blocksB g'.body := fun b hb => hbl b (by simpa [blocksI, blocksT] using hb)
        split at hq
        case isFalse => cases hq
        cases hr with
        | stop => exact .same ⟨0, .stop, Nat.zero_le _⟩
        | caseBad => exact absurd rfl hb
        | @caseCtor _ _ _ _ _ _ p' k' b' _ h2 h3 h4 =>
          have hm := (pick_ctor h3).2
          have := Alt.size_ctor hm; have := Body.size b'
          obtain ⟨o, h5, h6⟩ := chkA_ctor hq hm
          obtain ⟨q2, F1, e1, s1, _⟩ := enter_ctor h (var_ok h h1) h5 h2
          subst e1
          have h7 := h6 q2 rfl
          rw [chkB_mk] at h7
          obtain ⟨b, h8, h9⟩ := (took_pick htA).2.1 _ _ _ h3
          have h10 := rest_run hw k (ih m _ _ (.inr ⟨Nat.le_refl _, by simp only [Term.case.sizeOf_spec]; omega⟩)) h4 hb s1 h7 (tookB_parts h9)
            (by rw [← spotsB_mk]; exact hsC _ _ _ _ hm h5) (by rw [← cleanB_mk]; exact hcA _ _ _ (pick_ctor h8).2) (hn.none H) hnm hσ
            (fun b2 hb2 => hbl' b2 (blocks_ctor hm b2 (by rw [blocksB_mk]; exact hb2)))
          refine h10.map id (fun m' r' h => .caseCtor (by rw [he]; exact h2) h8 h) fun m' h => ?_
          have := sites_ctor (T := T) hm
          rw [sitesB_mk] at this; simp only [id]; omega
        | @caseDefault _ _ _ _ _ _ k' p' b' _ h2 h3 h4 =>
          have hm := pick_default h3
          have := Alt.size_default hm; have := Body.size b'
          have hnn : k'.1 ∉ named as' := fun hn => by obtain ⟨k, r, b, h2⟩ := pick_named hn; rw [h3] at h2; cases h2
          obtain ⟨o, h5, h6⟩ := chkA_default hq hm
          obtain ⟨q2, F1, e1, s1, _⟩ := enter_default h (var_ok h h1) h5 h2 hnn
          subst e1
          have h7 := h6 q2 rfl
          rw [chkB_mk] at h7
          obtain ⟨b, h8, h9⟩ := (took_pick htA).2.2 _ h3
          have h10 := rest_run hw k (ih m _ _ (.inr ⟨Nat.le_refl _, by simp only [Term.case.sizeOf_spec]; omega⟩)) h4 hb s1 h7 (tookB_parts h9)
            (by rw [← spotsB_mk]; exact hsD _ _ hm h5) (by rw [← cleanB_mk]; exact hcD _ (pick_default h8)) (hn.none H) hnm hσ
            (fun b2 hb2 => hbl' b2 (blocks_default hm b2 (by rw [blocksB_mk]; exact hb2)))
          refine h10.map id (fun m' r' h => .caseDefault (p := p') (by rw [he]; exact h2) h8 h) fun m' h => ?_
          have := sites_default (T := T) hm
          rw [sitesB_mk] at this; simp only [id]; omega
        | caseNone h2 h3 => exact .same ⟨0, .caseNone (by rw [he]; exact h2) ((took_pick htA).1 h3), Nat.zero_le _⟩
        | caseKind h2 h3 h4 => obtain ⟨b, h5, _⟩ := (took_pick htA).2.1 _ _ _ h3; exact .same ⟨0, .caseKind (by rw [he]; exact h2) h5 h4, Nat.zero_le _⟩
      · cases ht

/-- All of a function's code, where calls of up to so many steps do what's shown. -/
theorem code_all (hP : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) (hw : Elsewhere P Q) {f} (hf : P.fns f = some g) (hf' : Q.fns f = some g') (k : Taken P Q K g g' cert T Z)
    {N} (hcalls : ∀ k, k ≤ N → CallWith P Q K k) : ∀ m, m ≤ N → ∀ is t, CodeWith P Q K g g' cert T m is t := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
    intro hm is t
    generalize hs : sizeOf is + sizeOf t = z
    induction z using Nat.strongRecOn generalizing is t with
    | _ z ihz =>
      refine code_step hP hL hW hw hf hf' k (fun k hk => hcalls k (Nat.le_trans hk hm)) fun m' is' t' h => ?_
      rcases h with h | ⟨h1, h2⟩
      · exact ihm m' h (by omega) is' t'
      · rcases Nat.lt_or_eq_of_le h1 with h1 | h1
        · exact ihm m' h1 (by omega) is' t'
        · subst h1; exact ihz _ (hs ▸ h2) is' t' rfl

/-- What a function knows when it starts. -/
theorem pre_start {ps vs} (hpre : Pre Q H F top W ps vs) (hl : ps.length = vs.length) (ha : argsOk ps vs = true) :
    ∃ α', Sat Q H F top W [] α' (bindAll (fun _ => .imm 0) ps vs) (start {} ps) := by
  have s0 : Sat Q H F top W (ownedV ps vs) (fun _ => .imm 0) (fun _ => .imm 0) {} := by
    refine ⟨hpre.inv.congr fun a => by simp [held, sumTo],
      fun a c hc hne => .inl ⟨(hpre.full a c hc hne).1, fun s hs => by simp at hs⟩, ?_, ?_, hpre.const, fun a ha => ?_⟩
    · intro x w hx; simp [lookup] at hx
    · intro s hs; simp at hs
    · obtain ⟨h2, h3, h4, h5, _⟩ := hpre.priv a ha
      exact ⟨h2, h3, h4, h5, fun s hs => by simp at hs⟩
  exact start_ok s0 hl ha hpre.borrowed (fun a c hc hne => (hpre.full a c hc hne).2) (fun a ha => (hpre.priv a ha).2.2.2.2) hpre.held

/-- **Every run of the new program is one of the old in which fields may hold copies.** -/
theorem calls_all (hP : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) (h : Takes P Q K) : ∀ m, CallWith P Q K m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro f H vs r F top W hr hb hpre hl
    have hs : Q.sig f = P.sig f := congrFun h.world.sig f
    rcases h.fns f with ⟨h1, h2⟩ | ⟨g, g', cert, T, Z, h1, h2, k⟩
    · cases hr with
      | stop => exact .same ⟨0, .stop, Nat.zero_le _⟩
      | dangling | unheld => exact absurd rfl hb
      | misgiven h3 => exact .same ⟨0, .misgiven (hs ▸ h3), Nat.zero_le _⟩
      | miscounted h3 => exact .same ⟨0, .miscounted (hs ▸ h3), Nat.zero_le _⟩
      | fn h3 => rw [h2] at h3; cases h3
      | extern _ h3 h4 h5 h6 =>
        intro C
        obtain ⟨E, h7, h8, h9, h10⟩ := h.world.extern h6 C
        exact ⟨E, 0, h7, h8, h9, .extern h1 (hs ▸ h3) (hs ▸ h4) (hs ▸ h5) h10, Nat.zero_le _⟩
    · cases hr with
      | stop => exact .same ⟨0, .stop, Nat.zero_le _⟩
      | dangling | unheld => exact absurd rfl hb
      | misgiven h3 => exact .same ⟨0, .misgiven (hs ▸ h3), Nat.zero_le _⟩
      | miscounted h3 => exact .same ⟨0, .miscounted (hs ▸ h3), Nat.zero_le _⟩
      | extern h3 => rw [h2] at h3; cases h3
      | @fn N _ _ _ g2 _ h3 h4 h5 h6 =>
        rw [h2] at h3; cases h3
        obtain ⟨hsig, htb, _, hc0, _, _, hsp, _⟩ := k.parts
        have hg := hP.sig f g' h2
        rw [hg] at hpre h5
        obtain ⟨α', s1⟩ := pre_start hpre h4 h5
        have hc := k.ok.certified
        simp only [Own.certified] at hc
        obtain ⟨_, _, hc⟩ := bind_ok hc
        obtain ⟨_, h7, _⟩ := bind_ok hc
        rw [chkB_mk] at h7
        have h8 := rest_run h.world k (code_all hP hL hW h.world h1 h2 k (N := N) (fun k hk => ih k (by omega)) N (Nat.le_refl _) _ _) h6 hb s1 h7 (tookB_parts htb)
          (by rw [← spotsB_mk]; exact hsp) (by rw [← cleanB_mk]; exact hc0) Near.refl (fun _ h => by cases h) (.closed rfl) (fun b hb => by rw [blocksB_mk]; exact hb)
        refine h8.map (· + 1) (fun m' r' h => .fn h1 (hsig ▸ h4) (by rw [← hs, hg]; exact h5) (by rw [← hsig]; exact h)) fun m' h => ?_
        have := k.few.1
        rw [sitesB_mk] at this
        rw [Nat.mul_add]; omega

/-- What is returned is the same value in every heap that has the same objects. -/
theorem post_same {has v H2} (hp : Post H F W H1 v) (h : ∀ b c, H1 b = some c → H2 b = some c) : SameVal has H1 v H2 v := by
  obtain ⟨F', top', L, h1, h2, _, h4⟩ := hp
  have there : ∀ b, From H1 [v] b → ∃ c, H1 b = some c ∧ F' b = c.fields := by
    intro b hb
    induction hb with
    | @root b hm =>
      have e1 := List.mem_singleton.1 hm
      obtain ⟨c, hc, _⟩ := h1.acc b (by simp [cnt, ← e1]; omega)
      refine ⟨c, hc, ?_⟩
      by_cases e2 : F' b = c.fields
      · exact e2
      · exact absurd e1.symm (h4 b (h2 b c hc e2)).2
    | @step b x c _ hb hm ih =>
      obtain ⟨c', hc', h5⟩ := ih
      rw [hb] at hc'; cases hc'
      rw [← h5] at hm
      obtain ⟨d, hd⟩ := h1.field hm
      refine ⟨d, hd, ?_⟩
      by_cases e2 : F' x = d.fields
      · exact e2
      · have := (h4 x (h2 x d hd e2)).1; have := h1.refs_of_mem hm; omega
  refine ⟨fun a b => a = b ∧ From H1 [v] a, ?_, VB.id fun b e1 => ⟨rfl, .root (by rw [e1]; exact List.mem_singleton.2 rfl)⟩⟩
  rintro a _ ⟨rfl, ha⟩
  obtain ⟨c, hc, _⟩ := there a ha
  have hc2 : H2 a = some c := h a c hc
  refine ⟨c, c, hc, hc2, rfl, fun _ _ => rfl, by rw [fieldsOf_some hc, fieldsOf_some hc2], fun i v w hv hw => ?_⟩
  rw [fieldsOf_some hc] at hv
  rw [fieldsOf_some hc2, hv] at hw; cases hw
  exact VB.id fun b e1 => ⟨rfl, .step ha hc (by rw [← e1]; exact List.mem_iff_getElem?.2 ⟨i, hv⟩)⟩

theorem Pre.elsewhere {ps vs} (hw : Elsewhere P Q) (h : Pre P H F top W ps vs) : Pre Q H F top W ps vs :=
  { h with const := ⟨fun f b hb => h.const.pers f b (by rw [← hw.const]; exact hb), fun f b hb => h.const.held f b (by rw [← hw.interp]; exact hb)⟩ }

/-- **Taking a field out changes no result.** `P0`: the program that Lean's compiler makes, of which `Fair` is taken for granted; `P`: its code among closures whose fields may hold copies; `Q`: the
same with fields taken out, as the check allows. Whatever a call does in `Q`, given what its signature asks for: it never touches an object that isn't there, or changes one that something else holds;
and given values of the types that its parameters have, too: if it returns, `P0` returns the same value from the same call; and if it finds a value of another type than the code says, so
does `P0`. -/
theorem taken_ok {P0 : Prog} (hQ : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) (h : Takes P Q K) {typed has} (hF : Fair P0 P (TakenAt P Q K) typed has) {f vs}
    (hpre : Pre P H F top W (P.sig f).params vs) (hl : (P.sig f).params.length = vs.length) (hr : Run Q n (.call f H vs) r) :
    r ≠ .bad ∧ (typed f H vs → (∀ H1 v, r = .ok H1 v → ∃ m H2 v2, Run P0 m (.call f H vs) (.ok H2 v2) ∧ SameVal has H1 v H2 v2) ∧
      (r = .confused → ∃ m, Run P0 m (.call f H vs) .confused)) := by
  have hs : Q.sig f = P.sig f := congrFun h.world.sig f
  have hpre' := hpre.elsewhere h.world
  rw [← hs] at hpre'
  have hl' : (Q.sig f).params.length = vs.length := by rw [hs]; exact hl
  obtain ⟨h1, h2⟩ := safe hQ hr F top W hl' hpre'
  refine ⟨h1, fun ht => ⟨fun H1 v e => ?_, fun e => ?_⟩⟩
  · subst e
    obtain ⟨E, m', _, _, _, h6, _⟩ := calls_all hQ hL hW h n hr (by simp) hpre' hl' 0
    obtain ⟨m, H2, v2, h7, h8⟩ := hF.same ht hpre hl h6
    exact ⟨m, H2, v2, h7, (post_same (h2 H1 v rfl).1 fun _ _ => Heap.and_some).trans h8⟩
  · subst e
    obtain ⟨E, m', _, _, _, h6, _⟩ := calls_all hQ hL hW h n hr (by simp) hpre' hl' 0
    exact hF.types ht hpre hl h6

/-- **It ends when `P0` does.** If every run of a call in `P0` is over after so many functions and join points, that's so in `Q`: of a call that's given values of its parameters' types. -/
theorem taken_ends {P0 : Prog} (hQ : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) (h : Takes P Q K) {typed has} (hF : Fair P0 P (TakenAt P Q K) typed has) {f vs} (ht : typed f H vs)
    (hpre : Pre P H F top W (P.sig f).params vs) (hl : (P.sig f).params.length = vs.length) (he : Ends (Run P0) (.call f H vs)) : Ends (Run Q) (.call f H vs) := by
  have hs : Q.sig f = P.sig f := congrFun h.world.sig f
  have hpre' := hpre.elsewhere h.world
  rw [← hs] at hpre'
  obtain ⟨N, hN⟩ := hF.ends ht hpre hl he
  refine ⟨(K + 1) * N, fun n hr => ?_⟩
  obtain ⟨E, m', _, _, _, h6, h7⟩ := calls_all hQ hL hW h n hr (by simp) hpre' (by rw [hs]; exact hl) 0
  exact Nat.le_trans h7 (Nat.mul_le_mul_left _ (hN m' h6))

/-! ## A function that isn't changed -/

/-- No places. -/
def Marks.none : Marks := { fields := [], flags := [] }

theorem ArraysDo.none : ArraysDo P {} where
  elsewhere h := by simp at h
  size h := by cases h
  less h := by cases h
  set h := by cases h
  lens h := by cases h

theorem apart_none (xs) : apartFrom .none [] xs = true := by simp [apartFrom]
theorem eqArgs_same (T ρ) : ∀ ys, eqArgs T ρ ys ys = true
  | [] => rfl
  | y :: ys => by simpa [eqArgs] using eqArgs_same T ρ ys

theorem lengthOf_none (i) : lengthOf Marks.none.arrays i = none := by
  unfold lengthOf; split
  · split
    · simp [Marks.none]
    · rfl
  · rfl
theorem skips_none (is) : skips Marks.none.arrays {} is = ({}, is) := skips_closed rfl is
theorem pair_same {i : Instr} (is) (h : eqN .none [] i i = true) : pair .none [] {} i (i :: is) = some ({}, is) := by
  simp [pair, h, apart_none, Aside.off]
theorem eqN_let (z o ex) : eqN .none [] (.vdecl z o ex) (.vdecl z o ex) = true := by
  unfold eqN; split
  · rename_i e1 e2; cases e1; cases e2; simp [eqArgs_same]
  · simp [eqI]

mutual
theorem tookI_same : ∀ (is : List Instr) (t : Term), tookI .none [] {} is t is t = true
  | [], t => by unfold tookI; simpa using tookT_same t
  | .jdecl j ps b :: is, t => by
    unfold tookI; simp only [skips_none]
    simpa [Marks.none, Marks.behind, Marks.aside, lookup, apartFrom] using ⟨tookB_same b, tookI_same is t⟩
  | .vdecl z o ex :: is, t => by
    unfold tookI; simp only [lengthOf_none, pair_same is (eqN_let z o ex), skips_none]; exact tookI_same is t
  | .set .. :: is, t | .setTag .. :: is, t | .sset .. :: is, t | .inc .. :: is, t | .dec .. :: is, t | .del .. :: is, t => by
    unfold tookI; rw [pair_same is (by simp [eqN, eqI])]; simp only [lengthOf_none, skips_none]; exact tookI_same is t
termination_by is t => sizeOf is + sizeOf t
theorem tookT_same : ∀ t : Term, tookT .none [] {} t t = true
  | .ret _ | .unreachable | .jmp .. => by simp [tookT, Marks.none, Marks.behind, Marks.aside, lookup, Aside.off]
  | .case x as => by simpa [tookT, Aside.off] using tookA_same as
termination_by t => sizeOf t
theorem tookA_same : ∀ as : List Alt, tookA .none [] {} as as = true
  | [] => by simp [tookA]
  | .ctor k r b :: as => by simpa [tookA] using ⟨tookB_same b, tookA_same as⟩
  | .default b :: as => by simpa [tookA] using ⟨tookB_same b, tookA_same as⟩
termination_by as => sizeOf as
theorem tookB_same : ∀ b : Body, tookB .none [] {} b b = true
  | .mk is t => by simpa only [tookB, skips_none] using tookI_same is t
termination_by b => sizeOf b
end

mutual
theorem cleanI_none : ∀ (now) (is : List Instr) (t : Term), cleanI [] now is t = true
  | now, [], t => by simpa [cleanI] using cleanT_none t
  | now, i :: is, t => by simpa [cleanI] using cleanI_none i.binds is t
termination_by _ is t => sizeOf is + sizeOf t
theorem cleanT_none : ∀ t : Term, cleanT [] t = true
  | .ret _ | .unreachable | .jmp .. => by simp [cleanT]
  | .case x as => by simpa [cleanT] using cleanA_none as
termination_by t => sizeOf t
theorem cleanA_none : ∀ as : List Alt, cleanA [] as = true
  | [] => by simp [cleanA]
  | .ctor k r b :: as => by simpa [cleanA] using ⟨cleanB_none b, cleanA_none as⟩
  | .default b :: as => by simpa [cleanA] using ⟨cleanB_none b, cleanA_none as⟩
termination_by as => sizeOf as
theorem cleanB_none : ∀ b : Body, cleanB [] b = true
  | .mk is t => by simpa [cleanB] using cleanI_none none is t
termination_by b => sizeOf b
end

mutual
theorem spotsI_none {c : Ctx} : ∀ (p) (is : List Instr) (t : Term), chkI c p is t = .ok () → spotsI c [] p is t = true
  | p, [], t, h => by simp only [chkI] at h; unfold spotsI; exact spotsT_none p t h
  | p, i :: is, t, h => by
    simp only [chkI] at h
    obtain ⟨q, h1, h⟩ := bind_ok h
    unfold spotsI
    simp only [h1, Bool.and_eq_true]
    refine ⟨?_, spotsI_none q is t h⟩
    cases i <;> simp [lookup]
termination_by _ is t => sizeOf is + sizeOf t
theorem spotsT_none {c : Ctx} : ∀ (p) (t : Term), chkT c p t = .ok () → spotsT c [] p t = true
  | p, .ret _, _ | p, .unreachable, _ | p, .jmp .., _ => by simp [spotsT]
  | p, .case x as, h => by
    simp only [chkT] at h
    obtain ⟨w, h1, h⟩ := bind_ok h
    simp only [spotsT, h1]
    split at h
    · exact spotsA_none p x w _ as h
    · cases h
termination_by _ t => sizeOf t
theorem spotsA_none {c : Ctx} : ∀ (p x w names) (as : List Alt), chkA c p x w names as = .ok () → spotsA c [] p x w names as = true
  | p, x, w, names, [], _ => by simp [spotsA]
  | p, x, w, names, .ctor k r b :: as, h => by
    simp only [chkA] at h
    obtain ⟨o, h1, h⟩ := bind_ok h
    simp only [spotsA, h1, Bool.and_eq_true]
    cases o with
    | none => exact ⟨rfl, spotsA_none p x w names as (by obtain ⟨_, _, h3⟩ := bind_ok h; exact h3)⟩
    | some q => obtain ⟨_, h2, h3⟩ := bind_ok h; exact ⟨spotsB_none q b h2, spotsA_none p x w names as h3⟩
  | p, x, w, names, .default b :: as, h => by
    simp only [chkA] at h
    obtain ⟨o, h1, h⟩ := bind_ok h
    simp only [spotsA, h1, Bool.and_eq_true]
    cases o with
    | none => exact ⟨rfl, spotsA_none p x w names as (by obtain ⟨_, _, h3⟩ := bind_ok h; exact h3)⟩
    | some q => obtain ⟨_, h2, h3⟩ := bind_ok h; exact ⟨spotsB_none q b h2, spotsA_none p x w names as h3⟩
termination_by _ _ _ _ as => sizeOf as
theorem spotsB_none {c : Ctx} : ∀ (p) (b : Body), chkB c p b = .ok () → spotsB c [] p b = true
  | p, .mk is t, h => by simp only [chkB] at h; simp only [spotsB]; exact spotsI_none p is t h
termination_by _ b => sizeOf b
end

mutual
theorem sitesI_none : ∀ (is : List Instr) (t : Term), sitesI .none is t = 0
  | [], t => by simpa [sitesI] using sitesT_none t
  | .jdecl .. :: is, t | .vdecl .. :: is, t | .set .. :: is, t | .setTag .. :: is, t | .sset .. :: is, t | .inc .. :: is, t | .dec .. :: is, t | .del .. :: is, t => by
    simpa [sitesI, Marks.none, lookup] using sitesI_none is t
termination_by is t => sizeOf is + sizeOf t
theorem sitesT_none : ∀ t : Term, sitesT .none t = 0
  | .ret _ | .unreachable | .jmp .. => by simp [sitesT]
  | .case x as => by simpa [sitesT] using sitesA_none as
termination_by t => sizeOf t
theorem sitesA_none : ∀ as : List Alt, sitesA .none as = 0
  | [] => by simp [sitesA]
  | .ctor k r b :: as => by simpa [sitesA] using ⟨sitesB_none b, sitesA_none as⟩
  | .default b :: as => by simpa [sitesA] using ⟨sitesB_none b, sitesA_none as⟩
termination_by as => sizeOf as
theorem sitesB_none : ∀ b : Body, sitesB .none b = 0
  | .mk is t => by simpa [sitesB] using sitesI_none is t
termination_by b => sizeOf b
end

/-- A function that isn't changed passes the check. -/
theorem Taken.same (hg : FnOk Q g cert) : Taken P Q K g g cert .none [] := by
  refine ⟨hg, ?_, .none, .none, by rw [sitesB_none]; exact Nat.zero_le _, fun b _ => by rw [sitesB_none]; exact Nat.zero_le _⟩
  have hc := hg.certified
  simp only [Own.certified] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  have e1 : Marks.none.flags = [] := rfl
  have e2 : Marks.none.fields = [] := rfl
  have e3 : Marks.none.slots = [] := rfl
  have e4 : arraysOk g.callees Marks.none.arrays = true := rfl
  simp only [takesOk, tookB_same, e1, e2, e3, e4, cleanB_none, spotsB_none _ _ h1, decide_true, Bool.and_true, Bool.true_and, List.all_nil, List.all_eq_true, implies_true, Bool.and_eq_true, true_and]
  have : ∀ l : List (Nat × St), (l.forM fun (j, q) => match (blocksB g.body).find? (·.j == j) with
      | none => Except.error s!"no block {j}"
      | some b => chkB ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ q b.body) = Except.ok () → ∀ x, x ∈ l →
      (match (blocksB g.body).find? (·.j == x.1) with
        | some b => spotsB ⟨g.callees, g.sig.ret, blocksB g.body, cert, g.sig.held⟩ [] x.2 b.body
        | none => false) = true := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons a l ihl =>
      intro h1 x h2
      rw [List.forM_eq_forM, List.forM_cons] at h1
      obtain ⟨_, h3, h4⟩ := bind_ok h1
      rcases List.mem_cons.1 h2 with e | h2
      · subst e
        simp only at h3
        split at h3
        · cases h3
        · rename_i b hb; rw [hb]; exact spotsB_none _ _ h3
      · exact ihl (by rw [List.forM_eq_forM]; exact h4) x h2
  exact this cert hc

/-- So a program some of whose functions are changed is one that the theorem speaks of. -/
theorem Takes.of (hw : Elsewhere P Q) (h : ∀ f, (P.fns f = none ∧ Q.fns f = none) ∨ (∃ g cert, P.fns f = some g ∧ Q.fns f = some g ∧ FnOk Q g cert) ∨
    ∃ g g' cert T Z, P.fns f = some g ∧ Q.fns f = some g' ∧ Taken P Q K g g' cert T Z) : Takes P Q K where
  world := hw
  fns := fun f => (h f).imp_right fun h => h.elim (fun ⟨g, cert, h1, h2, h3⟩ => ⟨g, g, cert, .none, [], h1, h2, .same h3⟩) id

end

end Own

#print axioms Own.taken_ok
#print axioms Own.taken_ends
