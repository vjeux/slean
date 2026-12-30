import Own.Took

/-! # Taking a field out changes no result -/

namespace Own

section
variable {P Q : Prog} {K : Nat} {H H1 : Heap} {F : Nat → List V} {W : Outside} {top : Nat} {α : Nat → V} {e e0 e1 : Env} {p q : St} {g g' : Fn}
  {cert : List (Nat × St)} {T : Sites} {Z F0 : List Nat} {ins : Instr} {r : Out} {m n : Nat} {c : Cell} {a : Nat}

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
theorem counts_run (hP : ProgOk Q) (hg : FnOk Q g' cert) {j is t nn} : ∀ {ts : List (Nat × Nat × List (Nat × Nat))} {n H F top W α p r e0 now}, Run Q n (.code g' H e (counts ts) (.jmp j [])) r → r ≠ .bad →
    Sat Q H F top W [] α e p → chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p (counts ts) (.jmp j []) = .ok () →
    cleanI F0 now (counts ts ++ is) t = true → Near F0 now H e e0 →
    (∀ {H' F' top' W' α' p' now'}, Run Q n (.code g' H' e [] (.jmp j [])) r → Sat Q H' F' top' W' [] α' e p' → chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p' [] (.jmp j []) = .ok () →
      cleanI F0 now' is t = true → Near F0 now' H' e e0 → With P (TakenAt P Q K) K nn n (.code g H' e0 is t) r) →
    With P (TakenAt P Q K) K nn n (.code g H e0 (counts ts ++ is) t) r
  | [], n, H, F, top, W, α, p, r, e0, now, hr, _, h, hq, hc, hn, hk => hk hr h hq hc hn
  | t1 :: ts, n, H, F, top, W, α, p, r, e0, now, hr, hb, h, hq, hc, hn, hk => by
    simp only [counts, List.map_cons, List.cons_append] at hr hq hc ⊢
    simp only [chkI] at hq
    obtain ⟨q, h1, hq⟩ := bind_ok hq
    obtain ⟨hy, hc⟩ := clean_inc hc
    have hey := hn.rest _ hy
    rcases run_first hr hb with ⟨m, n', H1, e1, h2, h3, h4⟩ | h2
    · obtain ⟨F1, top1, α1, L, s1, _⟩ := goes_ok hP hg h h1 h3
      have key : ∀ {H1}, m = 0 → Onwards P (CallsC P (TakenAt P Q K)) 0 H e0 (.inc t1.1 1) H1 e0 → Run Q n' (.code g' H1 e (counts ts) (.jmp j [])) r → Sat Q H1 F1 top1 ⟨fun a => W.rest a + L a, W.priv⟩ [] α1 e q →
          With P (TakenAt P Q K) K nn n (.code g H e0 (.inc t1.1 1 :: (counts ts ++ is)) t) r := by
        intro H1 hm h5 h4 s1
        have hn' : n' = n := by omega
        subst hn'
        have h6 := counts_run hP hg h4 hb s1 hq hc (hn.none H1) hk
        refine h6.map id (fun m' r' h7 => ?_) fun _ h => h
        have := RunC.goes h5 h7; rwa [Nat.zero_add] at this
      cases h3 with
      | incImm h5 => exact key rfl (.incImm (hey.trans h5)) h4 s1
      | incPers h5 h6 h7 => exact key rfl (.incPers (hey.trans h5) h6 h7) h4 s1
      | inc h5 h6 h7 => exact key rfl (.inc (hey.trans h5) h6 h7) h4 s1
    · cases h2 with
      | stop => exact .same ⟨0, .stop, Nat.zero_le _⟩

/-- **The place.** -/
theorem place_ok (hP : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) {f} (hf : P.fns f = some g) (hf' : Q.fns f = some g') (k : Taken Q K g g' cert T Z F0)
    {j ps b is' t' s is t now} (hj : lookup j T = some s) (ih : ∀ N, N < m → CodeWith P Q K g g' cert T F0 N b.is b.tm)
    (hr : Run Q m (.code g' H e (.jdecl j ps b :: is') t') r) (hb : r ≠ .bad) (h : Sat Q H F top W [] α e p)
    (hq : chkI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ p (.jdecl j ps b :: is') t' = .ok ()) (ht : tookI T F0 (.jdecl j ps b :: is') t' is t = true)
    (hsp : spotsI ⟨g'.callees, g'.sig.ret, blocksB g'.body, cert, g'.sig.held⟩ T p (.jdecl j ps b :: is') t' = true) (hc : cleanI F0 now is t = true) (hn : Near F0 now H e e0)
    (hbl : ∀ b', b' ∈ blocksI (.jdecl j ps b :: is') ++ blocksT t' → b' ∈ blocksB g'.body) : With P (TakenAt P Q K) K (sitesI T (.jdecl j ps b :: is') t') m (.code g H e0 is t) r := by
  have hsites : sitesI T (.jdecl j ps b :: is') t' = 1 + sitesB T b + sitesI T is' t' := by simp only [sitesI, hj]
  unfold tookI at ht
  simp only [hj] at ht
  split at ht
  case h_2 => simp at ht
  rename_i rest hrest
  simp only [Bool.and_eq_true, List.isEmpty_iff] at ht
  obtain ⟨⟨rfl, hask⟩, htook⟩ := ht
  obtain ⟨f0, o, rfl, ⟨hf0, hx0⟩, rfl⟩ := asksWho_ok hask
  have := behind_ok hrest; subst this
  have hfind : (blocksB g'.body).find? (·.j == j) = some ⟨j, [], b⟩ :=
    find_mem k.ok.nodup (hbl ⟨j, [], b⟩ (by simp only [blocksI, List.cons_append, List.mem_cons, true_or]))
  have hTm := lookup_mem hj
  obtain ⟨_, _, _, _, _, hsok, _, _⟩ := k.parts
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
      have hne : ∀ {y}, F0.contains y = false → y ≠ f0 := fun hy e1 => by subst e1; rw [hf0] at hy; cases hy
      have hx1 : ∀ {v}, (upd e f0 v) s.x = .ptr a := by intro v; rw [upd_ne _ _ (hne hx0)]; exact hx
      have hval1 : ∀ {v} t', t' ∈ s.takes → c.fields[t'.2.1]? = some ((upd e f0 v) t'.1) := by
        intro v t' ht'; rw [upd_ne _ _ (hne (clean_counts hc t' ht'))]; exact hval t' ht'
      have hc0 : cleanI F0 none (counts s.takes ++ rest) t = true := by
        cases htk : s.takes with
        | nil => rw [htk] at ht1; cases ht1
        | cons t2 ts =>
          rw [htk] at hc
          simp only [counts, List.map_cons, List.cons_append] at hc ⊢
          obtain ⟨h10, h11⟩ := clean_inc hc
          simp only [cleanI, Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨.inl (by simpa [Instr.vars] using h10), h11⟩
      have hn1 : ∀ {v}, Near F0 none H (upd e f0 v) e0 := fun {v} => ⟨fun y hy => by rw [upd_ne _ _ (hne hy)]; exact hn.rest y hy, fun _ h => by cases h⟩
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
              have h26 := fills hP hL hW hf hf' k hj hfind h24 hset htook hx0 hTm (ih N (by omega)) s.takes [] rfl hnd hca hone hx1 hval1 h23 hb h25 hc0 hn1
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
              (.case f0 [.ctor (0, 0) false (.mk (clears s.x s.takes) (.jmp j [])), .ctor (1, 0) false (.mk (counts s.takes) (.jmp j []))])) hP k.ok h13 hb s2 h16 hc0 hn1
            fun h20 h21 h22 h23 h24 => by
              rcases enter h21 h22 h20 with ⟨h25, h26⟩ | ⟨N, qj, F4, α4, L4, h25, h26, h27, h28⟩
              · subst h26; exact .same ⟨0, .stop, by omega⟩
              · obtain ⟨_, _, _, _, _, _, _, hspots⟩ := k.parts
                have h29 := ih N (by omega) h26 hb h28 (k.ok.block h27 hfind) (by rw [tookB_mk] at htook; exact htook) (by rw [← spotsB_mk]; exact hspots j qj _ h27 hfind) h23 h24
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

/-- What the check says of an instruction that isn't a place: the old code has the same one. -/
theorem tookI_cons {is' t' is t} (h : tookI T F0 (ins :: is') t' is t = true) (hno : ∀ j ps b, ins = .jdecl j ps b → lookup j T = none) :
    ∃ i0 is0, is = i0 :: is0 ∧ (i0 = ins ∨ ∃ j ps b b0, ins = .jdecl j ps b ∧ i0 = .jdecl j ps b0) ∧ tookI T F0 is' t' is0 t = true ∧ sitesI T (ins :: is') t' = sitesI T is' t' ∧
      ∀ b, b ∈ blocksI is' ++ blocksT t' → b ∈ blocksI (ins :: is') ++ blocksT t' := by
  cases ins with
  | jdecl j ps b =>
    have hj := hno j ps b rfl
    unfold tookI at h
    simp only [hj] at h
    split at h
    · rename_i j0 ps0 b0 is0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, _⟩, h2⟩ := h
      exact ⟨_, is0, rfl, .inr ⟨j, ps, b, b0, rfl, rfl⟩, h2, by simp [sitesI, hj], fun b' hb => by
        simp only [blocksI, List.mem_append, List.mem_cons] at hb ⊢; exact hb.imp_left .inr⟩
    · cases h
  | _ =>
    unfold tookI at h
    split at h
    · simp only [Bool.and_eq_true] at h
      have := eqI_ok h.1; subst this
      exact ⟨_, _, rfl, .inl rfl, h.2, by simp [sitesI], fun b' hb => by simpa [blocksI] using hb⟩
    · cases h

/-- **One step of the code**, where what's left does what's shown, and so do calls. -/
theorem code_step (hP : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) (hw : Elsewhere P Q) {f} (hf : P.fns f = some g) (hf' : Q.fns f = some g') (k : Taken Q K g g' cert T Z F0)
    {is' t'} (hcalls : ∀ k, k ≤ m → CallWith P Q K k) (ih : ∀ m' is'' t'', Less2 m' is'' t'' m is' t' → CodeWith P Q K g g' cert T F0 m' is'' t'') : CodeWith P Q K g g' cert T F0 m is' t' := by
  intro is t H F top W α e e0 p r now hr hb h hq ht hsp hc hn hbl
  obtain ⟨hsig, htb, _, _, hcl, _, _, hspots⟩ := k.parts
  match is' with
  | ins :: is' =>
    by_cases hsite : ∃ j ps b s, ins = .jdecl j ps b ∧ lookup j T = some s
    · obtain ⟨j, ps, b, s, rfl, hj⟩ := hsite
      exact place_ok hP hL hW hf hf' k hj (fun N hN => ih N _ _ (.inl hN)) hr hb h hq ht hsp hc hn hbl
    · obtain ⟨i0, is0, rfl, hi, ht, hsites, hsub⟩ := tookI_cons ht fun j ps b e1 => by
        cases hj : lookup j T with
        | none => rfl
        | some s => exact absurd ⟨j, ps, b, s, e1, hj⟩ hsite
      rw [hsites]
      simp only [cleanI, Bool.and_eq_true] at hc
      simp only [chkI] at hq
      obtain ⟨q, h1, hq⟩ := bind_ok hq
      unfold spotsI at hsp
      simp only [h1, Bool.and_eq_true] at hsp
      rcases run_first hr hb with ⟨m1, m2, H1, e1, h2, h3, h4⟩ | h2
      · obtain ⟨F1, top1, α1, L, s1, _⟩ := goes_ok hP k.ok h h1 h3
        refine .after fun C => ?_
        -- what's left does the same where there are more objects
        obtain ⟨_, B, hB⟩ := more hW h4 hb ⟨top1, s1.inv.bound⟩
        obtain ⟨E1, m1', h5, h6, h7, h8, h9⟩ := goes_old hw k.ok h h1 (fun k hk => hcalls k (by omega)) h3 (max C (max top1 B))
        refine ⟨E1, h5.mono (by omega), h6, h7, ?_⟩
        obtain ⟨top2, s2⟩ := s1.more h6 h7 fun a c hc => h5 a (by have := s1.inv.lt hc; omega)
        have h8 : Onwards P (CallsC P (TakenAt P Q K)) m1' H e i0 (H1.and E1) e1 := by
          rcases hi with rfl | ⟨j, ps, b, b0, rfl, rfl⟩
          · exact h8
          · generalize H1.and E1 = H2 at h8
            cases h8; exact .jdecl
        obtain ⟨e2, h10, h11⟩ := h8.clean hc.1 hn
        have h12 := ih m2 is' t' (.inr ⟨by omega, by simp only [List.cons.sizeOf_spec]; omega⟩) (hB E1 (h5.mono (by omega))) (Out.and_bad hb) s2 hq ht hsp.2 hc.2 (h11 _)
          fun b hb => hbl b (hsub b hb)
        refine h12.map (m1' + ·) (fun m' r' h => .goes h10 h) fun m' h => ?_
        rw [Nat.mul_add]; omega
      · obtain ⟨m', h3, h4⟩ := halts_old hw k.ok h h1 hcalls h2
        have h3 : Halts P (CallsC P (TakenAt P Q K)) m' H e i0 r := by
          rcases hi with rfl | ⟨j, ps, b, b0, rfl, rfl⟩
          · exact h3
          · cases h3; exact .stop
        exact .same ⟨m', .halts (h3.clean hc.1 hn), by omega⟩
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
      · simp only [decide_eq_true_eq] at ht; subst ht
        simp only [cleanT] at hc
        have he := arg_congr (clean_vars hc hn)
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
        obtain ⟨⟨rfl, rfl⟩, hj⟩ := ht
        simp only [cleanT] at hc
        simp only [chkT] at hq
        have he := args_congr (clean_vars hc hn)
        have hpair := tookB_find hj htb
        cases hr with
        | stop => exact .same ⟨0, .stop, Nat.zero_le _⟩
        | @jmp N _ _ _ _ _ b' _ h1 h2 h3 =>
          obtain ⟨b, h4, h5, h6⟩ : ∃ b, (blocksB g.body).find? (·.j == j) = some b ∧ b'.params = b.params ∧ tookB T F0 b'.body b.body = true := by
            rw [h1] at hpair
            cases h4 : (blocksB g.body).find? (·.j == j) with
            | none => rw [h4] at hpair; exact hpair.elim
            | some b => rw [h4] at hpair; exact ⟨b, rfl, hpair⟩
          obtain ⟨qj, F1, L, α', h7, _, s1⟩ := jump_ok h hq h1
          have h8 := ih N _ _ (.inl (Nat.lt_succ_self _)) h3 hb s1 (k.ok.block h7 h1) (by rw [tookB_mk] at h6; exact h6) (by rw [← spotsB_mk]; exact hspots j qj _ h7 h1)
            (by rw [← cleanB_mk]; exact hcl b (List.mem_of_find?_eq_some h4)) ⟨Near.bindAll hn.rest, fun _ h => by cases h⟩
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
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        obtain ⟨rfl, htA⟩ := ht
        simp only [cleanT, Bool.and_eq_true, Bool.not_eq_true'] at hc
        have he := hn.rest x hc.1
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
          have h10 := ih m _ _ (.inr ⟨Nat.le_refl _, by simp only [Term.case.sizeOf_spec]; omega⟩) h4 hb s1 h7 (by rw [tookB_mk] at h9; exact h9)
            (by rw [← spotsB_mk]; exact hsC _ _ _ _ hm h5) (by rw [← cleanB_mk]; exact hcA _ _ _ (pick_ctor h8).2) (hn.none H)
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
          have h10 := ih m _ _ (.inr ⟨Nat.le_refl _, by simp only [Term.case.sizeOf_spec]; omega⟩) h4 hb s1 h7 (by rw [tookB_mk] at h9; exact h9)
            (by rw [← spotsB_mk]; exact hsD _ _ hm h5) (by rw [← cleanB_mk]; exact hcD _ (pick_default h8)) (hn.none H)
            (fun b2 hb2 => hbl' b2 (blocks_default hm b2 (by rw [blocksB_mk]; exact hb2)))
          refine h10.map id (fun m' r' h => .caseDefault (p := p') (by rw [he]; exact h2) h8 h) fun m' h => ?_
          have := sites_default (T := T) hm
          rw [sitesB_mk] at this; simp only [id]; omega
        | caseNone h2 h3 => exact .same ⟨0, .caseNone (by rw [he]; exact h2) ((took_pick htA).1 h3), Nat.zero_le _⟩
        | caseKind h2 h3 h4 => obtain ⟨b, h5, _⟩ := (took_pick htA).2.1 _ _ _ h3; exact .same ⟨0, .caseKind (by rw [he]; exact h2) h5 h4, Nat.zero_le _⟩
      · cases ht

/-- All of a function's code, where calls of up to so many steps do what's shown. -/
theorem code_all (hP : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) (hw : Elsewhere P Q) {f} (hf : P.fns f = some g) (hf' : Q.fns f = some g') (k : Taken Q K g g' cert T Z F0)
    {N} (hcalls : ∀ k, k ≤ N → CallWith P Q K k) : ∀ m, m ≤ N → ∀ is t, CodeWith P Q K g g' cert T F0 m is t := by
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
    rcases h.fns f with ⟨h1, h2⟩ | ⟨g, g', cert, T, Z, F0, h1, h2, k⟩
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
        have h8 := code_all hP hL hW h.world h1 h2 k (N := N) (fun k hk => ih k (by omega)) N (Nat.le_refl _) _ _ h6 hb s1 h7 (by rw [tookB_mk] at htb; exact htb)
          (by rw [← spotsB_mk]; exact hsp) (by rw [← cleanB_mk]; exact hc0) Near.refl (fun b hb => by rw [blocksB_mk]; exact hb)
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
if it returns, `P0` returns the same value from the same call; and if it finds a value of another type than the code says, so does `P0`. -/
theorem taken_ok {P0 : Prog} (hQ : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) (h : Takes P Q K) {has} (hF : Fair P0 P (TakenAt P Q K) has) {f vs} (hpre : Pre P H F top W (P.sig f).params vs)
    (hl : (P.sig f).params.length = vs.length) (hr : Run Q n (.call f H vs) r) :
    r ≠ .bad ∧ (∀ H1 v, r = .ok H1 v → ∃ m H2 v2, Run P0 m (.call f H vs) (.ok H2 v2) ∧ SameVal has H1 v H2 v2) ∧ (r = .confused → ∃ m, Run P0 m (.call f H vs) .confused) := by
  have hs : Q.sig f = P.sig f := congrFun h.world.sig f
  have hpre' := hpre.elsewhere h.world
  rw [← hs] at hpre'
  have hl' : (Q.sig f).params.length = vs.length := by rw [hs]; exact hl
  obtain ⟨h1, h2⟩ := safe hQ hr F top W hl' hpre'
  refine ⟨h1, fun H1 v e => ?_, fun e => ?_⟩
  · subst e
    obtain ⟨E, m', _, _, _, h6, _⟩ := calls_all hQ hL hW h n hr (by simp) hpre' hl' 0
    obtain ⟨m, H2, v2, h7, h8⟩ := hF.same hpre hl h6
    exact ⟨m, H2, v2, h7, (post_same (h2 H1 v rfl).1 fun _ _ => Heap.and_some).trans h8⟩
  · subst e
    obtain ⟨E, m', _, _, _, h6, _⟩ := calls_all hQ hL hW h n hr (by simp) hpre' hl' 0
    exact hF.types hpre hl h6

/-- **It ends when `P0` does.** If every run of a call in `P0` is over after so many functions and join points, that's so in `Q`. -/
theorem taken_ends {P0 : Prog} (hQ : ProgOk Q) (hL : Reached Q) (hW : Wide Q.toWorld) (h : Takes P Q K) {has} (hF : Fair P0 P (TakenAt P Q K) has) {f vs} (hpre : Pre P H F top W (P.sig f).params vs)
    (hl : (P.sig f).params.length = vs.length) (he : Ends (Run P0) (.call f H vs)) : Ends (Run Q) (.call f H vs) := by
  have hs : Q.sig f = P.sig f := congrFun h.world.sig f
  have hpre' := hpre.elsewhere h.world
  rw [← hs] at hpre'
  obtain ⟨N, hN⟩ := hF.ends hpre hl he
  refine ⟨(K + 1) * N, fun n hr => ?_⟩
  obtain ⟨E, m', _, _, _, h6, h7⟩ := calls_all hQ hL hW h n hr (by simp) hpre' (by rw [hs]; exact hl) 0
  exact Nat.le_trans h7 (Nat.mul_le_mul_left _ (hN m' h6))

/-! ## A function that isn't changed -/

mutual
theorem tookI_same : ∀ (is : List Instr) (t : Term), tookI [] [] is t is t = true
  | [], t => by unfold tookI; simpa using tookT_same t
  | .jdecl j ps b :: is, t => by unfold tookI; simpa [lookup] using ⟨tookB_same b, tookI_same is t⟩
  | .vdecl .. :: is, t | .set .. :: is, t | .setTag .. :: is, t | .sset .. :: is, t | .inc .. :: is, t | .dec .. :: is, t | .del .. :: is, t => by
    unfold tookI; simpa [eqI] using tookI_same is t
termination_by is t => sizeOf is + sizeOf t
theorem tookT_same : ∀ t : Term, tookT [] [] t t = true
  | .ret _ | .unreachable | .jmp .. => by simp [tookT, lookup]
  | .case x as => by simpa [tookT] using tookA_same as
termination_by t => sizeOf t
theorem tookA_same : ∀ as : List Alt, tookA [] [] as as = true
  | [] => by simp [tookA]
  | .ctor k r b :: as => by simpa [tookA] using ⟨tookB_same b, tookA_same as⟩
  | .default b :: as => by simpa [tookA] using ⟨tookB_same b, tookA_same as⟩
termination_by as => sizeOf as
theorem tookB_same : ∀ b : Body, tookB [] [] b b = true
  | .mk is t => by simpa [tookB] using tookI_same is t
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
theorem sitesI_none : ∀ (is : List Instr) (t : Term), sitesI [] is t = 0
  | [], t => by simpa [sitesI] using sitesT_none t
  | .jdecl .. :: is, t | .vdecl .. :: is, t | .set .. :: is, t | .setTag .. :: is, t | .sset .. :: is, t | .inc .. :: is, t | .dec .. :: is, t | .del .. :: is, t => by
    simpa [sitesI, lookup] using sitesI_none is t
termination_by is t => sizeOf is + sizeOf t
theorem sitesT_none : ∀ t : Term, sitesT [] t = 0
  | .ret _ | .unreachable | .jmp .. => by simp [sitesT]
  | .case x as => by simpa [sitesT] using sitesA_none as
termination_by t => sizeOf t
theorem sitesA_none : ∀ as : List Alt, sitesA [] as = 0
  | [] => by simp [sitesA]
  | .ctor k r b :: as => by simpa [sitesA] using ⟨sitesB_none b, sitesA_none as⟩
  | .default b :: as => by simpa [sitesA] using ⟨sitesB_none b, sitesA_none as⟩
termination_by as => sizeOf as
theorem sitesB_none : ∀ b : Body, sitesB [] b = 0
  | .mk is t => by simpa [sitesB] using sitesI_none is t
termination_by b => sizeOf b
end

/-- A function that isn't changed passes the check. -/
theorem Taken.same (hg : FnOk Q g cert) : Taken Q K g g cert [] [] [] := by
  refine ⟨hg, ?_, by rw [sitesB_none]; exact Nat.zero_le _, fun b _ => by rw [sitesB_none]; exact Nat.zero_le _⟩
  have hc := hg.certified
  simp only [Own.certified] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  simp only [takesOk, tookB_same, cleanB_none, spotsB_none _ _ h1, decide_true, Bool.and_true, Bool.true_and, List.all_nil, List.all_eq_true, implies_true, Bool.and_eq_true, true_and]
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
    ∃ g g' cert T Z F, P.fns f = some g ∧ Q.fns f = some g' ∧ Taken Q K g g' cert T Z F) : Takes P Q K where
  world := hw
  fns := fun f => (h f).imp_right fun h => h.elim (fun ⟨g, cert, h1, h2, h3⟩ => ⟨g, g, cert, [], [], [], h1, h2, .same h3⟩) id

end

end Own

#print axioms Own.taken_ok
#print axioms Own.taken_ends
