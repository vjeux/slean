import Entries

/-! # The interner is right, whatever threads use it in whatever order

`engines/slean-ir/src/code.rs`, `Interner`: a table of function names and their ids, which threads read without a lock while one of
them adds a name (spec 015 FR34). `Functions.lean` has its functions one by one, `System.lean` what any number of threads do with
them, one access to what they share after another, and this file what is so at any time: `one_id_each`, `found_is_right`,
`known_is_found`, `name_of` and `no_expect_fails`.

What it takes as given:
- **Rust's `Mutex`, `OnceLock` and atomics do what their documentation says.** A thread that has read what a release store wrote, by
  an acquire load, sees what the writer saw. Everything here is written by whoever has the lock, so all writes have one order, and
  what a thread is bound to see is all up to some point of it: one number (`Thread.bound`). Of what is later it may see the old value.
  The loads that are relaxed are the lock holder's, who is bound to see everything.
- **Two names that are equal have the same hash**, which is computed from the name and its owner.
- **There are fewer than 2^32 - 1 names.** One more, and the count would wrap.
- **A thread that stops, wherever that is, takes no more steps.** One that panics with the lock leaves it poisoned, and nobody gets
  it any more (`lock().unwrap()`); in a release build the process ends.

`Run.lean` is the model as a program, each of whose steps is proved to be one of the system's. `Tie.lean` runs it on what slean's
interner did, for slean-ir's test `the_interner_is_the_proved_one`: the same answers, and the same in every slot of every table. -/

set_option linter.unusedSectionVars false

namespace Interner

variable {N : Type} [DecidableEq N] {hash : N → UInt64} {S S' : Sys N}

theorem place_congr {k : Nat} {h h' : UInt64} (e : hi h = hi h') (i : Nat) : place k h i = place k h' i := by
  rw [place, place, e]

theorem holds_of_quiet {M : Mem N} {pc : Pc N} {c} (h : pc.call? = some c) (h1 : Quiet M) : Holds M pc := by
  cases pc <;> simp only [Pc.call?, reduceCtorEq] at h <;> exact h1

/-- A `find` goes on. -/
theorem Inv.goes (h : Inv hash S) {t c pc b} (hc : (S.thr t).pc.call? = some c) (hc' : pc.call? = some c)
    (h1 : (S.thr t).bound ≤ b) (h2 : b ≤ S.mem.now) (h3 : Seeks hash S.mem c (S.thr t).start b pc) :
    Inv hash (S.at t { pc := pc, bound := b, start := (S.thr t).start }) := by
  have hb := h.bound t
  refine h.thread h.log ⟨Nat.le_trans hb.1 h1, h2⟩ (fun c' h4 => ?_) (fun e => ?_) ?_ (fun ht => ?_) fun c' ht _ => h.again t c ht hc
  · change pc.call? = some c' at h4
    rw [hc'] at h4; cases h4; exact h3
  · change pc = .panicked at e; subst e; cases hc'
  · exact (holds_call hc').trans (holds_call hc).symm
  · obtain ⟨h4, h5⟩ := h.sees t ht
    exact ⟨by show b = _; omega, holds_of_quiet hc' (holds_quiet hc h5)⟩

/-- Where the entry of a name that is asked for stands: it is the one with its hash. -/
theorem Good.hi_of {M : Mem N} (h : Good hash M) {a : Ask N} (hf : a.fair hash) {k p x n t} (hp : M.isIn k p x)
    (hc : M.cell x = some (n, t)) (hn : a.is n = true) : hi (M.slot k p) = hi a.h := by
  obtain ⟨_, _, _, m, s, h1, _, h2⟩ := h.slots k p hp.1
  rw [hp.2, hc] at h1; cases h1
  rw [h2, hf n hn]

theorem Inv.step (h : Inv hash S) {t} (hs : Step hash S t S') : Inv hash S' := by
  have hb := h.bound t
  -- none of the threads that are in the middle of a write is anyone but the one with the lock
  have mine : ∀ {pc}, (S.thr t).pc = pc → pc.holds = true → S.holder = some t ∧ (S.thr t).bound = S.mem.now ∧ Holds S.mem pc := by
    intro pc e h1
    have ht := (h.holder t).2 (by rw [e]; exact h1)
    obtain ⟨h2, h3⟩ := h.sees t ht
    rw [e] at h3; exact ⟨ht, h2, h3⟩
  have seeks : ∀ {pc c}, (S.thr t).pc = pc → pc.call? = some c → Seeks hash S.mem c (S.thr t).start (S.thr t).bound pc := by
    intro pc c e h1
    have := h.seeks t c (by rw [e]; exact h1)
    rwa [e] at this
  cases hs with
  | @call c e hl =>
    have hh : (Pc.load c).holds = false := by
      cases c with
      | interned a => rfl
      | intern n l => cases l with
        | false => rfl
        | true => exact absurd rfl (hl n)
    have hno : S.holder = some t → False := fun h1 => by have := (h.holder t).1 h1; rw [e] at this; cases this
    exact h.thread h.log ⟨Nat.le_refl _, hb.2⟩ (fun _ _ => trivial) (by simp) (by rw [e]; exact hh) (fun h1 => (hno h1).elim)
      (fun _ h1 => (hno h1).elim)
  | @hear u e =>
    have hno : S.holder = some t → False := fun h1 => by have := (h.holder t).1 h1; rw [e] at this; cases this
    have hu := h.bound u
    exact h.thread (T := { S.thr t with bound := max (S.thr t).bound (S.thr u).bound }) h.log
      ⟨Nat.le_trans hb.1 (Nat.le_max_left _ _), Nat.max_le.2 ⟨hb.2, hu.2⟩⟩ (fun c h1 => by change (S.thr t).pc.call? = _ at h1; rw [e] at h1; cases h1) (h.fine t) rfl
      (fun h1 => (hno h1).elim) (fun _ h1 => (hno h1).elim)
  | @load c k e hk hj =>
    have h1 := curT_le h.mem hk
    refine h.goes (by rw [e]; rfl) rfl (Nat.le_max_left _ _) (by omega) ⟨hk, Nat.le_max_right _ _, fun hf x n s hx hr hc hn => ?_⟩
    rcases h.mem.there x k hx hk with ⟨h2, h3⟩ | ⟨p, h2, h3⟩
    · have := hj (k + 1) (by omega) h2; omega
    · obtain ⟨i, h4, h5, h6⟩ := h.mem.path k p h2.1
      have e1 := place_congr (k := k) (h.mem.hi_of hf h2 hc hn)
      refine ⟨i, Nat.zero_le _, h4, by rw [← e1, h5]; exact h2, fun j hj => ?_⟩
      rw [← e1]
      rcases Nat.lt_or_ge j i with h7 | h7
      · obtain ⟨h8, h9⟩ := h6 j h7; exact ⟨h8, by omega⟩
      · rw [show j = i by omega, h5]; exact ⟨h2.1, by omega⟩
  | @noTable c k e hn =>
    obtain ⟨h1, h2, h3⟩ := seeks e rfl
    refine h.answer (by rw [e]; rfl) (Nat.le_refl _) hb.2 (fun _ h4 => by cases h4) fun _ hf x n s hx hr hc => ?_
    cases hm : (c.ask hash).is n with
    | false => rfl
    | true =>
      obtain ⟨j, _, _, h4, h5⟩ := h3 hf x n s hx hr hc hm
      obtain ⟨_, _, ⟨s', h6, h7⟩, _⟩ := h.mem.slots _ _ h4.1
      have := hn s' h6; have := (h5 j (Nat.le_refl _)).2; omega
  | @table c k s e hs =>
    obtain ⟨h1, h2, h3⟩ := seeks e rfl
    have h4 := h.mem.tabT k s hs
    refine h.goes (by rw [e]; rfl) rfl (Nat.le_max_left _ _) (by omega) ⟨h1, by omega, fun hf x n s hx hr hc hn => ?_⟩
    obtain ⟨j, h5, h6, h7, h8⟩ := h3 hf x n s hx hr hc hn
    exact ⟨j, h5, h6, h7, fun j' hj => ⟨(h8 j' hj).1, by have := (h8 j' hj).2; omega⟩⟩
  | @allSlots c k i e hi =>
    obtain ⟨h1, h2, h3⟩ := seeks e rfl
    refine h.answer (by rw [e]; rfl) (Nat.le_refl _) hb.2 (fun _ h4 => by cases h4) fun _ hf x n s hx hr hc => ?_
    cases hm : (c.ask hash).is n with
    | false => rfl
    | true => obtain ⟨j, _, _, _⟩ := h3 hf x n s hx hr hc hm; omega
  | @freeSlot c k i e hi hz =>
    obtain ⟨h1, h2, h3⟩ := seeks e rfl
    refine h.answer (by rw [e]; rfl) (Nat.le_refl _) hb.2 (fun _ h4 => by cases h4) fun _ hf x n s hx hr hc => ?_
    cases hm : (c.ask hash).is n with
    | false => rfl
    | true =>
      obtain ⟨j, h4, _, _, h5⟩ := h3 hf x n s hx hr hc hm
      obtain ⟨h6, h7⟩ := h5 i h4
      rcases hz with hz | hz
      · exact absurd hz h6
      · omega
  | @otherHash c k i e hi hz hne =>
    obtain ⟨h1, h2, h3⟩ := seeks e rfl
    have h4 := (h.mem.slots _ _ hz).2.1
    refine h.goes (by rw [e]; rfl) rfl (Nat.le_max_left _ _) (by omega) ⟨h1, by omega, fun hf x n s hx hr hc hn => ?_⟩
    obtain ⟨j, h5, h6, h7, h8⟩ := h3 hf x n s hx hr hc hn
    have : j ≠ i := fun e1 => by subst e1; exact hne (h.mem.hi_of hf h7 hc hn)
    exact ⟨j, by omega, h6, h7, fun j' hj => ⟨(h8 j' hj).1, by have := (h8 j' hj).2; omega⟩⟩
  | @sameHash c k i e hi hz hs =>
    obtain ⟨h1, h2, h3⟩ := seeks e rfl
    obtain ⟨_, h4, _, m, s, h5, h6, _⟩ := h.mem.slots _ _ hz
    obtain ⟨h7, h8⟩ := h.mem.told k _ h1 hz
    refine h.goes (by rw [e]; rfl) rfl (Nat.le_max_left _ _) (by omega)
      ⟨h1, by omega, h7, by omega, m, s, h5, by omega, fun hm hf x n s' hx hr hc hn => ?_⟩
    obtain ⟨j, h9, h10, h11, h12⟩ := h3 hf x n s' hx hr hc hn
    have : j ≠ i := fun e1 => by
      subst e1; rw [h11.2, hc] at h5; cases h5; rw [hn] at hm; cases hm
    exact ⟨j, by omega, h10, h11, fun j' hj => ⟨(h12 j' hj).1, by have := (h12 j' hj).2; omega⟩⟩
  | @noName c k i id e hn =>
    obtain ⟨_, _, _, _, m, s, h1, h2, _⟩ := seeks e rfl
    have := hn m s h1; omega
  | @itsName c k i id m s e hc hm =>
    obtain ⟨_, _, h1, h2, m', s', h3, h4, _⟩ := seeks e rfl
    rw [hc] at h3; cases h3
    exact h.answer (by rw [e]; rfl) (Nat.le_max_left _ _) (by omega)
      (fun id' h5 => by cases h5; exact ⟨h1, by omega, m, s, hc, by omega, hm⟩) (fun h5 => by cases h5)
  | @otherName c k i id m s e hc hm =>
    obtain ⟨h1, h2, _, _, m', s', h3, h4, h5⟩ := seeks e rfl
    rw [hc] at h3; cases h3
    refine h.goes (by rw [e]; rfl) rfl (Nat.le_max_left _ _) (by omega) ⟨h1, by omega, fun hf x n s' hx hr hc' hn => ?_⟩
    obtain ⟨j, h6, h7, h8, h9⟩ := h5 hm hf x n s' hx hr hc' hn
    exact ⟨j, h6, h7, h8, fun j' hj => ⟨(h9 j' hj).1, by have := (h9 j' hj).2; omega⟩⟩
  | @lock n e hl =>
    obtain ⟨h1, h2⟩ := h.free hl
    have none' : ∀ u, (S.thr u).pc.holds = false := fun u => by
      cases h3 : (S.thr u).pc.holds with
      | false => rfl
      | true => rw [(h.holder u).2 h3] at hl; cases hl
    have hm : max (S.thr t).bound S.lockB = S.mem.now := by omega
    refine ⟨h.mem, fun u => ?_, fun u c => ?_, fun u => ?_, fun u => ?_, fun u hu => ?_, fun u c hu => ?_, fun hu => ?_, h.log⟩
    · show ((S.at t _).thr u).start ≤ ((S.at t _).thr u).bound ∧ ((S.at t _).thr u).bound ≤ S.mem.now
      by_cases e1 : u = t
      · subst e1; rw [at_same]; exact ⟨Nat.le_refl _, Nat.le_of_eq hm⟩
      · rw [at_ne S _ e1]; exact h.bound u
    · show ((S.at t _).thr u).pc.call? = some c → Seeks hash S.mem c ((S.at t _).thr u).start ((S.at t _).thr u).bound ((S.at t _).thr u).pc
      by_cases e1 : u = t
      · subst e1; rw [at_same]; intro _; trivial
      · rw [at_ne S _ e1]; exact h.seeks u c
    · show ((S.at t _).thr u).pc ≠ .panicked
      by_cases e1 : u = t
      · subst e1; rw [at_same]; simp
      · rw [at_ne S _ e1]; exact h.fine u
    · show some t = some u ↔ ((S.at t _).thr u).pc.holds = true
      by_cases e1 : u = t
      · subst e1; rw [at_same]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [at_ne S _ e1, none' u]; exact ⟨fun h3 => absurd (Option.some.inj h3).symm e1, fun h3 => by cases h3⟩
    · cases hu
      show ((S.at t _).thr t).bound = S.mem.now ∧ Holds S.mem ((S.at t _).thr t).pc
      rw [at_same]; exact ⟨hm, h2⟩
    · cases hu
      show ((S.at t _).thr t).pc.call? = some c → ((S.at t _).thr t).start = S.mem.now
      rw [at_same]; intro _; exact hm
    · cases hu
  | @cell n e hl =>
    obtain ⟨ht, h1, h2, h3⟩ := mine e rfl
    obtain ⟨g, gr, ho⟩ := h.mem.cell h2 h3 hl
    exact h.write ht gr g (by show (S.thr t).start ≤ S.mem.now + 1; omega) rfl rfl (by simp) rfl ho
  | @count n id e =>
    obtain ⟨ht, h1, h2, h3, h4⟩ := mine e rfl
    have g : Good hash { S.mem with len := S.mem.len + 1 } :=
      ⟨h.mem.cells, h.mem.one, h.mem.cellT, h.mem.noTab, h.mem.tabT, h.mem.slots, h.mem.once, h.mem.path, h.mem.told, h.mem.cur0,
        h.mem.curs, h.mem.up, h.mem.readyT, h.mem.there, h.mem.half⟩
    have gr : Grow S.mem { S.mem with len := S.mem.len + 1 } :=
      ⟨Nat.le_refl _, fun _ _ _ h => h, fun _ _ h => h, fun _ _ _ => ⟨rfl, rfl⟩, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _,
        fun _ _ => rfl, fun x h5 h6 => absurd h6 (Nat.not_lt.2 h5)⟩
    exact h.write ht gr g hb.1 h1 rfl (by simp) rfl ⟨h2, by show S.mem.len + 1 = _; rw [h3], h4⟩
  | @hasRoom n id s e hs =>
    obtain ⟨ht, h1, h2⟩ := mine e rfl
    exact h.thread (T := { S.thr t with pc := .put n id S.mem.room S.mem.grows }) h.log hb (fun _ h3 => by cases h3) (by simp)
      (by rw [e]; rfl) (fun _ => ⟨h1, h.mem.hasRoom hs h2⟩) (fun _ _ h3 => by cases h3)
  | @makes n id T e hs hT =>
    obtain ⟨ht, h1, h2⟩ := mine e rfl
    obtain ⟨T', h3, g, gr, ho⟩ := h.mem.makes hs h2
    rw [hT] at h3; cases h3
    exact h.write ht gr g (by show (S.thr t).start ≤ S.mem.now + 1; omega) rfl rfl (by simp) rfl ho
  | @noRoomToGrow n id e hs hT =>
    obtain ⟨ht, h1, h2⟩ := mine e rfl
    obtain ⟨T', h3, _⟩ := h.mem.makes hs h2
    rw [hT] at h3; cases h3
  | @put n id k p e hf =>
    obtain ⟨ht, h1, h2⟩ := mine e rfl
    obtain ⟨g, gr, ho⟩ := h.mem.put h2 hf
    exact h.write ht gr g (by show (S.thr t).start ≤ S.mem.now + 1; omega) rfl rfl (by simp) rfl ho
  | @putNew n id k p e hf =>
    obtain ⟨ht, h1, h2⟩ := mine e rfl
    obtain ⟨g, gr, ho⟩ := h.mem.putNew h2 hf
    exact h.write ht gr g (by show (S.thr t).start ≤ S.mem.now + 1; omega) rfl rfl (by simp) rfl ho
  | @noRoom n id k g e hf =>
    obtain ⟨ht, h1, _, _, _, _, _, _, _, h2, _, h3⟩ := mine e rfl
    obtain ⟨p, hp⟩ := (h.mem.table k).room h2 (lt_size (by omega)) (entry (hash n) id)
    rw [hf] at hp; cases hp
  | @store n id k e =>
    obtain ⟨ht, h1, h2⟩ := mine e rfl
    obtain ⟨g, gr, ho⟩ := h.mem.store h2
    exact h.write ht gr g (by show (S.thr t).start ≤ S.mem.now + 1; omega) rfl rfl (by simp) rfl ho
  | @unlock n id e =>
    obtain ⟨ht, h1, h2, h3, s, h4⟩ := mine e rfl
    have other : ∀ u, u ≠ t → (S.thr u).pc.holds = false := fun u hu => by
      cases h5 : (S.thr u).pc.holds with
      | false => rfl
      | true => have := (h.holder u).2 h5; rw [ht] at this; exact absurd (Option.some.inj this).symm hu
    refine ⟨h.mem, fun u => ?_, fun u c => ?_, fun u => ?_, fun u => ?_, fun u hu => ?_, fun u c hu => ?_, fun _ => ⟨h1, h2⟩,
      fun a ha => ?_⟩
    · show ((S.at t _).thr u).start ≤ ((S.at t _).thr u).bound ∧ ((S.at t _).thr u).bound ≤ S.mem.now
      by_cases e1 : u = t
      · subst e1; rw [at_same]; exact hb
      · rw [at_ne S _ e1]; exact h.bound u
    · show ((S.at t _).thr u).pc.call? = some c → Seeks hash S.mem c ((S.at t _).thr u).start ((S.at t _).thr u).bound ((S.at t _).thr u).pc
      by_cases e1 : u = t
      · subst e1; rw [at_same]; intro h5; cases h5
      · rw [at_ne S _ e1]; exact h.seeks u c
    · show ((S.at t _).thr u).pc ≠ .panicked
      by_cases e1 : u = t
      · subst e1; rw [at_same]; simp
      · rw [at_ne S _ e1]; exact h.fine u
    · show (none : Option Nat) = some u ↔ ((S.at t _).thr u).pc.holds = true
      by_cases e1 : u = t
      · subst e1; rw [at_same]; exact ⟨fun h5 => (by cases h5), fun h5 => by cases h5⟩
      · rw [at_ne S _ e1, other u e1]; exact ⟨fun h5 => (by cases h5), fun h5 => by cases h5⟩
    · cases hu
    · cases hu
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨h3, by rw [h1]; exact h.mem.readyT id h3, s, h4, by rw [h1]; exact (h.mem.cellT id n s h4).1⟩
      · exact h.log a ha

theorem Reach.inv (h : Reach hash S) : Inv hash S := by
  induction h with
  | init =>
    have no : ∀ {k p : Nat} {q : Prop}, ({} : Mem N).slot k p ≠ 0 → q := fun h => absurd rfl h
    refine ⟨⟨fun i hi => ?_, fun i j n t t' h => (by cases h), fun i n t h => (by cases h), fun _ _ _ => rfl, fun k s h => (by cases h),
      fun _ _ h => no h, fun _ _ _ _ h => no h.1, fun _ _ h => no h, fun _ _ _ h => no h, rfl, fun k h1 h2 => ?_, fun j k h1 h2 => ?_,
      fun x h => ?_, fun x k h => ?_, Nat.zero_le _⟩, fun t => ⟨Nat.le_refl _, Nat.le_refl _⟩, fun t c h => (by cases h),
      fun t h => (by cases h), fun t => ⟨fun h => (by cases h), fun h => (by cases h)⟩, fun t h => (by cases h), fun t c h => (by cases h),
      fun _ => ⟨rfl, rfl, fun i n t h => (by cases h), fun _ _ => rfl, fun _ => rfl⟩, fun a h => (by cases h)⟩
    · exact absurd hi (Nat.not_lt_zero _)
    · change k ≤ 0 at h2; omega
    · change k ≤ 0 at h2; omega
    · exact absurd h (Nat.not_lt_zero _)
    · exact absurd h (Nat.not_lt_zero _)
  | step _ hs ih => exact ih.step hs

/-! ## What follows -/

/-- **No name gets two ids, and no id two names**, however many threads call `intern`, in whatever order. -/
theorem one_id_each (h : Reach hash S) {n m i j b b'} (h1 : .gave n i b ∈ S.log) (h2 : .gave m j b' ∈ S.log) : n = m ↔ i = j := by
  have inv := h.inv
  obtain ⟨_, _, t, h3, _⟩ := inv.log _ h1
  obtain ⟨_, _, t', h4, _⟩ := inv.log _ h2
  constructor
  · intro e; subst e; exact inv.mem.one i j n t t' h3 h4
  · intro e; subst e; rw [h3] at h4; cases h4; rfl

/-- **What `find` answers is the id of a name that is the one asked for**: `intern` gave that name no other. -/
theorem found_is_right (h : Reach hash S) {a s b id} (h1 : .found a s b (some id) ∈ S.log) :
    ∃ n, a.is n = true ∧ ∀ i b', .gave n i b' ∈ S.log → i = id := by
  obtain ⟨_, n, t, h2, _, h3⟩ := h.inv.log _ h1
  refine ⟨n, h3, fun i b' h4 => ?_⟩
  obtain ⟨_, _, t', h5, _⟩ := h.inv.log _ h4
  exact h.inv.mem.one i id n t' t h5 h2

/-- **Whoever knows that a name has an id finds it**: "none" is for a name that nobody has added, or whose adding the asking
thread can't know of yet. -/
theorem known_is_found (h : Reach hash S) {a n id b s b' r} (hf : a.fair hash) (hn : a.is n = true) (ho : ∀ m, a.is m = true → m = n)
    (h1 : .gave n id b ∈ S.log) (h2 : .found a s b' r ∈ S.log) (hb : b ≤ s) : r = some id := by
  obtain ⟨h3, h4, t, h5, _⟩ := h.inv.log _ h1
  have h6 := h.inv.log _ h2
  cases r with
  | some i =>
    obtain ⟨_, m, t', h7, _, h8⟩ := h6
    rw [ho m h8] at h7
    rw [h.inv.mem.one i id n t' t h7 h5]
  | none =>
    have := h6.2 hf id n t h3 (Nat.le_trans h4 hb) h5
    rw [hn] at this; cases this

/-- **The name of an id is there for whoever got the id**, and is that name (`name_of`); it was written once. -/
theorem name_of (h : Reach hash S) {n id b} (h1 : .gave n id b ∈ S.log) : ∃ t, S.mem.cell id = some (n, t) ∧ t ≤ b := by
  obtain ⟨_, _, t, h2, h3⟩ := h.inv.log _ h1; exact ⟨t, h2, h3⟩

/-- **None of the `expect`s fails**: an entry's id has a name, and a table has room. -/
theorem no_expect_fails (h : Reach hash S) (t : Nat) : (S.thr t).pc ≠ .panicked := h.inv.fine t

end Interner

#print axioms Interner.one_id_each
#print axioms Interner.found_is_right
#print axioms Interner.known_is_found
#print axioms Interner.name_of
#print axioms Interner.no_expect_fails
