import TasksAsLeans.Woken

/-!
# The invariant through the stages of an end

An end is up to three changes, one after the other: a value is stored (`GoodAt.valued`), what's handed on leaves the thread's lists (`GoodAt.regroup`), and a
`sync` one begins on the thread (`GoodAt.beginsOn`). In between some tasks are in the limbo.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place} {i : Thr} {h0 : LTh L}

/-- What the thread is as it goes on with `fs`: over, if nothing's left. -/
def restOf (fs : List (LFr L)) (w : Bool) : Option (LTh L) := if fs.isEmpty then none else some { frames := fs, worker := w }

theorem restOf_elim (fs : List (LFr L)) (w : Bool) (q : List (LFr L) → List Tid) (e : q [] = []) : (restOf fs w).elim [] (fun h => q h.frames) = q fs := by
  cases fs with
  | nil => exact e.symm
  | cons f fs => rfl

theorem restOf_some {fs : List (LFr L)} {w : Bool} {y : LTh L} (e : restOf fs w = some y) : fs ≠ [] ∧ y = { frames := fs, worker := w } := by
  unfold restOf at e; split at e
  · cases e
  · next h => cases e; exact ⟨by simpa [List.isEmpty_iff] using h, rfl⟩

theorem then_then (φ1 φ2 : Tid → Option (Task L V) → Option (Task L V)) (h1 h2 : Option (LTh L)) :
    (s.then_ φ1 i h1 0 0).then_ φ2 i h2 0 0 = s.then_ (fun d y => φ2 d (φ1 d y)) i h2 0 0 := by
  simp only [then_, tr, id, List.append_nil, Nat.add_zero]
  congr 1; funext j; simp only [at1]; split <;> rfl

/-- No more workers have a task than before, if `i` is one only if it was. -/
theorem then_made {φ : Tid → Option (Task L V) → Option (Task L V)} {h : Option (LTh L)} {δ : Nat} {lim : List Tid} (g : s.GoodAt P lim loc) (hi : s.threads i = some h0)
    (e : (h.any (·.worker)).toNat ≤ h0.worker.toNat) : (s.then_ φ i h δ 0).withTask ≤ s.made := by
  have cnt : (s.then_ φ i h δ 0).count (·.worker) + ((s.threads i).any (·.worker)).toNat = s.count (·.worker) + (h.any (·.worker)).toNat := tr_counts g hi (·.worker)
  rw [hi] at cnt; simp only [Option.any_some] at cnt
  have m : s.count (·.worker) + s.back + s.coming ≤ s.made := g.made
  have c : (s.then_ φ i h δ 0).coming = s.coming := by unfold coming; rw [then_line]
  show (s.then_ φ i h δ 0).count (·.worker) + (s.back + 0) + (s.then_ φ i h δ 0).coming ≤ s.made
  rw [c]; omega

/-- A list of tasks goes from one place to another. -/
theorem placed_list {a a' : Place → List Tid} (m : ∀ pl t, t ∈ a pl ↔ loc t = some pl) (n : ∀ pl, (a pl).Nodup) {A B : Place} (ne : A ≠ B) {l q1 q2 : List Tid}
    (e1 : a A = l ++ q1) (e2 : a' A = q1) (e3 : a B = q2) (e4 : a' B = l ++ q2) (others : ∀ pl, pl ≠ A → pl ≠ B → a' pl = a pl) :
    (∀ pl u, u ∈ a' pl ↔ (if l.contains u then some B else loc u) = some pl) ∧ ∀ pl, (a' pl).Nodup := by
  have la : ∀ u ∈ l, loc u = some A := fun u hu => (m A u).mp (by rw [e1]; exact List.mem_append_left _ hu)
  have nA := n A
  rw [e1] at nA
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp nA
  constructor
  · intro pl u
    by_cases hu : u ∈ l
    · have c : l.contains u = true := by simpa using hu
      simp only [c, ↓reduceIte, Option.some.injEq]
      by_cases h1 : pl = B
      · subst h1; simp [e4, hu]
      · by_cases h2 : pl = A
        · subst h2; rw [e2]; exact ⟨fun h => absurd rfl (n3 u hu u h), fun h => absurd h.symm h1⟩
        · rw [others pl h2 h1, m, la u hu]; simp only [Option.some.injEq]; exact ⟨fun h => absurd h.symm h2, fun h => absurd h.symm h1⟩
    · have c : l.contains u = false := by simpa using hu
      simp only [c, Bool.false_eq_true, ↓reduceIte]
      rw [← m]
      by_cases h1 : pl = B
      · subst h1; rw [e4, e3]; simp [hu]
      · by_cases h2 : pl = A
        · subst h2; rw [e2, e1]; simp [hu]
        · rw [others pl h2 h1]
  · intro pl
    by_cases h1 : pl = B
    · subst h1
      rw [e4]
      refine List.nodup_append.mpr ⟨n1, e3 ▸ n pl, fun u hu w hw e => ?_⟩
      subst e
      have := (m pl u).mp (by rw [e3]; exact hw)
      rw [la u hu] at this; exact ne (Option.some.inj this)
    · by_cases h2 : pl = A
      · subst h2; rw [e2]; exact n2
      · rw [others pl h2 h1]; exact n pl

/-- One that runs on `i` is over with it, if there's one. -/
theorem placed_over {a : Place → List Tid} (m : ∀ pl t, t ∈ a pl ↔ loc t = some pl) (n : ∀ pl, (a pl).Nodup) {A : Place} {gone : Option Tid} {q : List Tid} (e : a A = gone.toList ++ q) :
    (∀ pl u, u ∈ (if pl = A then q else a pl) ↔ (if gone = some u then none else loc u) = some pl) ∧ ∀ pl, (if pl = A then q else a pl).Nodup := by
  cases gone with
  | none =>
    have e' : a A = q := e
    have : ∀ pl, (if pl = A then q else a pl) = a pl := fun pl => by
      split
      · next h => subst h; exact e'.symm
      · rfl
    refine ⟨fun pl u => ?_, fun pl => ?_⟩
    · rw [this]; simp only [reduceCtorEq, ↓reduceIte]; exact m pl u
    · rw [this]; exact n pl
  | some t =>
    have p := placed_gone (a := a) (a' := fun pl => if pl = A then q else a pl) m n (t := t) (src := A) ⟨[], q, e, by simp⟩ fun pl h => by simp [h]
    refine ⟨fun pl u => ?_, p.2⟩
    rw [p.1 pl u]
    simp only [upd, Option.some.injEq]
    by_cases h : u = t
    · subst h; simp
    · have h' : ¬ t = u := fun e => h e.symm
      simp [h, h']

/-- The thread goes on with less than it was at. -/
theorem ThreadOk.rest {T : Table L V} (ok : ThreadOk P T i h0) {fs : List (LFr L)} (st : Stack T i fs) (cal : ∀ f ∈ fs, f.calm = true)
    (bg : ∀ u ∈ running fs, ∃ x, T u = some x ∧ x.code = none) (y : LTh L) (e : restOf fs h0.worker = some y) : ThreadOk P T i y := by
  obtain ⟨ne, rfl⟩ := restOf_some e
  exact ⟨ne, st, fun f hf => cal f (List.mem_of_mem_tail hf), (calm_running cal).mpr bg, ok.worker, ⟨rfl, rfl, rfl⟩, ok.plain⟩

/-- Where the tasks are after `l` has left the thread's lists for the limbo, and `gone` is over. -/
def cutLoc (loc : Tid → Option Place) (gone : Option Tid) (l : List Tid) (u : Tid) : Option Place := if l.contains u then some .limbo else if gone = some u then none else loc u

/-- **What's handed on leaves the thread's lists,** and a dead task is over with it (`gone`). -/
theorem GoodAt.regroup (g : s.GoodAt P [] loc) (hi : s.threads i = some h0) {fs : List (LFr L)} {l : List Tid} {gone : Option Tid} (lo : leftOver h0.frames = l ++ leftOver fs)
    (ru : running h0.frames = gone.toList ++ running fs) (gd : ∀ t, gone = some t → (s.tasks t).any (·.dead) = true) (st : Stack s.tasks i fs) (cal : ∀ f ∈ fs, f.calm = true)
    (bg : ∀ u ∈ running fs, ∃ x, s.tasks u = some x ∧ x.code = none) :
    (s.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).GoodAt P l (cutLoc loc gone l) := by
  have la : ∀ u ∈ l, loc u = some (.left i) := fun u hu => (g.mem (.left i) u).mp (by simp [at_, hi, lo, hu])
  have lg : ∀ u, gone = some u → loc u = some (.runs i) := fun u e => (g.mem (.runs i) u).mp (by simp [at_, hi, ru, e])
  have p1 := placed_over g.mem g.nodup (A := .runs i) (gone := gone) (q := running fs) (by simp [at_, hi, ru])
  have p2 := placed_list (a' := (s.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).at_ l) p1.1 p1.2 (A := .left i) (B := .limbo) (by simp) (l := l) (q1 := leftOver fs) (q2 := [])
    (by simp [at_, hi, lo]) (by rw [then_at]; simp only [↓reduceIte]; exact restOf_elim fs _ leftOver rfl) (by simp [at_]) (by rw [then_at]; simp) fun pl n1 n2 => by
      rw [then_at]
      cases pl with
      | limbo => exact absurd rfl n2
      | left j =>
        have nj : j ≠ i := fun e => n1 (e ▸ rfl)
        simp [nj]
      | runs j =>
        by_cases nj : j = i
        · subst nj; simp only [↓reduceIte]; exact restOf_elim fs _ running rfl
        · simp [nj]
      | _ => rfl
  have ok := g.thread i h0 hi
  have ow : ∀ u pl, loc u = some pl → pl ≠ .runs (u + 1) → (s.then_ (fun _ y => y) i (restOf fs h0.worker) 0 0).threads (u + 1) = none := fun u pl h1 h2 => by
    have n := g.own u pl h1 h2
    rw [then_other fun e => by rw [e, hi] at n; cases n]; exact n
  refine g.then_ hi (fun u => gone = some u ∨ u ∈ l) none p2 (same_later _) (fun _ e => by cases e) (fun u n => ⟨?_, rfl, fun y _ => ⟨y, rfl, rfl, rfl, fun _ => id, fun _ => .inr rfl⟩⟩)
    (fun u c => ?_) (fun d h1 h2 => absurd h2 (Nat.not_lt_of_le h1)) (fun y hy => ok.rest st cal bg y hy) ?_
  · have c : l.contains u = false := by simpa using fun h => n (.inr h)
    have c2 : ¬ gone = some u := fun h => n (.inl h)
    unfold cutLoc; rw [c]; simp [c2]
  · -- those that have moved
    have here : ∃ x pl, s.tasks u = some x ∧ loc u = some pl := by
      rcases c with c | c
      · obtain ⟨x, hx, _⟩ := g.task u _ (lg u c); exact ⟨x, _, hx, lg u c⟩
      · obtain ⟨x, hx, _⟩ := g.task u _ (la u c); exact ⟨x, _, hx, la u c⟩
    obtain ⟨x, pl, hx, hl⟩ := here
    refine ⟨(g.there u).mp (by simp [hx]), x, hx, g.over u x hx, g.promise u x hx, g.dead u x hx, fun hn => ?_, fun pl' hp => ?_, fun pl' hp hn => ?_⟩
    · unfold cutLoc at hn
      split at hn
      · cases hn
      · split at hn
        · next h =>
          have := gd u h
          rw [hx] at this; exact g.dead u x hx this
        · rw [hl] at hn; cases hn
    · unfold cutLoc at hp
      split at hp
      · next h =>
        cases hp
        have hu : u ∈ l := by simpa using h
        obtain ⟨x', hx', a1, a2, a3⟩ := g.task u _ (la u hu)
        rw [hx] at hx'; cases hx'
        exact ⟨a1, a2, a3⟩
      · next h =>
        split at hp
        · cases hp
        · next h' => exact absurd c (by rintro (c | c); exact h' c; exact h (by simpa using c))
    · unfold cutLoc at hp
      split at hp
      · next h => exact ow u _ (la u (by simpa using h)) (by simp)
      · next h =>
        split at hp
        · cases hp
        · exact ow u pl' hp hn
  · exact then_made g hi (by unfold restOf; split <;> simp)

/-- The table with `t` begun. -/
def starts1 (t : Tid) : Tid → Option (Task L V) → Option (Task L V) := fun d y => if d = t then y.map fun y => { y with code := none } else y

theorem starts1_later (T : Table L V) (t : Tid) : TLater T (fun d => starts1 t d (T d)) (some t) := fun u y hy => by
  by_cases e : u = t
  · subst e; exact ⟨{ y with code := none }, by simp [starts1, hy], rfl, id, fun n => absurd rfl n⟩
  · exact ⟨y, by simp [starts1, e, hy], rfl, id, fun _ => .refl y⟩

/-- **A `sync` one out of the limbo begins on the thread `i`,** above what that's at. -/
theorem GoodAt.beginsOn {lim : List Tid} {t : Tid} (g : s.GoodAt P (t :: lim) loc) (hi : s.threads i = some h0) (_hw : h0.waits = none) (sy : (s.tasks t).any (·.kind == .sync) = true)
    {l : L} {gs : List (LFr L)} (hg : gs ≠ []) (r1 : running gs = running h0.frames) (r2 : leftOver gs = leftOver h0.frames) (st : Stack s.tasks i gs) (cal : ∀ f ∈ gs, f.calm = true)
    (bg : ∀ u ∈ running gs, ∃ x, s.tasks u = some x ∧ x.code = none) :
    (s.then_ (starts1 t) i (some { frames := .runs (some t) l :: gs, worker := h0.worker }) 0 0).GoodAt P lim (upd loc t (some (.runs i))) := by
  have lt : loc t = some .limbo := (g.mem .limbo t).mp (by simp [at_])
  obtain ⟨x, hx, hv, hp, hc⟩ := g.task t _ lt
  have ok := g.thread i h0 hi
  have la := starts1_later s.tasks t
  have il : i ≤ s.nextTask := Nat.le_of_not_lt fun q => by have := g.threads i q; rw [hi] at this; cases this
  have ltn : t < s.nextTask := (g.there t).mp (by simp [hx])
  have dp : ∀ u, ((starts1 t u (s.tasks u)).elim [] fun y => y.deps) = s.depsOf u := fun u => by
    unfold starts1 depsOf; split
    · next e => subst e; rw [hx]; rfl
    · rfl
  have pm := placed_move (a := s.at_ (t :: lim)) (a' := (s.then_ (starts1 t) i (some { frames := .runs (some t) l :: gs, worker := h0.worker }) 0 0).at_ lim) (loc := loc) g.mem g.nodup (t := t)
    (src := .limbo) (to := .runs i) (by simp) ⟨[], lim, by simp [at_], by rw [then_at]; rfl⟩
    ⟨[], running h0.frames, by simp [at_, hi], by rw [then_at]; simp [running, r1]⟩ fun pl n1 n2 => by
      rw [then_at]
      cases pl with
      | limbo => exact absurd rfl n1
      | dep u => exact dp u
      | left j =>
        dsimp only; split
        · next e => subst e; simp only [at_, hi, Option.elim_some, leftOver]; exact r2
        · rfl
      | runs j =>
        dsimp only; split
        · next e => exact absurd (e ▸ rfl) n2
        · rfl
      | _ => rfl
  have tn : starts1 t t (s.tasks t) = some { x with code := none } := by simp [starts1, hx]
  refine g.next (· = t) (some t) pm la (fun u e => Option.some.inj e) (Nat.le_refl _) (fun u n => ⟨by simp [upd, n], fun e => by show starts1 t u (s.tasks u) = none; simp [starts1, n, e], fun y hy =>
      ⟨y, by show starts1 t u (s.tasks u) = _; simp [starts1, n, hy], rfl, rfl, fun _ => id, fun _ => .inr rfl⟩⟩) (fun u e => ?_) (fun d h1 h2 => absurd h2 (Nat.not_lt_of_le h1)) (fun j => ?_) (then_made g hi (Nat.le_refl _))
  · subst e
    refine ⟨ltn, { x with code := none }, tn, fun e => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun pl e => ?_, fun pl _ _ => ?_⟩
    · have e' : x.val.isSome = true := e
      rw [hv] at e'; cases e'
    · simp only [upd, ↓reduceIte, Option.some.injEq] at e; subst e
      exact ⟨hv, hp, trivial⟩
    · have n := g.own u _ lt (by simp)
      rw [then_other fun e => by rw [e, hi] at n; cases n]; exact n
  · by_cases ej : j = i
    · subst ej
      refine .inr ⟨.inr il, fun y hy => ?_, fun u _ e pl hl n => ?_⟩
      · rw [then_own] at hy; cases hy
        have pc : Table.pool (fun d => starts1 t d (s.tasks d)) (some (j - 1)) = Table.pool s.tasks (some (j - 1)) ∨ j = 0 := by
          by_cases z : j = 0
          · exact .inr z
          · exact .inl (la.pool fun u hu => by cases hu; exact g.its hi z)
        refine ⟨by simp, ⟨.inl ⟨?_, hg⟩, la.stack st⟩, cal, ?_, ?_, ⟨rfl, rfl, rfl⟩, fun z => ?_⟩
        · show (starts1 t t (s.tasks t)).any _ = true
          rw [tn]; rw [hx] at sy; exact sy
        · intro u hu
          rcases List.mem_cons.mp (show u ∈ t :: running gs from hu) with e | e
          · subst e; exact ⟨{ x with code := none }, tn, rfl⟩
          · by_cases n : u = t
            · subst n; exact ⟨{ x with code := none }, tn, rfl⟩
            · obtain ⟨y, hy, hc'⟩ := bg u e
              exact ⟨y, by show starts1 t u (s.tasks u) = _; simp [starts1, n, hy], hc'⟩
        · refine ok.worker.trans ?_
          rcases pc with e | e
          · rw [show Table.pool (s.then_ (starts1 t) j (some { frames := .runs (some t) l :: gs, worker := h0.worker }) 0 0).tasks (some (j - 1)) = _ from e]
          · subst e; rfl
        · have k := la.kind (g.its hi z)
          have q := ok.plain z
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (g.its hi z)
          obtain ⟨y', hy', ky, _⟩ := la _ y hy
          show (starts1 t (j - 1) (s.tasks (j - 1))).any _ = false
          have hy2 : starts1 t (j - 1) (s.tasks (j - 1)) = some y' := hy'
          rw [hy2]; rw [hy] at q; simp only [Option.any_some, ky] at q ⊢; exact q
      · have := g.own u pl hl (by rw [e]; exact n)
        rw [e, hi] at this; cases this
    · refine .inl ⟨then_other ej, fun y hy u hu e => ?_⟩
      cases e
      rw [then_other ej] at hy
      have := g.runs_there hy hu
      rw [lt] at this; cases this

end Tasks.LSt

#print axioms Tasks.LSt.GoodAt.regroup
#print axioms Tasks.LSt.GoodAt.beginsOn
