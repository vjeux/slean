import TasksAsLeans.Ours1

/-!
# What's left is handed on, both sides: no `sync` one

`Start` is what's known where a hold begins: `φ` has changed the tasks and `fs` are the thread's frames, with the lists to be handed on on top. `onAll`: slean's
`handsOn` is official Lean's loop from there, whatever official Lean's own first step was.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc : Tid → Option Place} {i : Thr} {h0 : LTh L}
  {φ : Tid → Option (Task L V) → Option (Task L V)} {fs : List (LFr L)}

/-- What `φ` is to the line, and that what had a value keeps it. -/
structure Fine (s : LSt M L V) (φ : Tid → Option (Task L V) → Option (Task L V)) : Prop where
  no : ∀ t, s.Has t → φ t none = none
  yes : ∀ t, s.Has t → ∀ x, ∃ y, φ t (some x) = some y ∧ y.kind = x.kind ∧ y.dead = x.dead ∧ y.code = x.code ∧ φ t (some { x with code := none }) = some { y with code := none }
  plain : Plain φ
  val : ∀ t x, s.tasks t = some x → x.val.isSome = true → (φ t (some x)).bind (·.val) = x.val
  /-- Whether a task is a `sync` one it doesn't change. -/
  sync : ∀ (S : LSt M L V), Keeps s S → ∀ u, ((φ u (S.tasks u)).any fun x => !x.dead && x.kind == .sync) = S.isSync u
  /-- Nor does it see whether another task has begun. -/
  same : ∀ (S : LSt M L V), Keeps s S → ∀ u, (φ u (S.tasks u)).bind (·.val) = (φ u (s.tasks u)).bind (·.val)

/-- `S` is `s` with the line worked off, or `s` itself: what the hold needs is asked of both. -/
structure Start (P : Prog M L V) (S : LSt M L V) (φ : Tid → Option (Task L V) → Option (Task L V)) (i : Thr) (h0 : LTh L) (fs : List (LFr L)) : Prop where
  thread : S.threads i = some h0
  lends : h0.lends = false
  /-- With the change made and all that's in the lists in the limbo. (An empty list is on top, so that the thread is there though it may be over.) -/
  good : ∃ loc, (S.then_ φ i (some { frames := .hands [] :: (Line.left fs).2, worker := h0.worker }) 0 0).GoodAt P (Line.left fs).1.flatten loc
  stack : Stack (fun d => φ d (S.tasks d)) i (Line.left fs).2
  calm : ∀ f ∈ (Line.left fs).2, f.calm = true
  begun : ∀ u ∈ running (Line.left fs).2, ∃ x, φ u (S.tasks u) = some x ∧ x.code = none
  /-- None of those that are handed on has the thread `i`. -/
  apart : ∀ u ∈ (Line.left fs).1.flatten, S.threads (u + 1) = none

/-- What's in the lists and the limbo can be divided anew. -/
theorem Start.divide (st : S.Start P φ i h0 fs) {lim' : List Tid} {gs : List (LFr L)} (pm : ((Line.left fs).1.flatten ++ leftOver (Line.left fs).2).Perm (lim' ++ leftOver gs))
    (ru : running gs = running (Line.left fs).2) (sg : Stack (fun d => φ d (S.tasks d)) i gs) (cal : ∀ f ∈ gs, f.calm = true) :
    ∃ loc, (S.then_ φ i (restOf gs h0.worker) 0 0).GoodAt P lim' loc := by
  obtain ⟨loc, g⟩ := st.good
  obtain ⟨loc', g'⟩ := g.split (h0 := { frames := .hands [] :: (Line.left fs).2, worker := h0.worker }) then_own (fs := gs) (gone := none) (lim' := lim') pm (by simp [running, ru]) (fun _ e => by cases e) sg cal
    (fun u hu => st.begun u (ru ▸ hu))
  rw [then_then] at g'
  exact ⟨loc', g'⟩

theorem Start.over (st : S.Start P φ i h0 fs) : ∃ loc, (S.then_ φ i (restOf (Line.left fs).2 h0.worker) 0 0).GoodAt P (Line.left fs).1.flatten loc :=
  st.divide (.refl _) rfl st.stack st.calm

theorem goesAs_then (S : LSt M L V) (_hi : S.threads i = some h0) (φ : Tid → Option (Task L V) → Option (Task L V)) (gs : List (LFr L)) (w : Bool) (ext : List Entry) :
    ({ S with tasks := fun d => φ d (S.tasks d), line := S.line ++ ext } : LSt M L V).goesAs i gs w = S.tr φ (at1 i (restOf gs w)) id ext 0 0 := by
  simp only [goesAs, tr, id, Nat.add_zero]
  congr 1

/-- The worker whose thread is over isn't among the threads any more: its entry settles. -/
theorem worker_split (e : List (LFr L)) (w : Bool) : w.toNat = (if e.isEmpty then 0 else w.toNat) + (e.isEmpty && w).toNat ∧
    restOf e (w && !(e.isEmpty && w)) = restOf e w := by
  cases e with
  | nil => cases w <;> exact ⟨rfl, rfl⟩
  | cons f fs => cases w <;> exact ⟨rfl, rfl⟩

theorem all_hides (f : s.Fine φ) (hi : s.threads i = some h0) (hl : h0.lends = false) (gs : List (LFr L)) (now : List Tid) :
    s.Hides φ i (restOf gs h0.worker) (endEntry now (gs.isEmpty && h0.worker)) 0 0 := by
  have q := endEntry_settle now (gs.isEmpty && h0.worker)
  refine ⟨⟨h0, hi, ?_, ?_, ?_⟩, f.no, f.yes, f.plain, f.val, q.2.2⟩
  · rw [q.2.1, hl]; cases gs <;> rfl
  · rw [q.1]; cases gs <;> cases h0.worker <;> rfl
  · rw [q.1, q.2.1, hl]; cases gs <;> cases h0.worker <;> rfl

theorem all_made (g : s.GoodAt P [] loc) (hi : s.threads i = some h0) (gs : List (LFr L)) :
    (s.then_ φ i (restOf gs h0.worker) 0 0).withTask + (gs.isEmpty && h0.worker).toNat ≤ (s.then_ φ i (restOf gs h0.worker) 0 0).made := by
  have cnt : (s.then_ φ i (restOf gs h0.worker) 0 0).count (·.worker) + ((s.threads i).any (·.worker)).toNat = s.count (·.worker) + ((restOf gs h0.worker).any (·.worker)).toNat := tr_counts g hi (·.worker)
  rw [hi] at cnt; simp only [Option.any_some] at cnt
  have m : s.count (·.worker) + s.back + s.coming ≤ s.made := g.made
  have c : (s.then_ φ i (restOf gs h0.worker) 0 0).coming = s.coming := by unfold coming; rw [then_line]
  show (s.then_ φ i (restOf gs h0.worker) 0 0).count (·.worker) + (s.back + 0) + (s.then_ φ i (restOf gs h0.worker) 0 0).coming + _ ≤ s.made
  rw [c]
  have w : ((restOf gs h0.worker).any (·.worker)).toNat + (gs.isEmpty && h0.worker).toNat = h0.worker.toNat := by cases gs <;> cases h0.worker <;> rfl
  omega

/-- **No `sync` one in the lists: all is handed on.** `first`: official Lean gets from the state with the line worked off to its loop. -/
theorem onAll (g : s.Inv P) (f : s.Fine φ) (a : s.Start P φ i h0 fs) (a' : s.locked.Start P φ i h0 fs)
    (ns : ∀ u ∈ (Line.left fs).1.flatten, s.isSync u = false) (up : Line.upTo s (Line.left fs).1 = ((Line.left fs).1.flatten, none)) (ne : (Line.left fs).1 ≠ [])
    {lk : Option Holder} (ml : Mine ((s.locked.then_ φ i (restOf (Line.left fs).2 h0.worker) 0 0).raw P 0 none) i h0.worker lk)
    (first : Follows P (s.locked.raw P) (loops ((s.locked.then_ φ i (restOf (Line.left fs).2 h0.worker) 0 0).raw P 0 none) i (Line.left fs).1 ((Line.left fs).2.filterMap LFr.abs) h0.worker lk)) :
    ∃ s1, s.handsOn φ i fs = some s1 ∧ Done P i s s1 := by
  obtain ⟨loc, gg⟩ := g.good
  have ⟨w1, w2⟩ := worker_split (Line.left fs).2 h0.worker
  have hiw : s.isWorker i = h0.worker := by simp [isWorker, a.thread]
  have t1 : Line.through1 s (Line.left fs).1 = true := by
    cases h : (Line.left fs).1 with
    | nil => exact absurd h ne
    | cons l ls => rw [h] at ns; exact through1_all ns
  have vl := f.same _ (locked_keeps s)
  have ⟨iv, ab⟩ := finish_ours g (all_hides f a.thread a.lends (Line.left fs).2 (Line.left fs).1.flatten) a.over
    (fun u hu => (f.sync s (.refl s) u).trans (ns u hu)) (all_made gg a.thread (Line.left fs).2) vl true false
  refine ⟨((s.tr φ (at1 i (restOf (Line.left fs).2 h0.worker)) id (endEntry (Line.left fs).1.flatten ((Line.left fs).2.isEmpty && h0.worker)) 0 0).tells true).tellsEarly false, ?_, ?_, iv,
    fun j n => .inl ((all_hides f a.thread a.lends (Line.left fs).2 (Line.left fs).1.flatten).past_told gg n true false)⟩
  · unfold handsOn
    rw [up]
    simp only [hiw, t1]
    rw [goesAs_then s a.thread, w2]
    rfl
  · rw [ab, abs_raw]
    obtain ⟨loc', gQ⟩ := a'.over
    have kp := locked_keeps s
    have il : i ≤ s.locked.nextTask := Nat.le_of_not_lt fun q => by
      obtain ⟨loc2, g2⟩ := gg.go s.line rfl
      have := g2.threads i q
      rw [show (locked.go s.line s).threads i = _ from a'.thread] at this; cases this
    obtain ⟨loc2, g2⟩ := gg.go s.line rfl
    have g2 : s.locked.GoodAt P [] loc2 := g2
    have ni : ∀ u ∈ (Line.left fs).1.flatten, u + 1 ≠ i := fun u hu e => by have n := a'.apart u hu; rw [e, a'.thread] at n; cases n
    have th := through_all gQ (then_line.trans (locked_line s)) a'.stack then_own il w1 (all_made g2 a'.thread (Line.left fs).2)
      (fun u hu => (f.sync _ kp u).trans ((kp.isSync u).trans (ns u hu))) ni ne ml
    have oth : ∀ u ∈ (Line.left fs).1.flatten, (s.locked.then_ φ i (restOf (Line.left fs).2 h0.worker) 0 0).threads (u + 1) = none ∧ u < (s.locked.then_ φ i (restOf (Line.left fs).2 h0.worker) 0 0).nextTask := fun u hu => by
      have lu := (gQ.mem .limbo u).mp hu
      obtain ⟨x, hx, _⟩ := gQ.task u _ lu
      exact ⟨gQ.own u _ lu (by simp), (gQ.there u).mp (by simp [hx])⟩
    have cm := works1_tellBy (S := s.locked.then_ φ i (restOf (Line.left fs).2 h0.worker) 0 0) (tellG_new (s.locked.then_ φ i (restOf (Line.left fs).2 h0.worker) 0 0).has true false)
      (fun t => (s.locked.then_ φ i (restOf (Line.left fs).2 h0.worker) 0 0).threads (t + 1) = none ∧ t < (s.locked.then_ φ i (restOf (Line.left fs).2 h0.worker) 0 0).nextTask)
      (fun p t ht => gQ.has_thread (.inl ⟨p, ht⟩)) (fun _ h => h) { free := (Line.left fs).1.flatten, settle := (Line.left fs).2.isEmpty && h0.worker } oth
    rw [cm] at th
    exact Follows.by_ first th

end Tasks.LSt

#print axioms Tasks.LSt.onAll
