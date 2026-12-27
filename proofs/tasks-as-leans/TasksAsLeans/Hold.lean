import TasksAsLeans.Ends
import TasksAsLeans.Drain

/-!
# The whole hold of an end that sets no `sync` task free

Official Lean stores the value, hands on all lists, and the worker looks at the queue; the workers that were made come one by one. slean's state after that is
`works1` of the entry, on the state with the value stored.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V}

/-- Where the thread `i` is there already as it goes on, `rests` is only who has the lock. -/
theorem rests_at {i : Thr} {below : List (Frame L)} {w : Bool}
    (h : (s.threads i).bind (s.thread P) = if below.isEmpty then none else some { frames := below, worker := w }) (k : Nat) :
    rests (s.raw P k none) i below w = s.raw P k (if below.isEmpty && w then some .looker else none) := by
  simp only [rests, raw]
  congr 1
  funext j; simp only [upd]; split
  · next e => subst e; exact h.symm
  · rfl

theorem none_is (w : Bool) : s.none_ w = decide (s.made - 0 ≤ s.withTask + w.toNat) := by
  unfold LSt.none_; simp

/-- `hand` keeps the queue in order, if what's queued is new to it. -/
theorem hand_queue {i : Thr} (new : Bool) {t : Tid} {ts : List Tid} (q : s.Queue) (fr : s.Free i (t :: ts)) (nq : ∀ p, ∀ u ∈ t :: ts, u ∉ s.queue p) :
    (s.hand new t).Queue ∧ ∀ p, ∀ u ∈ ts, u ∉ (s.hand new t).queue p := by
  obtain ⟨nd, all⟩ := fr
  obtain ⟨q, qt⟩ := id q
  obtain ⟨n1, n2, x, hx, live, no⟩ := all t (List.mem_cons_self ..)
  have ⟨nt, nd'⟩ := List.nodup_cons.mp nd
  cases hd : x.dead with
  | true =>
    have : s.hand new t = s := by unfold hand; simp [hx, hd]
    rw [this]; exact ⟨⟨q, qt⟩, fun p u hu => nq p u (List.mem_cons_of_mem _ hu)⟩
  | false =>
    have started : ∀ (kd : ∀ p, x.kind ≠ .queued p), s.hand new t = s ∨ s.hand new t = s.ownThread t := fun kd => by
      have hc := live hd
      cases hk : x.kind with
      | queued p => exact absurd hk (kd p)
      | dedicated => right; unfold hand; simp [hx, hd, hk, hc]
      | sync => left; unfold hand; simp [hx, hd, hk]
    by_cases hq : ∃ p, x.kind = .queued p
    · obtain ⟨p, hk⟩ := hq
      have hl := hand_live (new := new) (late := false) hx (.inl hd) hk
      have tk : (s.hand new t).tasks = s.tasks := by rw [hl]; exact one_tasks s new _
      have qe : (s.hand new t).queue = upd s.queue p (s.queue p ++ [t]) := by rw [hl]
      have th : (s.hand new t).threads = s.threads := by rw [hl]; unfold one; split <;> rfl
      refine ⟨⟨fun p' => ?_, fun p' u hu => ?_⟩, fun p' u hu => ?_⟩
      · rw [qe, tk]
        by_cases e : p' = p
        · subst e
          simp only [upd, ↓reduceIte]
          refine ⟨List.nodup_append.mpr ⟨(q p').1, by simp, fun a ha b hb e => ?_⟩, fun u hu => ?_⟩
          · simp only [List.mem_singleton] at hb; subst hb; subst e
            exact nq p' a (List.mem_cons_self ..) ha
          · rcases List.mem_append.mp hu with hu | hu
            · exact (q p').2 u hu
            · cases List.mem_singleton.mp hu; exact ⟨x, hx, hk, live⟩
        · simp only [upd, e, ↓reduceIte]; exact q p'
      · rw [th]; rw [qe] at hu
        by_cases e : p' = p
        · subst e; simp only [upd, ↓reduceIte] at hu
          rcases List.mem_append.mp hu with hu | hu
          · exact qt p' u hu
          · cases List.mem_singleton.mp hu; exact no
        · simp only [upd, e, ↓reduceIte] at hu; exact qt p' u hu
      · rw [qe]
        by_cases e : p' = p
        · subst e
          simp only [upd, ↓reduceIte, List.mem_append, List.mem_singleton, not_or]
          exact ⟨nq p' u (List.mem_cons_of_mem _ hu), fun e => nt (e ▸ hu)⟩
        · simp only [upd, e, ↓reduceIte]; exact nq p' u (List.mem_cons_of_mem _ hu)
    · rcases started fun p hk => hq ⟨p, hk⟩ with hh | hh
      · rw [hh]; exact ⟨⟨q, qt⟩, fun p u hu => nq p u (List.mem_cons_of_mem _ hu)⟩
      · rw [hh]; exact ⟨Queue.ownThread ⟨q, qt⟩ (fun p => nq p t (List.mem_cons_self ..)), fun p u hu => nq p u (List.mem_cons_of_mem _ hu)⟩

theorem Free.tail {i : Thr} {new : Bool} {t : Tid} {ts : List Tid} (fr : s.Free i (t :: ts)) : (s.hand new t).Free i ts := by
  obtain ⟨nd, all⟩ := fr
  have ⟨nt, nd'⟩ := List.nodup_cons.mp nd
  obtain ⟨n1, n2, x, hx, live, no⟩ := all t (List.mem_cons_self ..)
  refine ⟨nd', fun u hu => ?_⟩
  obtain ⟨a1, a2, y, a3, a4, a5⟩ := all u (List.mem_cons_of_mem _ hu)
  have ne : u ≠ t := fun e => nt (e ▸ hu)
  unfold hand
  simp only [hx]
  split
  · exact ⟨a1, a2, y, a3, a4, a5⟩
  · split
    · have ot : (s.one new (s.max + s.lent)).threads = s.threads ∧ (s.one new (s.max + s.lent)).nextTask = s.nextTask := by unfold one; split <;> exact ⟨rfl, rfl⟩
      exact ⟨a1, by show u < (s.one new _).nextTask; rw [ot.2]; exact a2, y, by show (s.one new _).tasks u = _; rw [one_tasks]; exact a3, a4,
        by show (s.one new _).threads _ = _; rw [ot.1]; exact a5⟩
    · split
      · have e : u + 1 ≠ t + 1 := fun e => ne (Nat.succ.inj e)
        exact ⟨a1, a2, y, a3, a4, by simp only [LSt.ownThread, upd, e, ↓reduceIte]; exact a5⟩
      · exact ⟨a1, a2, y, a3, a4, a5⟩
    · exact ⟨a1, a2, y, a3, a4, a5⟩

theorem hand_thread {i : Thr} {new : Bool} {t : Tid} (n : t + 1 ≠ i) {late : Bool} : (s.hand new t late).threads i = s.threads i := by
  unfold hand
  split
  · rfl
  · split
    · rfl
    · split
      · show (s.one new _).threads i = _; unfold one; split <;> rfl
      · split
        · simp only [LSt.ownThread, upd, Ne.symm n, ↓reduceIte]
        · rfl
      · rfl

theorem hands_queue {i : Thr} (new : Bool) : ∀ (ts : List Tid) (s : LSt M L V), s.Queue → s.Free i ts → (∀ p, ∀ u ∈ ts, u ∉ s.queue p) →
    (ts.foldl (fun s t => s.hand new t) s).Queue ∧ (ts.foldl (fun s t => s.hand new t) s).threads i = s.threads i
  | [], _, q, _, _ => ⟨q, rfl⟩
  | t :: ts, s, q, fr, nq => by
    have ⟨q', nq'⟩ := hand_queue new q fr nq
    have ⟨a, b⟩ := hands_queue new ts (s.hand new t) q' fr.tail nq'
    exact ⟨a, b.trans (hand_thread (fr.2 t (List.mem_cons_self ..)).1)⟩

theorem mark_room : s.mark.room = s.room := by
  unfold LSt.room LSt.busy LSt.count LSt.coming LSt.leaving LSt.returning LSt.mark tr
  simp only [mark_any (fun h => h.worker && !h.lends) fun _ _ => rfl, List.append_nil, Nat.add_zero]

theorem mark_first : s.mark.first = s.first.map fun (t, s) => (t, s.mark) := tr_first

/-- What starts at the end of a hold is the same if those who wait are told before. -/
theorem mark_allLeave (s : LSt M L V) : s.mark.allLeave = s.allLeave.mark := by
  unfold LSt.allLeave; rw [mark_same.1, show s.mark.shut = s.shut from rfl]; split <;> rfl

theorem mark_starts : ∀ (n : Nat) (s : LSt M L V), starts.go n s.mark = (starts.go n s).mark
  | 0, s => mark_allLeave s
  | n + 1, s => by
    unfold starts.go
    have hi : s.mark.idle = s.idle := by unfold LSt.idle; rw [mark_same.1, mark_same.2.1]
    rw [mark_room, hi, mark_first]
    split
    · rfl
    · cases s.first with
      | none => exact mark_allLeave s
      | some b =>
        obtain ⟨t, s1⟩ := b
        simp only [Option.map_some]
        rw [show s1.mark.tasks = s1.tasks from rfl, mark_begins]
        split
        · exact mark_starts n s1
        · cases s1.begins t with
          | none => rfl
          | some b => simp only [Option.map_some, mark_add]; exact mark_starts n _

/-- Told, if it's so. -/
def markIf (b : Bool) (s : LSt M L V) : LSt M L V := if b then s.mark else s

theorem markIf_starts (b : Bool) (n : Nat) (s : LSt M L V) : starts.go n (s.markIf b) = (starts.go n s).markIf b := by
  cases b
  · rfl
  · exact mark_starts n s

/-- The thread `i` is as it goes on, and waits for nothing. -/
structure GoesOn (P : Prog M L V) (s : LSt M L V) (i : Thr) (below : List (Frame L)) (w : Bool) : Prop where
  at_ : (s.threads i).bind (s.thread P) = if below.isEmpty then none else some { frames := below, worker := w }
  quiet : ∀ h, s.threads i = some h → h.waits = none ∧ h.told = false

theorem GoesOn.markIf {i : Thr} {below : List (Frame L)} {w : Bool} (g : s.GoesOn P i below w) (b : Bool) : (s.markIf b).GoesOn P i below w := by
  cases b with
  | false => exact g
  | true =>
    have e : s.mark.threads i = s.threads i := by
      show (s.threads i).map _ = _
      cases h : s.threads i with
      | none => rfl
      | some x => have ⟨a, b⟩ := g.quiet x h; cases x; simp_all
    exact ⟨by show (s.mark.threads i).bind (s.thread P) = _; rw [e]; exact g.at_, by show ∀ h, s.mark.threads i = some h → _; rw [e]; exact g.quiet⟩

theorem GoesOn.of {i : Thr} {below : List (Frame L)} {w : Bool} (g : s.GoesOn P i below w) {s' : LSt M L V} (k : Keeps s s') (e : s'.threads i = s.threads i) :
    s'.GoesOn P i below w := ⟨by rw [e, show s'.thread P = s.thread P from funext fun x => thread_keeps k x]; exact g.at_, by rw [e]; exact g.quiet⟩

theorem Shape.markIf (g : s.Shape P) (b : Bool) : (s.markIf b).Shape P := by cases b; exact g; exact g.mark

/-- Once all is handed on: the workers look at the queue, `k'` new ones among them, and the one whose task has ended. -/
theorem rest_followed {S : LSt M L V} {i : Thr} {k' : Nat} {below : List (Frame L)} {w : Bool} (b : Bool) (a4 : S.Shape P) (a5 : S.line = [])
    (q' : S.Queue) (th : S.GoesOn P i below w) (hk : k' ≤ S.made - S.withTask) (hk' : below = [] → w = true → k' + 1 ≤ S.made - S.withTask) :
    Follows P (rests ((S.markIf b).raw P k' none) i below w) (((starts.go S.queued S).markIf b).raw P) := by
  have m1 : (S.markIf b).withTask = S.withTask := by cases b; rfl; exact mark_same.1
  have m2 : (S.markIf b).made = S.made := by cases b <;> rfl
  have m3 : (S.markIf b).line = [] := by cases b; exact a5; show S.line ++ [] = []; rw [a5]; rfl
  have m4 : (S.markIf b).Queue := by
    cases b
    · exact q'
    · exact ⟨q'.1, fun p t ht => by show (S.threads (t + 1)).map _ = none; rw [q'.2 p t ht]; rfl⟩
  have m5 : (S.markIf b).queued = S.queued := by cases b <;> rfl
  rw [rests_at (th.markIf b).at_, ← markIf_starts, ← m5]
  have d := drain (P := P) (S.markIf b).queued (S.markIf b) (Nat.le_refl _) (a4.markIf b) m4 m3 k'
  rw [m1, m2] at d
  cases hw : (below.isEmpty && w) with
  | false => exact d.1 hk
  | true =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hw
    exact d.2 (hk' hw.1 hw.2)

/-- What's needed of the state in which a hold begins; the thread `i` is there as it goes on after it, with `below`. -/
structure Ready (P : Prog M L V) (s : LSt M L V) (i : Thr) (below : List (Frame L)) (w se : Bool) : Prop where
  shape : s.Shape P
  line : s.line = []
  goes : s.GoesOn P i below w
  aside : s.Aside i w se
  queue : s.Queue
  /-- No more workers have a task than there are. -/
  made : s.withTask + se.toNat ≤ s.made
  seat : below = [] → w = true → se = true

/-- What's handed on, of the state in which that begins. -/
structure Handed (s : LSt M L V) (i : Thr) (l : List Tid) : Prop where
  free : s.Free i l
  plain : ∀ t ∈ l, s.isSync t = false
  notQueued : ∀ p, ∀ u ∈ l, u ∉ s.queue p

/-- Any entry: one worker more, perhaps, then what's handed on, then what starts. -/
theorem works1_any (e : Entry) :
    s.works1 e = starts.go (e.free.foldl (fun a t => a.hand (s.none_ e.settle) t e.late) (s.spare (s.none_ e.settle) e)).queued
      (e.free.foldl (fun a t => a.hand (s.none_ e.settle) t e.late) (s.spare (s.none_ e.settle) e)) := rfl

theorem works1_is (l : List Tid) (se : Bool) :
    s.works1 { free := l, settle := se } = starts.go (l.foldl (fun a t => a.hand (s.none_ se) t) s).queued (l.foldl (fun a t => a.hand (s.none_ se) t) s) := rfl

/-- **The whole hold of an end that sets no `sync` task free:** official Lean gets to where slean is with the entry worked off, but that those who wait are
told. -/
theorem hold_followed {i : Thr} {below : List (Frame L)} {w se : Bool}
    (g : s.Ready P i below w se) (hf : ∀ q fs, below ≠ .hands q :: fs) (ls : List (List Tid)) (l : List Tid) (o lk : Option Holder) (hl : Mine (s.raw P 0 o) i w lk) (f : s.Handed i (l ++ ls.flatten)) :
    By P (.thread i) (handing (s.raw P 0 o) i l (ls.map .hands ++ below) w lk) ((s.works1 { free := l ++ ls.flatten, settle := se }).mark.raw P) := by
  obtain ⟨k', fo, a1, a2, a3, a4, a5, a6⟩ := lists_followed (P := P) i below hf w se (s.none_ se) ls l s 0 o lk hl g.shape g.line g.aside f.free f.plain
    (Nat.zero_le _) (none_is se)
  have ⟨q', th⟩ := hands_queue (s.none_ se) (l ++ ls.flatten) s g.queue f.free f.notQueued
  have go := g.goes.of (hands_keeps (s.none_ se) (l ++ ls.flatten) s) th
  rw [works1_is]
  have gm := g.made
  refine fo.trans (rest_followed (k' := k') true a4 a5 q' go (by omega) fun h1 h2 => ?_)
  have := g.seat h1 h2; subst this
  simp only [Bool.toNat_true] at gm; omega

/-- The same for the end of a task that's dead by then: nothing is handed on, and nobody is told. -/
theorem dead_followed {i : Thr} {below : List (Frame L)} {w se : Bool}
    (g : s.Ready P i below w se) : Follows P (rests (s.raw P 0 none) i below w) ((s.works1 { free := [], settle := se }).raw P) := by
  rw [works1_is]
  have gm := g.made
  refine rest_followed (k' := 0) false g.shape g.line g.queue g.goes (Nat.zero_le _) fun h1 h2 => ?_
  have := g.seat h1 h2; subst this
  simp only [Bool.toNat_true] at gm; omega

/-! ## Up to a `sync` one -/

/-- A `sync` one begins on the thread that hands on, and that gives the lock back. -/
theorem enqueue_sync {i : Thr} {t : Tid} {x : Task L V} {k : Nat} {o : Option Holder} {s1 : LSt M L V} {l : L} (hx : s.tasks t = some x) (hd : x.dead = false)
    (hk : x.kind = .sync) (hb : s.begins t = some (s1, l)) {F0 : List (Frame L)} (h0 : F0 ≠ []) (F : List (Frame L)) (w : Bool) (lk : Option Holder) :
    Official.enqueue (on (s.raw P k o) i F0 w lk) i F t = some (on (s1.raw P k none) i (.runs (some t) l :: F) w none) := by
  have tasks : (on (s.raw P k o) i F0 w lk).tasks t = some x := hx
  have wk := fun a : State M L V => on_worker (a := a) (i := i) h0 w lk
  simp only [Official.enqueue, tasks, Option.bind_eq_bind, Option.bind_some, hd, hk, on_begins, hb, Option.map_some]
  simp only [State.frees, State.goes, wk]
  simp only [on, upd_twice]
  rfl

/-- **All before the first `sync` one:** `ls0` are the lists that are through by then, and `l1` is what stands before it in its own. -/
theorem upto_followed (i : Thr) (below : List (Frame L)) (w se new : Bool) (t : Tid) (q : List Tid) (ls' : List (List Tid)) (l1 : List Tid) :
    ∀ (ls0 : List (List Tid)) (s : LSt M L V) (k : Nat) (o lk : Option Holder), Mine (s.raw P k o) i w lk → s.Shape P → s.line = [] → s.Aside i w se →
    s.Free i (ls0.flatten ++ l1) → (∀ u ∈ ls0.flatten ++ l1, s.isSync u = false) → k ≤ s.made → new = decide (s.made - k ≤ s.withTask + se.toNat) →
    ∃ k' o' lk', let s' := (ls0.flatten ++ l1).foldl (fun s t => s.hand new t) s
      Mine ((s'.markIf (!ls0.isEmpty)).raw P k' o') i w lk' ∧ Follows P (on (s.raw P k o) i ((ls0 ++ (l1 ++ t :: q) :: ls').map .hands ++ below) w lk)
        (handing ((s'.markIf (!ls0.isEmpty)).raw P k' o') i (t :: q) (ls'.map .hands ++ below) w lk') ∧
      k' ≤ s'.made ∧ s'.made - k' = s.made - k ∧ s'.withTask = s.withTask ∧ s'.Shape P ∧ s'.line = [] ∧ s'.Aside i w se := by
  intro ls0
  induction ls0 with
  | nil =>
    intro s k o lk hl g e n fr sy hk hn
    simp only [List.flatten_nil, List.nil_append] at fr sy ⊢
    obtain ⟨k', o', lk', hl', f, a1, a2, a3, a4, a5, a6, a7⟩ := hands_followed (P := P) (t :: q) i (ls'.map .hands ++ below) w se new l1 s k o lk hl g e n [] (by simpa using fr) sy hk hn
    exact ⟨k', o', lk', hl', f, a5, a6, a7, a1, a2, a3⟩
  | cons l ls0 ih =>
    intro s k o lk hl g e n fr sy hk hn
    simp only [List.flatten_cons, List.append_assoc] at fr sy ⊢
    obtain ⟨k1, o1, lk1, hl1, f, a1, a2, a3, a4, a5, a6, a7⟩ := hands_followed (P := P) [] i ((ls0 ++ (l1 ++ t :: q) :: ls').map .hands ++ below) w se new l s k o lk hl g e n
      (ls0.flatten ++ l1) fr (fun u hu => sy u (List.mem_append_left _ hu)) hk hn
    rw [List.append_nil] at f
    have m := mark_same (s := l.foldl (fun s t => s.hand new t) s)
    have sm : ∀ u ∈ ls0.flatten ++ l1, (l.foldl (fun s t => s.hand new t) s).mark.isSync u = false := fun u hu =>
      ((hands_keeps new l s).isSync u).trans (sy u (List.mem_append_right _ hu))
    obtain ⟨k', o', lk', hl', f', b1, b2, b3, b4, b5, b6⟩ := ih (l.foldl (fun s t => s.hand new t) s).mark k1 none _ (.inl rfl) a1.mark (by show _ ++ [] = []; rw [a2]; rfl) a3.mark a4.mark sm
      (by rw [m.2.1]; exact a5) (by rw [m.1, m.2.1, a6, a7]; exact hn)
    simp only [mark_hands] at hl' f' b1 b2 b3 b4 b5 b6
    have m2 := mark_same (s := (ls0.flatten ++ l1).foldl (fun s t => s.hand new t) (l.foldl (fun s t => s.hand new t) s))
    have mm : (((ls0.flatten ++ l1).foldl (fun s t => s.hand new t) (l.foldl (fun s t => s.hand new t) s)).mark).markIf (!ls0.isEmpty) =
        ((ls0.flatten ++ l1).foldl (fun s t => s.hand new t) (l.foldl (fun s t => s.hand new t) s)).mark := by
      unfold LSt.markIf; split
      · exact mark_mark
      · rfl
    rw [mm] at f' hl'
    rw [List.foldl_append]
    refine ⟨k', o', lk', hl', f.trans ?_, ?_, ?_, ?_, b4.unmark, ?_, ?_⟩
    · -- the next list comes on top
      cases hl : (ls0 ++ (l1 ++ t :: q) :: ls') with
      | nil => simp at hl
      | cons q1 rest =>
        rw [hl] at f'
        exact .step (k := on_calm a3.1 fun _ e => by cases e) _ (next_followed q1 _ hl1) (.inr (hl1.quiet (by simp))) f'
    · rw [m2.2.1] at b1; exact b1
    · rw [m2.2.1, m.2.1] at b2; exact b2.trans a6
    · rw [m2.1, m.1] at b3; exact b3.trans a7
    · rw [hands_line, hands_line]; exact e
    · obtain ⟨c1, c2, c3⟩ := b6
      exact ⟨c1, (congrArg (Bool.toNat · + se.toNat) (mark_any (fun h => h.worker) (fun _ _ => rfl) i)).symm.trans c2, (mark_any (fun h => h.lends) (fun _ _ => rfl) i).symm.trans c3⟩

end Tasks.LSt

#print axioms Tasks.LSt.hold_followed
#print axioms Tasks.LSt.upto_followed
