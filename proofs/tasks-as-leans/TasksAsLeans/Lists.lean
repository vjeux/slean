import TasksAsLeans.Told

/-!
# All that an end and those around it hand on, a list each

After each list official Lean wakes everybody who waits (`notify_all`). `mark` is that, on slean's side: everybody who waits is told.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V}

def markTh (_ : Thr) (h : Option (LTh L)) : Option (LTh L) := h.map fun h => { h with told := h.waits.isSome }
def mark (s : LSt M L V) : LSt M L V := s.tr (fun _ x => x) markTh id [] 0 0

theorem mark_mark : s.mark.mark = s.mark := by
  simp only [mark, tr, List.append_nil, id]
  congr 1; funext j; simp only [markTh]; cases s.threads j <;> rfl

theorem mark_any (p : LTh L → Bool) (hp : ∀ h b, p { h with told := b } = p h) (j : Thr) : (markTh j (s.threads j)).any p = (s.threads j).any p := by
  unfold markTh; cases s.threads j <;> simp [hp]

theorem mark_lent : s.mark.lent = s.lent := by
  unfold LSt.lent LSt.count LSt.leaving LSt.returning mark tr
  simp only [mark_any (fun h => h.lends) fun _ _ => rfl, List.append_nil, Nat.add_zero]

theorem mark_begins (t : Tid) : s.mark.begins t = (s.begins t).map fun (s, l) => (s.mark, l) := by
  unfold LSt.begins
  rw [show s.mark.tasks = s.tasks from rfl]
  cases s.tasks t with
  | none => rfl
  | some x => cases h : x.code with
    | none => simp [h]
    | some c => simp only [Option.bind_eq_bind, Option.bind_some, h]; rfl

theorem mark_add (t : Tid) (l : L) (w b : Bool) : s.mark.add t l w b = (s.add t l w b).mark := by
  simp only [mark, tr, LSt.add]
  congr 1; funext j
  simp only [upd]
  split
  · simp [markTh]
  · rfl

theorem mark_ownThread (t : Tid) : s.mark.ownThread t = (s.ownThread t).mark := by
  simp only [mark, tr, LSt.ownThread]
  congr 1; funext j
  simp only [upd]
  split
  · simp [markTh]
  · rfl

theorem mark_hand (new : Bool) (t : Tid) : s.mark.hand new t = (s.hand new t).mark := by
  unfold hand
  rw [show s.mark.tasks = s.tasks from rfl, mark_lent, show s.mark.one new = fun most => (s.one new most).mark from funext fun most => tr_one new most]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · exact mark_ownThread _
        · rfl
      · rfl

/-- It's the same whether the others are told before those are handed on or after. -/
theorem mark_hands (new : Bool) : ∀ (ts : List Tid) (s : LSt M L V),
    ts.foldl (fun s t => s.hand new t) s.mark = (ts.foldl (fun s t => s.hand new t) s).mark
  | [], _ => rfl
  | t :: ts, s => by simp only [List.foldl_cons, mark_hand]; exact mark_hands new ts _

/-- Official Lean's `notify_all`. -/
theorem thread_mark (h : LTh L) : s.mark.thread P { h with told := h.waits.isSome } = (s.thread P h).map fun x => { x with told := x.waits.isSome } := by
  have e : s.mark.thread P { h with told := h.waits.isSome } = s.thread P { h with told := h.waits.isSome } := rfl
  rw [e]; unfold LSt.thread
  dsimp only
  repeat' (first | rfl | split)
  all_goals simp_all

/-- Where `i` is once all is handed on: it goes on with `below`, or is over. -/
def rests (a : State M L V) (i : Thr) (below : List (Frame L)) (w : Bool) : State M L V :=
  { a with lock := if below.isEmpty && w then some .looker else none
           threads := upd a.threads i (if below.isEmpty then none else some { frames := below, worker := w }) }

theorem tells_mark {k : Nat} {o lk : Option Holder} {i : Thr} (y _y' : Thread L) (lock : Option Holder) (z : Option (Thread L)) :
    ({ (handing (s.raw P k o) i [] y.frames y.worker lk).tells with
        lock, threads := upd (handing (s.raw P k o) i [] y.frames y.worker lk).tells.threads i z } : State M L V) =
      { s.mark.raw P k none with lock, threads := upd (s.mark.raw P k none).threads i z } := by
  simp only [State.tells, handing, on, raw, mark, tr, id]
  congr 1; funext j
  simp only [upd]
  split
  · rfl
  · next n =>
    cases h : s.threads j with
    | none => rfl
    | some x => exact (thread_mark x).symm

theorem over_followed {k : Nat} {o lk : Option Holder} {i : Thr} {w : Bool} (below : List (Frame L)) (hl : Mine (s.raw P k o) i w lk) (hb : ∀ q fs, below ≠ .hands q :: fs) :
    Official.moves P (handing (s.raw P k o) i [] below w lk) (.thread i) = some (rests (s.mark.raw P k none) i below w) := by
  have key : Official.moves P (handing (s.raw P k o) i [] below w lk) (.thread i) =
      some (Official.finish (handing (s.raw P k o) i [] below w lk).tells i below) := by
    rcases hl with rfl | ⟨rfl, _⟩ <;> simp [Official.moves, Official.step, handing, on, upd, State.mine]
  have at_ : ((handing (s.raw P k o) i [] below w lk).tells.threads i).any (·.worker) = w := by simp [State.tells, handing, on, upd]
  have tm := fun l z => tells_mark (P := P) (s := s) (k := k) (o := o) (lk := lk) (i := i) { frames := below, worker := w } { frames := below, worker := w } l z
  rw [key]; congr 1
  cases below with
  | nil =>
    simp only [Official.finish, State.goes, at_, List.isEmpty_nil, ↓reduceIte, rests, Bool.true_and]
    exact tm _ _
  | cons f fs =>
    cases f with
    | hands q => exact absurd rfl (hb q fs)
    | _ =>
      simp only [Official.finish, State.goes, State.frees, at_, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, rests, Bool.false_and]
      exact tm _ _

theorem next_followed {k : Nat} {o lk : Option Holder} {i : Thr} {w : Bool} (q : List Tid) (below : List (Frame L)) (hl : Mine (s.raw P k o) i w lk) :
    Official.moves P (handing (s.raw P k o) i [] (.hands q :: below) w lk) (.thread i) = some (handing (s.mark.raw P k none) i q below w) := by
  have key : Official.moves P (handing (s.raw P k o) i [] (.hands q :: below) w lk) (.thread i) =
      some (Official.finish (handing (s.raw P k o) i [] (.hands q :: below) w lk).tells i (.hands q :: below)) := by
    rcases hl with rfl | ⟨rfl, _⟩ <;> simp [Official.moves, Official.step, handing, on, upd, State.mine]
  have at_ : ((handing (s.raw P k o) i [] (.hands q :: below) w lk).tells.threads i).any (·.worker) = w := by simp [State.tells, handing, on, upd]
  have tm := fun l z => tells_mark (P := P) (s := s) (k := k) (o := o) (lk := lk) (i := i) { frames := .hands q :: below, worker := w } { frames := [], worker := w } l z
  rw [key]; congr 1
  simp only [Official.finish, State.goes, State.holds, at_, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  exact tm _ _

theorem Shape.mark (g : s.Shape P) : s.mark.Shape P := fun i x hx => by
  simp only [LSt.mark, tr, markTh] at hx
  cases h : s.threads i with
  | none => simp [h] at hx
  | some y =>
    simp only [h, Option.map_some, Option.some.injEq] at hx
    subst hx
    rw [thread_mark]
    have := g i y h
    cases hy : s.thread P y <;> simp_all

theorem Free.mark {i : Thr} {ts : List Tid} (f : s.Free i ts) : s.mark.Free i ts := ⟨f.1, fun t ht => by
  obtain ⟨a, b, x, hx, hl, hn⟩ := f.2 t ht
  exact ⟨a, b, x, hx, hl, by simp [LSt.mark, tr, markTh, hn]⟩⟩

theorem mark_same : s.mark.withTask = s.withTask ∧ s.mark.made = s.made ∧ s.mark.nextTask = s.nextTask :=
  ⟨withTask_same (fun j => mark_any (fun h => h.worker) (fun _ _ => rfl) j) rfl (List.append_nil _) rfl, rfl, rfl⟩

theorem Shape.unmark (g : s.mark.Shape P) : s.Shape P := fun i x hx => by
  have h := g i { x with told := x.waits.isSome } (show (s.threads i).map _ = _ by rw [hx]; rfl)
  rw [thread_mark] at h
  simp only [Option.any_map] at h
  exact h

theorem Aside.mark {i : Thr} {w se : Bool} (n : s.Aside i w se) : s.mark.Aside i w se :=
  ⟨n.1, (congrArg (Bool.toNat · + se.toNat) (mark_any (fun h => h.worker) (fun _ _ => rfl) i)).trans n.2.1, (mark_any (fun h => h.lends) (fun _ _ => rfl) i).trans n.2.2⟩

/-- **All the lists, up to a `sync` one:** official Lean goes from the first task of the first list to where nothing is left to hand on, and slean's
state is the same, but that those who wait are told. `k'` workers are made in this hold, and as many are idle as when it began. -/
theorem lists_followed (i : Thr) (below : List (Frame L)) (hb : ∀ q fs, below ≠ .hands q :: fs) (w se new : Bool) :
    ∀ (ls : List (List Tid)) (l : List Tid) (s : LSt M L V) (k : Nat) (o lk : Option Holder), Mine (s.raw P k o) i w lk → s.Shape P → s.line = [] → s.Aside i w se → s.Free i (l ++ ls.flatten) →
    (∀ t ∈ l ++ ls.flatten, s.isSync t = false) → k ≤ s.made → new = decide (s.made - k ≤ s.withTask + se.toNat) →
    ∃ k', let s' := (l ++ ls.flatten).foldl (fun s t => s.hand new t) s
      By P (.thread i) (handing (s.raw P k o) i l (ls.map .hands ++ below) w lk) (rests (s'.mark.raw P k' none) i below w) ∧
      k' ≤ s'.made ∧ s'.made - k' = s.made - k ∧ s'.withTask = s.withTask ∧ s'.Shape P ∧ s'.line = [] ∧ s'.Aside i w se := by
  intro ls
  induction ls with
  | nil =>
    intro l s k o lk hl g e n fr sy hk hn
    simp only [List.flatten_nil, List.append_nil, List.map_nil, List.nil_append] at fr sy ⊢
    obtain ⟨k', o', lk', hl', f, a1, a2, a3, a4, a5, a6, a7⟩ := hands_followed (P := P) [] i below w se new l s k o lk hl g e n [] (by simpa using fr) sy hk hn
    rw [List.append_nil] at f
    exact ⟨k', f.by_ (.one (over_followed below hl' hb) (.inr (hl'.quiet (by simp))) (on_calm a3.1 fun _ e => by cases e)), a5, a6, a7, a1, a2, a3⟩
  | cons q ls ih =>
    intro l s k o lk hl g e n fr sy hk hn
    simp only [List.flatten_cons, List.map_cons, List.cons_append] at fr sy ⊢
    obtain ⟨k1, o1, lk1, hl1, f, a1, a2, a3, a4, a5, a6, a7⟩ := hands_followed (P := P) [] i (.hands q :: (ls.map .hands ++ below)) w se new l s k o lk hl g e n
      (q ++ ls.flatten) fr (fun t ht => sy t (List.mem_append_left _ ht)) hk hn
    rw [List.append_nil] at f
    have sm : ∀ t ∈ q ++ ls.flatten, (l.foldl (fun s t => s.hand new t) s).mark.isSync t = false := fun t ht =>
      ((hands_keeps new l s).isSync t).trans (sy t (List.mem_append_right _ ht))
    have m := mark_same (s := l.foldl (fun s t => s.hand new t) s)
    obtain ⟨k', f', b1, b2, b3, b4, b5, b6⟩ := ih q (l.foldl (fun s t => s.hand new t) s).mark k1 none _ (.inl rfl) a1.mark (by simpa [LSt.mark, tr] using a2) a3.mark a4.mark sm
      (by rw [m.2.1]; exact a5) (by rw [m.1, m.2.1, a6, a7]; exact hn)
    simp only [mark_hands, mark_mark] at f' b1 b2 b3 b4 b5 b6
    have m2 := mark_same (s := (q ++ ls.flatten).foldl (fun s t => s.hand new t) (l.foldl (fun s t => s.hand new t) s))
    simp only [List.foldl_append (l := l)]
    refine ⟨k', f.by_ (Follows.by_ (.one _ (next_followed q _ hl1) (.inr (hl1.quiet (by simp))) (k := on_calm a3.1 fun _ e => by cases e)) f'), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m2.2.1] at b1; exact b1
    · rw [m2.2.1, m.2.1] at b2; exact b2.trans a6
    · rw [m2.1, m.1] at b3; exact b3.trans a7
    · exact b4.unmark
    · rw [hands_line, hands_line]; exact e
    · obtain ⟨c1, c2, c3⟩ := b6
      exact ⟨c1, (congrArg (Bool.toNat · + se.toNat) (mark_any (fun h => h.worker) (fun _ _ => rfl) i)).symm.trans c2, (mark_any (fun h => h.lends) (fun _ _ => rfl) i).symm.trans c3⟩

end Tasks.LSt

#print axioms Tasks.LSt.lists_followed
