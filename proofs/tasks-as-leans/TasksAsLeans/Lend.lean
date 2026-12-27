import TasksAsLeans.Phase

/-!
# A worker's task begins to wait and gives up its place

slean writes that down in the line (`Entry.waits`), with the lock of the task that it waits for held. Official Lean's `wait_for` does it with the manager's lock,
and makes one more worker where none is idle.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s S : LSt M L V} {loc : Tid → Option Place} {i : Thr} {c : Option Tid} {l : L} {fs : List (LFr L)} {w : Bool}

/-- The worker's thread, as it waits for `t`. -/
abbrev lent1 (c : Option Tid) (l : L) (fs : List (LFr L)) (w : Bool) (t : Tid) : LTh L := { frames := .runs c l :: fs, worker := w, waits := some [t], lends := true }

/-- A worker's thread has one frame of a task, and is a worker's: a `sync` task's isn't one with a place. -/
theorem GoodAt.pool_worker (g : s.GoodAt P [] loc) (h : s.At i c l fs w) (p : s.pool c = true) : fs = [] ∧ w = true := by
  have ok := g.thread i _ h
  cases c with
  | none => cases p
  | some t =>
    have ks : (s.tasks t).any (·.kind == .sync) = false := by
      unfold pool kindOf at p
      simp only [Option.bind_some] at p
      cases hx : s.tasks t with
      | none => rfl
      | some x =>
        rw [hx] at p
        cases hk : x.kind with
        | sync => rw [show (Option.map (fun x => x.kind) (some x)) = some Kind.sync from congrArg some hk] at p; cases p
        | _ => simp [hk]
    obtain ⟨q | ⟨q1, q2⟩, _⟩ := ok.stack
    · rw [show (s.tasks t).any (·.kind == .sync) = true from q.1] at ks; cases ks
    · refine ⟨q1, ?_⟩
      have wk := ok.worker
      have wk' : w = (i != 0 && Table.pool s.tasks (some (i - 1))) := wk
      rw [wk', q2]
      simp only [Nat.add_sub_cancel]
      have : Table.pool s.tasks (some t) = true := p
      rw [this]; rfl

theorem lend_hides (h : s.At i c l fs w) (hw : w = true) (t : Tid) :
    s.Hides (fun _ x => x) i (some (lent1 c l fs w t)) [{ free := [], settle := false, waits := true }] 0 0 where
  thread := ⟨_, h, by simp, by simp, by subst hw; simp⟩
  no _ _ := rfl
  yes _ _ x := ⟨x, rfl, rfl, rfl, rfl, rfl⟩
  plain := fun _ _ => rfl
  val _ _ _ _ := rfl
  places := rfl

/-- The state with the line worked off, in which the worker's thread `i` waits and has given up its place, and nothing else has happened yet. -/
def gaveUp (S : LSt M L V) (i : Thr) (c : Option Tid) (l : L) (fs : List (LFr L)) (w : Bool) (t : Tid) : LSt M L V := S.setThread i (lent1 c l fs w t)

theorem gaveUp_threads {t : Tid} (j : Thr) : (S.gaveUp i c l fs w t).threads j = if j = i then some (lent1 c l fs w t) else S.threads j := rfl

theorem gaveUp_withTask (h : S.At i c l fs w) (t : Tid) : (S.gaveUp i c l fs w t).withTask = S.withTask :=
  withTask_same (fun j => by rw [gaveUp_threads]; split
                             · next e => subst e; rw [show S.threads j = _ from h]; rfl
                             · rfl) rfl rfl rfl

theorem gaveUp_good (g : S.GoodAt P [] loc) (h : S.At i c l fs w) {t : Tid} {k : V → L} (a : P.act l = .wait t k) (p : S.pool c = true) : (S.gaveUp i c l fs w t).GoodAt P [] loc := by
  have ok := g.thread i _ h
  have el : ∀ j (q : List (LFr L) → List Tid), ((S.gaveUp i c l fs w t).threads j).elim [] (fun h => q h.frames) = (S.threads j).elim [] fun h => q h.frames := fun j q => by
    rw [gaveUp_threads]; split
    · next e => subst e; rw [show S.threads j = _ from h]; rfl
    · rfl
  have at' : ∀ pl, (S.gaveUp i c l fs w t).at_ [] pl = S.at_ [] pl := fun pl => by
    cases pl with
    | left j => exact el j leftOver
    | runs j => exact el j running
    | _ => rfl
  have ni : ∀ j, S.threads j = none → j ≠ i := fun j n e => by subst e; rw [show S.threads j = _ from h] at n; cases n
  refine ⟨fun pl t => by rw [at']; exact g.mem pl t, fun pl => by rw [at']; exact g.nodup pl, g.task, fun u pl hu hn => ?_, g.over, g.promise, g.dead, g.nowhere, g.there,
    fun j hj => ?_, fun j y hy => ?_, by rw [gaveUp_withTask h]; exact g.made⟩
  · have n := g.own u pl hu hn
    rw [gaveUp_threads, ite_no (ni _ n)]; exact n
  · have n := g.threads j hj
    rw [gaveUp_threads, ite_no (ni _ n)]; exact n
  · rw [gaveUp_threads] at hy
    split at hy
    · next e =>
      subst e; cases hy
      exact ⟨by simp, ok.stack, ok.calm, ok.begun, ok.worker, ⟨c, l, fs, rfl, fun e => (nomatch e), .inl ⟨t, k, a, rfl, fun _ => ⟨p, rfl⟩, fun e => (nomatch e)⟩⟩, ok.plain⟩
    · exact g.thread j y hy

/-- What official Lean's state is there. -/
theorem raw_gaveUp (t : Tid) (kk : Nat) (o : Option Holder) : (S.gaveUp i c l fs w t).raw P kk o =
    { S.raw P kk o with threads := upd (S.raw P kk o).threads i (some { frames := .runs c l :: fs.filterMap LFr.abs, worker := w, waits := some [t], lends := true }) } := by
  simp only [raw]
  congr 1; funext j
  simp only [upd, gaveUp_threads]
  split
  · simp [LSt.thread, LFr.abs]
  · rfl

/-- **Official Lean's `wait_for`:** the place is given up, and one more worker is made where none is idle. -/
theorem wait_step (g : S.GoodAt P [] loc) (e : S.line = []) (h : S.At i c l fs w) {t : Tid} {k : V → L} (a : P.act l = .wait t k) (no : (S.tasks t).bind (·.val) = none)
    (p : S.pool c = true) : ∃ j, j ≤ 1 ∧ (S.gaveUp i c l fs w t).one (decide (S.idle = 0)) (S.made + 1) = { S.gaveUp i c l fs w t with made := S.made + j } ∧
      Official.moves P (S.raw P) (.thread i) = some (({ S.gaveUp i c l fs w t with made := S.made + j } : LSt M L V).raw P j none) := by
  have l0 : (S.raw P).lock = none := rfl
  have hn : ((S.raw P).tasks t).bind (·.val) = none := no
  have id0 : (S.raw P).idle = S.idle := by rw [raw_idle g.toShape e]; simp [LSt.idle]
  have key : ∀ q : Bool, q = true → (if (q && decide ((S.raw P).idle = 0)) = true then
        ((S.raw P).setThread i { frames := .runs c l :: fs.filterMap LFr.abs, worker := w, waits := some [t], lends := q, told := false }).spawns else
        (S.raw P).setThread i { frames := .runs c l :: fs.filterMap LFr.abs, worker := w, waits := some [t], lends := q, told := false }) =
      if (decide (S.idle = 0)) = true then ((S.gaveUp i c l fs w t).raw P).spawns else (S.gaveUp i c l fs w t).raw P := fun q hq => by
    subst hq; rw [id0, raw_gaveUp]; simp only [Bool.true_and, State.setThread]
  have mv : Official.moves P (S.raw P) (.thread i) = some (if (decide (S.idle = 0)) = true then ((S.gaveUp i c l fs w t).raw P).spawns else (S.gaveUp i c l fs w t).raw P) := by
    simp only [Official.moves, Official.step, raw_at h, Option.bind_eq_bind, Option.bind_some, a, hn, l0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact congrArg some (key _ p)
  rw [mv]
  by_cases q : decide (S.idle = 0) = true ∧ S.shut = false
  · refine ⟨1, Nat.le_refl _, ?_, ?_⟩
    · unfold one
      have : (S.gaveUp i c l fs w t).shut = false := q.2
      have m : (S.gaveUp i c l fs w t).made = S.made := rfl
      simp only [q.1, this, m, Bool.not_false, Bool.and_self, Nat.lt_succ_self, decide_true, ↓reduceIte]
    · simp only [q.1, ↓reduceIte, State.spawns]
      have s0 : ((S.gaveUp i c l fs w t).raw P).shut = false := q.2
      simp only [s0, Bool.false_eq_true, ↓reduceIte]
      have s2 : (S.gaveUp i c l fs w t).shut = false := q.2
      simp only [raw, s2]
      rfl
  · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · unfold one
      have : (decide (S.idle = 0) && !(S.gaveUp i c l fs w t).shut) = false := by
        cases h1 : decide (S.idle = 0) with
        | false => rfl
        | true =>
          cases h2 : S.shut with
          | false => exact absurd ⟨h1, h2⟩ q
          | true => show (true && !S.shut) = false; rw [h2]; rfl
      simp only [this, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    · cases h1 : decide (S.idle = 0) with
      | false => rfl
      | true =>
        have s1 : ((S.gaveUp i c l fs w t).raw P).shut = true := by
          cases h2 : S.shut with
          | false => exact absurd ⟨h1, h2⟩ q
          | true => exact h2
        simp only [↓reduceIte, State.spawns, s1]
        rfl

/-- With what's made it's still in order. -/
theorem GoodAt.madeMore (g : S.GoodAt P [] loc) (j : Nat) : ({ S with made := S.made + j } : LSt M L V).GoodAt P [] loc :=
  ⟨g.mem, g.nodup, g.task, g.own, g.over, g.promise, g.dead, g.nowhere, g.there, g.threads, g.thread, Nat.le_trans g.made (Nat.le_add_right _ _)⟩

theorem lend_hidesTr (_h : s.At i c l fs w) (t : Tid) (ext : List Entry) :
    ({ s with line := s.line ++ ext } : LSt M L V).setThread i (lent1 c l fs w t) = s.tr (fun _ x => x) (at1 i (some (lent1 c l fs w t))) id ext 0 0 := by
  simp only [tr, setThread, id, Nat.add_zero]
  congr 1

/-- **`IO.wait` where a place is given up.** -/
theorem lend_done (g : s.Inv P) (h : s.At i c l fs w) {t : Tid} {k : V → L} (a : P.act l = .wait t k) (no : (s.tasks t).bind (·.val) = none) (p : s.pool c = true) :
    Done P i s (({ s with line := s.line ++ [{ free := [], settle := false, waits := true }] } : LSt M L V).setThread i (lent1 c l fs w t)) := by
  have st := g.locked
  obtain ⟨⟨loc, gg⟩, still⟩ := g
  obtain ⟨hfs, hw⟩ := gg.pool_worker h p
  have hd := lend_hides h hw t
  obtain ⟨loc', g'⟩ := gg.go s.line rfl
  have g' : s.locked.GoodAt P [] loc' := g'
  have hl : s.locked.At i c l fs w := locked_thread gg h
  have pl : s.locked.pool c = true := (keepsPool gg h).trans p
  have line := locked_line s
  have no' : (s.locked.tasks t).bind (·.val) = none := ((locked_keeps s).val t).trans no
  have gW := gaveUp_good (t := t) g' hl a pl
  obtain ⟨j, j1, one_, mv⟩ := wait_step g' line hl a no' pl
  rw [lend_hidesTr h]
  have hnone : (s.locked.gaveUp i c l fs w t).none_ false = decide (s.locked.idle = 0) := by
    have lnG : (s.locked.gaveUp i c l fs w t).line = [] := line
    rw [none_iff lnG]
    unfold LSt.idle; rw [gaveUp_withTask hl]; rfl
  have after : (s.tr (fun _ x => x) (at1 i (some (lent1 c l fs w t))) id [{ free := [], settle := false, waits := true }] 0 0).locked =
      starts.go ({ s.locked.gaveUp i c l fs w t with made := s.locked.made + j } : LSt M L V).queued ({ s.locked.gaveUp i c l fs w t with made := s.locked.made + j } : LSt M L V) := by
    rw [hd.locked gg]
    simp only [locked.go]
    have : ({ s.locked.tr (fun _ x => x) (at1 i (some (lent1 c l fs w t))) id [{ free := [], settle := false, waits := true }] 0 0 with line := [] } : LSt M L V) =
        s.locked.gaveUp i c l fs w t := by
      rw [← lend_hidesTr hl]
      unfold gaveUp setThread
      simp only [line]
    rw [this, works1_any]
    simp only [List.foldl_nil, spare, ↓reduceIte, hnone]
    rw [show (s.locked.gaveUp i c l fs w t).made = s.locked.made from rfl, one_]
  have gW1 := gW.madeMore j
  have lnW : ({ s.locked.gaveUp i c l fs w t with made := s.locked.made + j } : LSt M L V).line = [] := line
  refine ⟨?_, ⟨?_, fun hl0 => ?_⟩, fun j n => .inl (hd.past gg n)⟩
  · rw [abs_raw, abs_raw, after]
    refine By.trans (.one mv (.inr (st.quiet g'.toShape line)) (g'.calm i (by rw [show s.locked.threads i = _ from hl]; rfl))) ?_
    refine (drain _ _ (Nat.le_refl _) gW1.toShape gW1.toQueue lnW j).1 ?_
    have q1 := gaveUp_withTask hl t
    have q2 := g'.made
    have q3 : (s.locked.gaveUp i c l fs w t).made = s.locked.made := rfl
    show j ≤ s.locked.made + j - (s.locked.gaveUp i c l fs w t).withTask
    omega
  · -- the invariant, where it's still in the line
    have g1 := gaveUp_good (t := t) gg h a p
    rw [← lend_hidesTr h]
    refine ⟨loc, ⟨fun pl u => ?_, fun pl => ?_, g1.task, g1.own, g1.over, g1.promise, g1.dead, g1.nowhere, g1.there, g1.threads, g1.thread, ?_⟩⟩
    · have m := g1.mem pl u
      cases pl with
      | line => simp only [at_] at m ⊢; rw [← m]; show u ∈ (s.line ++ [_]).flatMap _ ↔ u ∈ s.line.flatMap _; simp
      | _ => exact m
    · have n := g1.nodup pl
      cases pl with
      | line => simp only [at_] at n ⊢; show ((s.line ++ [({ free := [], settle := false, waits := true } : Entry)]).flatMap (·.free)).Nodup; rw [List.flatMap_append]; have n' : (s.line.flatMap (·.free)).Nodup := n; simpa using n'
      | _ => exact n
    · have := (hd.sees (m := id) gg).withTask
      rw [← lend_hidesTr h] at this
      rw [this]; exact gg.made
  · have : s.line ++ [({ free := [], settle := false, waits := true } : Entry)] = [] := hl0
    simp at this

end Tasks.LSt

#print axioms Tasks.LSt.gaveUp_good
#print axioms Tasks.LSt.wait_step
#print axioms Tasks.LSt.lend_done
