import TasksAsLeans.OwnStep

/-!
# Every step of slean's, whoever moves

`moves_link`: what a step is in official Lean's state. `woken_can`: who has been told and has its place can go on.
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s s1 s2 : LSt M L V} {i j : Thr} {loc : Tid → Option Place}

/-- What a step of `w`'s from `s` to `s1` is in official Lean's state. -/
def Link (P : Prog M L V) (s s1 : LSt M L V) : Line.Who → Prop
  | .thread i => By P (.thread i) (s.abs P) (s1.abs P) ∨ (s1.abs P = s.abs P ∧ s1.rank P i < s.rank P i)
  | .back => By P .back (s.abs P) (s1.abs P)
  | .line => s1.abs P = s.abs P
  | .gives => Follows P (s.abs P) (s1.abs P)

/-- **Every step.** `hq`: a thread that moves doesn't wait for good. `na`: nobody who does is told. -/
theorem moves_link (g : s.Inv P) {w : Line.Who} (hq : ∀ i h, w = .thread i → s.threads i = some h → h.asked = false) (na : s1.UnTold) (e : Line.moves P s w = some s1) :
    s1.Inv P ∧ Link P s s1 w := by
  cases w with
  | thread i =>
    have e : Line.step P s i = some s1 := e
    rcases thread_done g (fun h => hq i h rfl) (fun s2 e2 => by rw [e] at e2; cases e2; exact na) e with ⟨h, k, _⟩ | ⟨⟨h, k⟩, q, _⟩
    · exact ⟨k, .inl h⟩
    · exact ⟨k, .inr ⟨h, q⟩⟩
  | back =>
    simp only [Line.moves] at e
    unfold Line.returns at e
    split at e
    · next pos => cases e; exact ⟨(returns_followed g pos).2, (returns_followed g pos).1⟩
    · cases e
  | line =>
    simp only [Line.moves] at e
    unfold Line.works at e
    cases hl : s.line with
    | nil => rw [hl] at e; cases e
    | cons x es =>
      rw [hl] at e; cases e
      have q := works_stays g hl
      exact ⟨q.2, q.1⟩
  | gives =>
    simp only [Line.moves] at e
    unfold Line.ends at e
    split at e
    · cases e
      have q := ends_followed g
      exact ⟨q.2, q.1⟩
    · cases e

/-- Nobody has the mark. -/
def Unmarked (s : LSt M L V) : Prop := ∀ j h, s.threads j = some h → h.asked = false

theorem Unmarked.wear (u : s.Unmarked) : s.wear (fun _ => false) = s := by
  have : (fun j => wearTh (fun _ => false) j (s.threads j)) = s.threads := by
    funext j; unfold wearTh
    cases h : s.threads j with
    | none => rfl
    | some y => have := u j y h; rw [Option.map_some, ← this]
  unfold LSt.wear; rw [this]
theorem Unmarked.untold (u : s.Unmarked) : s.UnTold := fun j h hj hq => by rw [u j h hj] at hq; cases hq

theorem moves_unmarked (g : s.Inv P) (u : s.Unmarked) {w : Line.Who} (e : Line.moves P s w = some s1) : s1.Unmarked := by
  have q := moves_wear g (A := fun _ => false) (fun _ _ => rfl) (w := w) (fun _ _ => rfl) (fun i h _ hi => u i h hi)
  rw [u.wear, e, Option.map_some, Option.some.injEq] at q
  intro j h hj
  rw [q] at hj
  have hj : (s1.threads j).map _ = some h := hj
  cases h1 : s1.threads j with
  | none => rw [h1] at hj; cases hj
  | some y => rw [h1] at hj; cases hj; rfl

/-! ## What stands in the line starts -/

theorem works1_stay (e : Entry) (h : (s.threads j).isSome = true) : ((s.works1 e).threads j).isSome = true := by
  rw [works1_any]
  refine starts_stay _ _ ?_
  have one : ∀ (new : Bool) (t : Tid) (S : LSt M L V), (S.threads j).isSome = true → ((S.hand new t e.late).threads j).isSome = true := fun new t S h => by
    by_cases q : t + 1 = j
    · unfold hand
      split
      · exact h
      · split
        · exact h
        · split
          · show ((S.one new _).threads j).isSome = true; unfold LSt.one; split <;> exact h
          · split
            · show (upd S.threads (t + 1) _ j).isSome = true; simp [upd, q]
            · exact h
          · exact h
    · rw [hand_thread q]; exact h
  have all : ∀ (new : Bool) (ts : List Tid) (S : LSt M L V), (S.threads j).isSome = true → ((ts.foldl (fun a t => a.hand new t e.late) S).threads j).isSome = true := fun new ts => by
    induction ts with
    | nil => exact fun _ h => h
    | cons t ts ih => exact fun S h => ih _ (one new t S h)
  exact all _ _ _ (by rw [spare_threads]; exact h)

theorem worked_more : ∀ (k n : Nat) (s : LSt M L V), n ≤ k → ((worked n s).threads j).isSome = true → ((worked k s).threads j).isSome = true
  | 0, n, s, l, h => by cases Nat.le_zero.mp l; exact h
  | k + 1, 0, s, _, h => by
    unfold worked
    cases hl : s.line with
    | nil => exact h
    | cons e es => exact worked_more k 0 _ (Nat.zero_le _) (works1_stay e (s := ({ s with line := es } : LSt M L V)) h)
  | k + 1, n + 1, s, l, h => by
    cases hl : s.line with
    | nil => simp only [worked, hl] at h ⊢; exact h
    | cons e es => simp only [worked, hl] at h ⊢; exact worked_more k n _ (Nat.le_of_succ_le_succ l) h

theorem turns_worked : ∀ (n : Nat) (s : LSt M L V), n ≤ s.line.length → 0 < s.back → worked n s.turns = (worked n s).turns
  | 0, _, _, _ => rfl
  | n + 1, s, l, p => by
    cases hl : s.line with
    | nil => rw [hl] at l; cases l
    | cons e es =>
      have h1 : s.turns.line = e :: (es ++ [{ free := [], settle := true }]) := by show s.line ++ _ = _; rw [hl]; rfl
      simp only [worked, hl, h1]
      rw [show ({ s.turns with line := es ++ [{ free := [], settle := true }] } : LSt M L V) = ({ s with line := es } : LSt M L V).turns from rfl, turns_works1 (s := ({ s with line := es } : LSt M L V)) e p]
      refine turns_worked n _ ?_ (by rw [works1_back]; exact p)
      rw [works1_line]; rw [hl] at l; exact Nat.le_of_succ_le_succ l

/-- **As many entries as would have started the thread `j` before a step of somebody else's start it after that.** Or it's there. -/
theorem moves_passes (g : s.Inv P) (u : s.Unmarked) {w : Line.Who} (nl : w ≠ .line) (nj : w ≠ .thread j) (e : Line.moves P s w = some s1) {n : Nat} (l : n ≤ s.line.length)
    (h : ((worked n s).threads j).isSome = true) : (n ≤ s1.line.length ∧ ((worked n s1).threads j).isSome = true) ∨ (s1.threads j).isSome = true := by
  have past : ∀ {s1 : LSt M L V}, Past j s s1 → n ≤ s1.line.length ∧ ((worked n s1).threads j).isSome = true := fun p => ⟨Nat.le_trans l p.longer, p.worked n l h⟩
  have u1 := (moves_unmarked g u e).untold
  cases w with
  | line => exact absurd rfl nl
  | thread i =>
    have e : Line.step P s i = some s1 := e
    have ps : Passes i s s1 := by
      rcases thread_done g (fun h => u i h) (fun s2 e2 => by rw [e] at e2; cases e2; exact u1) e with ⟨_, _, p⟩ | ⟨_, _, p⟩
      · exact p
      · exact p
    rcases ps j (fun q => nj (by rw [q])) with p | p
    · exact .inl (past p)
    · refine .inr (p ?_)
      have := worked_more _ n s l h
      rwa [worked_all s.line rfl] at this
  | back =>
    simp only [Line.moves] at e
    unfold Line.returns at e
    split at e
    · next pos =>
      cases e
      refine .inl ⟨Nat.le_trans l (by show _ ≤ (s.line ++ _).length; simp), ?_⟩
      rw [turns_worked n s l pos]; exact h
    · cases e
  | gives =>
    simp only [Line.moves] at e
    unfold Line.ends at e
    split at e
    · cases e
      obtain ⟨loc, gg⟩ := g.good
      exact .inl (past ⟨_, _, _, _, _, _, s.Has, comeBack_tr s, ⟨fun _ _ => rfl, fun _ _ x => ⟨x, rfl, rfl, rfl, rfl, rfl⟩, fun t a l w b => rfl, fun t a => rfl⟩, id_plain, comeBack_sees gg,
        fun e he t ht => .inr ⟨e, he, ht⟩, fun h => by simp [givesTh]⟩)
    · cases e

/-- **Who has been told, and has its place, can go on.** -/
theorem woken_can (g : s.Inv P) {h : LTh L} (hi : s.threads i = some h) (hw : h.waits.isSome = true) (ht : h.told = true) (hl : h.lends = false) : (Line.step P s i).isSome = true := by
  obtain ⟨loc, gg⟩ := g.good
  have ok := gg.thread i h hi
  obtain ⟨ts, hw⟩ := Option.isSome_iff_exists.mp hw
  have w := ok.waits
  unfold WaitsOk at w; rw [hw] at w
  obtain ⟨c, l, fs, hf, hv, w⟩ := w
  have hv := hv ht
  have hv : ts.any s.has = true := hv
  obtain ⟨t, ht1⟩ : ∃ t, ts.find? s.has = some t := by
    cases h1 : ts.find? s.has with
    | some t => exact ⟨t, rfl⟩
    | none =>
      rw [List.find?_eq_none] at h1
      rw [List.any_eq_true] at hv
      obtain ⟨t, m, q⟩ := hv
      exact absurd q (h1 t m)
  have q := List.find?_some ht1
  obtain ⟨v, hv⟩ : ∃ v, (s.tasks t).bind (·.val) = some v := by
    unfold LSt.has at q
    cases hx : s.tasks t with
    | none => rw [hx] at q; cases q
    | some x => rw [hx] at q; exact Option.isSome_iff_exists.mp q
  unfold Line.step
  simp only [hi, Option.bind_eq_bind, Option.bind_some, hw, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ht, hl, Bool.not_true, Bool.or_self, ht1, hf]
  rcases w with ⟨t0, k, a, _⟩ | ⟨⟨k, a⟩, _⟩
  · simp only [a, hv]; rfl
  · simp only [a]; rfl

end Tasks.LSt

namespace Tasks
variable {M L V : Type} {P : Prog M L V}

/-- **Only a worker who looks at the queue gives back the lock that it has for that.** -/
theorem moves_lock {a a' : State M L V} {w : Official.Who} (e : Official.moves P a w = some a') (n : w ≠ .looker) (h : a.lock = some .looker) : a'.lock = some .looker := by
  have hs : a.lock.isSome = true := by rw [h]; rfl
  have hn : a.lock.isNone = false := by rw [h]; rfl
  have goes : ∀ (b : State M L V) j fs, b.lock = some .looker → (b.goes j fs).lock = some .looker := fun _ _ _ h => h
  cases w with
  | looker => exact absurd rfl n
  | idle => simp only [Official.moves] at e; unfold Official.comes at e; simp [hn] at e
  | new => simp only [Official.moves] at e; unfold Official.arrives at e; simp [hn] at e
  | back => simp only [Official.moves] at e; unfold Official.returns at e; simp [hn] at e
  | thread j =>
    have mine : a.mine j = false := by unfold State.mine; simp [h]
    simp only [Official.moves] at e
    unfold Official.step at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, hj, e⟩ := e
    cases hw : x.waits with
    | some ts => simp only [hw, hn, Bool.and_false, Bool.not_false, ↓reduceIte] at e; cases e
    | none =>
      simp only [hw] at e
      split at e
      · cases e
      · simp only [mine, Bool.not_false, ↓reduceIte] at e; cases e
      · simp only [mine, Bool.not_false, ↓reduceIte] at e; cases e
      · simp only [hs, ↓reduceIte] at e; cases e
      · simp only [hs, ↓reduceIte] at e; cases e
      · simp only [hs, ↓reduceIte] at e; cases e
      · next c l fs hf =>
        cases ac : P.act l <;> simp only [ac, hs, hn, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at e
        case mem f =>
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨⟨m, l'⟩, _, e⟩ := e
          cases e; exact h
        case spawn => cases e
        case dep t1 kind code k' =>
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨x, _, e⟩ := e
          cases e
        case promise => cases e; exact h
        case resolve =>
          split at e
          · cases e
          · split at e
            · cases e; exact h
            · cases e
        case peek => cases e; exact h
        case wait =>
          split at e
          · cases e; exact h
          · cases e
        case waitAny =>
          split at e
          · cases e; exact h
          · cases e
        case phase =>
          split at e
          · cases e
          · split at e
            · cases e; exact h
            · cases e
        case cancel =>
          split at e
          · cases e
          · split at e
            · cases e; exact h
            · cases e
        case canceled => cases e; exact h
        case drop => split at e <;> cases e
        case ret =>
          split at e
          · cases e; exact h
          · cases e
        case retTask =>
          split at e
          · cases e
          · cases e
          · cases e; exact h
        case shut => cases e
        case join => cases e

end Tasks

#print axioms Tasks.LSt.moves_link
#print axioms Tasks.LSt.moves_unmarked
#print axioms Tasks.LSt.woken_can
#print axioms Tasks.moves_lock
