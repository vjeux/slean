import TasksAsLeans.RingSteps

/-!
# A fair run with the ring is a fair one of the line's

`line_run`: for a run with the ring there's one of the line's through the same states, in which each entry is worked off right after the step that has handed it in; and it's fair if the ring's is.
-/

namespace Tasks
open LSt
variable {M L V : Type} {P : Prog M L V} {r r1 : RSt M L V} {s s1 s2 : LSt M L V} {i : Thr} {c : Counts}

/-! ## Who can go on with an entry in the line can once it's worked off -/

/-- What a thread's step here waits for. -/
theorem can_reason (g : s.Inv P) {h : LTh L} (hi : s.threads i = some h) (hw : h.waits = none) (hr : h.ready = true) (e : (Line.step P s i).isSome = true) :
    Reason P (h.frames.filterMap LFr.abs) (s.abs P).mem (s.abs P).tasks (Joined i (s.abs P)) := by
  have there : ∀ {t : Tid}, (s.tasks t).isSome = true → ((s.abs P).tasks t).isSome = true := fun {t} q => by
    have k := locked_keeps s t
    show (s.locked.tasks t).isSome = true
    cases h2 : s.locked.tasks t with
    | some _ => rfl
    | none => rw [h2] at k; cases h1 : s.tasks t with | none => rw [h1] at q; cases q | some _ => rw [h1] at k; cases k
  have bound : ∀ {α : Type} {t : Tid} {f : Task L V → Option α}, ((s.tasks t).bind f).isSome = true → (s.tasks t).isSome = true := fun {α t f} q => by
    cases h : s.tasks t with | none => rw [h] at q; cases q | some _ => rfl
  unfold Line.step at e
  simp only [hi, Option.bind_eq_bind, Option.bind_some, hr, hw, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at e
  cases hf : h.frames with
  | nil => trivial
  | cons f fs =>
    simp only [hf] at e
    cases f with
    | hands q => trivial
    | looked t t1 l => trivial
    | starts t => trivial
    | adds t t1 => exact there (bound e)
    | runs o l =>
      show Reason P (.runs o l :: fs.filterMap LFr.abs) _ _ _
      unfold Reason
      dsimp only at e ⊢
      cases a : P.act l <;> simp only [a] at e ⊢
      case mem f =>
        show (f s.locked.mem).isSome = true
        rw [locked_mem]
        cases h : f s.mem with | none => rw [h] at e; cases e | some q => rfl
      case dep t kind code k => exact there (bound e)
      case phase t k =>
        cases h : s.has t with
        | true => refine there ?_; unfold LSt.has at h; cases q : s.tasks t with | none => rw [q] at h; cases h | some _ => rfl
        | false => simp only [h, Bool.false_eq_true, ↓reduceIte] at e; exact there (bound e)
      case cancel t k => exact there (bound e)
      case drop t k => exact there (bound e)
      case resolve t v k =>
        have q : (s.tasks t).any (·.promise) = true := by cases q : (s.tasks t).any (·.promise) with | true => rfl | false => simp [q] at e
        have k := locked_keeps s t
        show (s.locked.tasks t).any (·.promise) = true
        cases h1 : s.tasks t with
        | none => rw [h1] at q; cases q
        | some x =>
          rw [h1] at k q
          cases h2 : s.locked.tasks t with
          | none => rw [h2] at k; cases k
          | some y => rw [h2] at k; simp only [Option.map_some, Option.some.injEq] at k; exact (show (bare y).promise = (bare x).promise by rw [k]).trans q
      case join k =>
        split at e
        · next q =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at q
          obtain ⟨⟨q1, q2⟩, q3⟩ := q
          have q1' : (s.abs P).made = 0 := q1
          have q2' : (s.abs P).back = 0 := q2
          have q4 : (List.range ((s.abs P).nextTask + 1)).all (fun j => j == i || ((s.abs P).threads j).isNone) = true := by
            rw [List.all_eq_true] at q3 ⊢
            intro j hj
            rw [abs_isNone g]; exact q3 j hj
          unfold Joined Joins State.allLeft
          rw [q1', q2', q4]; rfl
        · cases e
      case retTask t1 => cases o with | none => cases e | some _ => rfl

/-- **Who can go on with one entry in the line can once that's worked off.** -/
theorem still_can (g : s1.Inv P) (u : s1.Unmarked) {e : Entry} (hl : s1.line = [e]) (m : Line.moves P s1 .line = some s2) {w : Line.Who} (nw : w ≠ .line) (can : (Line.moves P s1 w).isSome = true) :
    (Line.moves P s2 w).isSome = true := by
  obtain ⟨g2, u2⟩ := moves_inv g u m
  obtain ⟨loc, gg⟩ := g.good
  have ws : s2 = ({ s1 with line := [] } : LSt M L V).works1 e := by
    have m : Line.works s1 = some s2 := m
    unfold Line.works at m; rw [hl] at m; cases m; rfl
  have lk : s2 = s1.locked := by rw [ws]; unfold locked; rw [hl]; rfl
  have ab : s2.abs P = s1.abs P := by rw [ws]; exact works1_abs P hl
  cases w with
  | line => exact absurd rfl nw
  | back =>
    have can : (Line.returns s1).isSome = true := can
    show (Line.returns s2).isSome = true
    unfold Line.returns at can ⊢
    have bk : s2.back = s1.back := by rw [ws]; exact works1_back e
    rw [bk]
    split at can
    · next q => rw [ite_yes q]; rfl
    · cases can
  | gives i =>
    have can : (Line.ends s1 i).isSome = true := can
    obtain ⟨s3, e3⟩ := Option.isSome_iff_exists.mp can
    obtain ⟨h, hi, ht, hle, _⟩ := ends_is e3
    exact gives_can (by rw [lk]; exact locked_thread gg hi) ht hle
  | thread i =>
    have can : (Line.step P s1 i).isSome = true := can
    show (Line.step P s2 i).isSome = true
    obtain ⟨h, hi⟩ : ∃ h, s1.threads i = some h := by
      cases q : s1.threads i with
      | none => unfold Line.step at can; rw [q] at can; cases can
      | some h => exact ⟨h, rfl⟩
    have hi2 : s2.threads i = some h := by rw [lk]; exact locked_thread gg hi
    cases hw : h.waits with
    | some ts =>
      -- it has been told, and has its place
      have q : h.told = true ∧ h.lends = false := by
        unfold Line.step at can
        simp only [hi, Option.bind_eq_bind, Option.bind_some, hw, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at can
        split at can
        · cases can
        · next q => simpa using q
      exact woken_can g2 hi2 (by rw [hw]; rfl) q.1 q.2
    | none =>
      cases hr : h.ready with
      | false =>
        unfold Line.step
        simp only [hi2, Option.bind_eq_bind, Option.bind_some, hr, hw, Option.isNone_none, Bool.not_false, Bool.and_self, ↓reduceIte]; rfl
      | true =>
        have R := can_reason g hi hw hr can
        rw [← ab] at R
        exact can_step g2 u2 hi2 hw R

/-- Who can go on in the line's state can in the ring's. -/
theorem ring_can {w : Ring.Who} (can : (Line.moves P r.s w.line).isSome = true) : (Ring.moves P r w).isSome = true := by
  cases w with
  | thread i =>
    have can : (Line.step P r.s i).isSome = true := can
    show (Ring.step P r i).isSome = true
    unfold Ring.step
    split
    · rfl
    · rw [Option.isSome_map]; exact can
    · rw [Option.isSome_map]; exact can
  | back => show ((Line.returns r.s).map _).isSome = true; rw [Option.isSome_map]; exact can
  | gives i =>
    obtain ⟨s3, e3⟩ := Option.isSome_iff_exists.mp (show (Line.ends r.s i).isSome = true from can)
    obtain ⟨h, hi, ht, hle, _⟩ := ends_is e3
    show (Ring.gives r i).isSome = true
    unfold Ring.gives
    simp only [hi, Option.bind_eq_bind, Option.bind_some, ht, hle, Bool.and_self, ↓reduceIte]; rfl

/-! ## The run -/

/-- What a step of the ring's is as steps of the line's. -/
structure RPiece (P : Prog M L V) (a : RSt M L V) (w : Option Ring.Who) (l : List (LSt M L V × Line.Who)) (b : RSt M L V) : Prop where
  path : Path (Line.moves P) a.s l b.s
  who : ∀ w', w = some w' → (a.s, w'.line) ∈ l
  /-- With an entry in the line that's what's next. -/
  line : ∀ x ∈ l, x.1.line ≠ [] → x.2 = .line
  /-- Who can go on somewhere in it can before it or after it. -/
  can : ∀ l1 m l2, l = l1 ++ l2 → Path (Line.moves P) a.s l1 m → Path (Line.moves P) m l2 b.s → ∀ w' : Ring.Who, (Line.moves P m w'.line).isSome = true →
    (Line.moves P a.s w'.line).isSome = true ∨ (Line.moves P b.s w'.line).isSome = true
  mem : ∃ l1 l2, l = l1 ++ l2 ∧ (∀ x ∈ l1, x.1.mem = a.s.mem) ∧ ∀ x ∈ l2, x.1.mem = b.s.mem

theorem path_nil {S W : Type} {moves : S → W → Option S} {a b : S} (h : Path moves a [] b) : a = b := by cases h; rfl
theorem path_cons {S W : Type} {moves : S → W → Option S} {a b : S} {x : S × W} {l : List (S × W)} (h : Path moves a (x :: l) b) : a = x.1 := by cases h; rfl

theorem RPiece.none : RPiece P r none [] r :=
  ⟨.nil, fun _ h => (by cases h), fun _ h => (by cases h), fun l1 m l2 e p1 _ w' h => (by
    cases l1 with
    | nil => rw [← path_nil p1] at h; exact .inl h
    | cons _ _ => cases e), [], [], rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem not_line (w : Ring.Who) : w.line ≠ .line := by cases w <;> exact fun h => by cases h

theorem RPiece.one (h : Right P r) {w : Ring.Who} (e : Ring.moves P r w = some r1) : ∃ l, RPiece P r (some w) l r1 := by
  obtain ⟨h1, s1, m, ⟨_, e1⟩ | ⟨⟨x, ln⟩, m2⟩⟩ := moves_right h e
  · refine ⟨[(r.s, w.line)], .cons m (e1 ▸ .nil), fun w' h => by cases h; exact List.mem_cons_self .., fun x hx n => ?_, fun l1 a l2 e p1 p2 w' q => ?_, [(r.s, w.line)], [], rfl, fun x hx => ?_, fun _ h => (by cases h)⟩
    · rw [List.mem_singleton.mp hx] at n; exact absurd h.line n
    · cases l1 with
      | nil => rw [← path_nil p1] at q; exact .inl q
      | cons y l1 =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.2.symm
        rw [path_nil p2] at q; exact .inr q
    · rw [List.mem_singleton.mp hx]
  · obtain ⟨g1, u1⟩ := moves_inv h.inv h.unmarked m
    have mm : s1.mem = r1.s.mem := by
      have m2 : Line.works s1 = some r1.s := m2
      have lk : s1.locked = r1.s := by
        unfold Line.works at m2; rw [ln] at m2
        have m2 : ({ s1 with line := [] } : LSt M L V).works1 x = r1.s := Option.some.inj m2
        rw [← m2]; unfold locked; rw [ln]; rfl
      rw [← lk, locked_mem]
    refine ⟨[(r.s, w.line), (s1, .line)], .cons m (.cons m2 .nil), fun w' h => by cases h; exact List.mem_cons_self .., fun x hx n => ?_, fun l1 a l2 e p1 p2 w' q => ?_, [(r.s, w.line)], [(s1, .line)], rfl, fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd h.line n
      · rw [List.mem_singleton.mp hx]
    · cases l1 with
      | nil => rw [← path_nil p1] at q; exact .inl q
      | cons y l1 =>
        simp only [List.cons_append, List.cons.injEq] at e
        cases l1 with
        | nil =>
          rw [List.nil_append] at e
          rw [← e.2] at p2; rw [path_cons p2] at q
          exact .inr (still_can g1 u1 ln m2 (not_line w') q)
        | cons z l1 =>
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.2.2.symm
          rw [path_nil p2] at q; exact .inr q
    · rw [List.mem_singleton.mp hx]
    · rw [List.mem_singleton.mp hx]; exact mm

/-- **For a run with the ring there's one of the line's, through the same states,** and it's fair if that one is. -/
theorem line_run {R : RSt M L V} (ours : Run (RSt M L V) Ring.Who R (Ring.moves P)) (h : Right P R) :
    ∃ c : Chain (Line.moves P), (∀ k, c.st k = (ours.at_ k).s) ∧ (ours.Fair → c.run.Fair) ∧
      ∀ k, ∃ l1 l2, c.l k = l1 ++ l2 ∧ (∀ x ∈ l1, x.1.mem = (c.st k).mem) ∧ ∀ x ∈ l2, x.1.mem = (c.st (k + 1)).mem := by
  have all : ∀ k, Right P (ours.at_ k) := fun k => by
    induction k with
    | zero => rw [ours.begins]; exact h
    | succ k ih =>
      have go := ours.goes k
      cases hw : ours.who k with
      | none => rw [hw] at go; rw [show ours.at_ (k + 1) = ours.at_ k from go]; exact ih
      | some w => rw [hw] at go; exact (moves_right ih go).1
  have piece : ∀ k, ∃ l, RPiece P (ours.at_ k) (ours.who k) l (ours.at_ (k + 1)) := fun k => by
    have go := ours.goes k
    cases hw : ours.who k with
    | none => rw [hw] at go; rw [show ours.at_ (k + 1) = ours.at_ k from go]; exact ⟨[], .none⟩
    | some w => rw [hw] at go; exact RPiece.one (all k) go
  have pc := fun k => (piece k).choose_spec
  let c : Chain (Line.moves P) := { st := fun k => (ours.at_ k).s, l := fun k => (piece k).choose, path := fun k => (pc k).path }
  refine ⟨c, fun _ => rfl, fun fair => c.fair fun w can n => ?_, fun k => (pc k).mem⟩
  -- what the ring can do
  have usual : ∀ w' : Ring.Who, (∀ n, ∃ k, n ≤ k ∧ c.Can w'.line k) → ∃ k, n ≤ k ∧ ∃ a, (a, w'.line) ∈ c.l k := fun w' can => by
    obtain ⟨m, hm, em⟩ := fair w' (fun n1 => by
      obtain ⟨k, lk, l1, a, l2, e, q, p1, p2⟩ := can n1
      rcases (pc k).can l1 a l2 e p1 p2 w' q with q | q
      · exact ⟨k, lk, ring_can q⟩
      · exact ⟨k + 1, Nat.le_succ_of_le lk, ring_can q⟩) n
    exact ⟨m, hm, _, (pc m).who w' em⟩
  cases w with
  | thread i => exact usual (.thread i) can
  | back => exact usual .back can
  | gives i => exact usual (.gives i) can
  | line =>
    obtain ⟨k, lk, l1, a, l2, e, q, p1, p2⟩ := can n
    have ne : a.line ≠ [] := fun h => by
      have q : (Line.works a).isSome = true := q
      unfold Line.works at q; rw [h] at q; cases q
    cases l2 with
    | nil => rw [path_nil p2] at ne; exact absurd (all (k + 1)).line ne
    | cons x l2 =>
      have m : x ∈ c.l k := by rw [e]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have := (pc k).line x m (by rw [← path_cons p2]; exact ne)
      exact ⟨k, lk, x.1, by rw [← this]; exact m⟩

end Tasks

#print axioms Tasks.still_can
#print axioms Tasks.line_run
