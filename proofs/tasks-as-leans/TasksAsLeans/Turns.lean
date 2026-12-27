import TasksAsLeans.Hold
import TasksAsLeans.Gives

/-!
# A worker whose `bind` waits is there again

He writes that down behind all that stands in the line (`turns`). Until that's worked off he counts as busy, as before it. So the line can be worked off before or after it
(`turns_locked`).
-/

namespace Tasks.LSt
variable {M L V : Type} {P : Prog M L V} {s : LSt M L V} {loc : Tid → Option Place}

/-! ## How many come back stays, whatever is worked off -/

theorem one_back (new : Bool) (most : Nat) : (s.one new most).back = s.back := by unfold one; split <;> rfl
theorem hand_back (new late : Bool) (t : Tid) : (s.hand new t late).back = s.back := by
  unfold hand
  split
  · rfl
  · split
    · rfl
    · split
      · exact one_back _ _
      · split <;> rfl
      · rfl
theorem hands_back (new late : Bool) : ∀ (ts : List Tid) (s : LSt M L V), (ts.foldl (fun s t => s.hand new t late) s).back = s.back
  | [], _ => rfl
  | t :: ts, s => (hands_back new late ts (s.hand new t late)).trans (hand_back new late t)
theorem starts_back : ∀ (n : Nat) (s : LSt M L V), (starts.go n s).back = s.back
  | 0, s => allLeave_back s
  | n + 1, s => by
    unfold starts.go
    split
    · rfl
    · split
      · exact allLeave_back s
      · next h =>
        have h1 := (first_rest h).2.2.1
        split
        · exact (starts_back n _).trans h1
        · split
          · next s2 l h2 => exact ((starts_back n (s2.add _ l true false)).trans (begins_threads h2).2.2.2.1).trans h1
          · exact h1
theorem works1_back (e : Entry) : (s.works1 e).back = s.back := by
  rw [works1_any, starts_back, hands_back]
  unfold spare; split
  · exact one_back _ _
  · rfl
theorem go_back : ∀ (es : List Entry) (s : LSt M L V), (locked.go es s).back = s.back
  | [], _ => rfl
  | e :: es, s => (go_back es _).trans (works1_back (s := ({ s with line := es } : LSt M L V)) e)
theorem locked_back : s.locked.back = s.back := go_back s.line s

/-! ## The counts are the same with him in the line -/

theorem turns_coming : s.turns.coming = s.coming + 1 := by unfold coming turns; simp [List.filter_append]
theorem turns_leaving : s.turns.leaving = s.leaving := by unfold leaving turns; simp [List.filter_append]
theorem turns_returning : s.turns.returning = s.returning := by unfold returning turns; simp [List.map_append]
theorem turns_withTask (p : 0 < s.back) : s.turns.withTask = s.withTask := by
  show s.count (·.worker) + (s.back - 1) + s.turns.coming = s.count (·.worker) + s.back + s.coming
  rw [turns_coming]; omega
theorem turns_busy (p : 0 < s.back) : s.turns.busy = s.busy := by
  show s.count (fun h => h.worker && !h.lends) + (s.back - 1) + s.turns.coming + s.turns.leaving = s.count (fun h => h.worker && !h.lends) + s.back + s.coming + s.leaving
  rw [turns_coming, turns_leaving]; omega
theorem turns_lent : s.turns.lent = s.lent := by unfold lent; rw [turns_leaving, turns_returning]; rfl
theorem turns_idle (p : 0 < s.back) : s.turns.idle = s.idle := by unfold idle; rw [turns_withTask p]; rfl
theorem turns_room (p : 0 < s.back) : s.turns.room = s.room := by unfold room; rw [turns_busy p, turns_returning]; rfl
theorem turns_none (p : 0 < s.back) (e : Bool) : s.turns.none_ e = s.none_ e := by unfold none_; rw [turns_withTask p]; rfl

/-! ## So each thing that's done is the same -/

theorem turns_one (new : Bool) (most : Nat) : s.turns.one new most = (s.one new most).turns := by
  unfold one; rw [show s.turns.shut = s.shut from rfl, show s.turns.made = s.made from rfl]; split <;> rfl
theorem turns_first : s.turns.first = s.first.map fun (t, s) => (t, s.turns) := by
  unfold LSt.first
  generalize [8, 7, 6, 5, 4, 3, 2, 1, 0] = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.findSome?_cons]
    rw [show s.turns.queue = s.queue from rfl]
    cases s.queue p with
    | nil => exact ih
    | cons t ts => rfl
theorem turns_begins {t : Tid} : s.turns.begins t = (s.begins t).map fun (s, l) => (s.turns, l) := by
  unfold LSt.begins
  rw [show s.turns.tasks = s.tasks from rfl]
  cases hx : s.tasks t with
  | none => rfl
  | some x => cases h : x.code with
    | none => simp [h]
    | some c => simp only [Option.bind_eq_bind, Option.bind_some, h]; rfl
theorem turns_hand (new late : Bool) (t : Tid) : s.turns.hand new t late = (s.hand new t late).turns := by
  unfold hand
  rw [show s.turns.tasks = s.tasks from rfl]
  cases hx : s.tasks t with
  | none => rfl
  | some x =>
    dsimp only
    split
    · rfl
    · cases x.kind with
      | queued p => dsimp only; rw [turns_lent, show s.turns.max = s.max from rfl, turns_one]; rfl
      | dedicated => dsimp only; split <;> rfl
      | sync => rfl
theorem turns_hands (new late : Bool) : ∀ (ts : List Tid) (s : LSt M L V), ts.foldl (fun s t => s.hand new t late) s.turns = (ts.foldl (fun s t => s.hand new t late) s).turns
  | [], _ => rfl
  | t :: ts, s => by simp only [List.foldl_cons]; rw [turns_hand]; exact turns_hands new late ts (s.hand new t late)
theorem turns_allLeave (p : 0 < s.back) : s.turns.allLeave = s.allLeave.turns := by
  unfold allLeave; rw [turns_withTask p, show s.turns.shut = s.shut from rfl]; split <;> rfl
theorem turns_starts : ∀ (n : Nat) (s : LSt M L V), 0 < s.back → starts.go n s.turns = (starts.go n s).turns
  | 0, _, p => turns_allLeave p
  | n + 1, s, p => by
    unfold starts.go
    rw [turns_idle p, turns_room p, turns_first]
    split
    · rfl
    · cases hf : s.first with
      | none => exact turns_allLeave p
      | some a =>
        obtain ⟨t, s1⟩ := a
        have p1 : 0 < s1.back := by rw [(first_rest hf).2.2.1]; exact p
        simp only [Option.map_some]
        rw [show s1.turns.tasks = s1.tasks from rfl]
        split
        · exact turns_starts n s1 p1
        · rw [turns_begins]
          cases hb : s1.begins t with
          | none => rfl
          | some a =>
            obtain ⟨s2, l⟩ := a
            have p2 : 0 < s2.back := by rw [(begins_threads hb).2.2.2.1]; exact p1
            exact turns_starts n (s2.add t l true false) p2
theorem turns_works1 (e : Entry) (p : 0 < s.back) : s.turns.works1 e = (s.works1 e).turns := by
  rw [works1_any, works1_any, turns_none p]
  have sp : s.turns.spare (s.none_ e.settle) e = (s.spare (s.none_ e.settle) e).turns := by
    unfold spare; split
    · rw [show s.turns.made = s.made from rfl, turns_one]
    · rfl
  rw [sp, turns_hands]
  refine turns_starts _ _ ?_
  rw [hands_back]
  unfold spare; split
  · rw [one_back]; exact p
  · exact p

theorem go_turns : ∀ (es : List Entry) (s : LSt M L V), s.line = es → 0 < s.back →
    locked.go (es ++ [{ free := [], settle := true }]) s.turns =
      locked.go [{ free := [], settle := true }] ({ (locked.go es s) with back := (locked.go es s).back - 1, line := [{ free := [], settle := true }] } : LSt M L V)
  | [], s, h, _ => by
    have : s.turns = ({ s with back := s.back - 1, line := [{ free := [], settle := true }] } : LSt M L V) := by unfold turns; rw [h]; rfl
    rw [this]; rfl
  | e :: es, s, _, p => by
    simp only [List.cons_append, locked.go]
    have q := turns_works1 (s := ({ s with line := es } : LSt M L V)) e p
    rw [show ({ s.turns with line := es ++ [{ free := [], settle := true }] } : LSt M L V) = ({ s with line := es } : LSt M L V).turns from rfl, q]
    exact go_turns es _ (works1_line ..) (by rw [works1_back]; exact p)

/-- **The line worked off, with him in it.** -/
theorem turns_locked (p : 0 < s.back) :
    s.turns.locked = ({ s.locked with back := s.locked.back - 1, line := [{ free := [], settle := true }] } : LSt M L V).locked := go_turns s.line s rfl p

theorem GoodAt.turns (g : s.GoodAt P [] loc) (p : 0 < s.back) : s.turns.GoodAt P [] loc := by
  have at' : ∀ pl, s.turns.at_ [] pl = s.at_ [] pl := fun pl => by
    cases pl with
    | line => simp only [at_, LSt.turns, List.flatMap_append]; simp
    | _ => rfl
  exact ⟨fun pl t => by rw [at']; exact g.mem pl t, fun pl => by rw [at']; exact g.nodup pl, g.task, g.own, g.over, g.promise, g.dead, g.nowhere, g.there, g.threads, g.thread,
    by rw [turns_withTask p]; exact g.made⟩

end Tasks.LSt

#print axioms Tasks.LSt.turns_locked
