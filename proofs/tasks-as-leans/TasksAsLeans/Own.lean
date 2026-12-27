import TasksAsLeans.Sim

/-!
# A step that only one thread sees, and the line

`own m i f` changes the memory and the frames of the thread `i`, and nothing that the manager goes by: which threads are workers, who gave up a place, who
waits. To work the line off before or after such a change is the same (`locked_own`). So a read of a reference, a look at a value and the like are one
and the same step for slean's manager and for official Lean's.
-/

namespace Tasks.LSt
variable {M L V : Type}

/-- The memory is `m m`, and the thread `i`, if there is one, has the frames `f` of its own. -/
def own (m : M → M) (i : Thr) (f : List (LFr L) → List (LFr L)) (s : LSt M L V) : LSt M L V :=
  { s with mem := m s.mem, threads := fun j => (s.threads j).map fun h => if j = i then { h with frames := f h.frames } else h }

variable {m : M → M} {i : Thr} {f : List (LFr L) → List (LFr L)}

theorem own_any (s : LSt M L V) (p : LTh L → Bool) (hp : ∀ h fs, p { h with frames := fs } = p h) (j : Thr) :
    ((s.own m i f).threads j).any p = (s.threads j).any p := by
  simp only [own]; cases s.threads j with
  | none => rfl
  | some h => simp only [Option.map_some, Option.any_some]; split <;> simp [hp]

theorem own_count (s : LSt M L V) (p : LTh L → Bool) (hp : ∀ h fs, p { h with frames := fs } = p h) : (s.own m i f).count p = s.count p := by
  unfold count
  rw [show (s.own m i f).nextTask = s.nextTask from rfl]
  congr 2; funext j; exact own_any s p hp j

theorem own_lent (s : LSt M L V) : (s.own m i f).lent = s.lent := by
  unfold lent; rw [own_count s _ fun _ _ => rfl]; rfl
theorem own_withTask (s : LSt M L V) : (s.own m i f).withTask = s.withTask := by
  unfold withTask; rw [own_count s _ fun _ _ => rfl]; rfl
theorem own_busy (s : LSt M L V) : (s.own m i f).busy = s.busy := by
  unfold busy; rw [own_count s _ fun _ _ => rfl]; rfl
theorem own_idle (s : LSt M L V) : (s.own m i f).idle = s.idle := by unfold idle; rw [own_withTask]; rfl
theorem own_room (s : LSt M L V) : (s.own m i f).room = s.room := by unfold room; rw [own_busy]; rfl
theorem own_none (s : LSt M L V) (e : Bool) : (s.own m i f).none_ e = s.none_ e := by unfold none_; rw [own_withTask]; rfl

theorem own_allLeave (s : LSt M L V) : (s.own m i f).allLeave = s.allLeave.own m i f := by
  unfold allLeave; rw [own_withTask]; rw [show (s.own m i f).shut = s.shut from rfl]; split <;> rfl

theorem own_one (s : LSt M L V) (new : Bool) (most : Nat) : (s.own m i f).one new most = (s.one new most).own m i f := by
  unfold one; rw [show (s.own m i f).shut = s.shut from rfl, show (s.own m i f).made = s.made from rfl]; split <;> rfl

theorem own_first (s : LSt M L V) : (s.own m i f).first = s.first.map fun (t, s) => (t, s.own m i f) := by
  unfold first
  generalize [8, 7, 6, 5, 4, 3, 2, 1, 0] = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.findSome?_cons]
    rw [show (s.own m i f).queue = s.queue from rfl]
    cases s.queue p with
    | nil => exact ih
    | cons t ts => rfl

theorem own_begins (s : LSt M L V) (t : Tid) : (s.own m i f).begins t = (s.begins t).map fun (s, l) => (s.own m i f, l) := by
  unfold begins
  rw [show (s.own m i f).tasks = s.tasks from rfl]
  cases s.tasks t with
  | none => rfl
  | some x => cases h : x.code with
    | none => simp [h]
    | some c => simp only [Option.bind_eq_bind, Option.bind_some, h]; rfl

/-- A thread that a task gets isn't `i`, which was there before. -/
theorem own_add (s : LSt M L V) (t : Tid) (l : L) (w b : Bool) (h : t + 1 ≠ i) : (s.own m i f).add t l w b = (s.add t l w b).own m i f := by
  simp only [add, own]
  congr 1; funext j
  simp only [upd]
  split
  · next e => simp [e, h]
  · rfl

theorem own_ownThread (s : LSt M L V) (t : Tid) (h : t + 1 ≠ i) : (s.own m i f).ownThread t = (s.ownThread t).own m i f := by
  simp only [ownThread, own]
  congr 1; funext j
  simp only [upd]
  split
  · next e => simp [e, h]
  · rfl

/-- The thread `i` is none that a task still gets: it's the main one, or its task has begun. (`Good`, below, has that of all threads that there are.) -/
def Fresh (s : LSt M L V) (i : Thr) : Prop := ∀ t x, s.tasks t = some x → t + 1 = i → x.code = none

theorem Fresh.begins {s s' : LSt M L V} {t : Tid} {l : L} (g : s.Fresh i) (h : s.begins t = some (s', l)) : t + 1 ≠ i ∧ s'.Fresh i := by
  simp only [LSt.begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, ⟨a, c⟩, hc, h⟩ := h
  cases h
  constructor
  · intro e
    have := g t x hx e
    rw [this] at hc; cases hc
  · intro t' x' h' e
    change (if t' = t then _ else s.tasks t') = _ at h'
    split at h'
    · cases h'; rfl
    · exact g t' x' h' e

theorem Fresh.of_tasks {s s' : LSt M L V} (g : s.Fresh i) (h : s'.tasks = s.tasks) : s'.Fresh i := fun t x hx e => g t x (h ▸ hx) e

theorem Fresh.one {s : LSt M L V} (g : s.Fresh i) (new : Bool) (most : Nat) : (s.one new most).Fresh i := by
  refine g.of_tasks ?_; unfold LSt.one; split <;> rfl

theorem Fresh.first {s s' : LSt M L V} {t : Tid} (g : s.Fresh i) (h : s.first = some (t, s')) : s'.Fresh i := by
  unfold LSt.first at h
  obtain ⟨p, _, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h
  · cases h; exact g.of_tasks rfl

theorem hand_own {s : LSt M L V} (g : s.Fresh i) (new : Bool) (t : Tid) {late : Bool} :
    (s.own m i f).hand new t late = (s.hand new t late).own m i f ∧ (s.hand new t late).Fresh i := by
  unfold hand
  rw [show (s.own m i f).tasks = s.tasks from rfl, own_lent, own_one]
  split
  · exact ⟨rfl, g⟩
  · next x hx =>
    split
    · exact ⟨rfl, g⟩
    · split
      · exact ⟨rfl, Fresh.of_tasks (Fresh.one g new _) rfl⟩
      · split
        · next hc => exact ⟨own_ownThread _ _ fun e => (by rw [g t x hx e] at hc; cases hc), g.of_tasks rfl⟩
        · exact ⟨rfl, g⟩
      · exact ⟨rfl, g⟩

theorem hands_own (new : Bool) {late : Bool} : ∀ (ts : List Tid) {s : LSt M L V}, s.Fresh i →
    ts.foldl (fun s t => s.hand new t late) (s.own m i f) = (ts.foldl (fun s t => s.hand new t late) s).own m i f ∧ (ts.foldl (fun s t => s.hand new t late) s).Fresh i
  | [], _, g => ⟨rfl, g⟩
  | t :: ts, s, g => by
    have ⟨e, g'⟩ := hand_own (m := m) (f := f) g new t (late := late)
    simp only [List.foldl_cons, e]
    exact hands_own new ts g'

theorem starts_go_own : ∀ (n : Nat) {s : LSt M L V}, s.Fresh i → starts.go n (s.own m i f) = (starts.go n s).own m i f ∧ (starts.go n s).Fresh i
  | 0, s, g => ⟨own_allLeave s, g.of_tasks (allLeave_tasks s)⟩
  | n + 1, s, g => by
    unfold starts.go
    rw [own_room, own_idle, own_first]
    split
    · exact ⟨rfl, g⟩
    · cases h : s.first with
      | none => exact ⟨own_allLeave s, g.of_tasks (allLeave_tasks s)⟩
      | some b =>
        obtain ⟨t, s1⟩ := b
        have g1 := g.first h
        simp only [Option.map_some]
        rw [show (s1.own m i f).tasks = s1.tasks from rfl, own_begins]
        split
        · exact starts_go_own n g1
        · cases h' : s1.begins t with
          | none => exact ⟨rfl, g1⟩
          | some b =>
            have ⟨ne, g'⟩ := g1.begins h'
            simp only [Option.map_some]
            rw [own_add _ _ _ _ _ ne]
            exact starts_go_own n (g'.of_tasks rfl)

theorem starts_own {s : LSt M L V} (g : s.Fresh i) : (s.own m i f).starts = s.starts.own m i f ∧ s.starts.Fresh i := by
  unfold starts; exact starts_go_own _ g

theorem spare_own {s : LSt M L V} (g : s.Fresh i) (new : Bool) (e : Entry) : (s.own m i f).spare new e = (s.spare new e).own m i f ∧ (s.spare new e).Fresh i := by
  unfold spare; split
  · exact ⟨own_one s new _, g.one new _⟩
  · exact ⟨rfl, g⟩

theorem works1_own {s : LSt M L V} (g : s.Fresh i) (e : Entry) : (s.own m i f).works1 e = (s.works1 e).own m i f ∧ (s.works1 e).Fresh i := by
  unfold works1
  rw [own_none]
  have ⟨h0, g0⟩ := spare_own (m := m) (f := f) g (s.none_ e.settle) e
  have ⟨h1, g1⟩ := hands_own (m := m) (f := f) (s.none_ e.settle) (late := e.late) e.free g0
  simp only [h0, h1]
  generalize e.free.foldl (fun s_1 t => s_1.hand (s.none_ e.settle) t e.late) (s.spare (s.none_ e.settle) e) = s1 at g1 ⊢
  exact starts_own g1

theorem go_own : ∀ (es : List Entry) {s : LSt M L V}, s.Fresh i → locked.go es (s.own m i f) = (locked.go es s).own m i f ∧ (locked.go es s).Fresh i
  | [], _, g => ⟨rfl, g⟩
  | e :: es, s, g => by
    simp only [locked.go]
    rw [show ({ s.own m i f with line := es } : LSt M L V) = ({ s with line := es } : LSt M L V).own m i f from rfl]
    have ⟨h, g'⟩ := works1_own (m := m) (f := f) (s := { s with line := es }) (g.of_tasks rfl) e
    rw [h]; exact go_own es g'

/-- **To work the line off before or after a step that only the thread `i` sees is the same.** -/
theorem locked_own {s : LSt M L V} (g : s.Fresh i) : (s.own m i f).locked = s.locked.own m i f := (go_own s.line g).1

end Tasks.LSt

#print axioms Tasks.LSt.locked_own
