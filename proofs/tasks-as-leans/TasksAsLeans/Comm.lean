import TasksAsLeans.Enq

/-!
# To work the line off, and a change that the manager doesn't see

`tr φ ψ m ext δ β` changes tasks by `φ`, threads by `ψ`, the memory to `m`, and puts `ext` behind the line. Where none of that is a task that the line or the
queue has (`A`), nor what one of those takes its value from, and all counts stay, the line can be worked off before or after it (`go_tr`). The end of a
task is such a change: its value is stored, those that waited for it are canceled with it, its thread goes, and its entry comes to the end of the line.
-/

namespace Tasks.LSt
variable {M L V : Type}
variable (φ : Tid → Option (Task L V) → Option (Task L V)) (ψ : Thr → Option (LTh L) → Option (LTh L)) (m : M → M) (ext : List Entry) (δ β : Nat) (A : Tid → Prop)

def tr (s : LSt M L V) : LSt M L V :=
  { s with mem := m s.mem, tasks := fun t => φ t (s.tasks t), threads := fun j => ψ j (s.threads j), line := s.line ++ ext, nextTask := s.nextTask + δ, back := s.back + β }

/-- A task of the line's or the queue's may get others that wait for it, or be canceled; nothing else of it changes. -/
structure Hidden : Prop where
  no : ∀ t, A t → φ t none = none
  yes : ∀ t, A t → ∀ x, ∃ y, φ t (some x) = some y ∧ y.kind = x.kind ∧ y.dead = x.dead ∧ y.code = x.code ∧
    φ t (some { x with code := none }) = some { y with code := none }
  /-- A thread that a task just got is left alone. -/
  new : ∀ t, A t → ∀ l w b, ψ (t + 1) (some { frames := [.runs (some t) l], worker := w, ready := b }) = some { frames := [.runs (some t) l], worker := w, ready := b }
  own : ∀ t, A t → ψ (t + 1) (some { frames := [.starts t] }) = some { frames := [.starts t] }

structure Sees (s : LSt M L V) : Prop where
  queue : ∀ p, ∀ t ∈ s.queue p, A t
  from_ : ∀ t, A t → ∀ x f c, s.tasks t = some x → x.code = some (some f, c) → (φ f (s.tasks f)).bind (·.val) = (s.tasks f).bind (·.val)
  /-- As many have given up a place, but for those whose entry that is stands at the end of the line, or whose place comes back there. -/
  lent : (s.tr φ ψ m ext δ β).count (·.lends) + (ext.map (·.places)).sum = s.count (·.lends) + (ext.filter (·.waits)).length
  withTask : (s.tr φ ψ m ext δ β).withTask = s.withTask
  busy : (s.tr φ ψ m ext δ β).busy = s.busy + (ext.map (·.places)).sum
  thread : ∀ t, A t → ψ (t + 1) (s.threads (t + 1)) = s.threads (t + 1)
  less : ∀ t, A t → t < s.nextTask

variable {φ ψ m ext δ β A} {s : LSt M L V}

/-- The task `t` gets the thread `y`. -/
def withTh (s : LSt M L V) (t : Tid) (y : LTh L) : LSt M L V := { s with threads := upd s.threads (t + 1) (some y) }

theorem tr_withTh {t : Tid} {y : LTh L} (h : ψ (t + 1) (some y) = some y) : (s.tr φ ψ m ext δ β).withTh t y = (s.withTh t y).tr φ ψ m ext δ β := by
  simp only [tr, withTh]
  congr 1; funext j
  simp only [upd]
  split
  · next e => subst e; exact h.symm
  · rfl
theorem tr_add (h : Hidden φ ψ A) {t : Tid} (a : A t) (l : L) (w b : Bool) : (s.tr φ ψ m ext δ β).add t l w b = (s.add t l w b).tr φ ψ m ext δ β :=
  tr_withTh (h.new t a l w b)
theorem tr_ownThread (h : Hidden φ ψ A) {t : Tid} (a : A t) : (s.tr φ ψ m ext δ β).ownThread t = (s.ownThread t).tr φ ψ m ext δ β := tr_withTh (h.own t a)

theorem count_withTh (g : s.Sees φ ψ m ext δ β A) {t : Tid} (a : A t) {y : LTh L} (h : ψ (t + 1) (some y) = some y) (p : LTh L → Bool) :
    ((s.withTh t y).tr φ ψ m ext δ β).count p + s.count p = (s.withTh t y).count p + (s.tr φ ψ m ext δ β).count p := by
  have lt : t < s.nextTask := g.less t a
  have two : ∀ (F G : Nat → Bool) (i n n' : Nat) (b : Bool), i < n → i < n' → F i = G i →
      ((List.range n').filter fun j => if j = i then b else F j).length + ((List.range n).filter G).length =
      ((List.range n).filter fun j => if j = i then b else G j).length + ((List.range n').filter F).length := fun F G i n n' b h h' e => by
    have h1 := count_set G i b n h
    have h2 := count_set F i b n' h'
    rw [e] at h2; omega
  have e0 : ((s.tr φ ψ m ext δ β).threads (t + 1)).any p = (s.threads (t + 1)).any p := by simp only [tr, g.thread t a]
  have e1 : ∀ f : Nat → Option (LTh L), (fun i => (if i = t + 1 then some y else f i).any p) = (fun i => if i = t + 1 then p y else (f i).any p) := fun f => by
    funext i; split <;> rfl
  have lt' : t + 1 < s.nextTask + 1 := Nat.succ_lt_succ lt
  have := two (fun j => ((s.tr φ ψ m ext δ β).threads j).any p) (fun j => (s.threads j).any p) (t + 1) (s.nextTask + 1) (s.nextTask + δ + 1)
    (p y) lt' (Nat.lt_of_lt_of_le lt' (by omega)) e0
  rw [← tr_withTh h]
  unfold LSt.count
  simp only [LSt.withTh, upd, e1]
  exact this

theorem leaving_tr : (s.tr φ ψ m ext δ β).leaving = s.leaving + (ext.filter (·.waits)).length := by
  simp only [leaving, tr, List.filter_append, List.length_append]

theorem returning_tr : (s.tr φ ψ m ext δ β).returning = s.returning + (ext.map (·.places)).sum := by
  simp only [returning, tr, List.map_append, List.sum_append]

theorem coming_tr (s s' : LSt M L V) (e : s'.line = s.line) : (s'.tr φ ψ m ext δ β).coming + s.coming = s'.coming + (s.tr φ ψ m ext δ β).coming := by
  simp only [coming, tr, List.filter_append, List.length_append, e]; omega

theorem Sees.withTh (g : s.Sees φ ψ m ext δ β A) {t : Tid} (a : A t) {y : LTh L} (h : ψ (t + 1) (some y) = some y) : (s.withTh t y).Sees φ ψ m ext δ β A where
  queue := g.queue
  from_ := g.from_
  lent := by
    have := count_withTh (s := s) (m := m) (ext := ext) (δ := δ) (β := β) g a h (·.lends); have := g.lent; omega
  withTask := by
    have h1 := count_withTh (s := s) (m := m) (ext := ext) (δ := δ) (β := β) g a h (·.worker); have h2 := g.withTask
    have h3 := coming_tr (φ := φ) (ψ := ψ) (m := m) (ext := ext) (δ := δ) (β := β) s (s.withTh t y) rfl
    unfold LSt.withTask at *
    have b1 : ((s.withTh t y).tr φ ψ m ext δ β).back = s.back + β := rfl
    have b2 : (s.tr φ ψ m ext δ β).back = s.back + β := rfl
    have b3 : (s.withTh t y).back = s.back := rfl
    rw [b1, b3]; rw [b2] at h2; omega
  busy := by
    have h1 := count_withTh (s := s) (m := m) (ext := ext) (δ := δ) (β := β) g a h (fun h => h.worker && !h.lends); have h2 := g.busy
    have h3 := coming_tr (φ := φ) (ψ := ψ) (m := m) (ext := ext) (δ := δ) (β := β) s (s.withTh t y) rfl
    unfold LSt.busy at *
    have b1 : ((s.withTh t y).tr φ ψ m ext δ β).back = s.back + β := rfl
    have b2 : (s.tr φ ψ m ext δ β).back = s.back + β := rfl
    have b3 : (s.withTh t y).back = s.back := rfl
    have b4 : (s.withTh t y).leaving = s.leaving := rfl
    rw [b1, b3, leaving_tr, b4]; rw [b2, leaving_tr] at h2; omega
  thread := fun t' a' => by
    simp only [LSt.withTh, upd]
    split
    · next e => cases Nat.succ.inj e; exact h
    · exact g.thread t' a'
  less := g.less
theorem Sees.add (h : Hidden φ ψ A) (g : s.Sees φ ψ m ext δ β A) {t : Tid} (a : A t) (l : L) (w b : Bool) : (s.add t l w b).Sees φ ψ m ext δ β A := g.withTh a (h.new t a l w b)
theorem Sees.ownThread (h : Hidden φ ψ A) (g : s.Sees φ ψ m ext δ β A) {t : Tid} (a : A t) : (s.ownThread t).Sees φ ψ m ext δ β A := g.withTh a (h.own t a)

theorem Sees.of (g : s.Sees φ ψ m ext δ β A) {s' : LSt M L V} (q : ∀ p, ∀ t ∈ s'.queue p, A t) (h1 : s'.threads = s.threads) (h2 : s'.tasks = s.tasks)
    (h3 : s'.back = s.back) (h4 : s'.line = s.line) (h5 : s'.nextTask = s.nextTask) : s'.Sees φ ψ m ext δ β A where
  queue := q
  from_ := by rw [h2]; exact g.from_
  lent := by have := g.lent; unfold LSt.count tr at *; simp only [h1, h5] at *; exact this
  withTask := by have := g.withTask; unfold LSt.withTask LSt.count LSt.coming tr at *; simp only [h1, h3, h4, h5] at *; exact this
  busy := by have := g.busy; unfold LSt.busy LSt.count LSt.coming LSt.leaving tr at *; simp only [h1, h3, h4, h5] at *; exact this
  thread := by rw [h1]; exact g.thread
  less := by rw [h5]; exact g.less

/-- So as many places are lent. -/
theorem Sees.lent' (g : s.Sees φ ψ m ext δ β A) : (s.tr φ ψ m ext δ β).lent = s.lent := by
  have := g.lent
  unfold LSt.lent; rw [leaving_tr, returning_tr]; omega

theorem tr_one (new : Bool) (most : Nat) : (s.tr φ ψ m ext δ β).one new most = (s.one new most).tr φ ψ m ext δ β := by
  unfold one; rw [show (s.tr φ ψ m ext δ β).shut = s.shut from rfl, show (s.tr φ ψ m ext δ β).made = s.made from rfl]; split <;> rfl

theorem tr_first : (s.tr φ ψ m ext δ β).first = s.first.map fun (t, s) => (t, s.tr φ ψ m ext δ β) := by
  unfold first
  generalize [8, 7, 6, 5, 4, 3, 2, 1, 0] = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.findSome?_cons]
    rw [show (s.tr φ ψ m ext δ β).queue = s.queue from rfl]
    cases s.queue p with
    | nil => exact ih
    | cons t ts => rfl

theorem Sees.first (g : s.Sees φ ψ m ext δ β A) {s' : LSt M L V} {t : Tid} (h : s.first = some (t, s')) : A t ∧ s'.Sees φ ψ m ext δ β A := by
  obtain ⟨p, ts, _, e, rfl⟩ := first_is h
  refine ⟨g.queue p t (e ▸ List.mem_cons_self ..), g.of (fun p' t' ht => ?_) rfl rfl rfl rfl rfl⟩
  simp only [upd] at ht
  split at ht
  · exact g.queue p t' (e ▸ List.mem_cons_of_mem _ ht)
  · exact g.queue p' t' ht

theorem Hidden.any (h : Hidden φ ψ A) {t : Tid} (a : A t) (p : Task L V → Bool) (hp : ∀ x y : Task L V, y.kind = x.kind → y.dead = x.dead → y.code = x.code → p y = p x)
    (o : Option (Task L V)) : (φ t o).any p = o.any p := by
  cases o with
  | none => rw [h.no t a]
  | some x => obtain ⟨y, e, k, d, c, _⟩ := h.yes t a x; rw [e]; exact hp x y k d c

theorem tr_begins (h : Hidden φ ψ A) (g : s.Sees φ ψ m ext δ β A) {t : Tid} (a : A t) :
    (s.tr φ ψ m ext δ β).begins t = (s.begins t).map fun (s, l) => (s.tr φ ψ m ext δ β, l) := by
  unfold begins
  rw [show (s.tr φ ψ m ext δ β).tasks t = φ t (s.tasks t) from rfl]
  cases hx : s.tasks t with
  | none => rw [h.no t a]; rfl
  | some x =>
    obtain ⟨y, ey, k, d, cy, e0⟩ := h.yes t a x
    rw [ey]
    cases hc : x.code with
    | none => rw [hc] at cy; simp [hc, cy]
    | some c =>
      rw [hc] at cy
      simp only [Option.bind_eq_bind, Option.bind_some, hc, cy]
      obtain ⟨f, c⟩ := c
      congr 2
      · simp only [tr, setTask]
        congr 1; funext t'
        simp only [upd]
        split
        · next e => subst e; exact e0.symm
        · rfl
      · cases f with
        | none => rfl
        | some f => exact congrArg c (g.from_ t a x f c hx hc)

theorem Sees.begins (g : s.Sees φ ψ m ext δ β A) {s' : LSt M L V} {t : Tid} {l : L} (hφ : ∀ f x, (φ f (some { x with code := none })).bind (·.val) = (φ f (some x)).bind (·.val))
    (hb : s.begins t = some (s', l)) : s'.Sees φ ψ m ext δ β A := by
  have k := begins_keeps hb
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := begins_threads hb
  simp only [LSt.begins, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨x, hx, ⟨f, c⟩, _, hb⟩ := hb
  cases hb
  refine ⟨g.queue, fun t' a' x' f' c' hx' hc' => ?_, g.lent, g.withTask, g.busy, g.thread, g.less⟩
  have nt : t' ≠ t := fun e => by subst e; simp only [setTask, upd, ↓reduceIte] at hx'; cases hx'; cases hc'
  simp only [setTask, upd, nt, ↓reduceIte] at hx'
  have := g.from_ t' a' x' f' c' hx' hc'
  simp only [setTask, upd]
  split
  · next e => subst e; rw [hx] at this; exact (hφ _ x).trans this
  · exact this

/-- What `φ` does goes neither by a task's code nor changes whether it's dead. -/
def Plain (φ : Tid → Option (Task L V) → Option (Task L V)) : Prop := ∀ f x, (φ f (some { x with code := none })).bind (·.val) = (φ f (some x)).bind (·.val)

theorem hand_tr (h : Hidden φ ψ A) (g : s.Sees φ ψ m ext δ β A) (new : Bool) {t : Tid} (a : A t) {late : Bool} :
    (s.tr φ ψ m ext δ β).hand new t late = (s.hand new t late).tr φ ψ m ext δ β ∧ (s.hand new t late).Sees φ ψ m ext δ β A := by
  unfold hand
  rw [show (s.tr φ ψ m ext δ β).tasks t = φ t (s.tasks t) from rfl, g.lent', tr_one]
  cases hx : s.tasks t with
  | none => rw [h.no t a]; exact ⟨rfl, g⟩
  | some x =>
    obtain ⟨y, ey, k, d, cy, _⟩ := h.yes t a x
    rw [ey]
    simp only [k, d, cy]
    split
    · exact ⟨rfl, g⟩
    · split
      · next p _ =>
        refine ⟨rfl, g.of (fun p' t' ht => ?_) (by unfold one; split <;> rfl) (one_tasks s new _) (by unfold one; split <;> rfl) (one_line s new _) (by unfold one; split <;> rfl)⟩
        simp only [upd] at ht
        split at ht
        · rcases List.mem_append.mp ht with ht | ht
          · exact g.queue p t' ht
          · cases List.mem_singleton.mp ht; exact a
        · exact g.queue p' t' ht
      · split
        · exact ⟨tr_ownThread h a, g.ownThread h a⟩
        · exact ⟨rfl, g⟩
      · exact ⟨rfl, g⟩

theorem hands_tr (h : Hidden φ ψ A) (new : Bool) {late : Bool} : ∀ (ts : List Tid) {s : LSt M L V}, s.Sees φ ψ m ext δ β A → (∀ t ∈ ts, A t) →
    ts.foldl (fun s t => s.hand new t late) (s.tr φ ψ m ext δ β) = (ts.foldl (fun s t => s.hand new t late) s).tr φ ψ m ext δ β ∧
      (ts.foldl (fun s t => s.hand new t late) s).Sees φ ψ m ext δ β A
  | [], _, g, _ => ⟨rfl, g⟩
  | t :: ts, s, g, a => by
    have ⟨e, g'⟩ := hand_tr h g new (a t (List.mem_cons_self ..)) (late := late)
    simp only [List.foldl_cons, e]
    exact hands_tr h new ts g' fun t' ht => a t' (List.mem_cons_of_mem _ ht)

/-- As many more count as busy as have their places back in what's put behind: so as much room is there. -/
theorem tr_room (h : (s.tr φ ψ m ext δ β).busy = s.busy + (ext.map (·.places)).sum) : (s.tr φ ψ m ext δ β).room = s.room := by
  unfold LSt.room
  rw [h, returning_tr, show (s.tr φ ψ m ext δ β).shut = s.shut from rfl, show (s.tr φ ψ m ext δ β).max = s.max from rfl, decide_eq_decide.mpr (show
    s.busy + (ext.map (·.places)).sum < s.max + (s.returning + (ext.map (·.places)).sum) ↔ s.busy < s.max + s.returning by omega)]
theorem Sees.room (g : s.Sees φ ψ m ext δ β A) : (s.tr φ ψ m ext δ β).room = s.room := tr_room g.busy
theorem Sees.idle (g : s.Sees φ ψ m ext δ β A) : (s.tr φ ψ m ext δ β).idle = s.idle := by unfold LSt.idle; rw [g.withTask]; rfl
theorem Sees.none_ (g : s.Sees φ ψ m ext δ β A) (e : Bool) : (s.tr φ ψ m ext δ β).none_ e = s.none_ e := by unfold LSt.none_; rw [g.withTask]; rfl

theorem Sees.allLeave (g : s.Sees φ ψ m ext δ β A) : (s.tr φ ψ m ext δ β).allLeave = s.allLeave.tr φ ψ m ext δ β ∧ s.allLeave.Sees φ ψ m ext δ β A := by
  refine ⟨?_, g.of (by rw [allLeave_queue]; exact g.queue) (allLeave_threads s) (allLeave_tasks s) (allLeave_back s) (allLeave_line s) (allLeave_shut s).2.2⟩
  unfold LSt.allLeave; rw [g.withTask, show (s.tr φ ψ m ext δ β).shut = s.shut from rfl]; split <;> rfl

theorem starts_tr (h : Hidden φ ψ A) (pl : Plain φ) : ∀ (n : Nat) {s : LSt M L V}, s.Sees φ ψ m ext δ β A →
    starts.go n (s.tr φ ψ m ext δ β) = (starts.go n s).tr φ ψ m ext δ β ∧ (starts.go n s).Sees φ ψ m ext δ β A
  | 0, _, g => g.allLeave
  | n + 1, s, g => by
    unfold starts.go
    rw [g.room, g.idle, tr_first]
    split
    · exact ⟨rfl, g⟩
    · cases hf : s.first with
      | none => exact g.allLeave
      | some b =>
        obtain ⟨t, s1⟩ := b
        have ⟨a, g1⟩ := g.first hf
        simp only [Option.map_some]
        rw [show ((s1.tr φ ψ m ext δ β).tasks t).any (·.dead) = (s1.tasks t).any (·.dead) from h.any a (·.dead) (fun _ _ _ d _ => d) _, tr_begins h g1 a]
        split
        · exact starts_tr h pl n g1
        · cases hb : s1.begins t with
          | none => exact ⟨rfl, g1⟩
          | some b =>
            simp only [Option.map_some, tr_add h a]
            exact starts_tr h pl n ((g1.begins pl hb).add h a _ _ _)

theorem spare_tr (g : s.Sees φ ψ m ext δ β A) (new : Bool) (e : Entry) :
    (s.tr φ ψ m ext δ β).spare new e = (s.spare new e).tr φ ψ m ext δ β ∧ (s.spare new e).Sees φ ψ m ext δ β A := by
  unfold spare; split
  · refine ⟨tr_one new _, ?_⟩
    have ot : (s.one new (s.made + 1)).queue = s.queue ∧ (s.one new (s.made + 1)).threads = s.threads ∧ (s.one new (s.made + 1)).tasks = s.tasks ∧
        (s.one new (s.made + 1)).back = s.back ∧ (s.one new (s.made + 1)).line = s.line ∧ (s.one new (s.made + 1)).nextTask = s.nextTask := by
      unfold one; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact g.of (by rw [ot.1]; exact g.queue) ot.2.1 ot.2.2.1 ot.2.2.2.1 ot.2.2.2.2.1 ot.2.2.2.2.2
  · exact ⟨rfl, g⟩

theorem works1_tr (h : Hidden φ ψ A) (pl : Plain φ) (g : s.Sees φ ψ m ext δ β A) (e : Entry) (a : ∀ t ∈ e.free, A t) :
    (s.tr φ ψ m ext δ β).works1 e = (s.works1 e).tr φ ψ m ext δ β ∧ (s.works1 e).Sees φ ψ m ext δ β A := by
  unfold works1
  dsimp only
  rw [g.none_]
  have ⟨h0, g0⟩ := spare_tr g (s.none_ e.settle) e
  have ⟨h1, g1⟩ := hands_tr h (s.none_ e.settle) (late := e.late) e.free g0 a
  rw [h0, h1]
  generalize e.free.foldl (fun s_1 t => s_1.hand (s.none_ e.settle) t e.late) (s.spare (s.none_ e.settle) e) = s1 at g1 ⊢
  unfold starts; exact starts_tr h pl _ g1

theorem Sees.line (g : s.Sees φ ψ m ext δ β A) (es : List Entry) : ({ s with line := es } : LSt M L V).Sees φ ψ m ext δ β A where
  queue := g.queue
  from_ := g.from_
  lent := g.lent
  withTask := by
    have h2 := g.withTask
    unfold LSt.withTask LSt.coming tr LSt.count at *
    simp only [List.filter_append, List.length_append] at *; omega
  busy := by
    have h2 := g.busy
    unfold LSt.busy LSt.coming LSt.leaving tr LSt.count at *
    simp only [List.filter_append, List.length_append] at *; omega
  thread := g.thread
  less := g.less

/-- **The line can be worked off before or after a change that it doesn't see.** -/
theorem go_tr (h : Hidden φ ψ A) (pl : Plain φ) : ∀ (es : List Entry) {s : LSt M L V}, s.line = es → s.Sees φ ψ m ext δ β A →
    (∀ e ∈ es, ∀ t ∈ e.free, A t) → locked.go (es ++ ext) (s.tr φ ψ m ext δ β) = locked.go ext ((locked.go es s).tr φ ψ m ext δ β) ∧
      (locked.go es s).Sees φ ψ m ext δ β A
  | [], _, _, g, _ => ⟨rfl, g⟩
  | e :: es, s, _, g, a => by
    simp only [locked.go, List.cons_append]
    rw [show ({ s.tr φ ψ m ext δ β with line := es ++ ext } : LSt M L V) = ({ s with line := es } : LSt M L V).tr φ ψ m ext δ β from rfl]
    have ⟨w, g'⟩ := works1_tr h pl (g.line es) e (a e (List.mem_cons_self ..))
    rw [w]
    exact go_tr h pl es (works1_line ..) g' fun e' he => a e' (List.mem_cons_of_mem _ he)

theorem locked_tr (h : Hidden φ ψ A) (pl : Plain φ) (g : s.Sees φ ψ m ext δ β A) (a : ∀ e ∈ s.line, ∀ t ∈ e.free, A t) :
    (s.tr φ ψ m ext δ β).locked = locked.go ext (s.locked.tr φ ψ m ext δ β) := (go_tr h pl s.line rfl g a).1

end Tasks.LSt

#print axioms Tasks.LSt.locked_tr
