/-!
# A file that's checked beside others gets the answer that it gets alone (`slean check`, spec 033 FR2, spec 044 FR60, FR61, FR62)

`slean check` imports once what several files import, before the process has any session. Then each file is a session that begins with that import, with as many threads as it has tasks.
What the import left that can still change is a cell (a reference), or a thunk that nobody has asked. Such a thunk is a cell, too: it's empty until somebody has asked, and whoever finds
it empty runs its function and puts the value there. Each session has a cell of its own for each that it uses, made from the import's when it first uses it. Before a run changes
something outside, or runs code of its file's own, which may write anywhere, it leaves: then the file is checked from its start in a process that it has to itself. So is one that was
stopped, or whose time was up, or that ran when its process went.

**What is to be shown,** for any files, any number of threads of each, and any order in which all of them take their steps:

* `finds_what_it_finds_alone`: as long as a file hasn't left, each of its threads is where it would be if the file had been alone, with the same steps in the same order, and it finds in
  each cell what it would find then. So whatever answer it gives beside others is one that it can give alone. It has done nothing outside by then, nor would it have alone;
* `nothing_is_done_outside`: the process that they share never does anything outside, whoever has left it, so what a file does from its start again in a process of its own is done once;
* `each_is_open_once`, `rounds_end`: `slean check` comes to its end whatever its processes do with the files that they're given, and until then each file that has no answer is in one
  group, once.

The controls: without one of the two rules a file's answer goes by another one's (`bug_one_cell_for_all`, `bug_code_of_its_own_runs_here`).

**Taken as given:**
* That it's known what the import left that can change: each cell and each thunk is noted as it's made. What else can change of it is a task, a promise, or an object of the runtime's of
  which nobody has said that it's everybody's: with one of these no file is checked beside others (`made_for_all`).
* That slean's own statics hold nothing of one session's that another one finds: `cargo xtask global-state` asks each of them.
* That the code of the imports writes to memory by cells and thunks alone, as Lean's compiler makes it, or belongs to slean.
* That of two threads of one session that ask a thunk at once one runs its function, and the other one waits: that's as without sessions (`lean_thunk_get_core`).
* That a file in a process of its own always has an answer: `alone` gives one also where that process crashes.
* That a thread which could go on in a `lean` gets to go on here (spec 010 FR77). What follows says what a file finds, whenever that is, and not that its next step comes: until Dec 30, 2026 a task that
  waited for the first of several kept its place, and what it waited for never got one.
* A cell that a file has made itself isn't here: nobody else has its address.

| here | in the code | as read |
|---|---|---|
| `Together.cell`: a cell | `engines/slean-rt-core/src/session.rs` `Session::cell` | `e1b1f01f` |
| the same: a thunk | `engines/slean-rt-core/src/session.rs` `Session::thunk` | `f304b786` |
| `Rules.own`: whose cell it is that somebody reads or writes | `engines/slean-rt-core/src/session.rs` `cell_of_global` | `3fef7749` |
| the same: whose thunk | `engines/slean-rt-core/src/session.rs` `thunk_of` | `c47d9793` |
| the import's `n` cells: all that were made before the sessions | `engines/slean-rt-core/src/session.rs` `freeze` | `99cc5b52` |
| the same: and what else would have to be one | `engines/slean-rt-core/src/session.rs` `made_for_all` | `40d1e018` |
| `Rules.leaves` | `engines/slean-rt-core/src/session.rs` `leaves_before` | `5d8ac27c` |
| the same, where something is done all the same | `engines/slean-rt-core/src/session.rs` `Session::stays` | `bfa97110` |
| `beyond`: something outside | `engines/slean-rt-core/src/io.rs` `refused` | `9433ba8f` |
| `beyond`: code of the file's own | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::own_code` | `ea739291` |
| `Act.goes` | `engines/slean-rt-core/src/session.rs` `Session::is_told_to_leave` | `1bf21093` |
| `together`: what each file begins with, which is the import of all of them, with the file's own name for its module's, as it has it alone | `engines/slean-driver/src/check.rs` `Work::answer` | `8e68b3f5` |
| the same: the table of what's derived from the import is each one's own | `engines/slean-driver/src/check.rs` `as_just_imported` | `dcae5f11` |
| the answer of one that has left, and of one that hasn't, with what it wrote to its session's own streams | `engines/slean-driver/src/check.rs` `Together::check` | `76763349` |
| `after`, `round` | `engines/slean-driver/src/check.rs` `check_all` | `72a7e0b3` |
| `after`: a file by itself has an answer | `engines/slean-driver/src/check.rs` `check_groups` | `3968db40` |
-/

namespace CheckedBesideOthers

variable {n : Nat} {V : Type}

/-! ## The files' runs -/

/-- What a thread of a file's run does next, by what it has found so far. The import left `n` cells. -/
inductive Does (n : Nat) (V : Type) : Type where
  | ends
  | reads (c : Fin n) (next : V → Does n V)
  | writes (c : Fin n) (v : V) (next : Does n V)
  /-- It starts a task. -/
  | starts (task next : Does n V)
  /-- It would change something outside, or have code of the file's own run, which writes `v` at the address `a`, wherever that is; and it goes on by whether it could. -/
  | beyond (a : Nat) (v : V) (next : Bool → Does n V)

/-- `f`, but `v` for `a`. -/
def upd {K X : Type} [DecidableEq K] (f : K → X) (a : K) (v : X) : K → X := fun x => if x = a then v else f x

@[simp] theorem upd_self {K X : Type} [DecidableEq K] (f : K → X) (a : K) (v : X) : upd f a v a = v := by simp [upd]
@[simp] theorem upd_other {K X : Type} [DecidableEq K] (f : K → X) {a b : K} (v : X) (h : b ≠ a) : upd f a v b = f b := by simp [upd, h]

/-- A file in a process that it has to itself, which imports what the file imports. -/
structure Alone (n : Nat) (V : Type) where
  threads : List (Does n V)
  cells : Fin n → V
  /-- What it did outside, or by code of its own. -/
  outside : List Nat := []

/-- Its thread `k` takes a step. -/
def Alone.step (s : Alone n V) (k : Nat) : Alone n V :=
  match s.threads[k]? with
  | some (.reads c next) => { s with threads := s.threads.set k (next (s.cells c)) }
  | some (.writes c v next) => { s with threads := s.threads.set k next, cells := upd s.cells c v }
  | some (.starts task next) => { s with threads := s.threads.set k next ++ [task] }
  | some (.beyond a v next) => { s with
      threads := s.threads.set k (next true)
      cells := fun c => if c.val = a then v else s.cells c
      outside := a :: s.outside }
  | some .ends | none => s

/-- The file whose first thread is `file`, over an import that left `g`, after the steps `ks`. -/
def alone (g : Fin n → V) (file : Does n V) (ks : List Nat) : Alone n V := ks.foldl Alone.step { threads := [file], cells := g }

/-! ## One process for all of them -/

/-- What the code does so and not otherwise. -/
structure Rules where
  /-- Each session has a cell of its own for each of the import's. -/
  own : Bool := true
  /-- A run leaves before it goes beyond. -/
  leaves : Bool := true

structure Together (n : Nat) (V : Type) where
  /-- The memory. The import's cells are at the first `n` addresses. -/
  mem : Nat → V
  /-- Nobody has anything from here on. -/
  free : Nat
  /-- Where the session of a file has its own cell for one of the import's, if it has one yet. -/
  own : Nat → Fin n → Option Nat
  threads : Nat → List (Does n V)
  left : Nat → Bool
  /-- What was done outside here, and by which file. -/
  outside : List (Nat × Nat)

/-- The cell that the session `i` uses for the import's `c`: made now if it has none. -/
def Together.cell (r : Rules) (s : Together n V) (i : Nat) (c : Fin n) : Nat × Together n V :=
  match r.own, s.own i c with
  | false, _ => (c, s)
  | true, some a => (a, s)
  | true, none => (s.free, { s with
      mem := upd s.mem s.free (s.mem c)
      free := s.free + 1
      own := upd s.own i (upd (s.own i) c (some s.free)) })

/-- What happens next. -/
inductive Act where
  /-- The thread `k` of the file `i` takes a step. (One of a file that has left goes on until its code has returned.) -/
  | step (i k : Nat)
  /-- The file `i` is told to leave as its time is up, or was stopped. -/
  | goes (i : Nat)

def Together.act (r : Rules) (s : Together n V) : Act → Together n V
  | .goes i => { s with left := upd s.left i true }
  | .step i k => match (s.threads i)[k]? with
    | some (.reads c next) =>
      let at_ := s.cell r i c
      { at_.2 with threads := upd at_.2.threads i ((s.threads i).set k (next (at_.2.mem at_.1))) }
    | some (.writes c v next) =>
      let at_ := s.cell r i c
      { at_.2 with threads := upd at_.2.threads i ((s.threads i).set k next), mem := upd at_.2.mem at_.1 v }
    | some (.starts task next) => { s with threads := upd s.threads i ((s.threads i).set k next ++ [task]) }
    | some (.beyond a v next) => match r.leaves with
      | true => { s with left := upd s.left i true, threads := upd s.threads i ((s.threads i).set k (next false)) }
      | false => { s with
          threads := upd s.threads i ((s.threads i).set k (next true))
          mem := upd s.mem a v
          outside := (i, a) :: s.outside }
    | some .ends | none => s

/-- The files over an import that left `g`, as they begin. (The rest of the memory holds whatever it holds.) -/
def begun (g : Fin n → V) (rest : V) (files : Nat → Does n V) : Together n V where
  mem a := if h : a < n then g ⟨a, h⟩ else rest
  free := n
  own _ _ := none
  threads i := [files i]
  left _ := false
  outside := []

def together (r : Rules) (g : Fin n → V) (rest : V) (files : Nat → Does n V) (acts : List Act) : Together n V := acts.foldl (Together.act r) (begun g rest files)

/-- What the file `i` finds in the import's cell `c`. -/
def Together.finds (s : Together n V) (i : Nat) (c : Fin n) : V := s.mem ((s.own i c).getD c)

/-- The steps of the file `i` alone, in their order. -/
def mine (i : Nat) : List Act → List Nat
  | [] => []
  | .step i' k :: acts => if i' = i then k :: mine i acts else mine i acts
  | .goes _ :: acts => mine i acts

/-- What holds at every moment. `a i` is the file `i` alone. -/
structure Right (g : Fin n → V) (s : Together n V) (a : Nat → Alone n V) : Prop where
  /-- Nobody writes to a cell of the import's. -/
  imports : ∀ c : Fin n, s.mem c = g c
  low : n ≤ s.free
  owns : ∀ {i c x}, s.own i c = some x → n ≤ x ∧ x < s.free
  /-- No two have one cell. -/
  one : ∀ {i c i' c' x}, s.own i c = some x → s.own i' c' = some x → i = i' ∧ c = c'
  same : ∀ {i}, s.left i = false → s.threads i = (a i).threads ∧ (∀ c, s.finds i c = (a i).cells c) ∧ (a i).outside = []
  outside : s.outside = []

theorem begun_right (g : Fin n → V) (rest : V) (files : Nat → Does n V) : Right g (begun g rest files) fun i => { threads := [files i], cells := g } where
  imports c := by simp [begun]
  low := Nat.le_refl _
  owns h := by cases h
  one h := by cases h
  same _ := ⟨rfl, fun c => by simp [Together.finds, begun], rfl⟩
  outside := rfl

/-- A session's own cell is that one's alone, and has what it found there before; nobody finds anything else than before. -/
theorem cell_right {g : Fin n → V} {s : Together n V} {a} (h : Right g s a) (i : Nat) (c : Fin n) :
    Right g (s.cell {} i c).2 a ∧ (s.cell {} i c).2.own i c = some (s.cell {} i c).1 ∧ (s.cell {} i c).2.mem (s.cell {} i c).1 = s.finds i c ∧
      (s.cell {} i c).2.threads = s.threads ∧ (s.cell {} i c).2.left = s.left ∧ ∀ i' c', (s.cell {} i c).2.finds i' c' = s.finds i' c' := by
  cases o : s.own i c with
  | some x =>
    have e : s.cell {} i c = (x, s) := by simp [Together.cell, o]
    rw [e]; exact ⟨h, o, by simp [Together.finds, o], rfl, rfl, fun _ _ => rfl⟩
  | none =>
    have e : s.cell {} i c = (s.free, { s with mem := upd s.mem s.free (s.mem c), free := s.free + 1, own := upd s.own i (upd (s.own i) c (some s.free)) }) := by
      simp [Together.cell, o]
    rw [e]
    have lt : ∀ c : Fin n, (c : Nat) ≠ s.free := fun c => by have := c.isLt; have := h.low; omega
    -- (what anybody's cell is now is what it was, or this one)
    have old : ∀ {i' c' x}, (upd s.own i (upd (s.own i) c (some s.free))) i' c' = some x → (i' = i ∧ c' = c ∧ x = s.free) ∨ (s.own i' c' = some x ∧ x < s.free) := by
      intro i' c' x hx
      by_cases ei : i' = i
      · subst ei
        by_cases ec : c' = c
        · subst ec
          rw [upd_self, upd_self] at hx
          exact .inl ⟨rfl, rfl, (Option.some.inj hx).symm⟩
        · rw [upd_self, upd_other _ _ ec] at hx
          exact .inr ⟨hx, (h.owns hx).2⟩
      · rw [upd_other _ _ ei] at hx
        exact .inr ⟨hx, (h.owns hx).2⟩
    have finds : ∀ i' c', ({ s with mem := upd s.mem s.free (s.mem c), free := s.free + 1, own := upd s.own i (upd (s.own i) c (some s.free)) } : Together n V).finds i' c' = s.finds i' c' := by
      intro i' c'
      have not_new : ∀ {o' : Option Nat}, o' = s.own i' c' → upd s.mem s.free (s.mem c) (o'.getD c') = s.mem ((s.own i' c').getD c') := by
        intro o' eo; subst eo
        cases ho : s.own i' c' with
        | none => exact upd_other _ _ (lt c')
        | some x => exact upd_other _ _ (by have := (h.owns ho).2; show x ≠ s.free; omega)
      show upd s.mem s.free (s.mem c) (((upd s.own i (upd (s.own i) c (some s.free))) i' c').getD c') = s.mem ((s.own i' c').getD c')
      by_cases ei : i' = i
      · subst ei
        by_cases ec : c' = c
        · subst ec; simp [o]
        · exact not_new (by rw [upd_self, upd_other _ _ ec])
      · exact not_new (by rw [upd_other _ _ ei])
    refine ⟨⟨fun c' => ?_, Nat.le_succ_of_le h.low, fun hx => ?_, fun h₁ h₂ => ?_, fun l => ?_, h.outside⟩, by simp, by simp [Together.finds, o], rfl, rfl, finds⟩
    · exact (upd_other _ _ (lt c')).trans (h.imports c')
    · rcases old hx with ⟨_, _, rfl⟩ | ⟨ho, lt'⟩
      · exact ⟨h.low, Nat.lt_succ_self _⟩
      · exact ⟨(h.owns ho).1, Nat.lt_succ_of_lt lt'⟩
    · rcases old h₁ with ⟨rfl, rfl, rfl⟩ | ⟨h₁, n₁⟩ <;> rcases old h₂ with ⟨rfl, rfl, new⟩ | ⟨h₂, n₂⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd n₂ (Nat.lt_irrefl _)
      · rw [new] at n₁; exact absurd n₁ (Nat.lt_irrefl _)
      · exact h.one h₁ h₂
    · obtain ⟨t, f, w⟩ := h.same l
      exact ⟨t, fun c' => (finds _ c').trans (f c'), w⟩

/-- What the file `i` does leaves all others as they are. -/
theorem others {g : Fin n → V} {s s' : Together n V} {a} (h : Right g s a) (i : Nat) (x : Alone n V)
    (imports : ∀ c : Fin n, s'.mem c = g c) (low : n ≤ s'.free) (owns : ∀ {i c x}, s'.own i c = some x → n ≤ x ∧ x < s'.free)
    (one : ∀ {i c i' c' x}, s'.own i c = some x → s'.own i' c' = some x → i = i' ∧ c = c') (outside : s'.outside = [])
    (left : ∀ i' ≠ i, s'.left i' = s.left i') (threads : ∀ i' ≠ i, s'.threads i' = s.threads i') (finds : ∀ i' ≠ i, ∀ c, s'.finds i' c = s.finds i' c)
    (its : s'.left i = false → s'.threads i = x.threads ∧ (∀ c, s'.finds i c = x.cells c) ∧ x.outside = []) : Right g s' (upd a i x) := by
  refine ⟨imports, low, owns, one, fun {i'} l => ?_, outside⟩
  by_cases e : i' = i
  · subst e; rw [upd_self]; exact its l
  · rw [left i' e] at l
    obtain ⟨t, f, w⟩ := h.same l
    rw [upd_other _ _ e]
    exact ⟨(threads i' e).trans t, fun c => (finds i' e c).trans (f c), w⟩

/-- What a step of the file `i` does with it alone. -/
def with_step (a : Nat → Alone n V) : Act → Nat → Alone n V
  | .step i k => upd a i ((a i).step k)
  | .goes _ => a

theorem act_right {g : Fin n → V} {s : Together n V} {a} (h : Right g s a) (act : Act) : Right g (s.act {} act) (with_step a act) := by
  cases act with
  | goes i =>
    refine ⟨h.imports, h.low, h.owns, h.one, fun {i'} l => ?_, h.outside⟩
    have e : i' ≠ i := by rintro rfl; simp [Together.act] at l
    exact h.same (i := i') (by simpa [Together.act, e] using l)
  | step i k =>
    show Right g (s.act {} (.step i k)) (upd a i ((a i).step k))
    -- (what it finds next, where it hasn't left, it finds alone as well)
    have alike {d : Does n V} (at_ : (s.threads i)[k]? = some d) (l : s.left i = false) : (a i).threads[k]? = some d := by rw [← (h.same l).1]; exact at_
    simp only [Together.act]
    split
    · next c next at_ =>
      obtain ⟨hr, _, m, t', l', f'⟩ := cell_right h i c
      refine others h i _ hr.imports hr.low hr.owns hr.one hr.outside (fun i' _ => congrFun l' i') (fun i' e => ?_) (fun i' _ c' => f' i' c') fun l => ?_
      · exact (upd_other _ _ e).trans (congrFun t' i')
      · have l : s.left i = false := (congrFun l' i).symm.trans l
        obtain ⟨t, f, w⟩ := h.same l
        simp only [Alone.step, alike at_ l]
        exact ⟨by rw [upd_self, m, f c, t], fun c' => (f' i c').trans (f c'), w⟩
    · next c v next at_ =>
      obtain ⟨hr, o, m, t', l', f'⟩ := cell_right h i c
      generalize hx : (s.cell {} i c).1 = x at o m
      generalize hs : (s.cell {} i c).2 = s' at hr o m t' l' f'
      obtain ⟨lo, _⟩ := hr.owns o
      -- (nobody else's cell is there, nor one of the import's)
      have elsewhere {i' c'} (ne : ¬(i' = i ∧ c' = c)) : ((s'.own i' c').getD c') ≠ x := by
        cases o' : s'.own i' c' with
        | none => have := c'.isLt; show (c' : Nat) ≠ x; omega
        | some x' => rintro rfl; exact ne (hr.one o' o)
      refine others h i _ (fun c' => ?_) hr.low hr.owns hr.one hr.outside (fun i' _ => congrFun l' i') (fun i' e => ?_) (fun i' e c' => ?_) fun l => ?_
      · exact (upd_other _ _ (by have := c'.isLt; omega)).trans (hr.imports c')
      · exact (upd_other _ _ e).trans (congrFun t' i')
      · exact (upd_other _ _ (elsewhere fun e' => e e'.1)).trans (f' i' c')
      · have l : s.left i = false := (congrFun l' i).symm.trans l
        obtain ⟨t, f, w⟩ := h.same l
        simp only [Alone.step, alike at_ l]
        refine ⟨by rw [upd_self, t], fun c' => ?_, w⟩
        by_cases e : c' = c
        · subst e; simp [Together.finds, o]
        · rw [upd_other _ _ e, ← f c', ← f' i c']
          exact upd_other _ _ (elsewhere fun e' => e e'.2)
    · next task next at_ =>
      refine others h i _ h.imports h.low h.owns h.one h.outside (fun _ _ => rfl) (fun i' e => upd_other _ _ e) (fun _ _ _ => rfl) fun l => ?_
      obtain ⟨t, f, w⟩ := h.same l
      simp only [Alone.step, alike at_ l]
      exact ⟨by rw [upd_self, t], f, w⟩
    · next b v next at_ =>
      refine others h i _ h.imports h.low h.owns h.one h.outside (fun i' e => upd_other _ _ e) (fun i' e => upd_other _ _ e) (fun _ _ _ => rfl) fun l => ?_
      simp at l
    · next at_ =>
      refine others h i _ h.imports h.low h.owns h.one h.outside (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun l => ?_
      simp only [Alone.step, alike at_ l]
      exact h.same l
    · next at_ =>
      refine others h i _ h.imports h.low h.owns h.one h.outside (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun l => ?_
      have : (a i).threads[k]? = none := by rw [← (h.same l).1]; exact at_
      simp only [Alone.step, this]
      exact h.same l

theorem right (g : Fin n → V) (rest : V) (files : Nat → Does n V) (acts : List Act) :
    Right g (together {} g rest files acts) fun i => alone g (files i) (mine i acts) := by
  suffices ∀ (s : Together n V) a, Right g s a → Right g (acts.foldl (Together.act {}) s) fun i => (mine i acts).foldl Alone.step (a i) from
    this _ _ (begun_right g rest files)
  induction acts with
  | nil => exact fun _ _ h => h
  | cons act acts ih =>
    intro s a h
    have := ih _ _ (act_right h act)
    refine cast (congrArg _ (funext fun i => ?_)) this
    cases act with
    | goes i' => rfl
    | step i' k =>
      by_cases e : i = i'
      · subst e; simp [with_step, mine]
      · have e' : ¬i' = i := fun e' => e e'.symm
        simp [with_step, mine, e, e']

/-- **Theorem.** As long as the file `i` hasn't left, it is where it would be alone after the same steps, all of its threads, and finds what it would find then in each cell of the import's; and it
would have done nothing outside by then. -/
theorem finds_what_it_finds_alone (g : Fin n → V) (rest : V) (files : Nat → Does n V) (acts : List Act) (i : Nat) (l : (together {} g rest files acts).left i = false) :
    (together {} g rest files acts).threads i = (alone g (files i) (mine i acts)).threads ∧
      (∀ c, (together {} g rest files acts).finds i c = (alone g (files i) (mine i acts)).cells c) ∧ (alone g (files i) (mine i acts)).outside = [] :=
  (right g rest files acts).same l

/-- **Theorem.** And nothing is done outside in the process that they share, also by those that have left it. -/
theorem nothing_is_done_outside (g : Fin n → V) (rest : V) (files : Nat → Does n V) (acts : List Act) : (together {} g rest files acts).outside = [] :=
  (right g rest files acts).outside

/-! ## Which process has which file -/

/-- What's left of the group `g` once its process has ended, which has answered some of its files, and had begun with some: each that it had begun with has a process of its own next, and the others
have one together; where it had begun with none, each has its own. -/
def after (answered begun : Nat → Bool) (g : List Nat) : List (List Nat) :=
  let (apart, rest) := (g.filter (!answered ·)).partition fun i => !g.any begun || begun i
  apart.map ([·]) ++ if rest = [] then [] else [rest]

/-- All groups, by what each one's process does. -/
def round (does : List Nat → (Nat → Bool) × (Nat → Bool)) (groups : List (List Nat)) : List (List Nat) := groups.flatMap fun g => after (does g).1 (does g).2 g

/-- **Theorem.** What has no answer yet is in one group after that, and as often as before: once. -/
theorem each_is_open_once (answered begun : Nat → Bool) (g : List Nat) : (after answered begun g).flatten.Perm (g.filter (!answered ·)) := by
  have flat (l : List Nat) : (l.map ([·])).flatten = l := by induction l <;> simp_all
  have last (l : List Nat) : (if l = [] then [] else [l]).flatten = l := by split <;> simp_all
  simp only [after, List.partition_eq_filter_filter, List.flatten_append, flat, last]
  exact List.filter_append_perm _ _

/-- How much there's to do at most: a file by itself is done in one round, and one of several may need two. -/
def size (g : List Nat) : Nat := 2 * g.length - 1

theorem sizes_of_one (l : List Nat) : ((l.map ([·])).map size).sum = l.length := by induction l <;> simp_all [size]; omega

theorem after_is_less {answered begun : Nat → Bool} {g : List Nat} (some : g ≠ []) (one : ∀ i, g = [i] → answered i = true) :
    ((after answered begun g).map size).sum < size g ∧ ∀ g' ∈ after answered begun g, g' ≠ [] := by
  generalize hp : (fun i => !g.any begun || begun i) = p
  generalize ho : g.filter (!answered ·) = o
  have e : after answered begun g = (o.filter p).map ([·]) ++ if o.filter (!p ·) = [] then [] else [o.filter (!p ·)] := by
    simp [after, List.partition_eq_filter_filter, hp, ho, Function.comp_def]
  have le : o.length ≤ g.length := by rw [← ho]; exact List.length_filter_le _ _
  have both : (o.filter p).length + (o.filter (!p ·)).length = o.length := by
    have := (List.filter_append_perm p o).length_eq
    simpa using this
  have pos : 0 < g.length := List.length_pos_iff.2 some
  refine ⟨?_, fun g' h => ?_⟩
  · rw [e, List.map_append, List.sum_append, sizes_of_one]
    by_cases r : o.filter (!p ·) = []
    · -- (each has its own next, or an answer)
      rw [r] at both
      simp only [r, ite_true, List.map_nil, List.sum_nil, size]
      by_cases l : g.length = 1
      · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 l
        have : o = [] := by rw [← ho]; simp [one i rfl]
        simp [this]
      · have : (o.filter p).length = o.length := by simpa using both
        omega
    · -- (the process had begun with one, which isn't among the rest)
      have rest : 0 < (o.filter (!p ·)).length := List.length_pos_iff.2 r
      have less : (o.filter (!p ·)).length < g.length := by
        obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos rest
        have hb : g.any begun = true := by
          have := (List.mem_filter.1 hj).2
          rw [← hp] at this
          cases h : g.any begun <;> simp_all
        obtain ⟨i, hi, bi⟩ := List.any_eq_true.1 hb
        rw [← ho, List.filter_filter]
        refine Nat.lt_of_le_of_ne (List.length_filter_le _ _) fun same => ?_
        have all := List.length_filter_eq_length_iff.1 same i hi
        rw [← hp] at all
        simp [bi] at all
      simp only [r, ite_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size]
      omega
  · rw [e] at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; simp
    · split at h
      · cases h
      · next r => rw [List.mem_singleton.1 h]; exact r

/-- **Theorem.** After as many rounds as there's to do at most each file has its answer, whatever the processes do, if only a file by itself has one always. -/
theorem rounds_end (does : Nat → List Nat → (Nat → Bool) × (Nat → Bool)) (one : ∀ t i, (does t [i]).1 i = true) (groups : List (List Nat)) (some : ∀ g ∈ groups, g ≠ []) :
    ∃ t ≤ (groups.map size).sum, (List.range t).foldl (fun gs t => round (does t) gs) groups = [] := by
  -- (one round has less to do after it)
  have less (t : Nat) : ∀ gs : List (List Nat), (∀ g ∈ gs, g ≠ []) → gs ≠ [] →
      ((round (does t) gs).map size).sum < (gs.map size).sum ∧ ∀ g ∈ round (does t) gs, g ≠ [] := by
    intro gs
    induction gs with
    | nil => intro _ h; exact absurd rfl h
    | cons g gs ih =>
      intro some _
      obtain ⟨l, s⟩ := after_is_less (some g (List.mem_cons_self ..)) (answered := (does t g).1) (begun := (does t g).2) (by rintro i rfl; exact one t i)
      have some' : ∀ g ∈ gs, g ≠ [] := fun g' h => some g' (List.mem_cons_of_mem _ h)
      have e : round (does t) (g :: gs) = after (does t g).1 (does t g).2 g ++ round (does t) gs := by simp [round]
      rw [e, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      by_cases no : gs = []
      · subst no
        refine ⟨by simpa [round] using l, fun g' h => ?_⟩
        rcases List.mem_append.1 h with h | h
        · exact s g' h
        · simp [round] at h
      · obtain ⟨l', s'⟩ := ih some' no
        refine ⟨by omega, fun g' h => ?_⟩
        rcases List.mem_append.1 h with h | h
        · exact s g' h
        · exact s' g' h
  suffices ∀ m t₀ (gs : List (List Nat)), (∀ g ∈ gs, g ≠ []) → (gs.map size).sum ≤ m →
      ∃ t ≤ m, (List.range' t₀ t).foldl (fun gs t => round (does t) gs) gs = [] by
    obtain ⟨t, h, e⟩ := this _ 0 groups some (Nat.le_refl _)
    exact ⟨t, h, by rw [List.range_eq_range']; exact e⟩
  intro m
  induction m with
  | zero =>
    intro t₀ gs some le
    refine ⟨0, Nat.le_refl _, ?_⟩
    by_cases no : gs = []
    · simp [no]
    · have := (less t₀ gs some no).1; omega
  | succ m ih =>
    intro t₀ gs some le
    by_cases no : gs = []
    · exact ⟨0, Nat.zero_le _, by simp [no]⟩
    · obtain ⟨l, s⟩ := less t₀ gs some no
      obtain ⟨t, h, e⟩ := ih (t₀ + 1) _ s (by omega)
      exact ⟨t + 1, by omega, by rw [List.range'_succ, List.foldl_cons]; exact e⟩

/-! ## Controls -/

/-- One file writes to the import's cell. -/
def writes : Does 1 Nat := .writes 0 7 .ends
/-- One goes by what's there: it takes a step more where that isn't 0. -/
def asks : Does 1 Nat := .reads 0 fun v => if v = 0 then .ends else .starts .ends .ends

/-- **Control.** With one cell for all sessions the second file finds what the first one has written, and isn't where it would be alone. -/
theorem bug_one_cell_for_all : let s := together { own := false } (fun _ => 0) 0 (fun i => if i = 0 then writes else asks) [.step 0 0, .step 1 0, .step 1 0]
    s.left 1 = false ∧ (s.threads 1).length ≠ (alone (fun _ => 0) asks [0, 0]).threads.length := by decide

/-- **Control.** If a file's own code ran here it could write into the cell that another session has (at 1: behind the import's one). -/
theorem bug_code_of_its_own_runs_here :
    let own : Does 1 Nat := .writes 0 0 asks
    let s := together { leaves := false } (fun _ => 0) 0 (fun i => if i = 0 then .beyond 1 7 fun _ => .ends else own) [.step 1 0, .step 0 0, .step 1 0, .step 1 0]
    s.left 1 = false ∧ (s.threads 1).length ≠ (alone (fun _ => 0) own [0, 0, 0]).threads.length := by decide

#print axioms finds_what_it_finds_alone
#print axioms nothing_is_done_outside
#print axioms each_is_open_once
#print axioms rounds_end
#print axioms bug_one_cell_for_all
#print axioms bug_code_of_its_own_runs_here

end CheckedBesideOthers
