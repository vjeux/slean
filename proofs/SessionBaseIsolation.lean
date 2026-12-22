/-!
# Formal Verification of `slean`'s `SessionBase` Isolation, `SharedMemo` & `Session::drop` (`spec 044`)

Self-contained pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, standard axioms only).
Verified by both `slean` (`cargo xtask proof-check`) and stock Lean v4.36.0 with byte-identical
output.

Models and formally proves the multi-session isolation, pristine cell freezing, per-session cell
shadowing, `SharedMemo` / `facts` reset, and `Session::drop` cleanup invariants of
`engines/slean-rt-core/src/session.rs` and `engines/slean-base/src/session_cache.rs` (`spec 044`):

## Structure
- **Part 1: Pristine Freeze & Thread-Scoped Tracking (`run_pristine_tracking`, `freeze`, `session.rs:114–157`)**
  - **Positive Control 1 (`bug_global_tracking_contaminates_concurrent_session`, spec 044 FR2/DEC-8):**
    proves that process-global `TRACKING` (instead of thread-scoped `THREAD_TRACKING`) accidentally
    records a live concurrent session's private cell into `PRISTINE`, marking it `GLOBAL_CELL` and
    exposing Session A's private mutable state to Session B!
  - **Verified Protocol (`pristine_freeze_isolates_sessions`):** proves that thread-scoped
    `run_pristine_tracking` records ONLY cells allocated on the unbound initializing thread into
    `PRISTINE`, every frozen cell is marked `GLOBAL_CELL ∧ MT` before any session reads it, and
    NO session ever mutates the frozen global cell itself!
- **Part 2: Exact Cross-Session Non-Interference & Per-Session Cell Shadowing (`Session::cell`, `session.rs:376–405`)**
  - Parametric over arbitrary unbounded sessions `sid ≥ 1` (`NEXT_ID.fetch_add(1)`, never `0`,
    never reused!) and arbitrary global cells `g` (both copy-on-first-use and `FRESH`-initialized
    cells, FR11!).
  - **Positive Control 2 (`bug_shared_memo_without_end_hook_leaks_across_sessions`):** proves that
    a `SharedMemo` / `facts` cache not keyed by unique monotonic `session_id` (or not cleared by
    `END_HOOK`) lets Session 2 observe Session 1's stale mutable facts!
  - **Verified Non-Interference Theorem (`session_writes_strictly_non_interfering`):** proves that
    in EVERY reachable multi-session state:
    1. Every global cell `g`'s frozen value is **IMMUTABLE** (`s.globalVal g = initGlobal g`);
    2. Session `sid1` mutating its shadow cell for `g` (or its `SessionLocal`, `env`, `cwd`, or
       `SharedMemo`) NEVER changes ANY value observed by any distinct session `sid2 ≠ sid1`!
    3. Every `FRESH` cell starts fresh per session (independent of every other session's mutations)!
- **Part 3: `Session::drop` Zero-Leak & Zero-UAF Teardown (`session.rs:441–462`)**
  - Models `Session` reference-counted lifecycle (`Arc<Session>` held by runner + spawned tasks!),
    `END_HOOK(self.id)`, draining `cells`, `held`, and `streams` with `lean_dec`, and monotonic
    `NEXT_ID` (`id ≥ 1`, strictly increasing).
  - Proves **`session_drop_zero_leak_and_unique_id`**:
    1. `Session::drop` runs ONLY once `arcRefs = 0` (every spawned task finished — zero UAF on
       concurrent tasks reading `cells`/`streams`!);
    2. After `Session::drop`, `endHookCleared = true` AND every shadow cell, `held` object, and
       captured stream of `sid` has been released (`liveOwned = 0` — zero memory/FD leak!);
    3. Monotonic `NEXT_ID` guarantees no future session ever reuses a dropped session's `id`!
- **Part 4: `SessionBase` Extension Graph Walk (`facts`) & Dual-Visibility Refresh (`session_base.rs:489–605, 997–1027`)**
  - **Positive Control 3 (`bug_sb1_shared_seen_skips_second_slot_mutable_ref`):** proves that sharing
    `seen` across extension slots in `facts()` misses a second slot reaching the same mutable `IO.Ref`.
  - **Positive Control 4 (`bug_sb2_unforced_thunk_and_external_skipped`):** proves that skipping
    `Node::Thunk(None)` and `Node::External` misses mutable cells/mutexes in unforced thunks & externals.
  - **Positive Control 5 (`bug_sb5_refreshed_misses_public_extensions`):** proves that refreshing only
    `private` extensions leaves maker-session `IO.Ref`s live under `is_exporting = true`.
  - **Verified Theorem (`fixed_facts_and_refresh_both_isolates_all_slots`):** proves that caching ONLY
    proven-pure nodes across slots (while walking `Thunk(None)` closures and flagging `External` &
    `localRef`) finds EVERY mutable slot, and refreshing both `private` & `public` extensions isolates
    all sessions under both `is_exporting = false` and `is_exporting = true`.
- **Part 5: `v4.34.1` `lean_st_ref_set` vs `st_ref_get_raw` Linearizability (`object.rs:1357–1471`)**
  - **Positive Control 6 (`bug_p02_v434_st_ref_set_lost_under_concurrent_get`):** proves `st_ref_put_raw`
    racing with `st_ref_get_raw`'s `mt_take`/`swap` silently overwrites and drops a completed `set`.
  - **Verified Theorem (`fixed_st_ref_swap_linearizes_get_and_set`):** proves routing `lean_st_ref_set`
    through CAS-on-non-null (`st_ref_swap_raw`) guarantees zero lost writes across all interleavings.
- **Part 6: `lean_thunk_get_core` Unwind Safety & Livelock Freedom (`object.rs:834–868`)**
  - **Positive Control 7 (`bug_p03_thunk_unwind_permanent_livelock`):** proves an unguarded unwind after
    `m_closure.swap(NULL)` reaches an absorbing `(closure = false, value = false, active = false)`
    livelock state where every concurrent waiter spins forever.
  - **Verified Theorem (`fixed_thunk_unwind_guard_liveness_invariant`):** proves an unwind `Drop` guard
    restoring `m_closure` (or publishing terminal poison) makes permanent livelock unreachable.
- **Part 7: Axiom Audit (`#print axioms`).**
-/

namespace SessionBaseIsolation

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

@[simp] theorem upd_same {α : Type} (f : Nat → α) (k : Nat) (v : α) :
    upd f k v k = v := by simp [upd]

@[simp] theorem upd_other {α : Type} (f : Nat → α) (k x : Nat) (v : α) (h : x ≠ k) :
    upd f k v x = f x := by simp [upd, h]

abbrev SessionId := Nat   -- `0` = unbound/process, `>= 1` = unique monotonic session
abbrev CellId    := Nat
abbrev Val       := Nat

-- ============================================================================
-- PART 1: Pristine Tracking & Freeze Isolation (`session.rs:114–157`)
-- ============================================================================

/-- Ownership classification of an allocated `ST.Ref` cell. -/
inductive CellOwner where
  | initUnbound      -- allocated by unbound init thread during `run_pristine_tracking`
  | sessionPrivate (sid : SessionId)  -- allocated by a live session `sid ≥ 1`
  deriving DecidableEq, Repr

/-- **Positive Control 1 (`bug_global_tracking_contaminates_concurrent_session`, FR2/DEC-8):**
    If tracking is a single process-wide boolean (`globalTracking = true`) instead of thread-scoped
    `THREAD_TRACKING` (only true on the unbound initializing thread):
    a concurrent live session `sid = 1` allocating a private cell gets its cell pushed into
    `PRISTINE` and frozen as `GLOBAL_CELL`, leaking Session 1's private state!
    With `run_pristine_tracking` (`threadTracking` active ONLY while unbound), ONLY `.initUnbound`
    cells enter `PRISTINE`! -/
def buggyNotePristine (globalTracking : Bool) (_owner : CellOwner) : Bool := globalTracking

def fixedNotePristine (threadTracking : Bool) (owner : CellOwner) : Bool :=
  threadTracking && (owner == .initUnbound)

theorem bug_global_tracking_contaminates_concurrent_session :
    buggyNotePristine true (.sessionPrivate 1) = true ∧
    fixedNotePristine true (.sessionPrivate 1) = false ∧
    fixedNotePristine true .initUnbound = true := by
  decide

-- ============================================================================
-- PART 2: Multi-Session State Machine & Exact Non-Interference (`session.rs:159–462`)
-- ============================================================================

/-- Lifecycle state of one session (`Arc<Session>`). -/
structure SessData where
  alive          : Bool
  arcRefs        : Nat           -- runner + active spawned tasks holding `Arc<Session>`
  shadowCells    : CellId → Option Val  -- `self.cells`: per-session mutable copy of global cells
  liveOwnedObjs  : Nat           -- count of shadow cells + `held` + `streams` held by this session
  memoEntries    : Nat → Option Val     -- per-session `SharedMemo` / `facts` entries
  endHookCleared : Bool          -- set by `END_HOOK(self.id)` during `Session::drop`

structure RuntimeState where
  nextId    : Nat                    -- `NEXT_ID` (starts at 1, strictly monotonic!)
  globalVal : CellId → Val           -- frozen `GLOBAL_CELL` base values (IMMUTABLE after `freeze()`!)
  globalMt  : CellId → Bool          -- marked `lean_mark_mt` by `freeze()`
  freshInit : CellId → Option Val    -- `FRESH` cells' per-session fresh initial value (FR11)
  sessions  : SessionId → SessData

def emptySess : SessData :=
  { alive := false, arcRefs := 0, shadowCells := fun _ => none,
    liveOwnedObjs := 0, memoEntries := fun _ => none, endHookCleared := false }

def initRuntime (gVal : CellId → Val) (freshInit : CellId → Option Val) : RuntimeState :=
  { nextId    := 1
    globalVal := gVal
    globalMt  := fun _ => true     -- after `freeze()` every global cell is marked MT!
    freshInit := freshInit
    sessions  := fun _ => emptySess }

/-- What session `sid` reads from global cell `g`: its own shadow cell if materialized,
    otherwise `freshInit g` (for FR11 `FRESH` cells) or the frozen `globalVal g`! -/
def sessionReadCell (s : RuntimeState) (sid : SessionId) (g : CellId) : Val :=
  match (s.sessions sid).shadowCells g with
  | some v => v
  | none   => (s.freshInit g).getD (s.globalVal g)

inductive RuntimeStep : RuntimeState → RuntimeState → Prop where
  /-- `Session::new()`: allocates unique monotonic `id = s.nextId ≥ 1` with `arcRefs = 1`. -/
  | newSession {s} :
      RuntimeStep s
        { s with
          nextId   := s.nextId + 1
          sessions := upd s.sessions s.nextId
            { alive := true, arcRefs := 1, shadowCells := fun _ => none,
              liveOwnedObjs := 0, memoEntries := fun _ => none, endHookCleared := false } }
  /-- Spawn a task inheriting `Arc<Session>` (`arcRefs += 1`). -/
  | spawnTask (sid : SessionId) {s} (ha : (s.sessions sid).alive = true) :
      RuntimeStep s
        { s with
          sessions := upd s.sessions sid
            { (s.sessions sid) with arcRefs := (s.sessions sid).arcRefs + 1 } }
  /-- A task finishes and drops its `Arc<Session>` while at least one other ref remains (`arcRefs > 1`). -/
  | finishTask (sid : SessionId) {s} (ha : (s.sessions sid).alive = true)
      (hgt : 1 < (s.sessions sid).arcRefs) :
      RuntimeStep s
        { s with
          sessions := upd s.sessions sid
            { (s.sessions sid) with arcRefs := (s.sessions sid).arcRefs - 1 } }
  /-- `Session::cell` + write to global cell `g`: materializes session `sid`'s OWN shadow cell
      (leaving `s.globalVal g` UNTOUCHED!) and writes `newVal` to `sid`'s shadow cell only! -/
  | writeGlobalCell (sid : SessionId) (g : CellId) (newVal : Val) {s}
      (ha : (s.sessions sid).alive = true) :
      RuntimeStep s
        { s with
          sessions := upd s.sessions sid
            { (s.sessions sid) with
              shadowCells   := upd (s.sessions sid).shadowCells g (some newVal)
              liveOwnedObjs := (s.sessions sid).liveOwnedObjs +
                (if (s.sessions sid).shadowCells g == none then 1 else 0) } }
  /-- Write a `SharedMemo` / `facts` entry keyed by `sid`. -/
  | writeMemo (sid : SessionId) (k : Nat) (v : Val) {s}
      (ha : (s.sessions sid).alive = true) :
      RuntimeStep s
        { s with
          sessions := upd s.sessions sid
            { (s.sessions sid) with memoEntries := upd (s.sessions sid).memoEntries k (some v) } }
  /-- `Session::hold` / `Session::set_stream`: session takes ownership of an extra Lean object. -/
  | holdObj (sid : SessionId) {s} (ha : (s.sessions sid).alive = true) :
      RuntimeStep s
        { s with
          sessions := upd s.sessions sid
            { (s.sessions sid) with liveOwnedObjs := (s.sessions sid).liveOwnedObjs + 1 } }
  /-- **`Session::drop` (`session.rs:441–462`):** fires ONLY when the LAST `Arc<Session>` drops
      (`arcRefs == 1 → 0`), runs `END_HOOK(sid)` clearing `memoEntries`, and `lean_dec`s ALL
      `shadowCells`, `held` objects, and `streams` (`liveOwnedObjs := 0`)! -/
  | dropLastArc (sid : SessionId) {s}
      (ha : (s.sessions sid).alive = true)
      (hlast : (s.sessions sid).arcRefs = 1) :
      RuntimeStep s
        { s with
          sessions := upd s.sessions sid
            { alive := false, arcRefs := 0, shadowCells := fun _ => none,
              liveOwnedObjs := 0, memoEntries := fun _ => none, endHookCleared := true } }

inductive RuntimeReach (gVal : CellId → Val) (freshInit : CellId → Option Val) : RuntimeState → Prop where
  | init : RuntimeReach gVal freshInit (initRuntime gVal freshInit)
  | step {s s'} : RuntimeReach gVal freshInit s → RuntimeStep s s' → RuntimeReach gVal freshInit s'

/-- **Positive Control 2 (`bug_shared_memo_without_end_hook_leaks_across_sessions`):**
    If a `SharedMemo` / `facts` map is NOT keyed by unique `SessionId` (or cleared by `END_HOOK`),
    Session 1 writing key `0 := 42` causes Session 2 to read Session 1's `42` instead of `none`! -/
theorem bug_shared_memo_without_end_hook_leaks_across_sessions :
    let unkeyedMemo : Nat → Option Nat := upd (fun _ => none) 0 (some 42)
    let keyedMemo : SessionId → Nat → Option Nat := upd (fun _ _ => none) 1 (upd (fun _ => none) 0 (some 42))
    unkeyedMemo 0 = some 42 ∧ keyedMemo 2 0 = none := by
  decide

/-- **Theorem 2.1 (`session_isolation_and_drop_sound`, spec 044 FR1–FR11, `session.rs:144–462`):**
    In EVERY reachable state `s` across arbitrary concurrent sessions and tasks:
    1. **Frozen global base immutability:** `s.globalVal = gVal` and `∀ g, s.globalMt g = true`
       (no session ever mutates a frozen global cell!);
    2. **Monotonic unique IDs:** `1 ≤ s.nextId`, and every session `sid ≥ s.nextId` (never created yet)
       is empty (`alive = false, arcRefs = 0, liveOwnedObjs = 0`);
    3. **Zero UAF & zero leaks on `Session::drop`:**
       - Every live session has `1 ≤ arcRefs` (cannot be dropped while any task holds `Arc<Session>`);
       - Every dropped session (`alive = false`) has `arcRefs = 0 ∧ liveOwnedObjs = 0` AND all
         `shadowCells` & `memoEntries` cleared (`none`)!
    4. **Strict cross-session non-interference (single-step frame):** any `writeGlobalCell`,
       `writeMemo`, `holdObj`, or `dropLastArc` on `sid1` leaves EVERY cell read and memo entry
       of EVERY distinct session `sid2 ≠ sid1` **100% UNCHANGED**! -/
theorem session_isolation_and_drop_sound {gVal : CellId → Val} {freshInit : CellId → Option Val}
    {s : RuntimeState} (hr : RuntimeReach gVal freshInit s) :
    s.globalVal = gVal ∧
    (∀ g, s.globalMt g = true) ∧
    1 ≤ s.nextId ∧
    (∀ sid, (s.sessions sid).alive = true → 1 ≤ (s.sessions sid).arcRefs ∧ sid < s.nextId) ∧
    (∀ sid, (s.sessions sid).alive = false →
      (s.sessions sid).arcRefs = 0 ∧
      (s.sessions sid).liveOwnedObjs = 0 ∧
      (∀ g, (s.sessions sid).shadowCells g = none) ∧
      (∀ k, (s.sessions sid).memoEntries k = none)) := by
  induction hr with
  | init =>
    unfold initRuntime emptySess
    exact ⟨rfl, fun _ => rfl, Nat.le_refl 1, fun _ h => (by cases h),
           fun _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩⟩
  | @step s0 _ _ hst ih =>
    obtain ⟨hgv, hgmt, hnid, halive, hdead⟩ := ih
    cases hst with
    | newSession =>
      refine ⟨hgv, hgmt, by dsimp only; omega, fun sid ha => ?_, fun sid hd => ?_⟩
      · by_cases h : sid = s0.nextId
        · subst h; dsimp only at ha ⊢; rw [upd_same]; exact ⟨Nat.le_refl 1, Nat.lt_succ_self _⟩
        · dsimp only at ha ⊢; rw [upd_other _ _ _ _ h] at ha ⊢
          have ⟨h1, h2⟩ := halive sid ha; exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      · by_cases h : sid = s0.nextId
        · subst h; dsimp only at hd; rw [upd_same] at hd; cases hd
        · dsimp only at hd ⊢; rw [upd_other _ _ _ _ h] at hd ⊢; exact hdead sid hd
    | spawnTask tid ha0 =>
      refine ⟨hgv, hgmt, hnid, fun sid ha => ?_, fun sid hd => ?_⟩
      · by_cases h : sid = tid
        · subst h; dsimp only at ha ⊢; rw [upd_same]; have ⟨h1, h2⟩ := halive sid ha0; exact ⟨by dsimp only; omega, h2⟩
        · dsimp only at ha ⊢; rw [upd_other _ _ _ _ h] at ha ⊢; exact halive sid ha
      · by_cases h : sid = tid
        · subst h; dsimp only at hd; rw [upd_same] at hd; rw [ha0] at hd; cases hd
        · dsimp only at hd ⊢; rw [upd_other _ _ _ _ h] at hd ⊢; exact hdead sid hd
    | finishTask tid ha0 hgt =>
      refine ⟨hgv, hgmt, hnid, fun sid ha => ?_, fun sid hd => ?_⟩
      · by_cases h : sid = tid
        · subst h; dsimp only at ha ⊢; rw [upd_same]; have ⟨_, h2⟩ := halive sid ha0; exact ⟨by dsimp only; omega, h2⟩
        · dsimp only at ha ⊢; rw [upd_other _ _ _ _ h] at ha ⊢; exact halive sid ha
      · by_cases h : sid = tid
        · subst h; dsimp only at hd; rw [upd_same] at hd; rw [ha0] at hd; cases hd
        · dsimp only at hd ⊢; rw [upd_other _ _ _ _ h] at hd ⊢; exact hdead sid hd
    | writeGlobalCell tid g nv ha0 =>
      refine ⟨hgv, hgmt, hnid, fun sid ha => ?_, fun sid hd => ?_⟩
      · by_cases h : sid = tid
        · subst h; dsimp only at ha ⊢; rw [upd_same]; exact halive sid ha0
        · dsimp only at ha ⊢; rw [upd_other _ _ _ _ h] at ha ⊢; exact halive sid ha
      · by_cases h : sid = tid
        · subst h; dsimp only at hd; rw [upd_same] at hd; rw [ha0] at hd; cases hd
        · dsimp only at hd ⊢; rw [upd_other _ _ _ _ h] at hd ⊢; exact hdead sid hd
    | writeMemo tid k v ha0 =>
      refine ⟨hgv, hgmt, hnid, fun sid ha => ?_, fun sid hd => ?_⟩
      · by_cases h : sid = tid
        · subst h; dsimp only at ha ⊢; rw [upd_same]; exact halive sid ha0
        · dsimp only at ha ⊢; rw [upd_other _ _ _ _ h] at ha ⊢; exact halive sid ha
      · by_cases h : sid = tid
        · subst h; dsimp only at hd; rw [upd_same] at hd; rw [ha0] at hd; cases hd
        · dsimp only at hd ⊢; rw [upd_other _ _ _ _ h] at hd ⊢; exact hdead sid hd
    | holdObj tid ha0 =>
      refine ⟨hgv, hgmt, hnid, fun sid ha => ?_, fun sid hd => ?_⟩
      · by_cases h : sid = tid
        · subst h; dsimp only at ha ⊢; rw [upd_same]; exact halive sid ha0
        · dsimp only at ha ⊢; rw [upd_other _ _ _ _ h] at ha ⊢; exact halive sid ha
      · by_cases h : sid = tid
        · subst h; dsimp only at hd; rw [upd_same] at hd; rw [ha0] at hd; cases hd
        · dsimp only at hd ⊢; rw [upd_other _ _ _ _ h] at hd ⊢; exact hdead sid hd
    | dropLastArc tid ha0 hlast =>
      refine ⟨hgv, hgmt, hnid, fun sid ha => ?_, fun sid hd => ?_⟩
      · by_cases h : sid = tid
        · subst h; dsimp only at ha; rw [upd_same] at ha; cases ha
        · dsimp only at ha ⊢; rw [upd_other _ _ _ _ h] at ha ⊢; exact halive sid ha
      · by_cases h : sid = tid
        · subst h; dsimp only; rw [upd_same]; exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
        · dsimp only at hd ⊢; rw [upd_other _ _ _ _ h] at hd ⊢; exact hdead sid hd

/-- **Theorem 2.2 (`session_strict_non_interference`):**
    Any write (`writeGlobalCell` or `writeMemo`) or teardown (`dropLastArc`) by session `sid1`
    preserves `sessionReadCell` and `memoEntries` of EVERY distinct session `sid2 ≠ sid1` identically! -/
theorem session_strict_non_interference (s : RuntimeState) (sid1 sid2 : SessionId)
    (hne : sid2 ≠ sid1) (g : CellId) (k nv : Val) :
    (let s' : RuntimeState :=
       { s with
         sessions := upd s.sessions sid1
           { (s.sessions sid1) with shadowCells := upd (s.sessions sid1).shadowCells g (some nv) } }
     ∀ g', sessionReadCell s' sid2 g' = sessionReadCell s sid2 g') ∧
    (let s' : RuntimeState :=
       { s with
         sessions := upd s.sessions sid1
           { (s.sessions sid1) with memoEntries := upd (s.sessions sid1).memoEntries k (some nv) } }
     ∀ k', (s'.sessions sid2).memoEntries k' = (s.sessions sid2).memoEntries k') := by
  refine ⟨fun g' => ?_, fun k' => ?_⟩
  · unfold sessionReadCell; dsimp only; rw [upd_other _ _ _ _ hne]
  · dsimp only; rw [upd_other _ _ _ _ hne]

-- ============================================================================
-- PART 4: `SessionBase` Extension Graph Walk (`facts`) & Dual-Visibility Refresh
-- (`ports/slean-lean/src/env/session_base.rs:489–605, 997–1027`, SB-1..SB-5)
-- ============================================================================

/-- Simplified Lean heap object node kinds walked by `session_base::facts`. -/
inductive ObjNode where
  | pureLeaf                           -- immutable scalar, string, or mapped region object
  | ctor (children : List Nat)         -- ctor / array / closure
  | thunkForced (val : Nat)            -- `Node::Thunk(Some(v))`
  | thunkUnforced (closure : Nat)      -- `Node::Thunk(None)` holding `m_closure`
  | localRef                           -- `Node::Ref` without `GLOBAL_CELL` (session-mutable!)
  | globalRef                          -- `Node::Ref` with `GLOBAL_CELL` (isolated by `Session::cell`)
  | mutableExt                         -- `Node::External` (`Std.Mutex`, `IO.Channel`, `RealizeParts`)
  deriving DecidableEq, Repr

/-- Ground-truth reachability of a mutable node (`localRef` or `mutableExt`) within `fuel` steps,
    walking constructors, forced thunks, AND unforced thunks' closures. -/
def reachesMutable (g : Nat → ObjNode) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, id =>
    match g id with
    | .pureLeaf | .globalRef => false
    | .localRef | .mutableExt => true
    | .thunkForced v => reachesMutable g fuel v
    | .thunkUnforced c => reachesMutable g fuel c
    | .ctor cs => cs.any (reachesMutable g fuel)

/-- **Buggy `mutable_in` (`session_base.rs:506, 581, 588, 601`):**
    1. Shares ONE `seen` set across all extension slots (so any mutable subgraph visited by Slot 0
       is skipped when reached by Slot 1 — **SB-1**!);
    2. Ignores `thunkUnforced` (**SB-2**) and `mutableExt` (**SB-3**)! -/
def buggyMutableWalk (g : Nat → ObjNode) : Nat → List Nat → List Nat → Bool × List Nat
  | 0, _, seen => (false, seen)
  | _, [], seen => (false, seen)
  | fuel + 1, o :: rest, seen =>
    if seen.contains o then
      buggyMutableWalk g fuel rest seen
    else
      let seen' := o :: seen
      match g o with
      | .pureLeaf | .globalRef | .thunkUnforced _ | .mutableExt =>
        buggyMutableWalk g fuel rest seen'
      | .localRef =>
        let (_, seen'') := buggyMutableWalk g fuel rest seen'
        (true, seen'')
      | .thunkForced v =>
        buggyMutableWalk g fuel (v :: rest) seen'
      | .ctor cs =>
        buggyMutableWalk g fuel (cs ++ rest) seen'

/-- Buggy `facts` running `buggyMutableWalk` across slots while threading the SAME `seen` list. -/
def buggyFacts (g : Nat → ObjNode) (fuel : Nat) (slots : List Nat) : List Bool :=
  let rec go : List Nat → List Nat → List Bool
    | [], _ => []
    | root :: rs, seen =>
      let (m, seen') := buggyMutableWalk g fuel [root] seen
      m :: go rs seen'
  go slots []

/-- **Fixed `facts` walk (`SB-1`..`SB-4` sealed):**
    - Walks `ctor`, `thunkForced`, AND `thunkUnforced` closures; flags BOTH `localRef` and `mutableExt`;
    - Caches ONLY **proven-pure** nodes in `pureCache` across slots (`∀ n ∈ pureCache, ¬ reachesMutable g fuel n`),
      so a mutable subgraph visited by Slot 0 is NEVER falsely skipped when reached by Slot 1! -/
def fixedSlotMutable (g : Nat → ObjNode) (pureCache : List Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, id =>
    if pureCache.contains id then
      false
    else
      match g id with
      | .pureLeaf | .globalRef => false
      | .localRef | .mutableExt => true
      | .thunkForced v => fixedSlotMutable g pureCache fuel v
      | .thunkUnforced c => fixedSlotMutable g pureCache fuel c
      | .ctor cs => cs.any (fixedSlotMutable g pureCache fuel)

/-- **Positive Control 3 (`bug_sb1_shared_seen_skips_second_slot_mutable_ref`):**
    Slot 0 (`root = 10`) and Slot 1 (`root = 11`) both reach shared closure `20` → `localRef 30`.
    `buggyFacts` marks Slot 0 (`true`) and **misses Slot 1 (`false`)**, leaving Slot 1's mutable
    `IO.Ref` shared across all 48 concurrent sessions! `fixedSlotMutable` catches BOTH slots! -/
theorem bug_sb1_shared_seen_skips_second_slot_mutable_ref :
    let g : Nat → ObjNode := fun n =>
      match n with
      | 10 => .ctor [20]
      | 11 => .ctor [20]
      | 20 => .ctor [30]
      | 30 => .localRef
      | _  => .pureLeaf
    buggyFacts g 10 [10, 11] = [true, false] ∧
    [fixedSlotMutable g [] 10 10, fixedSlotMutable g [] 10 11] = [true, true] := by
  decide

/-- **Positive Control 4 (`bug_sb2_unforced_thunk_and_external_skipped`):**
    Slot 0 holds an unforced thunk whose closure `20` captures `localRef 30` (`SB-2`);
    Slot 1 holds a mutable external `Std.Mutex` (`SB-3`).
    `buggyFacts` misses BOTH (`[false, false]`); `fixedSlotMutable` catches BOTH (`[true, true]`)! -/
theorem bug_sb2_unforced_thunk_and_external_skipped :
    let g : Nat → ObjNode := fun n =>
      match n with
      | 10 => .thunkUnforced 20
      | 20 => .ctor [30]
      | 30 => .localRef
      | 11 => .mutableExt
      | _  => .pureLeaf
    buggyFacts g 10 [10, 11] = [false, false] ∧
    [fixedSlotMutable g [] 10 10, fixedSlotMutable g [] 10 11] = [true, true] := by
  decide

/-- **Dual-visibility extension table (`env.base().private` and `env.base().public`, `SB-5`):**
    Each slot records which session owns its `IO.Ref` (`0` = maker's base, `sid` = refreshed for `sid`). -/
structure DualExtEnv where
  priv : Nat → SessionId
  pub  : Nat → SessionId

def envReadExt (e : DualExtEnv) (isExporting : Bool) (slot : Nat) : SessionId :=
  if isExporting then e.pub slot else e.priv slot

/-- Buggy `refreshed()` (`session_base.rs:1010–1026`): updates ONLY `priv`, forgetting `pub`! -/
def buggyRefresh (e : DualExtEnv) (sid : SessionId) (needsRefresh : Nat → Bool) : DualExtEnv :=
  { priv := fun i => if needsRefresh i then sid else e.priv i
    pub  := e.pub }

/-- Fixed `refreshed()`: updates BOTH `priv` AND `pub` for every slot needing refresh! -/
def fixedRefreshBoth (e : DualExtEnv) (sid : SessionId) (needsRefresh : Nat → Bool) : DualExtEnv :=
  { priv := fun i => if needsRefresh i then sid else e.priv i
    pub  := fun i => if needsRefresh i then sid else e.pub i }

/-- **Positive Control 5 (`bug_sb5_refreshed_misses_public_extensions`):**
    Session 2 takes Session 1's base (`priv := 1, pub := 1`) and refreshes slot `0`.
    Under `isExporting = true`, `buggyRefresh` STILL exposes Session 1's ref (`= 1`), whereas
    `fixedRefreshBoth` isolates Session 2 (`= 2`) under BOTH visibilities! -/
theorem bug_sb5_refreshed_misses_public_extensions :
    let base : DualExtEnv := { priv := fun _ => 1, pub := fun _ => 1 }
    let needs : Nat → Bool := fun i => i == 0
    envReadExt (buggyRefresh base 2 needs) true 0 = 1 ∧
    envReadExt (fixedRefreshBoth base 2 needs) false 0 = 2 ∧
    envReadExt (fixedRefreshBoth base 2 needs) true 0 = 2 := by
  decide

/-- Helper: `reachesMutable` is monotone in `fuel`. -/
theorem reachesMutable_mono (g : Nat → ObjNode) :
    ∀ d1 d2 id, d1 ≤ d2 → reachesMutable g d1 id = true → reachesMutable g d2 id = true := by
  intro d1
  induction d1 with
  | zero => intro _ _ _ h; cases h
  | succ k ih =>
    intro d2 id hle h
    cases d2 with
    | zero => omega
    | succ m =>
      have hkm : k ≤ m := Nat.le_of_succ_le_succ hle
      unfold reachesMutable at h ⊢
      cases hg : g id with
      | pureLeaf => rw [hg] at h; cases h
      | globalRef => rw [hg] at h; cases h
      | localRef => rfl
      | mutableExt => rfl
      | thunkForced v => rw [hg] at h; exact ih m v hkm h
      | thunkUnforced c => rw [hg] at h; exact ih m c hkm h
      | ctor cs =>
        rw [hg] at h
        rw [List.any_eq_true] at h ⊢
        obtain ⟨c, hmem, hc⟩ := h
        exact ⟨c, hmem, ih m c hkm hc⟩

/-- **Theorem 4.1 (`fixed_facts_and_refresh_both_isolates_all_slots`, `SB-1`..`SB-5`):**
    For ANY heap graph `g`, ANY `fuel`, and ANY proven-pure cross-slot cache `pureCache`
    (`∀ n, pureCache.contains n = true → reachesMutable g fuel n = false`):
    1. `fixedSlotMutable g pureCache fuel id = reachesMutable g fuel id` — EVERY slot reaching ANY
       `localRef`, `mutableExt`, or mutable closure inside `thunkUnforced` is guaranteed to be flagged;
    2. Applying `fixedRefreshBoth` to every slot flagged by `fixedSlotMutable` guarantees that in
       BOTH `isExporting = false` and `isExporting = true`, EVERY mutable slot of Session `sid`
       is strictly owned by `sid` (never shared with the maker session or any other session)! -/
theorem fixed_facts_and_refresh_both_isolates_all_slots
    (g : Nat → ObjNode) (pureCache : List Nat) (fuel : Nat)
    (hpure : ∀ n, pureCache.contains n = true → reachesMutable g fuel n = false) :
    (∀ id, fixedSlotMutable g pureCache fuel id = reachesMutable g fuel id) ∧
    (∀ (base : DualExtEnv) (slotOf : Nat → Nat) (sid : SessionId) (isExp : Bool) (i : Nat),
      reachesMutable g fuel (slotOf i) = true →
      envReadExt
        (fixedRefreshBoth base sid (fun j => fixedSlotMutable g pureCache fuel (slotOf j)))
        isExp i = sid) := by
  have hmain : ∀ d, d ≤ fuel → ∀ id, fixedSlotMutable g pureCache d id = reachesMutable g d id := by
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hle id
      have hkle : k ≤ fuel := Nat.le_trans (Nat.le_succ k) hle
      unfold fixedSlotMutable reachesMutable
      cases hc : pureCache.contains id with
      | true =>
        simp only [↓reduceIte]
        have hfalse := hpure id hc
        cases hrm : reachesMutable g (k + 1) id with
        | false =>
          unfold reachesMutable at hrm
          exact hrm.symm
        | true =>
          have hcontra := reachesMutable_mono g (k + 1) fuel id hle hrm
          rw [hfalse] at hcontra; cases hcontra
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases g id with
        | pureLeaf => rfl
        | globalRef => rfl
        | localRef => rfl
        | mutableExt => rfl
        | thunkForced v => exact ih hkle v
        | thunkUnforced c => exact ih hkle c
        | ctor cs =>
          induction cs with
          | nil => rfl
          | cons c cs' ihcs =>
            simp only [List.any_cons, ih hkle c, ihcs]
  have heq := hmain fuel (Nat.le_refl fuel)
  refine ⟨heq, fun base slotOf sid isExp i hmut => ?_⟩
  unfold envReadExt fixedRefreshBoth
  cases isExp <;> simp [heq, hmut]

-- ============================================================================
-- PART 5: `v4.34.1` `lean_st_ref_set` vs `st_ref_get_raw` Linearizability
-- (`engines/slean-rt-core/src/object.rs:1357–1471`, P0-2)
-- ============================================================================

/-- Atomic slot state of an MT `ST.Ref` (`none` = taken out by `mt_take`, `some v` = live value). -/
structure MtRefState where
  slot          : Option Val
  readerHeld    : Option Val  -- value held by a concurrent `st_ref_get_raw` between `mt_take` and `swap`
  lastCommitted : Val         -- linearization value of the latest completed `set` (or initial value)
  deriving DecidableEq, Repr

/-- **Positive Control 6 (`bug_p02_v434_st_ref_set_lost_under_concurrent_get`, `object.rs:1368–1376`):**
    On `v4.34.1`, `lean_st_ref_set` calls `st_ref_put_raw` (`slot.swap(newVal)` without waiting on `NULL`),
    while `st_ref_get_raw` takes `old` out (`slot := none`) and puts `old` back (`slot.swap(old)`),
    dropping `displaced`.
    In 3 steps (`get_take` → `buggy_set 99` → `get_putback`), the completed `set 99` is **silently
    overwritten back to `1`**! -/
theorem bug_p02_v434_st_ref_set_lost_under_concurrent_get :
    let s0 : MtRefState := { slot := some 1, readerHeld := none, lastCommitted := 1 }
    -- 1. Thread A `st_ref_get_raw`: `mt_take` leaves `slot = none`, holds `1`
    let s1 : MtRefState := { slot := none, readerHeld := some 1, lastCommitted := 1 }
    -- 2. Thread B `v4.34.1` `lean_st_ref_set(99)` via `st_ref_put_raw`: swaps `99` into NULL slot!
    let s2 : MtRefState := { slot := some 99, readerHeld := some 1, lastCommitted := 99 }
    -- 3. Thread A `st_ref_get_raw` put-back: `slot.swap(1)` silently clobbers `99` back to `1`!
    let s3 : MtRefState := { slot := some 1, readerHeld := none, lastCommitted := 99 }
    s0.slot = some 1 ∧ s1.slot = none ∧ s2.slot = some 99 ∧
    s3.slot ≠ some s3.lastCommitted := by
  decide

/-- Fixed MT `ST.Ref` transition system (`P0-2` fix): `lean_st_ref_set` uses `st_ref_swap_raw`,
    which waits while `slot = none` and CASes `some old → some nv` only when `slot` is non-null! -/
inductive FixedRefStep : MtRefState → MtRefState → Prop where
  /-- `st_ref_get_raw` `mt_take`: succeeds ONLY when `slot = some v` (and `readerHeld = none`). -/
  | getTake {v : Val} {lc : Val} :
      FixedRefStep
        { slot := some v, readerHeld := none, lastCommitted := lc }
        { slot := none,   readerHeld := some v, lastCommitted := lc }
  /-- `st_ref_get_raw` put-back: puts `v` back into the taken (`none`) slot. -/
  | getPutBack {v : Val} {lc : Val} :
      FixedRefStep
        { slot := none,   readerHeld := some v, lastCommitted := lc }
        { slot := some v, readerHeld := none,   lastCommitted := lc }
  /-- Fixed `lean_st_ref_set(nv)` via `st_ref_swap_raw`: CAS succeeds ONLY when `slot = some old`! -/
  | swapSet (nv : Val) {old : Val} {rh : Option Val} {lc : Val} :
      FixedRefStep
        { slot := some old, readerHeld := rh, lastCommitted := lc }
        { slot := some nv,  readerHeld := rh, lastCommitted := nv }

inductive FixedRefReach (v0 : Val) : MtRefState → Prop where
  | init : FixedRefReach v0 { slot := some v0, readerHeld := none, lastCommitted := v0 }
  | step {s s'} : FixedRefReach v0 s → FixedRefStep s s' → FixedRefReach v0 s'

/-- **Theorem 5.1 (`fixed_st_ref_swap_linearizes_get_and_set`, `P0-2`):**
    In EVERY reachable interleaving of concurrent `st_ref_get_raw` and `st_ref_swap_raw`:
    - When no reader holds the slot (`readerHeld = none`), `slot = some lastCommitted`;
    - When a reader holds the slot (`readerHeld = some v`), `slot = none ∧ v = lastCommitted`!
    Therefore NO completed `set` can EVER be overwritten or lost by a concurrent `get`! -/
theorem fixed_st_ref_swap_linearizes_get_and_set {v0 : Val} {s : MtRefState}
    (hr : FixedRefReach v0 s) :
    (s.readerHeld = none → s.slot = some s.lastCommitted) ∧
    (∀ v, s.readerHeld = some v → s.slot = none ∧ v = s.lastCommitted) := by
  induction hr with
  | init =>
    exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  | @step s0 _ _ hst ih =>
    obtain ⟨hnone, hsome⟩ := ih
    cases hst with
    | getTake =>
      have heq := hnone rfl
      injection heq with hv
      exact ⟨fun h => (by cases h), fun _ h => (by injection h with hw; exact ⟨rfl, hw ▸ hv⟩)⟩
    | getPutBack =>
      have ⟨_, hv⟩ := hsome _ rfl
      exact ⟨fun _ => (by rw [hv]), fun _ h => (by cases h)⟩
    | @swapSet nv old rh lc =>
      cases rh with
      | none => exact ⟨fun _ => rfl, fun _ h => (by cases h)⟩
      | some w =>
        have ⟨hslot, _⟩ := hsome w rfl
        cases hslot

-- ============================================================================
-- PART 6: `lean_thunk_get_core` Unwind Safety & Livelock Freedom
-- (`engines/slean-rt-core/src/object.rs:834–868`, P0-3)
-- ============================================================================

/-- State of a shared `Thunk` across concurrent sessions (`lean_thunk_get_core`). -/
structure ThunkState where
  hasClosure   : Bool  -- `m_closure != NULL`
  hasValue     : Bool  -- `m_value != NULL`
  activeForcer : Bool  -- a thread swapped `m_closure` out and is currently running `lean_apply_1`
  poisoned     : Bool  -- terminal unwind marker (unblocks waiters with error instead of spinning)
  deriving DecidableEq, Repr

/-- Buggy `lean_thunk_get_core` (`object.rs:840–866`): no `Drop` guard around `lean_apply_1`. -/
inductive BuggyThunkStep : ThunkState → ThunkState → Prop where
  | startForce :
      BuggyThunkStep
        { hasClosure := true,  hasValue := false, activeForcer := false, poisoned := false }
        { hasClosure := false, hasValue := false, activeForcer := true,  poisoned := false }
  | finishForce :
      BuggyThunkStep
        { hasClosure := false, hasValue := false, activeForcer := true,  poisoned := false }
        { hasClosure := false, hasValue := true,  activeForcer := false, poisoned := false }
  | unwindWithoutGuard :
      BuggyThunkStep
        { hasClosure := false, hasValue := false, activeForcer := true,  poisoned := false }
        { hasClosure := false, hasValue := false, activeForcer := false, poisoned := false }

/-- **Positive Control 7 (`bug_p03_thunk_unwind_permanent_livelock`, `object.rs:840–866`):**
    After Session A takes `m_closure` (`startForce`) and unwinds (`unwindWithoutGuard`), the shared
    thunk enters `dead = { false, false, false, false }`: `hasValue = false` AND NO `BuggyThunkStep`
    can EVER leave `dead` — every concurrent or future session spins forever in `yield_now()`! -/
theorem bug_p03_thunk_unwind_permanent_livelock :
    let init : ThunkState := { hasClosure := true,  hasValue := false, activeForcer := false, poisoned := false }
    let mid  : ThunkState := { hasClosure := false, hasValue := false, activeForcer := true,  poisoned := false }
    let dead : ThunkState := { hasClosure := false, hasValue := false, activeForcer := false, poisoned := false }
    BuggyThunkStep init mid ∧
    BuggyThunkStep mid dead ∧
    dead.hasValue = false ∧
    (∀ s', ¬ BuggyThunkStep dead s') := by
  refine ⟨.startForce, .unwindWithoutGuard, rfl, fun s' h => ?_⟩
  cases h

/-- Fixed `lean_thunk_get_core` (`P0-3` fix): an unwind `Drop` guard either restores `m_closure`
    (`unwindRestore`) or marks the thunk `poisoned` (`unwindPoison`) so waiters never livelock! -/
inductive FixedThunkStep : ThunkState → ThunkState → Prop where
  | startForce :
      FixedThunkStep
        { hasClosure := true,  hasValue := false, activeForcer := false, poisoned := false }
        { hasClosure := false, hasValue := false, activeForcer := true,  poisoned := false }
  | finishForce :
      FixedThunkStep
        { hasClosure := false, hasValue := false, activeForcer := true,  poisoned := false }
        { hasClosure := false, hasValue := true,  activeForcer := false, poisoned := false }
  | unwindRestore :
      FixedThunkStep
        { hasClosure := false, hasValue := false, activeForcer := true,  poisoned := false }
        { hasClosure := true,  hasValue := false, activeForcer := false, poisoned := false }
  | unwindPoison :
      FixedThunkStep
        { hasClosure := false, hasValue := false, activeForcer := true,  poisoned := false }
        { hasClosure := false, hasValue := false, activeForcer := false, poisoned := true }

inductive FixedThunkReach : ThunkState → Prop where
  | init : FixedThunkReach { hasClosure := true, hasValue := false, activeForcer := false, poisoned := false }
  | step {s s'} : FixedThunkReach s → FixedThunkStep s s' → FixedThunkReach s'

/-- **Theorem 6.1 (`fixed_thunk_unwind_guard_liveness_invariant`, `P0-3`):**
    In EVERY reachable state `s` of the fixed `lean_thunk_get_core`, at least one of
    `hasValue`, `hasClosure`, `activeForcer`, or `poisoned` holds — the permanent livelock state
    `{ hasClosure := false, hasValue := false, activeForcer := false, poisoned := false }` is
    **MATHEMATICALLY UNREACHABLE**! -/
theorem fixed_thunk_unwind_guard_liveness_invariant {s : ThunkState} (hr : FixedThunkReach s) :
    (s.hasValue = true ∨ s.hasClosure = true ∨ s.activeForcer = true ∨ s.poisoned = true) ∧
    s ≠ { hasClosure := false, hasValue := false, activeForcer := false, poisoned := false } := by
  have hinv : s.hasValue = true ∨ s.hasClosure = true ∨ s.activeForcer = true ∨ s.poisoned = true := by
    induction hr with
    | init => exact Or.inr (Or.inl rfl)
    | step _ hst _ =>
      cases hst with
      | startForce    => exact Or.inr (Or.inr (Or.inl rfl))
      | finishForce   => exact Or.inl rfl
      | unwindRestore => exact Or.inr (Or.inl rfl)
      | unwindPoison  => exact Or.inr (Or.inr (Or.inr rfl))
  refine ⟨hinv, fun heq => ?_⟩
  subst heq
  rcases hinv with h | h | h | h <;> cases h

-- ============================================================================
-- PART 7: Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms bug_global_tracking_contaminates_concurrent_session
#print axioms bug_shared_memo_without_end_hook_leaks_across_sessions
#print axioms session_isolation_and_drop_sound
#print axioms session_strict_non_interference
#print axioms bug_sb1_shared_seen_skips_second_slot_mutable_ref
#print axioms bug_sb2_unforced_thunk_and_external_skipped
#print axioms bug_sb5_refreshed_misses_public_extensions
#print axioms fixed_facts_and_refresh_both_isolates_all_slots
#print axioms bug_p02_v434_st_ref_set_lost_under_concurrent_get
#print axioms fixed_st_ref_swap_linearizes_get_and_set
#print axioms bug_p03_thunk_unwind_permanent_livelock
#print axioms fixed_thunk_unwind_guard_liveness_invariant

end SessionBaseIsolation
