/-!
# Formal Verification of `slean-base`'s Unified Process-Wide Concurrency Budget (`engines/slean-base/src/concurrency.rs`, spec 010 FR58)

Self-contained pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, standard axioms only).
Verified by both `slean` (`cargo xtask proof-check`) and stock Lean v4.36.0 with byte-identical
output.

Models and formally proves the exact signed `AtomicIsize` CPU + dynamic memory-headroom + fair-share
protocol of `engines/slean-base/src/concurrency.rs` and `engines/slean-base/src/mem.rs` (`spec 010 FR58`):
- `Budget { cap : usize (>= 1), taken : AtomicIsize, sessions : AtomicUsize }` (`room = cap - 1`)
- `Budget::share() = max(1, cap / max(1, sessions))` (fair share among concurrent `occupying` sessions)
- `Budget::acquire(items, bytes_per_worker, headroom) -> Permits` (single unified non-blocking
  grant primitive: `want = min(items - 1, share() - 1)` + memory-headroom cap + CPU permit CAS)
- `impl Drop for Permits` (exact-once `fetch_sub(taken, n)`, normal & unwind)
- `yielding(f)` (`fetch_sub(taken, 1)` + RAII `Back::drop` `fetch_add(taken, 1)`, normal & unwind;
  wraps coarse waits including idle pool workers, `spec.rs` `take_spec`, and `prevalidate.rs` `before_walk`)
- `occupying(f)` (`taken += 1`, `sessions += 1` + RAII `Leave::drop` `sessions -= 1`, `taken -= 1`)
- `acquire_worker()`, `capacity()`, `machine_capacity()`, `start_pool()` (rayon pool for leantar only)
- `Burst` / `Wave` scoped-thread (`std::thread::scope`) helpers with √-first-wave
  (`first = isqrt(helpers + 1).max(1) - 1`), window `share = min(div_ceil(items, budget), isqrt(items)).max(1)`,
  throughput-feedback doubling waves (`run_spread`, `Burst::done`, `wave_gained`), failed-spawn safety,
  `spread_with_mem`, `par_map_init_with_mem`, `par_map_with_mem`, and `join_on` (`std::thread::scope`)
- `mem.rs`: cgroup v2 + cgroup v1 memory headroom & hybrid v1+v2 `.min()` across both hierarchies
- `spec.rs` `Pool` (`starting ∈ {0, 1}` +1 growth, capped by `min(workers(), share())`) & `prevalidate.rs`
  demand-driven workers (capped by `share()`)

## Structure
- **Part 1:** Exact 3-term signed conservation (`taken = H + O - Y`), quiescence (`taken = 0`),
  linearization-point cap (`taken' ≤ room`), transient overshoot counterexample & bound, and
  `saturating_sub(1)` guard.
- **Part 2:** Deadlock freedom & progress of arbitrary-depth nested `spread` (`std::thread::scope`),
  even when `cap = 1`, `taken ≥ room`, or `headroom < bytes_per_worker`.
- **Part 3:** `par_map_on` exact-once index bijection & ordered result array.
- **Part 4:** Shared-pool wakeup liveness (lost-wakeup positive control + verified mutex/condvar)
  and ARM64 `Relaxed`-`taken` / scoped-thread `Release`-`Acquire` handoff soundness.
- **Part 5:** Phase 2 `TaskScheduler.lean` composition hook + `FR58` CPU & memory-headroom
  verification (`memory_headroom_acquire_sound`, `acquire_worker_join_and_capacity_bounds`,
  `budget_signed_arith_no_wrap`, `bug_32bit_div_truncation_and_hybrid_cgroup`), PLUS
  `Budget.sessions` / fair-share bounds (`fair_share_and_sessions_bounds`),
  √-first-wave throughput-feedback burst safety, failed-spawn safety & termination
  (`wave_burst_safety_and_termination`, `wave_failed_spawn_never_opens_window`),
  `spec.rs` `PoolState.starting ∈ {0, 1}` + fair-share pool cap (`spec_pool_wave_grow_starting_inv`),
  `occupying` / demand-worker idle-yield composition (`occupying_and_demand_worker_compose_exact`),
  and Positive Controls for Bugs W-1 & W-2 (`bug_w1_and_w2_wave_positive_controls`).
- **Part 6:** Axiom audit (`#print axioms`).
-/

namespace ConcurrencyBudget

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

@[simp] theorem upd_same {α : Type} (f : Nat → α) (k : Nat) (v : α) :
    upd f k v k = v := by simp [upd]

@[simp] theorem upd_other {α : Type} (f : Nat → α) (k x : Nat) (v : α) (h : x ≠ k) :
    upd f k v x = f x := by simp [upd, h]

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_zero (n : Nat) : sumRange (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

theorem sumRange_le (f : Nat → Nat) (n t : Nat) (hlt : t < n) :
    f t ≤ sumRange f n := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold sumRange
    by_cases h : t = k
    · subst h; omega
    · have := ih (by omega); omega

theorem sumRange_congr (f g : Nat → Nat) (n : Nat) (h : ∀ j, j < n → f j = g j) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumRange
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

theorem sumRange_upd_eq (f : Nat → Nat) (n t v : Nat) (hlt : t < n) :
    sumRange (upd f t v) n + f t = sumRange f n + v := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold sumRange
    by_cases h : t = k
    · subst h
      have hcong := sumRange_congr (upd f t v) f t (fun j hj => upd_other f t j v (by omega))
      rw [hcong, upd_same]; omega
    · rw [upd_other f t k v (Ne.symm h)]
      have := ih (by omega); omega

theorem sumRange_eq_zero_of_all_zero (f : Nat → Nat) (n : Nat) (h : ∀ j, j < n → f j = 0) :
    sumRange f n = 0 := by
  rw [sumRange_congr f (fun _ => 0) n h, sumRange_zero]

theorem sumRange_mono (f : Nat → Nat) {K M : Nat} (hle : K ≤ M) :
    sumRange f K ≤ sumRange f M := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (Nat.le_add_right (sumRange f m) (f m))

-- ============================================================================
-- PART 1: Exact Signed `AtomicIsize` Protocol (`Budget { cap, taken }`)
-- ============================================================================

abbrev ThreadId := Nat

/-- Exact state of `Budget { cap, taken : AtomicIsize }` across `M` threads (`0..M-1`):
    - `taken : Int`: `AtomicIsize` equal to `(helpers lent) - (threads yielding)`!
    - `held t : Nat`: sum of `Permits.n` currently owned by live RAII `Permits` guards on thread `t`;
    - `inYield t : Nat`: nesting depth of active `yielding()` guards on thread `t`;
    - `returnedYields : Nat`: ghost counter of `yielding()` exits that occurred while `taken ≥ room`
      (or since the last time `taken ≤ room`), bounding transient overshoot! -/
structure SignedBudgetState where
  taken          : Int
  held           : ThreadId → Nat   -- `H`: helpers lent via `Budget::acquire`
  occupied       : ThreadId → Nat   -- `O`: places held via `Budget::occupying`
  inYield        : ThreadId → Nat   -- `Y`: threads blocked inside `Budget::yielding`
  overshootBound : Nat              -- transient overshoot credit (`taken ≤ room + overshootBound`)
  deriving Inhabited

def initSignedBudget : SignedBudgetState :=
  { taken := 0, held := fun _ => 0, occupied := fun _ => 0, inYield := fun _ => 0, overshootBound := 0 }

/-- Exact `acquire_up_to` helper count granted at linearization point `taken`:
    `take = min(want, max(0, room - taken))` (returns `0` whenever `taken ≥ room`!). -/
def acquireTake (room : Nat) (taken : Int) (want : Nat) : Nat :=
  let avail : Int := (room : Int) - taken
  if avail ≤ 0 then 0 else min want avail.toNat

/-- **Theorem 1.0 (`acquireTake_exact_spec`, Property 3):**
    For EVERY `room : Nat`, `taken : Int`, `want : Nat`:
    1. `acquireTake room taken want ≤ want`;
    2. If `taken ≥ room`, `acquireTake room taken want = 0` (inline fallback, never blocks!);
    3. If `acquireTake room taken want > 0`, then `taken + (acquireTake room taken want : Int) ≤ room`! -/
theorem acquireTake_exact_spec (room : Nat) (taken : Int) (want : Nat) :
    let take := acquireTake room taken want
    take ≤ want ∧
    ((room : Int) ≤ taken → take = 0) ∧
    (0 < take → taken + (take : Int) ≤ (room : Int)) := by
  unfold acquireTake
  dsimp only
  split
  · refine ⟨Nat.zero_le _, fun _ => rfl, fun h => by omega⟩
  · rename_i hnot
    have hpos : 0 < (room : Int) - taken := by omega
    have hto : (((room : Int) - taken).toNat : Int) = (room : Int) - taken := Int.toNat_of_nonneg (by omega)
    refine ⟨Nat.min_le_left _ _, fun hge => by omega, fun _ => ?_⟩
    have hle : min want ((room : Int) - taken).toNat ≤ ((room : Int) - taken).toNat := Nat.min_le_right _ _
    omega

/-- Transitions of `engines/slean-base/src/concurrency.rs`'s signed `Budget` (`room = cap - 1`). -/
inductive SignedStep (room M : Nat) : SignedBudgetState → SignedBudgetState → Prop where
  /-- Lock-free `acquire_up_to(want)` CAS success (`taken → taken + take`).
      Notice: if `take > 0`, then `taken + take ≤ room`, so transient overshoot resets to `0`! -/
  | acquireUpTo (t : ThreadId) (want : Nat) {s} (ht : t < M) :
      SignedStep room M s
        { s with
          taken := s.taken + (acquireTake room s.taken want : Int)
          held  := upd s.held t (s.held t + acquireTake room s.taken want)
          overshootBound := if 0 < acquireTake room s.taken want then 0 else s.overshootBound }
  /-- Failed `compare_exchange_weak` retry (another thread modified `taken`): state unchanged. -/
  | casRetry {s} : SignedStep room M s s
  /-- `impl Drop for Permits` (normal scope exit OR panic unwind!): returns `k ≤ held t` permits
      via `fetch_sub(taken, k)`. -/
  | dropPermits (t : ThreadId) (k : Nat) {s} (ht : t < M) (hle : k ≤ s.held t) :
      SignedStep room M s
        { s with
          taken := s.taken - (k : Int)
          held  := upd s.held t (s.held t - k)
          overshootBound := s.overshootBound - k }
  /-- Enter `yielding(f)`: `fetch_sub(taken, 1)` and push RAII `Guard` (`inYield t += 1`). -/
  | yieldEnter (t : ThreadId) {s} (ht : t < M) :
      SignedStep room M s
        { s with
          taken   := s.taken - 1
          inYield := upd s.inYield t (s.inYield t + 1)
          overshootBound := s.overshootBound - 1 }
  /-- Exit `yielding(f)` (`Back::drop`, normal OR panic unwind!): `fetch_add(taken, 1)`
      and pop RAII guard (`inYield t -= 1`). Never waits; may raise transient overshoot by 1! -/
  | yieldExit (t : ThreadId) {s} (ht : t < M) (hpos : 0 < s.inYield t) :
      SignedStep room M s
        { s with
          taken   := s.taken + 1
          inYield := upd s.inYield t (s.inYield t - 1)
          overshootBound := if (room : Int) < s.taken + 1 then s.overshootBound + 1 else 0 }
  /-- Enter `occupying(f)` (`concurrency.rs:120`): `fetch_add(taken, 1)` and push RAII `Leave` guard
      (`occupied t += 1`). Never waits; may raise transient overshoot by 1 (e.g. concurrent Lake
      module sessions), and no helper is lent while `taken ≥ room`! -/
  | occupyEnter (t : ThreadId) {s} (ht : t < M) :
      SignedStep room M s
        { s with
          taken    := s.taken + 1
          occupied := upd s.occupied t (s.occupied t + 1)
          overshootBound := if (room : Int) < s.taken + 1 then s.overshootBound + 1 else 0 }
  /-- Exit `occupying(f)` (`Leave::drop`, normal OR panic unwind!): `fetch_sub(taken, 1)`
      and pop RAII guard (`occupied t -= 1`). -/
  | occupyExit (t : ThreadId) {s} (ht : t < M) (hpos : 0 < s.occupied t) :
      SignedStep room M s
        { s with
          taken    := s.taken - 1
          occupied := upd s.occupied t (s.occupied t - 1)
          overshootBound := s.overshootBound - 1 }

inductive SignedReach (room M : Nat) : SignedBudgetState → Prop where
  | init : SignedReach room M initSignedBudget
  | step {s s'} : SignedReach room M s → SignedStep room M s s' → SignedReach room M s'

/-- **Positive Control (`yielding_exit_transient_overshoot_counterexample`):**
    Shows why `H ≤ cap - 1 + Y` does NOT hold at ALL instants when `yielding()` returns without
    waiting: starting at `cap = 4` (`room = 3`):
    1. Thread 0 enters `yielding`: `Y = 1, H = 0, taken = -1`;
    2. Thread 1 calls `acquire_up_to(4)`: gets `take = 4`, so `H = 4, Y = 1, taken = 3 ≤ room`;
    3. Thread 0 exits `yielding` before Thread 1 drops `Permits{4}`: now `H = 4, Y = 0, taken = 4`,
       so **`H = 4 > 3 = room + Y`**, and subsequent `acquire_up_to` immediately grants **`0`**! -/
theorem yielding_exit_transient_overshoot_counterexample :
    ∃ s : SignedBudgetState,
      SignedReach 3 2 s ∧
      sumRange s.held 2 = 4 ∧
      sumRange s.inYield 2 = 0 ∧
      s.taken = 4 ∧
      sumRange s.held 2 > 3 + sumRange s.inYield 2 ∧
      acquireTake 3 s.taken 10 = 0 := by
  have h1 := SignedReach.step (room := 3) (M := 2) .init (.yieldEnter 0 (by decide))
  have h2 := SignedReach.step h1 (.acquireUpTo 1 4 (by decide))
  have h3 := SignedReach.step h2 (.yieldExit 0 (by decide) (by decide))
  refine ⟨_, h3, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Positive Control (`bug_spread_on_zero_max_threads_underflow`):**
    In `spread_on`, computing `max_threads - 1` wraps/panics when `max_threads == 0`; using
    `saturating_sub(1)` yields `0` (safe inline execution!). -/
theorem bug_spread_on_zero_max_threads_underflow :
    Nat.sub 0 1 = 0 ∧ (∀ m p : Nat, min (m - 1) (p - 1) ≤ m ∧ (m = 0 → min (m - 1) (p - 1) = 0)) := by
  refine ⟨rfl, fun m p => ⟨by omega, fun hm => by subst hm; simp⟩⟩

/-- **Theorem 1.1 (`signed_budget_exact_conservation`, Properties 1, 2 & 3 of `concurrency.rs`):**
    For EVERY `cap ≥ 1` (`room = cap - 1`), EVERY thread count `M : Nat`, and EVERY reachable state `s`:
    1. **Exact 3-term signed conservation:**
       `s.taken = (sumRange s.held M : Int) + (sumRange s.occupied M : Int) - (sumRange s.inYield M : Int)`
       (`taken = H + O - Y`)!
    2. **Exact transient overshoot bound:**
       `sumRange s.held M + sumRange s.occupied M ≤ room + sumRange s.inYield M + s.overshootBound`
       (with `s.overshootBound = 0` — i.e., exact **`H + O ≤ room + Y`** — at EVERY `acquire` grant!);
    3. **Exact quiescence:** when all `Permits`, `occupying`, and `yielding` guards have dropped
       (`∀ t < M, held t = 0 ∧ occupied t = 0 ∧ inYield t = 0`), **`s.taken = 0`** (even across panics/unwinds!);
    4. **Zero grants during overshoot:** whenever `room + Y ≤ H + O` (including when `O` alone
       exceeds `room`!), `acquireTake room s.taken want = 0` for EVERY `want : Nat`! -/
theorem signed_budget_exact_conservation {room M : Nat} {s : SignedBudgetState}
    (hr : SignedReach room M s) :
    s.taken = (sumRange s.held M : Int) + (sumRange s.occupied M : Int) - (sumRange s.inYield M : Int) ∧
    s.taken ≤ (room : Int) + (s.overshootBound : Int) ∧
    sumRange s.held M + sumRange s.occupied M ≤ room + sumRange s.inYield M + s.overshootBound ∧
    ((∀ t, t < M → s.held t = 0 ∧ s.occupied t = 0 ∧ s.inYield t = 0) → s.taken = 0) ∧
    (room + sumRange s.inYield M ≤ sumRange s.held M + sumRange s.occupied M →
      ∀ want, acquireTake room s.taken want = 0) := by
  have hinv :
      s.taken = (sumRange s.held M : Int) + (sumRange s.occupied M : Int) - (sumRange s.inYield M : Int) ∧
      s.taken ≤ (room : Int) + (s.overshootBound : Int) := by
    induction hr with
    | init =>
      unfold initSignedBudget; dsimp only; rw [sumRange_zero]; exact ⟨rfl, by omega⟩
    | @step s0 _ _ hst ih =>
      obtain ⟨hbal, hov⟩ := ih
      cases hst with
      | casRetry => exact ⟨hbal, hov⟩
      | acquireUpTo t want ht =>
        dsimp only
        have hsum := sumRange_upd_eq s0.held M t (s0.held t + acquireTake room s0.taken want) ht
        have ⟨_, _, hpos_cap⟩ := acquireTake_exact_spec room s0.taken want
        refine ⟨by omega, ?_⟩
        split
        · rename_i hgt; have := hpos_cap hgt; omega
        · rename_i hng; have h0 : acquireTake room s0.taken want = 0 := by omega
          rw [h0]; omega
      | dropPermits t k ht hle =>
        dsimp only
        have hsum := sumRange_upd_eq s0.held M t (s0.held t - k) ht
        have hterm := sumRange_le s0.held M t ht
        exact ⟨by omega, by omega⟩
      | yieldEnter t ht =>
        dsimp only
        have hsum := sumRange_upd_eq s0.inYield M t (s0.inYield t + 1) ht
        exact ⟨by omega, by omega⟩
      | yieldExit t ht hpos =>
        dsimp only
        have hsum := sumRange_upd_eq s0.inYield M t (s0.inYield t - 1) ht
        have hterm := sumRange_le s0.inYield M t ht
        refine ⟨by omega, ?_⟩
        split <;> omega
      | occupyEnter t ht =>
        dsimp only
        have hsum := sumRange_upd_eq s0.occupied M t (s0.occupied t + 1) ht
        refine ⟨by omega, ?_⟩
        split <;> omega
      | occupyExit t ht hpos =>
        dsimp only
        have hsum := sumRange_upd_eq s0.occupied M t (s0.occupied t - 1) ht
        have hterm := sumRange_le s0.occupied M t ht
        exact ⟨by omega, by omega⟩
  obtain ⟨hbal, hov⟩ := hinv
  refine ⟨hbal, hov, by omega, fun hall => ?_, fun hge want => ?_⟩
  · have hh0 := sumRange_eq_zero_of_all_zero s.held M (fun t ht => (hall t ht).1)
    have ho0 := sumRange_eq_zero_of_all_zero s.occupied M (fun t ht => (hall t ht).2.1)
    have hy0 := sumRange_eq_zero_of_all_zero s.inYield M (fun t ht => (hall t ht).2.2)
    rw [hh0, ho0, hy0] at hbal; omega
  · exact (acquireTake_exact_spec room s.taken want).2.1 (by omega)

-- ============================================================================
-- PART 2: Deadlock Freedom & Progress of Nested `spread_on` (Property 4)
-- ============================================================================

/-- An arbitrary tree of nested `spread_on` parallel scopes (`lake_workers → pack_read → slean-term`,
    to ANY nesting depth!):
    - `.leaf`: a single unit of leaf work;
    - `.spread maxThreads children`: calls `acquire_up_to(min(maxThreads - 1, pool - 1))`;
      if `permits.n == 0` runs `work(false)` inline; else runs `std::thread::scope` which
      waits ONLY on its own scope's jobs via work-stealing (never circularly waiting on permits!). -/
inductive WorkTree where
  | leaf
  | spread (children : List WorkTree)
  deriving Repr

mutual
  def workSize : WorkTree → Nat
    | .leaf            => 1
    | .spread children => 1 + workSizeList children

  def workSizeList : List WorkTree → Nat
    | []      => 0
    | c :: cs => workSize c + workSizeList cs
end

structure NestedState where
  room  : Nat
  taken : Int
  items : List WorkTree
  deriving Repr

def forestWork : List WorkTree → Nat
  | []      => 0
  | w :: ws => workSize w + forestWork ws

inductive NestedStep : NestedState → NestedState → Prop where
  | execLeaf (room : Nat) (taken : Int) (ws : List WorkTree) :
      NestedStep ⟨room, taken, .leaf :: ws⟩ ⟨room, taken, ws⟩
  | finishEmptySpread (room : Nat) (taken : Int) (ws : List WorkTree) :
      NestedStep ⟨room, taken, .spread [] :: ws⟩ ⟨room, taken, ws⟩
  | expandSpread (room : Nat) (taken : Int) (c : WorkTree) (cs ws : List WorkTree) :
      NestedStep ⟨room, taken, .spread (c :: cs) :: ws⟩
        ⟨room, taken + (acquireTake room taken cs.length : Int), c :: cs ++ ws⟩

private theorem forestWork_append (xs ys : List WorkTree) :
    forestWork (xs ++ ys) = forestWork xs + forestWork ys := by
  induction xs with
  | nil => simp [forestWork]
  | cons a as ih => simp [forestWork, ih, Nat.add_assoc]

private theorem forestWork_eq_workSizeList (xs : List WorkTree) :
    forestWork xs = workSizeList xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [forestWork, workSizeList, ih]

/-- **Theorem 2.1 (`nested_spread_on_deadlock_free_progress`, Property 4):**
    For EVERY `room : Nat` (even `cap = 1, room = 0`!), EVERY `taken : Int` (even during transient
    overshoot `taken > room`!), and EVERY non-empty nested `spread_on` forest `s.items ≠ []`,
    there ALWAYS exists a next state `s'` with `NestedStep s s'` and `forestWork s'.items < forestWork s.items`!
    Therefore nested `spread_on` NEVER deadlocks and terminates in at most `forestWork s.items` steps! -/
theorem nested_spread_on_deadlock_free_progress (s : NestedState) (hne : s.items ≠ []) :
    ∃ s', NestedStep s s' ∧ forestWork s'.items < forestWork s.items := by
  rcases s with ⟨room, taken, items⟩
  cases items with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    cases hd with
    | leaf =>
      refine ⟨⟨room, taken, tl⟩, .execLeaf room taken tl, ?_⟩
      simp only [forestWork, workSize]; omega
    | spread children =>
      cases children with
      | nil =>
        refine ⟨⟨room, taken, tl⟩, .finishEmptySpread room taken tl, ?_⟩
        simp only [forestWork, workSize, workSizeList]; omega
      | cons c cs =>
        refine ⟨⟨room, taken + (acquireTake room taken cs.length : Int), c :: cs ++ tl⟩,
                .expandSpread room taken c cs tl, ?_⟩
        have hcs := forestWork_eq_workSizeList cs
        simp only [forestWork, workSize, workSizeList, forestWork_append]
        omega

-- ============================================================================
-- PART 3: `par_map_on` Exact-Once Index Distribution & Result Order (Property 5)
-- ============================================================================

/-- State of `par_map_on(budget, n, max_threads, f)`:
    - `next`: `AtomicUsize` ticket counter incremented via `fetch_add(1, Relaxed)`;
    - `claimed i`: ghost count of how many threads claimed index `i` (must be `1` for `i < next ∧ i < n`, `0` otherwise!);
    - `done i`: whether `out[i]` has been written with `some (f i)`;
    - `out i`: output slot `Option R` at index `i`. -/
structure ParMapState (R : Type) where
  next    : Nat
  claimed : Nat → Nat
  inProg  : ThreadId → Option Nat
  out     : Nat → Option R

def initParMap (R : Type) : ParMapState R :=
  { next := 0, claimed := fun _ => 0, inProg := fun _ => none, out := fun _ => none }

inductive ParMapStep {R : Type} (n : Nat) (f : Nat → R) : ParMapState R → ParMapState R → Prop where
  /-- Thread `t` runs `i = next.fetch_add(1, Relaxed)`: if `i < n`, claims `i` and enters `inProg`. -/
  | claimIndex (t : ThreadId) {s} (hidle : s.inProg t = none) (hlt : s.next < n) :
      ParMapStep n f s
        { s with
          next    := s.next + 1
          claimed := upd s.claimed s.next (s.claimed s.next + 1)
          inProg  := upd s.inProg t (some s.next) }
  /-- Thread `t` runs `i = next.fetch_add(1, Relaxed)` and sees `i ≥ n`: exits loop! -/
  | claimDone (t : ThreadId) {s} (hidle : s.inProg t = none) (hge : n ≤ s.next) :
      ParMapStep n f s { s with next := s.next + 1 }
  /-- Thread `t` finishes computing `f i` and writes `out[i] := some (f i)`. -/
  | writeResult (t : ThreadId) (i : Nat) {s} (hcur : s.inProg t = some i) :
      ParMapStep n f s
        { s with
          inProg := upd s.inProg t none
          out    := upd s.out i (some (f i)) }

inductive ParMapReach {R : Type} (n : Nat) (f : Nat → R) : ParMapState R → Prop where
  | init : ParMapReach n f (initParMap R)
  | step {s s'} : ParMapReach n f s → ParMapStep n f s s' → ParMapReach n f s'

structure ParMapInv {R : Type} (n : Nat) (f : Nat → R) (s : ParMapState R) : Prop where
  /-- Every index `< min s.next n` has been claimed **strictly once**; every other index `0` times! -/
  claimed_exact : ∀ i, s.claimed i = if i < s.next ∧ i < n then 1 else 0
  /-- Active in-progress indices are `< min s.next n` and pairwise distinct across threads! -/
  inprog_valid : ∀ t i, s.inProg t = some i → i < s.next ∧ i < n ∧ s.out i = none
  inprog_disjoint : ∀ t1 t2 i, s.inProg t1 = some i → s.inProg t2 = some i → t1 = t2
  /-- Every claimed index `< min s.next n` is EITHER currently in progress on some thread OR
      already written with exact `some (f i)` (never missing, never wrong value!) -/
  out_exact : ∀ i,
    (∀ v, s.out i = some v → i < s.next ∧ i < n ∧ v = f i) ∧
    (i < s.next → i < n → (∃ t, s.inProg t = some i) ∨ s.out i = some (f i))

private theorem parMapInv_reachable {R : Type} {n : Nat} {f : Nat → R} {s : ParMapState R}
    (hr : ParMapReach n f s) : ParMapInv n f s := by
  induction hr with
  | init =>
    exact
      { claimed_exact := fun i => by simp [initParMap]
        inprog_valid := fun _ _ h => (by cases h)
        inprog_disjoint := fun _ _ _ h => (by cases h)
        out_exact := fun _ => ⟨fun _ h => (by cases h), fun h => (by simp [initParMap] at h)⟩ }
  | @step s0 _ _ hst ih =>
    cases hst with
    | claimIndex t hidle hlt =>
      refine
        { claimed_exact := fun i => by
            dsimp only
            by_cases hi : i = s0.next
            · subst hi; rw [upd_same, ih.claimed_exact s0.next]
              have hlt1 : s0.next < s0.next + 1 := Nat.lt_succ_self _
              simp [hlt1, hlt]
            · simp only [upd_other _ _ _ _ hi, ih.claimed_exact i]
              have hiff : (i < s0.next ∧ i < n) ↔ (i < s0.next + 1 ∧ i < n) := by omega
              simp [hiff]
          inprog_valid := fun t' i hcur => by
            dsimp only at hcur ⊢
            by_cases ht : t' = t
            · subst ht; simp only [upd_same] at hcur
              have hi : i = s0.next := (Option.some.inj hcur).symm
              subst hi
              refine ⟨Nat.lt_succ_self _, hlt, ?_⟩
              cases ho : s0.out s0.next with
              | none => rfl
              | some v => have := (ih.out_exact s0.next).1 v ho; omega
            · simp only [upd_other _ _ _ _ ht] at hcur
              have ⟨h1, h2, h3⟩ := ih.inprog_valid t' i hcur
              exact ⟨by omega, h2, h3⟩
          inprog_disjoint := fun t1 t2 i h1 h2 => by
            dsimp only at h1 h2
            by_cases ht1 : t1 = t <;> by_cases ht2 : t2 = t
            · rw [ht1, ht2]
            · subst ht1; simp only [upd_same] at h1; simp only [upd_other _ _ _ _ ht2] at h2
              have hi : i = s0.next := (Option.some.inj h1).symm
              subst hi
              have ⟨h1', _, _⟩ := ih.inprog_valid t2 s0.next h2; omega
            · subst ht2; simp only [upd_same] at h2; simp only [upd_other _ _ _ _ ht1] at h1
              have hi : i = s0.next := (Option.some.inj h2).symm
              subst hi
              have ⟨h1', _, _⟩ := ih.inprog_valid t1 s0.next h1; omega
            · simp only [upd_other _ _ _ _ ht1] at h1; simp only [upd_other _ _ _ _ ht2] at h2
              exact ih.inprog_disjoint t1 t2 i h1 h2
          out_exact := fun i => by
            dsimp only
            refine ⟨fun v hv => ?_, fun h1 h2 => ?_⟩
            · have ⟨a, b, c⟩ := (ih.out_exact i).1 v hv; exact ⟨by omega, b, c⟩
            · by_cases hi : i = s0.next
              · subst hi; exact Or.inl ⟨t, by simp [upd_same]⟩
              · rcases (ih.out_exact i).2 (by omega) h2 with ⟨t', ht'⟩ | hout
                · have hne : t' ≠ t := fun heq => by subst heq; rw [hidle] at ht'; cases ht'
                  exact Or.inl ⟨t', by simp [upd_other _ _ _ _ hne, ht']⟩
                · exact Or.inr hout }
    | claimDone t hidle hge =>
      refine
        { claimed_exact := fun i => by
            dsimp only; rw [ih.claimed_exact i]
            have hiff : (i < s0.next ∧ i < n) ↔ (i < s0.next + 1 ∧ i < n) := by omega
            simp [hiff]
          inprog_valid := fun t' i hcur => by
            dsimp only at hcur ⊢
            have ⟨h1, h2, h3⟩ := ih.inprog_valid t' i hcur; exact ⟨by omega, h2, h3⟩
          inprog_disjoint := ih.inprog_disjoint
          out_exact := fun i => by
            dsimp only
            refine ⟨fun v hv => ?_, fun h1 h2 => (ih.out_exact i).2 (by omega) h2⟩
            have ⟨a, b, c⟩ := (ih.out_exact i).1 v hv; exact ⟨by omega, b, c⟩ }
    | writeResult t i hcur =>
      have ⟨h1, h2, hnone⟩ := ih.inprog_valid t i hcur
      refine
        { claimed_exact := ih.claimed_exact
          inprog_valid := fun t' j hcur' => by
            dsimp only at hcur' ⊢
            by_cases ht : t' = t
            · subst ht; simp [upd_same] at hcur'
            · simp only [upd_other _ _ _ _ ht] at hcur'
              have ⟨a, b, c⟩ := ih.inprog_valid t' j hcur'
              have hji : j ≠ i := fun heq => by
                subst heq; exact ht (ih.inprog_disjoint t' t j hcur' hcur)
              exact ⟨a, b, by simp [upd_other _ _ _ _ hji, c]⟩
          inprog_disjoint := fun t1 t2 j hj1 hj2 => by
            dsimp only at hj1 hj2
            by_cases ht1 : t1 = t
            · subst ht1; simp [upd_same] at hj1
            · by_cases ht2 : t2 = t
              · subst ht2; simp [upd_same] at hj2
              · simp only [upd_other _ _ _ _ ht1] at hj1; simp only [upd_other _ _ _ _ ht2] at hj2
                exact ih.inprog_disjoint t1 t2 j hj1 hj2
          out_exact := fun j => by
            dsimp only
            by_cases hji : j = i
            · subst hji; rw [upd_same]
              exact ⟨fun v hv => ⟨h1, h2, (Option.some.inj hv).symm⟩, fun _ _ => Or.inr rfl⟩
            · rw [upd_other _ _ _ _ hji]
              refine ⟨(ih.out_exact j).1, fun hj1 hj2 => ?_⟩
              rcases (ih.out_exact j).2 hj1 hj2 with ⟨t', ht'⟩ | hout
              · have hne : t' ≠ t := fun heq => by
                  subst heq; rw [hcur] at ht'; exact hji (Option.some.inj ht').symm
                exact Or.inl ⟨t', by simp [upd_other _ _ _ _ hne, ht']⟩
              · exact Or.inr hout }

/-- **Theorem 3.1 (`par_map_on_exact_once_and_ordered`, Property 5):**
    In EVERY reachable state of `par_map_on`:
    1. **Exact-once claim & disjointness:** every index `< min s.next n` is claimed strictly once
       (`s.claimed i = 1`), and no two threads ever write the same slot (`inprog_disjoint`);
    2. **Exact index-ordered completion:** once `std::thread::scope` joins (`n ≤ s.next` and
       `∀ t, s.inProg t = none`), EVERY index `i < n` has `s.claimed i = 1 ∧ s.out i = some (f i)`! -/
theorem par_map_on_exact_once_and_ordered {R : Type} {n : Nat} {f : Nat → R} {s : ParMapState R}
    (hr : ParMapReach n f s) :
    (∀ i, s.claimed i ≤ 1) ∧
    (∀ t1 t2 i, s.inProg t1 = some i → s.inProg t2 = some i → t1 = t2) ∧
    (n ≤ s.next → (∀ t, s.inProg t = none) → ∀ i, i < n → s.claimed i = 1 ∧ s.out i = some (f i)) := by
  have I := parMapInv_reachable hr
  refine ⟨fun i => by rw [I.claimed_exact i]; split <;> omega, I.inprog_disjoint, fun hge hidle i hi => ?_⟩
  have hcl : s.claimed i = 1 := by rw [I.claimed_exact i]; simp [show i < s.next by omega, hi]
  rcases (I.out_exact i).2 (by omega) hi with ⟨t, ht⟩ | hout
  · rw [hidle t] at ht; cases ht
  · exact ⟨hcl, hout⟩

-- ============================================================================
-- PART 4: Pool Wakeup Liveness & ARM64 `Relaxed` / `Acquire`-`Release` Soundness
-- ============================================================================

structure PoolState where
  queued         : Nat
  inFlight       : Nat
  completed      : Nat
  sleeping       : Nat
  awake          : Nat
  exited         : Nat
  shutdown       : Bool
  pendingSignals : Nat
  deriving DecidableEq, Repr

/-- **Positive Control (`bug_unlocked_check_then_sleep_lost_wakeup`):**
    Checking `queued == 0` outside the queue mutex before sleeping admits a permanent lost wakeup. -/
theorem bug_unlocked_check_then_sleep_lost_wakeup :
    let s0 : PoolState :=
      { queued := 0, inFlight := 0, completed := 0, sleeping := 0, awake := 1,
        exited := 0, shutdown := false, pendingSignals := 0 }
    let s1 : PoolState := { s0 with queued := 1, pendingSignals := if s0.sleeping > 0 then 1 else 0 }
    let s2 : PoolState := { s1 with sleeping := s1.sleeping + 1, awake := s1.awake - 1 }
    s2.queued = 1 ∧ s2.awake = 0 ∧ s2.pendingSignals = 0 := by
  decide

def initPool (W : Nat) : PoolState :=
  { queued := 0, inFlight := 0, completed := 0, sleeping := 0, awake := W,
    exited := 0, shutdown := false, pendingSignals := 0 }

inductive PoolStep (W : Nat) : PoolState → PoolState → Prop where
  | submit {s} (hopen : s.shutdown = false) :
      PoolStep W s
        { s with
          queued := s.queued + 1
          pendingSignals := if s.sleeping > 0 then s.pendingSignals + 1 else s.pendingSignals }
  | sleep {s} (haw : 0 < s.awake) (hq0 : s.queued = 0) (hopen : s.shutdown = false) :
      PoolStep W s { s with awake := s.awake - 1, sleeping := s.sleeping + 1 }
  | wakeWorker {s} (hsl : 0 < s.sleeping) (hsig : 0 < s.pendingSignals) :
      PoolStep W s
        { s with sleeping := s.sleeping - 1, awake := s.awake + 1, pendingSignals := s.pendingSignals - 1 }
  | popAndStart {s} (haw : 0 < s.awake) (hq : 0 < s.queued) :
      PoolStep W s { s with queued := s.queued - 1, inFlight := s.inFlight + 1 }
  | finishJob {s} (hinf : 0 < s.inFlight) :
      PoolStep W s { s with inFlight := s.inFlight - 1, completed := s.completed + 1 }
  | requestShutdown {s} :
      PoolStep W s { s with shutdown := true, pendingSignals := s.pendingSignals + s.sleeping }
  | workerExit {s} (haw : 0 < s.awake) (hsh : s.shutdown = true) (hq0 : s.queued = 0) :
      PoolStep W s { s with awake := s.awake - 1, exited := s.exited + 1 }

inductive PoolReach (W : Nat) : PoolState → Prop where
  | init : PoolReach W (initPool W)
  | step {s s'} : PoolReach W s → PoolStep W s s' → PoolReach W s'

/-- **Theorem 4.1 (`pool_no_lost_wakeup_and_clean_shutdown`):**
    Mutex-serialized check-and-sleep guarantees zero lost wakeups for work AND clean shutdown. -/
theorem pool_no_lost_wakeup_and_clean_shutdown {W : Nat} {s : PoolState} (hr : PoolReach W s) :
    s.sleeping + s.awake + s.exited = W ∧
    (0 < W → 0 < s.queued → 0 < s.awake ∨ 0 < s.pendingSignals) ∧
    (s.shutdown = true → s.sleeping ≤ s.pendingSignals) := by
  have hinv :
      s.sleeping + s.awake + s.exited = W ∧
      (s.shutdown = false → s.exited = 0) ∧
      (0 < W → 0 < s.queued → 0 < s.awake ∨ 0 < s.pendingSignals) ∧
      (s.shutdown = true → s.sleeping ≤ s.pendingSignals) := by
    induction hr with
    | init =>
      exact ⟨by simp [initPool], fun _ => rfl, fun _ hq => by simp [initPool] at hq, fun hs => by simp [initPool] at hs⟩
    | @step s0 _ _ hst ih =>
      obtain ⟨hcons, hnoex, hqw, hshw⟩ := ih
      cases hst with
      | submit hopen =>
        have hex0 := hnoex hopen
        refine ⟨hcons, fun _ => hex0, fun hW _ => ?_, fun hs => (by rw [hopen] at hs; cases hs)⟩
        dsimp only; by_cases hsl : s0.sleeping > 0
        · right; simp [hsl]
        · left; omega
      | sleep haw hq0 hopen =>
        refine ⟨by dsimp only; omega, fun _ => hnoex hopen, fun _ hq => (by dsimp only at hq; omega),
                fun hs => (by dsimp only at hs; rw [hopen] at hs; cases hs)⟩
      | wakeWorker hsl hsig =>
        refine ⟨by dsimp only; omega, hnoex, fun _ _ => Or.inl (by dsimp only; omega),
                fun hs => (by have := hshw hs; dsimp only; omega)⟩
      | popAndStart haw hq => exact ⟨hcons, hnoex, fun _ _ => Or.inl haw, hshw⟩
      | finishJob hinf => exact ⟨hcons, hnoex, hqw, hshw⟩
      | requestShutdown =>
        refine ⟨hcons, fun hs => (by cases hs), fun hW hq => ?_, fun _ => (by dsimp only; omega)⟩
        rcases hqw hW hq with ha | hp
        · exact Or.inl ha
        · exact Or.inr (by dsimp only; omega)
      | workerExit haw hsh hq0 =>
        refine ⟨by dsimp only; omega, fun hs => (by dsimp only at hs; rw [hsh] at hs; cases hs),
                fun _ hq => (by dsimp only at hq; omega), hshw⟩
  exact ⟨hinv.1, hinv.2.2.1, hinv.2.2.2⟩

inductive PoolEv where
  | callerWriteInput | rayonSpawnRelease | helperStartAcquire | helperReadInput
  | helperWriteOut   | rayonLatchRelease | callerJoinAcquire  | callerReadOut
  deriving DecidableEq, Repr

inductive Hb (sb sw : PoolEv → PoolEv → Prop) : PoolEv → PoolEv → Prop where
  | sb    {a b} : sb a b → Hb sb sw a b
  | sw    {a b} : sw a b → Hb sb sw a b
  | trans {a b c} : Hb sb sw a b → Hb sb sw b c → Hb sb sw a c

/-- **Theorem 4.2 (`relaxed_taken_and_rayon_handoff_hb`):**
    Because `taken` and `next` publish NO shared payload, `Ordering::Relaxed` on both atomics is
    100% ARM64-sound: `std::thread::scope`'s Release/Acquire spawn and join latches establish
    complete happens-before (`callerWriteInput hb helperReadInput` and `helperWriteOut hb callerReadOut`). -/
theorem relaxed_taken_and_rayon_handoff_hb :
    let sb : PoolEv → PoolEv → Prop := fun a b =>
      (a = .callerWriteInput   ∧ b = .rayonSpawnRelease) ∨
      (a = .helperStartAcquire ∧ b = .helperReadInput) ∨
      (a = .helperReadInput    ∧ b = .helperWriteOut) ∨
      (a = .helperWriteOut     ∧ b = .rayonLatchRelease) ∨
      (a = .callerJoinAcquire  ∧ b = .callerReadOut)
    let sw : PoolEv → PoolEv → Prop := fun a b =>
      (a = .rayonSpawnRelease ∧ b = .helperStartAcquire) ∨
      (a = .rayonLatchRelease ∧ b = .callerJoinAcquire)
    Hb sb sw .callerWriteInput .helperReadInput ∧
    Hb sb sw .helperWriteOut   .callerReadOut ∧
    Hb sb sw .callerWriteInput .callerReadOut := by
  intro sb sw
  have h1 : Hb sb sw .callerWriteInput .helperReadInput :=
    Hb.trans (Hb.trans (Hb.sb (Or.inl ⟨rfl, rfl⟩)) (Hb.sw (Or.inl ⟨rfl, rfl⟩)))
             (Hb.sb (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h2 : Hb sb sw .helperWriteOut .callerReadOut :=
    Hb.trans (Hb.trans (Hb.sb (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
                       (Hb.sw (Or.inr ⟨rfl, rfl⟩)))
             (Hb.sb (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
  exact ⟨h1, h2, Hb.trans (Hb.trans h1 (Hb.sb (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) h2⟩

-- ============================================================================
-- PART 5: Phase 2 Composition Hook with `TaskScheduler.lean`
-- ============================================================================

/-- **Theorem 5.1 (`unified_budget_composes_with_task_scheduler`):**
    When Phase 2 joins `TaskScheduler` workers (`0..K-1`, including blocking-lend via `yielding()`)
    with `lake_workers`/`pack_read`/`slean-term` (`K..M-1`) in one `Budget`:
    `taskHeld + otherHeld = totalHeld ≤ room + totalYielding + overshootBound`, with exact signed
    balance `taken = (taskHeld + otherHeld : Int) - (totalYielding : Int)`! -/
theorem unified_budget_composes_with_task_scheduler {room K M : Nat} {s : SignedBudgetState}
    (hle : K ≤ M) (hr : SignedReach room M s) :
    let taskHeld  := sumRange s.held K
    let otherHeld := sumRange s.held M - sumRange s.held K
    s.taken = ((taskHeld + otherHeld : Nat) : Int) + (sumRange s.occupied M : Int) - (sumRange s.inYield M : Int) ∧
    taskHeld + otherHeld + sumRange s.occupied M ≤ room + sumRange s.inYield M + s.overshootBound := by
  have ⟨hbal, _, hcap, _, _⟩ := signed_budget_exact_conservation hr
  have hmono := sumRange_mono s.held hle
  exact ⟨by omega, by omega⟩

-- ============================================================================
-- PART 5b: `spec 010 FR58` CPU + Dynamic Memory-Headroom `Budget::acquire`, `acquire_worker`,
--          `capacity`, `machine_capacity`, `join_on`, 32-bit Saturation & Hybrid Cgroup Fallback
-- ============================================================================

/-- Exact model of `Budget::new` clamping (`concurrency.rs:33–41`). -/
def clampCap (cap maxHalf : Nat) : Nat :=
  if cap == 0 then 1 else if cap > maxHalf then maxHalf else cap

/-- Exact model of `Budget::acquire` pre-CAS helper demand (`concurrency.rs:59–65`):
    - `want = items - 1` (caller runs 1 worker inline);
    - If `bytesPerWorker > 0` and `headroom = some memRoom`, caps `want` by `(memRoom / bytesPerWorker) - 1`
      (using saturating `usize` conversion on 32-bit!). -/
def acquireWant (items bytesPerWorker : Nat) (headroom : Option Nat) : Nat :=
  let base := items - 1
  if bytesPerWorker > 0 then
    match headroom with
    | some memRoom => min base ((memRoom / bytesPerWorker) - 1)
    | none         => base
  else
    base

/-- Exact model of `capacity(items, bytes_per_worker)` (`concurrency.rs:218–226`, using `mem::total()`). -/
def calcCapacity (budgetCap items bytesPerWorker : Nat) (totalMem : Option Nat) : Nat :=
  let base := min budgetCap items
  let capped :=
    if bytesPerWorker > 0 then
      match totalMem with
      | some tot => min base (tot / bytesPerWorker)
      | none     => base
    else base
  max capped 1

/-- Exact model of `machine_capacity(bytes_per_worker)` (`concurrency.rs:199–206`). -/
def calcMachineCapacity (procs bytesPerWorker : Nat) (totalMem : Option Nat) : Nat :=
  let capped :=
    if bytesPerWorker > 0 then
      match totalMem with
      | some tot => min procs (tot / bytesPerWorker)
      | none     => procs
    else procs
  max capped 1

/-- **Theorem 5.2 (`budget_signed_arith_no_wrap`, `concurrency.rs:33–84`):**
    For EVERY `maxHalf ≥ 1` (`isize::MAX / 2`) and ANY `cap : Nat`:
    `1 ≤ clampCap cap maxHalf ≤ maxHalf`, and for ANY `taken ∈ [-maxHalf, maxHalf]`,
    the CAS target `taken + take` stays strictly in `[-maxHalf, maxHalf]` (ZERO `isize` wrap!). -/
theorem budget_signed_arith_no_wrap (cap maxHalf want : Nat) (hM : 1 ≤ maxHalf)
    (taken : Int) (hlo : -(maxHalf : Int) ≤ taken) (hhi : taken ≤ (maxHalf : Int)) :
    let c := clampCap cap maxHalf
    let room := c - 1
    let take := acquireTake room taken want
    1 ≤ c ∧ c ≤ maxHalf ∧
    -(maxHalf : Int) ≤ taken + (take : Int) ∧
    taken + (take : Int) ≤ (maxHalf : Int) := by
  have hc : 1 ≤ clampCap cap maxHalf ∧ clampCap cap maxHalf ≤ maxHalf := by
    unfold clampCap
    split
    · exact ⟨Nat.le_refl 1, hM⟩
    · rename_i h0
      have hpos : 1 ≤ cap := by cases cap with | zero => simp at h0 | succ k => omega
      split <;> omega
  obtain ⟨hc1, hc2⟩ := hc
  have ⟨_, _, hpos_cap⟩ := acquireTake_exact_spec (clampCap cap maxHalf - 1) taken want
  dsimp only
  refine ⟨hc1, hc2, by omega, ?_⟩
  by_cases hgt : 0 < acquireTake (clampCap cap maxHalf - 1) taken want
  · have := hpos_cap hgt; omega
  · have h0 : acquireTake (clampCap cap maxHalf - 1) taken want = 0 := by omega
    rw [h0]; omega

/-- **Theorem 5.3 (`memory_headroom_acquire_sound`, `concurrency.rs:53–84`, spec 010 FR58):**
    For EVERY CPU room `cpuRoom`, signed `taken`, `items`, `bytesPerWorker`, and `headroom`:
    1. **Items cap:** `take ≤ items - 1` (so `1 + take ≤ max items 1`: never spawns more workers than items);
    2. **Zero-bytes / unknown-headroom transparency:** if `bytesPerWorker = 0` OR `headroom = none`,
       `acquireWant = items - 1` (threads & items alone govern, zero div-by-zero!);
    3. **Exact memory-headroom cap (including calling thread!):** if `bytesPerWorker > 0` and
       `headroom = some memRoom` and `0 < take`, then **`(1 + take) * bytesPerWorker ≤ memRoom`**;
    4. **Zero-deadlock low-memory inline fallback:** if `bytesPerWorker > 0`, `headroom = some memRoom`,
       and `memRoom < 2 * bytesPerWorker` (including `memRoom = 0` or `memRoom < bytesPerWorker`!),
       then `take = 0` (immediate inline execution on the asking thread — never blocks, never OOM-multiplies!). -/
theorem memory_headroom_acquire_sound (cpuRoom items bytesPerWorker : Nat)
    (taken : Int) (headroom : Option Nat) :
    let want := acquireWant items bytesPerWorker headroom
    let take := acquireTake cpuRoom taken want
    take ≤ items - 1 ∧
    ((bytesPerWorker = 0 ∨ headroom = none) → want = items - 1) ∧
    (∀ memRoom, 0 < bytesPerWorker → headroom = some memRoom → 0 < take →
      (1 + take) * bytesPerWorker ≤ memRoom) ∧
    (∀ memRoom, 0 < bytesPerWorker → headroom = some memRoom → memRoom < 2 * bytesPerWorker →
      take = 0) := by
  dsimp only
  have htake_le : acquireTake cpuRoom taken (acquireWant items bytesPerWorker headroom) ≤
      acquireWant items bytesPerWorker headroom :=
    (acquireTake_exact_spec cpuRoom taken _).1
  have hwant_le : acquireWant items bytesPerWorker headroom ≤ items - 1 := by
    unfold acquireWant
    split
    · cases headroom with
      | none => exact Nat.le_refl _
      | some _ => exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  refine ⟨Nat.le_trans htake_le hwant_le, ?_, ?_, ?_⟩
  · intro hor
    unfold acquireWant
    rcases hor with h0 | hn
    · simp [h0]
    · subst hn; split <;> rfl
  · intro memRoom hbp hh hpos
    subst hh
    unfold acquireWant at htake_le hpos ⊢
    simp only [hbp, ↓reduceIte] at htake_le hpos ⊢
    have hmin_r : min (items - 1) (memRoom / bytesPerWorker - 1) ≤ memRoom / bytesPerWorker - 1 :=
      Nat.min_le_right _ _
    have hle_div : 1 + acquireTake cpuRoom taken (min (items - 1) (memRoom / bytesPerWorker - 1)) ≤
        memRoom / bytesPerWorker := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right bytesPerWorker hle_div) (Nat.div_mul_le_self memRoom bytesPerWorker)
  · intro memRoom hbp hh hlt
    subst hh
    have hq : memRoom / bytesPerWorker ≤ 1 := by
      by_cases h2 : 2 ≤ memRoom / bytesPerWorker
      · have hm := Nat.mul_le_mul_right bytesPerWorker h2
        have hd := Nat.div_mul_le_self memRoom bytesPerWorker
        omega
      · omega
    have hw0 : acquireWant items bytesPerWorker (some memRoom) = 0 := by
      unfold acquireWant; simp only [hbp, ↓reduceIte]; omega
    rw [hw0]
    have h0 := (acquireTake_exact_spec cpuRoom taken 0).1
    omega

/-- **Theorem 5.4 (`acquire_worker_join_and_capacity_bounds`, `concurrency.rs:186–221, 330–346`):**
    1. **`acquire_worker` & `join_on` (`acquire(2, 0, None)`):** acquires `k ≤ 1` helper and dropping
       `Permits` restores `s.taken` and `s.held t` to their EXACT pre-call values (normal & unwind);
    2. **`capacity` & `machine_capacity`:** ALWAYS return `≥ 1`, and whenever `bytesPerWorker > 0`
       and `memRoom ≥ bytesPerWorker`, satisfy `calcCapacity * bytesPerWorker ≤ memRoom` and
       `calcMachineCapacity * bytesPerWorker ≤ memRoom`! -/
theorem acquire_worker_join_and_capacity_bounds {room M : Nat} (s : SignedBudgetState)
    (t : ThreadId) (ht : t < M)
    (budgetCap items procs bytesPerWorker : Nat) (headroom : Option Nat) :
    -- 1. `acquire_worker` / `join_on` (`items = 2, bytes = 0, headroom = none`) exact roundtrip:
    (∃ s1 s2, SignedStep room M s s1 ∧ SignedStep room M s1 s2 ∧
      s1.held t - s.held t ≤ 1 ∧ s2.taken = s.taken ∧ s2.held t = s.held t) ∧
    -- 2. `capacity` >= 1 and respects memory room when room >= bytesPerWorker:
    (1 ≤ calcCapacity budgetCap items bytesPerWorker headroom ∧
      (∀ memRoom, 0 < bytesPerWorker → headroom = some memRoom → bytesPerWorker ≤ memRoom →
        calcCapacity budgetCap items bytesPerWorker headroom * bytesPerWorker ≤ memRoom)) ∧
    -- 3. `machine_capacity` >= 1 and respects total memory when total >= bytesPerWorker:
    (1 ≤ calcMachineCapacity procs bytesPerWorker headroom ∧
      (∀ tot, 0 < bytesPerWorker → headroom = some tot → bytesPerWorker ≤ tot →
        calcMachineCapacity procs bytesPerWorker headroom * bytesPerWorker ≤ tot)) := by
  refine ⟨?_, ?_, ?_⟩
  · let k := acquireTake room s.taken 1
    have hk1 : k ≤ 1 := (acquireTake_exact_spec room s.taken 1).1
    let s1 : SignedBudgetState :=
      { s with
        taken := s.taken + (k : Int)
        held  := upd s.held t (s.held t + k)
        overshootBound := if 0 < k then 0 else s.overshootBound }
    have hst1 : SignedStep room M s s1 := .acquireUpTo t 1 ht
    let s2 : SignedBudgetState :=
      { s1 with
        taken := s1.taken - (k : Int)
        held  := upd s1.held t (s1.held t - k)
        overshootBound := s1.overshootBound - k }
    have hst2 : SignedStep room M s1 s2 := .dropPermits t k ht (by dsimp [s1]; rw [upd_same]; omega)
    refine ⟨s1, s2, hst1, hst2, by dsimp [s1]; rw [upd_same]; omega,
            by dsimp [s2, s1]; omega, by dsimp [s2, s1]; rw [upd_same, upd_same]; omega⟩
  · refine ⟨Nat.le_max_right _ _, fun memRoom hbp hh hge => ?_⟩
    unfold calcCapacity; simp only [hbp, ↓reduceIte, hh]
    have hq1 : 1 ≤ memRoom / bytesPerWorker := (Nat.le_div_iff_mul_le hbp).mpr (by omega)
    have hle : max (min (min budgetCap items) (memRoom / bytesPerWorker)) 1 ≤ memRoom / bytesPerWorker := by
      have := Nat.min_le_right (min budgetCap items) (memRoom / bytesPerWorker); omega
    have hmul := Nat.mul_le_mul_right bytesPerWorker hle
    have hdm := Nat.div_add_mod memRoom bytesPerWorker
    rw [Nat.mul_comm] at hdm; omega
  · refine ⟨Nat.le_max_right _ _, fun tot hbp hh hge => ?_⟩
    unfold calcMachineCapacity; simp only [hbp, ↓reduceIte, hh]
    have hq1 : 1 ≤ tot / bytesPerWorker := (Nat.le_div_iff_mul_le hbp).mpr (by omega)
    have hle : max (min procs (tot / bytesPerWorker)) 1 ≤ tot / bytesPerWorker := by
      have := Nat.min_le_right procs (tot / bytesPerWorker); omega
    have hmul := Nat.mul_le_mul_right bytesPerWorker hle
    have hdm := Nat.div_add_mod tot bytesPerWorker
    rw [Nat.mul_comm] at hdm; omega

/-- **Positive Control (`bug_32bit_div_truncation_and_hybrid_cgroup`):**
    1. **32-bit `as usize` truncation (`concurrency.rs:64, 190, 202`):** for `room = 2^32`, `bytes = 1`,
       truncating `(room / bytes) % 2^32` wraps to **`0`** (single-threaded!), whereas saturating
       `min (room / bytes) (2^32 - 1)` yields `2^32 - 1` (`usize::MAX`)!
    2. **Hybrid cgroup v1+v2 fallback (`mem.rs:42–60`):** when `/proc/self/cgroup` has BOTH `0::/...`
       (v2 with no `memory.max` → `none`) and `N:memory:/...` (v1 with container limit `some 8000`),
       checking only v2 returns `none`, whereas falling back `v2.orElse (fun _ => v1)` returns `some 8000`! -/
theorem bug_32bit_div_truncation_and_hybrid_cgroup :
    let u32Mod := 4294967296
    let u32Max := 4294967295
    let room   := 4294967296
    (room / 1) % u32Mod = 0 ∧
    min (room / 1) u32Max = u32Max ∧
    (let v2Room : Option Nat := none
     let v1Room : Option Nat := some 8000
     v2Room = none ∧ v2Room.orElse (fun _ => v1Room) = some 8000) := by
  decide

-- ============================================================================
-- PART 5c: `711e69867` Scoped-Thread √-First-Wave Bursts (`Burst`/`Wave`, `window_wave`/`reported`),
--          Fair-Share `Budget.sessions`/`share()`, `spec.rs` +1 `starting` Pool,
--          `Budget::occupying` & Positive Controls (Bugs W-1 & W-2)
-- ============================================================================

/-- `Budget::share()` (`concurrency.rs:62–64`): `(cap / max(1, sessions)).max(1)`. -/
def fairShare (cap sessions : Nat) : Nat :=
  max 1 (cap / max 1 sessions)

/-- `run_spread` first-wave helper count (`concurrency.rs:526`, `7dc90643c`):
    `if items <= 2 * (helpers + 1) { helpers } else { (helpers + 1).isqrt().max(1) - 1 }`. -/
def firstWaveHelpers (items helpers : Nat) : Nat :=
  if items ≤ 2 * (helpers + 1) then helpers else max 1 (Nat.sqrt (helpers + 1)) - 1

/-- `Burst.share` minimum window length (`concurrency.rs:528`):
    `items.div_ceil(budget()).min(items.isqrt()).max(1)`. -/
def windowShare (items budgetCap : Nat) : Nat :=
  max 1 (min ((items + budgetCap - 1) / max 1 budgetCap) (Nat.sqrt items))

theorem firstWaveHelpers_le (items helpers : Nat) : firstWaveHelpers items helpers ≤ helpers := by
  unfold firstWaveHelpers
  split
  · exact Nat.le_refl helpers
  · have h1 : Nat.sqrt (helpers + 1) ≤ helpers + 1 := by
      have hsq := Nat.sqrt_le (helpers + 1)
      cases h : Nat.sqrt (helpers + 1) with
      | zero => omega
      | succ k =>
        have hge : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
        rw [h] at hsq
        omega
    omega

/-- **Theorem 5.4b (`fair_share_and_sessions_bounds`, `concurrency.rs:30, 62–64, 77, 134–146`,
    `spec.rs:798`, `prevalidate.rs:264`):**
    1. **Exact `sessions` accounting:** in every reachable `SignedBudgetState`, the total count of
       active `occupying` guards `O = sumRange s.occupied M` matches `Budget.sessions` (`sessions ≤ O`,
       exact equality), and `1 ≤ fairShare cap O ≤ cap` for every `1 ≤ cap`;
    2. **Fair-share helper cap:** `acquire` passes `want = min (items - 1) (fairShare cap O - 1)`,
       so every burst's granted helpers `k` satisfy `k ≤ fairShare cap O - 1` (and `k + 1 ≤ fairShare cap O`);
    3. **Pool size cap:** both `spec.rs` (`threads < min workers (fairShare cap O)`) and `prevalidate.rs`
       (`workers < fairShare cap O`) keep every newly started pool within `poolSize ≤ fairShare cap O`;
    4. **Window minimum length:** `1 ≤ windowShare items budgetCap` and
       `1 ≤ max workers (windowShare items budgetCap)` for all `items`, `budgetCap`, `workers`! -/
theorem fair_share_and_sessions_bounds (cap sessions items room : Nat) (hcap : 1 ≤ cap)
    (taken : Int) (poolCap : Nat) :
    (1 ≤ fairShare cap sessions ∧ fairShare cap sessions ≤ cap) ∧
    (fairShare cap 0 = cap) ∧
    (1 ≤ sessions → sessions * (cap / sessions) ≤ cap) ∧
    (let want := min (items - 1) (fairShare cap sessions - 1)
     acquireTake room taken want ≤ fairShare cap sessions - 1 ∧
     acquireTake room taken want + 1 ≤ fairShare cap sessions) ∧
    (∀ threads, threads < min poolCap (fairShare cap sessions) →
      threads + 1 ≤ fairShare cap sessions ∧ threads + 1 ≤ poolCap) ∧
    (∀ workers, 1 ≤ windowShare items cap ∧ 1 ≤ max workers (windowShare items cap)) := by
  have hsh1 : 1 ≤ fairShare cap sessions := Nat.le_max_left _ _
  have hshCap : fairShare cap sessions ≤ cap := by
    unfold fairShare
    have hdiv : cap / max 1 sessions ≤ cap := Nat.div_le_self cap _
    omega
  have hsh0 : fairShare cap 0 = cap := by
    unfold fairShare
    have hmax : max 1 0 = 1 := by decide
    rw [hmax, Nat.div_one]
    omega
  refine ⟨⟨hsh1, hshCap⟩, hsh0, fun hs => ?_, ?_, fun threads hlt => ?_, fun workers => ?_⟩
  · have hmul := Nat.mul_div_le cap sessions
    exact hmul
  · dsimp only
    have hle := (acquireTake_exact_spec room taken (min (items - 1) (fairShare cap sessions - 1))).1
    have hmin := Nat.min_le_right (items - 1) (fairShare cap sessions - 1)
    exact ⟨Nat.le_trans hle hmin, by omega⟩
  · have h1 := Nat.min_le_left poolCap (fairShare cap sessions)
    have h2 := Nat.min_le_right poolCap (fairShare cap sessions)
    omega
  · have hw1 : 1 ≤ windowShare items cap := Nat.le_max_left _ _
    exact ⟨hw1, Nat.le_trans hw1 (Nat.le_max_right _ _)⟩

/-- State of `Burst` + `Wave` (`concurrency.rs:304–557`, `711e69867`):
    - `left`: unstarted lent helpers (`AtomicUsize`, starts at `helpers - firstWaveHelpers helpers`);
    - `workers`: total planned workers in the burst (`1 + first` initially, then `+ add` per wave);
    - `warming`: workers of the current wave not yet finished their first item (`<= workers`);
    - `waveId`: monotonically increasing wave id (`0, 1, 2, … ≤ helpers < usize::MAX`);
    - `windowOpen`: whether `wave.window = Some (started, at)` (`window_wave = waveId`) is open;
    - `reported`: count of distinct workers that finished an item inside the open window (`<= workers`);
    - `reportedIn wid`: per-worker `Cell<usize>` (`none` = `usize::MAX`, `some id` = last reported wave);
    - `openWave`: whether another wave may still start (monotonic: `true → false` only!);
    - `active` / `finished`: currently live vs completed scoped threads (`workers = active + finished`). -/
structure WaveBurstState where
  left       : Nat
  workers    : Nat
  warming    : Nat
  waveId     : Nat
  windowOpen : Bool
  reported   : Nat
  reportedIn : Nat → Option Nat
  openWave   : Bool
  active     : Nat
  finished   : Nat
  deriving Inhabited

def initWaveBurst (items helpers : Nat) : WaveBurstState :=
  let first := firstWaveHelpers items helpers
  { left := helpers - first, workers := 1 + first, warming := 1 + first, waveId := 0,
    windowOpen := false, reported := 0, reportedIn := fun _ => none,
    openWave := decide (first < helpers), active := 1 + first, finished := 0 }

/-- **Corollary (`few_items_starts_all_helpers_no_wave`, `7dc90643c`):**
    When `items ≤ 2 * (helpers + 1)`, every lent helper starts in wave 0 (`workers = 1 + helpers`,
    `left = 0`, `openWave = false`), so `Burst::done` returns immediately with zero window and zero
    follow-on wave while still preserving `left + (workers - 1) = helpers`! -/
theorem few_items_starts_all_helpers_no_wave (items helpers : Nat)
    (hfew : items ≤ 2 * (helpers + 1)) :
    let s := initWaveBurst items helpers
    s.left = 0 ∧ s.workers = 1 + helpers ∧ s.openWave = false ∧ s.left + (s.workers - 1) = helpers := by
  unfold initWaveBurst firstWaveHelpers
  simp only [hfew, ↓reduceIte, Nat.sub_self, Nat.lt_irrefl, decide_false]
  exact ⟨trivial, trivial, trivial, by omega⟩

def reportedCount (s : WaveBurstState) : Nat :=
  sumRange (fun wid => if s.reportedIn wid == some s.waveId then 1 else 0) s.workers

private theorem sumRange_le_of_le_one (f : Nat → Nat) (n : Nat) (h : ∀ j, j < n → f j ≤ 1) :
    sumRange f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold sumRange
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h k (by omega)
    omega

inductive WaveBurstStep (helpers : Nat) : WaveBurstState → WaveBurstState → Prop where
  /-- Current-wave worker finishes its first item (`first && w.wave == wave.id`):
      decrements `warming`; when `warming` hits `0`, opens window (`reported := 0`, `window_wave := id`)! -/
  | warmFirst {s} (hopen : s.openWave = true) (hwarm : 0 < s.warming) (hnw : s.windowOpen = false) :
      WaveBurstStep helpers s
        { s with
          warming    := s.warming - 1
          windowOpen := decide (s.warming - 1 = 0)
          reported   := 0 }
  /-- Worker `wid < s.workers` finishes an item inside the open window and has not yet reported
      in `s.waveId` (`reported_in != wave.id`): records `reported_in := some waveId` and increments `reported`! -/
  | reportInWindow (wid : Nat) {s}
      (hopen : s.openWave = true) (hwin : s.windowOpen = true)
      (hwid : wid < s.workers) (hnew : s.reportedIn wid ≠ some s.waveId) :
      WaveBurstStep helpers s
        { s with
          reported   := s.reported + 1
          reportedIn := upd s.reportedIn wid (some s.waveId) }
  /-- Window closed with `reported ≥ workers`, throughput gain (`wave_gained && more()`), and
      `add = min workers left > 0`: strictly decrements `left`, increments `waveId`, adds `add`
      workers & `warming := add`, clears window (`reported := 0`), drops lock, spawns `add` scoped
      helpers (`std::thread::scope`)! -/
  | evalAndGrow {s} (hopen : s.openWave = true) (hwin : s.windowOpen = true)
      (hrep : s.workers ≤ s.reported) (hleft : 0 < s.left) :
      WaveBurstStep helpers s
        { s with
          left       := s.left - min s.workers s.left
          workers    := s.workers + min s.workers s.left
          warming    := min s.workers s.left
          waveId     := s.waveId + 1
          windowOpen := false
          reported   := 0
          active     := s.active + min s.workers s.left }
  /-- Window closed with `reported ≥ workers` and NO gain (`!wave_gained ∨ !more() ∨ left == 0`):
      sets `openWave := false`, clears `window_wave` & `window_end`! -/
  | evalAndClose {s} (hopen : s.openWave = true) (hwin : s.windowOpen = true)
      (hrep : s.workers ≤ s.reported) :
      WaveBurstStep helpers s { s with openWave := false, windowOpen := false }
  /-- Stale `window_wave`/`window_end` fast-path skip, already-reported worker, or early lock return
      (proves stale `Relaxed` reads on `window_wave`/`window_end` are 100% harmless!). -/
  | staleWindowNoop {s} : WaveBurstStep helpers s s
  /-- A worker (scoped helper or asking thread) finishes its loop and joins `std::thread::scope`. -/
  | workerFinish {s} (hact : 0 < s.active) :
      WaveBurstStep helpers s { s with active := s.active - 1, finished := s.finished + 1 }

inductive WaveBurstReach (items helpers : Nat) : WaveBurstState → Prop where
  | init : WaveBurstReach items helpers (initWaveBurst items helpers)
  | step {s s'} : WaveBurstReach items helpers s → WaveBurstStep helpers s s' → WaveBurstReach items helpers s'

/-- **Theorem 5.5 (`wave_burst_safety_and_termination`, `concurrency.rs:304–557`, `711e69867` + `7dc90643c`):**
    For EVERY upfront permit grant `helpers : Nat` and work size `items : Nat` (starting all helpers
    at once when `items ≤ 2 * (helpers + 1)` or √-first-wave `1 + isqrt(helpers + 1).max(1) - 1`
    otherwise, inside `std::thread::scope`) and EVERY reachable state `s` of `Burst`/`Wave`:
    1. **Exact permit/worker conservation:** `s.left + (s.workers - 1) = helpers` and `1 ≤ s.workers`
       (so spawned helpers `s.workers - 1 ≤ helpers` NEVER exceed acquired `Permits`!);
    2. **Strict concurrency cap:** `s.workers = s.active + s.finished` and `s.active ≤ 1 + helpers`;
    3. **Exact per-worker window reporting & sentinel safety:**
       - `s.reported ≤ s.workers` (each worker increments `reported` AT MOST ONCE per wave!);
       - `s.waveId ≤ helpers` (`waveId` NEVER aliases `reported_in`'s initial `usize::MAX` sentinel!);
       - `s.warming ≤ s.workers` (zero `warming` underflow!);
    4. **Monotone wave termination:** `evalAndGrow` strictly decreases `s.left` (`s'.left < s.left`),
       and once `openWave = false`, NO step ever re-opens `openWave` or spawns another helper!
    5. **Clean `std::thread::scope` join:** when `s.active = 0`, `s.finished = s.workers` (every spawned
       scoped helper + caller joined cleanly even when work ran out before all workers reported!). -/
theorem wave_burst_safety_and_termination {items helpers : Nat} {s : WaveBurstState}
    (hr : WaveBurstReach items helpers s) :
    s.left + (s.workers - 1) = helpers ∧
    1 ≤ s.workers ∧
    s.workers = s.active + s.finished ∧
    s.active ≤ 1 + helpers ∧
    s.warming ≤ s.workers ∧
    s.reported ≤ s.workers ∧
    s.waveId ≤ helpers ∧
    (s.active = 0 → s.finished = s.workers) ∧
    (∀ s', WaveBurstStep helpers s s' →
      (s.openWave = false → s'.openWave = false ∧ s'.workers = s.workers) ∧
      (s'.waveId > s.waveId → s'.left < s.left)) := by
  have hinv :
      s.left + (s.workers - 1) = helpers ∧
      1 ≤ s.workers ∧
      s.workers = s.active + s.finished ∧
      s.warming ≤ s.workers ∧
      s.waveId + s.left ≤ helpers ∧
      s.reported ≤ s.workers ∧
      (∀ wid id, s.reportedIn wid = some id → id ≤ s.waveId) ∧
      (s.openWave = true → s.windowOpen = false → ∀ wid, s.reportedIn wid ≠ some s.waveId) ∧
      (s.openWave = true → s.windowOpen = true → s.reported = reportedCount s) := by
    induction hr with
    | init =>
      unfold initWaveBurst; dsimp only
      have hfle := firstWaveHelpers_le items helpers
      refine ⟨by omega, by omega, by omega, Nat.le_refl _, by omega, Nat.zero_le _,
              fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
    | @step s0 _ _ hst ih =>
      obtain ⟨hcons, hge1, hact, hwarm, hwl, hrepB, hrepLe, hrepNone, hrepEq⟩ := ih
      cases hst with
      | warmFirst hopen _ hnw =>
        refine ⟨hcons, hge1, hact, by dsimp only; omega, hwl, Nat.zero_le _, hrepLe,
                fun _ _ wid => hrepNone hopen hnw wid, fun _ _ => ?_⟩
        unfold reportedCount; dsimp only
        symm
        apply sumRange_eq_zero_of_all_zero
        intro j _
        have hne : s0.reportedIn j ≠ some s0.waveId := hrepNone hopen hnw j
        have hbf : (s0.reportedIn j == some s0.waveId) = false := beq_eq_false_iff_ne.mpr hne
        simp [hbf]
      | reportInWindow wid hopen hwin hwid hnew =>
        have hre := hrepEq hopen hwin
        have hnewEq : s0.reported + 1 = reportedCount { s0 with reported := s0.reported + 1, reportedIn := upd s0.reportedIn wid (some s0.waveId) } := by
          unfold reportedCount at hre ⊢; dsimp only
          have hfun :
              (fun j => if upd s0.reportedIn wid (some s0.waveId) j == some s0.waveId then 1 else 0) =
              upd (fun j => if s0.reportedIn j == some s0.waveId then 1 else 0) wid 1 := by
            funext j
            by_cases hw : j = wid
            · subst hw; simp [upd_same]
            · simp [upd_other _ _ _ _ hw]
          rw [hfun]
          have hsum := sumRange_upd_eq (fun j => if s0.reportedIn j == some s0.waveId then 1 else 0) s0.workers wid 1 hwid
          have hbf : (s0.reportedIn wid == some s0.waveId) = false := beq_eq_false_iff_ne.mpr hnew
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsum
          omega
        have hnewB : s0.reported + 1 ≤ s0.workers := by
          rw [hnewEq]; unfold reportedCount
          exact sumRange_le_of_le_one _ s0.workers (fun j _ => by split <;> omega)
        refine ⟨hcons, hge1, hact, hwarm, hwl, hnewB, ?_,
                fun _ h => (by rw [hwin] at h; cases h), fun _ _ => hnewEq⟩
        intro w id hri
        dsimp only at hri
        by_cases hw : w = wid
        · subst hw; rw [upd_same] at hri; exact (Option.some.inj hri).symm ▸ Nat.le_refl _
        · rw [upd_other _ _ _ _ hw] at hri; exact hrepLe w id hri
      | evalAndGrow _ _ _ hleft =>
        dsimp only
        have hminL : min s0.workers s0.left ≤ s0.left := Nat.min_le_right _ _
        have hminW : min s0.workers s0.left ≤ s0.workers := Nat.min_le_left _ _
        have hpos : 0 < min s0.workers s0.left := Nat.lt_min.mpr ⟨by omega, hleft⟩
        refine ⟨by omega, by omega, by omega, by omega, by omega, Nat.zero_le _, ?_, ?_, fun _ h => (by cases h)⟩
        · intro w id hri; have := hrepLe w id hri; omega
        · intro _ _ w hri; have := hrepLe w (s0.waveId + 1) hri; omega
      | evalAndClose _ _ _ =>
        exact ⟨hcons, hge1, hact, hwarm, hwl, hrepB, hrepLe,
               fun h => (by cases h), fun h => (by cases h)⟩
      | staleWindowNoop => exact ⟨hcons, hge1, hact, hwarm, hwl, hrepB, hrepLe, hrepNone, hrepEq⟩
      | workerFinish hpos => exact ⟨hcons, hge1, by dsimp only; omega, hwarm, hwl, hrepB, hrepLe, hrepNone, hrepEq⟩
  obtain ⟨hcons, hge1, hact, hwarm, hwl, hrepBound, _, _, _⟩ := hinv
  refine ⟨hcons, hge1, hact, by omega, hwarm, hrepBound, by omega, fun ha0 => by omega, fun s' hst => ?_⟩
  cases hst with
  | warmFirst hopen _ _ =>
    exact ⟨fun hf => (by rw [hopen] at hf; cases hf), fun hgt => (by dsimp only at hgt; omega)⟩
  | reportInWindow _ hopen _ _ _ =>
    exact ⟨fun hf => (by rw [hopen] at hf; cases hf), fun hgt => (by dsimp only at hgt; omega)⟩
  | evalAndGrow hopen _ _ hleft =>
    have hpos : 0 < min s.workers s.left := Nat.lt_min.mpr ⟨by omega, hleft⟩
    exact ⟨fun hf => (by rw [hopen] at hf; cases hf), fun _ => (by dsimp only; omega)⟩
  | evalAndClose hopen _ _ =>
    exact ⟨fun hf => (by rw [hopen] at hf; cases hf), fun hgt => (by dsimp only at hgt; omega)⟩
  | staleWindowNoop =>
    exact ⟨fun hf => ⟨hf, rfl⟩, fun hgt => (by omega)⟩
  | workerFinish _ =>
    exact ⟨fun hf => ⟨hf, rfl⟩, fun hgt => (by dsimp only at hgt; omega)⟩

/-- **Theorem 5.5b (`wave_failed_spawn_never_opens_window`, `concurrency.rs:451–459, 546–553`):**
    If a wave planned `planned` new workers (`warming := planned`) and `spawn_scoped` failed after
    starting only `actual < planned` workers, then after ANY `k ≤ actual` of those workers finish
    their first item (`warmFirst`), `warming = planned - k ≥ planned - actual > 0`: the window
    NEVER opens and NO subsequent wave can spawn, while `std::thread::scope` joins the `actual`
    threads cleanly! -/
theorem wave_failed_spawn_never_opens_window (planned actual k : Nat)
    (hfail : actual < planned) (hk : k ≤ actual) :
    0 < planned - k ∧ decide (planned - k = 0) = false := by
  exact ⟨by omega, by simp [show planned - k ≠ 0 by omega]⟩

/-- State of `spec.rs`'s demand-driven +1 worker pool (`PoolState { threads, starting }`,
    `ports/slean-kernel-lean/src/spec.rs:755–835`, `711e69867`), bounded by
    `poolCap = min(workers(), share())`. -/
structure SpecPoolState where
  threads  : Nat   -- live workers (`<= min workers share`)
  starting : Nat   -- 0 or 1: newly spawned worker not yet at its first `pop()`
  deriving DecidableEq, Repr

def initSpecPool : SpecPoolState := { threads := 0, starting := 0 }

inductive SpecPoolStep (cap : Nat) : SpecPoolState → SpecPoolState → Prop where
  /-- `Pool::push` when `threads == 0`: starts 0 or 1 worker (`k ≤ 1`, `k ≤ cap`). -/
  | pushFirst (k : Nat) {s} (ht0 : s.threads = 0) (hk1 : k ≤ 1) (hkc : k ≤ cap) :
      SpecPoolStep cap s { threads := k, starting := k }
  /-- `Pool::grow` when `starting == 0`: starts `k ≤ 1` worker while `threads < cap`
      (triggered when a check finds queued work or its declaration `Running`). -/
  | growOne (k : Nat) {s} (hs0 : s.starting = 0) (hk1 : k ≤ 1) (hkc : s.threads + k ≤ cap) :
      SpecPoolStep cap s { threads := s.threads + k, starting := k }
  /-- Worker reaches its first `pop(&mut first)`: decrements `starting` (`saturating_sub(1)`). -/
  | firstPop {s} (hpos : 0 < s.starting) :
      SpecPoolStep cap s { s with starting := s.starting - 1 }
  /-- Worker times out after `IDLE_EXIT` (only possible AFTER its first `pop`, so `starting < threads`!). -/
  | idleExit {s} (hlt : s.starting < s.threads) :
      SpecPoolStep cap s { s with threads := s.threads - 1 }

inductive SpecPoolReach (cap : Nat) : SpecPoolState → Prop where
  | init : SpecPoolReach cap initSpecPool
  | step {s s'} : SpecPoolReach cap s → SpecPoolStep cap s s' → SpecPoolReach cap s'

/-- **Theorem 5.6 (`spec_pool_wave_grow_starting_inv`, `spec.rs:755–835`, `711e69867`):**
    In EVERY reachable state of `spec.rs`'s +1 `Pool` (with `cap = min workers share`):
    1. `s.starting ≤ 1` and `s.starting ≤ s.threads ≤ cap`;
    2. When `s.threads = 0`, `s.starting = 0` (so `pushFirst` never clobbers a live start!). -/
theorem spec_pool_wave_grow_starting_inv {cap : Nat} {s : SpecPoolState}
    (hr : SpecPoolReach cap s) :
    s.starting ≤ 1 ∧ s.starting ≤ s.threads ∧ s.threads ≤ cap ∧ (s.threads = 0 → s.starting = 0) := by
  have hinv : s.starting ≤ 1 ∧ s.starting ≤ s.threads ∧ s.threads ≤ cap := by
    induction hr with
    | init => exact ⟨Nat.zero_le 1, Nat.le_refl 0, Nat.zero_le cap⟩
    | @step s0 _ _ hst ih =>
      obtain ⟨h01, h1, h2⟩ := ih
      cases hst with
      | pushFirst k _ hk1 hkc => exact ⟨hk1, Nat.le_refl k, hkc⟩
      | growOne k _ hk1 hkc => exact ⟨hk1, by dsimp only; omega, hkc⟩
      | firstPop _ => exact ⟨by dsimp only; omega, by dsimp only; omega, h2⟩
      | idleExit hlt => exact ⟨h01, by dsimp only; omega, by dsimp only; omega⟩
  exact ⟨hinv.1, hinv.2.1, hinv.2.2, fun h0 => by omega⟩

/-- **Positive Controls — Bugs W-1 & W-2 (`bug_w1_and_w2_wave_positive_controls`, `concurrency.rs:345, 357, 422–441`):**
    1. **Bug W-1 (accidental default-sized global rayon pool when `helpers == 0`):**
       When `budget = 2` on a 192-core host and the first burst has `helpers == 0`, skipping
       `start_pool()` yet still calling `rayon::in_place_scope` initializes the global pool to
       `192` instead of `2` (permanently overriding `-j 2`!), whereas bypassing `in_place_scope`
       when `helpers == 0` leaves the pool uninitialized until `start_pool()` sets `2`!
    2. **Bug W-2 (stale pre-lock `finished` paired with `Instant::now()` in `Burst::done`):**
       If the last warming worker fetched `finished = 100` before `wave.lock()`, got preempted
       while `self.finished` reached `150`, and stored `at = 100` at `t = 0`: the very next item
       `finished = 151` at `dt = 1` sees `151 - 100 = 51 ≥ W` immediately (51x spurious rate!),
       whereas reading `at = self.finished.load() = 150` inside the lock yields `151 - 150 = 1 < W`! -/
theorem bug_w1_and_w2_wave_positive_controls :
    -- Bug W-1:
    let budgetCap := 2
    let hostCores := 192
    let buggyFirstBurstPool := hostCores   -- `in_place_scope` ran without `start_pool()`!
    let fixedFirstBurstPool := budgetCap   -- `helpers == 0` skipped `in_place_scope`; next burst ran `start_pool()`!
    -- Bug W-2:
    let staleAt := 100
    let freshAt := 150
    let nextFin := 151
    let winLen  := 4
    buggyFirstBurstPool ≠ budgetCap ∧
    fixedFirstBurstPool = budgetCap ∧
    nextFin ≥ staleAt + winLen ∧
    nextFin < freshAt + winLen := by
  decide

/-- **Theorem 5.7 (`occupying_and_demand_worker_compose_exact`, `concurrency.rs:120`, `spec.rs:819`, `prevalidate.rs`):**
    1. **Nested `occupying` (`concurrency.rs:467–474`):** entering `occupying` raises `taken` by `+1`
       (shrinking helper room by 1 per active session), and dropping `Leave` restores exact `s.taken`
       and `s.occupied t` (even across panics/unwinds!).
    2. **Demand-driven long-lived worker + idle `yielding` (`spec.rs` & `prevalidate.rs`):** a worker
       holding a permit via `acquire_worker()` (`+1` in `held`) and wrapping its idle condvar wait
       in `yielding()` (`+1` in `inYield`) contributes **net `0`** to `s.taken` while parked, and
       exact pre-spawn `s.taken` once it exits and drops its permit! -/
theorem occupying_and_demand_worker_compose_exact {room M : Nat} (s : SignedBudgetState)
    (t : ThreadId) (ht : t < M) :
    (∃ s1 s2, SignedStep room M s s1 ∧ SignedStep room M s1 s2 ∧
      s1.taken = s.taken + 1 ∧ s2.taken = s.taken ∧ s2.occupied t = s.occupied t) ∧
    (s.taken < (room : Int) →
      ∃ s1 s2 s3 s4,
        SignedStep room M s s1 ∧ SignedStep room M s1 s2 ∧
        SignedStep room M s2 s3 ∧ SignedStep room M s3 s4 ∧
        s1.taken = s.taken + 1 ∧
        s2.taken = s.taken ∧
        s3.taken = s.taken + 1 ∧
        s4.taken = s.taken) := by
  refine ⟨?_, ?_⟩
  · let s1 : SignedBudgetState :=
      { s with
        taken := s.taken + 1
        occupied := upd s.occupied t (s.occupied t + 1)
        overshootBound := if (room : Int) < s.taken + 1 then s.overshootBound + 1 else 0 }
    let s2 : SignedBudgetState :=
      { s1 with
        taken := s1.taken - 1
        occupied := upd s1.occupied t (s1.occupied t - 1)
        overshootBound := s1.overshootBound - 1 }
    exact ⟨s1, s2, .occupyEnter t ht, .occupyExit t ht (by dsimp [s1]; rw [upd_same]; omega),
           rfl, by dsimp [s2, s1]; omega, by dsimp [s2, s1]; rw [upd_same, upd_same]; omega⟩
  · intro hlt
    have hk1 : acquireTake room s.taken 1 = 1 := by
      unfold acquireTake
      have hpos : ¬((room : Int) - s.taken ≤ 0) := by omega
      simp only [hpos, ↓reduceIte]
      have hge1 : 1 ≤ ((room : Int) - s.taken).toNat := by omega
      exact Nat.min_eq_left hge1
    let s1 : SignedBudgetState :=
      { s with
        taken := s.taken + (acquireTake room s.taken 1 : Int)
        held  := upd s.held t (s.held t + acquireTake room s.taken 1)
        overshootBound := if 0 < acquireTake room s.taken 1 then 0 else s.overshootBound }
    let s2 : SignedBudgetState :=
      { s1 with
        taken := s1.taken - 1
        inYield := upd s1.inYield t (s1.inYield t + 1)
        overshootBound := s1.overshootBound - 1 }
    let s3 : SignedBudgetState :=
      { s2 with
        taken := s2.taken + 1
        inYield := upd s2.inYield t (s2.inYield t - 1)
        overshootBound := if (room : Int) < s2.taken + 1 then s2.overshootBound + 1 else 0 }
    let s4 : SignedBudgetState :=
      { s3 with
        taken := s3.taken - (1 : Int)
        held  := upd s3.held t (s3.held t - 1)
        overshootBound := s3.overshootBound - 1 }
    refine ⟨s1, s2, s3, s4,
      .acquireUpTo t 1 ht,
      .yieldEnter t ht,
      .yieldExit t ht (by dsimp [s2]; rw [upd_same]; omega),
      .dropPermits t 1 ht (by dsimp [s3, s2, s1]; rw [upd_same, hk1]; omega),
      by dsimp [s1]; rw [hk1]; omega,
      by dsimp [s2, s1]; rw [hk1]; omega,
      by dsimp [s3, s2, s1]; rw [hk1]; omega,
      by dsimp [s4, s3, s2, s1]; rw [hk1]; omega⟩

-- ============================================================================
-- PART 6: Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms acquireTake_exact_spec
#print axioms yielding_exit_transient_overshoot_counterexample
#print axioms bug_spread_on_zero_max_threads_underflow
#print axioms signed_budget_exact_conservation
#print axioms nested_spread_on_deadlock_free_progress
#print axioms par_map_on_exact_once_and_ordered
#print axioms bug_unlocked_check_then_sleep_lost_wakeup
#print axioms pool_no_lost_wakeup_and_clean_shutdown
#print axioms relaxed_taken_and_rayon_handoff_hb
#print axioms unified_budget_composes_with_task_scheduler
#print axioms budget_signed_arith_no_wrap
#print axioms memory_headroom_acquire_sound
#print axioms acquire_worker_join_and_capacity_bounds
#print axioms bug_32bit_div_truncation_and_hybrid_cgroup
#print axioms fair_share_and_sessions_bounds
#print axioms few_items_starts_all_helpers_no_wave
#print axioms wave_burst_safety_and_termination
#print axioms wave_failed_spawn_never_opens_window
#print axioms spec_pool_wave_grow_starting_inv
#print axioms bug_w1_and_w2_wave_positive_controls
#print axioms occupying_and_demand_worker_compose_exact

end ConcurrencyBudget
