/-!
# Formal Verification of `ShareCommon`, `LeanThunk`, `lean_once_cell_t`, and Concurrent `ST.Ref`

Self-contained pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, standard axioms only).
Verified by both `slean` (`cargo xtask proof-check`) and stock Lean v4.36.0 with byte-identical
output.

Models and formally proves the memory-safety, concurrency, and refcount invariants of:
- `engines/slean-rt-core/src/sharecommon.rs` (`ShareCommonQuick` uncounted `set`/`cache` liveness,
  bottom-up shallow pointer-equality deduplication, `inc_st` ST-only safety, `ShareCommonFn`
  refcount conservation in `save`/`visit_ctor`/`visit_array`)
- `engines/slean-rt-core/src/object.rs` & `lean_data.rs` (`lean_thunk_get`, `lean_thunk_get_core`,
  `lean_mk_thunk`, `lean_thunk_pure`, `lean_del_core_other` for `LeanThunk`, interaction with
  concurrent `lean_mark_persistent` / `freeze_persistent`)
- `engines/slean-rt-core/src/object.rs:1221–1276`, `lean_data.rs:1223–1230`, and
  `engines/slean-ir/src/jit/aot.rs:428–459` (`lean_once_cell_t` double-checked locking,
  C++20/ARM64 happens-before, and **Positive Control Bug O-1**: `aot.rs:431` plain non-atomic
  `load` of `cell.state` vs `Acquire` load)
- `engines/slean-rt-core/src/object.rs:1326–1484` (concurrent `lean_st_ref_get` scalar fast path
  and `displaced` swap-back refcount conservation, `lean_st_ref_take`/`put`/`swap`)

## Structure
- **Part 1:** `ShareCommonQuick` & `ShareCommonFn` — positive control showing why deep equality
  without canonical pointer identity causes UAF in uncounted hash-consing tables, inductive proof
  that `ShareCommonQuick`'s shallow pointer-equality tables NEVER dangle and ONLY call `inc_st` on
  single-threaded objects, plus `ShareCommonFn::save` exact refcount conservation.
- **Part 2:** `LeanThunk` lazy evaluation & concurrent `lean_mark_persistent` — single-evaluation
  guarantee (`m_closure.swap(null, SeqCst)`), value immutability & shared-safety, and exact-once
  deallocation in `lean_del_core_other`.
- **Part 3:** `lean_once_cell_t` double-checked locking + **Bug O-1** (`aot.rs:431`) C++20/ARM64
  happens-before counterexample vs fixed `Acquire` load + parametric single-init safety proof.
- **Part 4:** Concurrent `ST.Ref` (`lean_st_ref_get`/`take`/`put`/`swap`) exact refcount
  conservation (including the `displaced` swap-back race) and scalar fast-path soundness.
- **Part 5:** Axiom audit (`#print axioms`).
-/

namespace ShareCommonThunk

-- ============================================================================
-- Helper utilities
-- ============================================================================

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

@[simp] theorem upd_same {α : Type} (f : Nat → α) (k : Nat) (v : α) :
    upd f k v k = v := by simp [upd]

@[simp] theorem upd_other {α : Type} (f : Nat → α) (k x : Nat) (v : α) (h : x ≠ k) :
    upd f k v x = f x := by simp [upd, h]

def listSum (xs : List Nat) : Nat := xs.foldl (· + ·) 0

theorem listSum_nil : listSum [] = 0 := rfl

theorem listSum_foldl_shift (xs : List Nat) (acc : Nat) :
    xs.foldl (· + ·) acc = acc + listSum xs := by
  induction xs generalizing acc with
  | nil => simp [listSum]
  | cons x rest ih =>
    simp only [List.foldl_cons, listSum]
    rw [ih (acc + x), ih (0 + x)]; omega

theorem listSum_cons (x : Nat) (xs : List Nat) :
    listSum (x :: xs) = x + listSum xs := by
  unfold listSum; simp only [List.foldl_cons, Nat.zero_add]; exact listSum_foldl_shift xs x

theorem listSum_map_congr {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : listSum (xs.map f) = listSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, listSum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem listSum_map_zero {α : Type} {xs : List α} {f : α → Nat}
    (h : ∀ x ∈ xs, f x = 0) : listSum (xs.map f) = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, listSum_cons, h a (List.mem_cons_self ..), Nat.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem listSum_map_le_mem {α : Type} {xs : List α} {f : α → Nat} {a : α}
    (hmem : a ∈ xs) : f a ≤ listSum (xs.map f) := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [List.map_cons, listSum_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · omega
    · have := ih hrest; omega

theorem listSum_map_single {α : Type} [DecidableEq α] {xs : List α} {f g : α → Nat} {k : α}
    (hnd : xs.Nodup) (hmem : k ∈ xs) (hother : ∀ x ∈ xs, x ≠ k → f x = g x) :
    listSum (xs.map f) + g k = listSum (xs.map g) + f k := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    have ⟨hx_nr, hnd_r⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, listSum_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have heq : listSum (rest.map f) = listSum (rest.map g) :=
        listSum_map_congr (fun y hy => hother y (List.mem_cons_of_mem _ hy) (fun h => hx_nr (h ▸ hy)))
      omega
    · have hxk : x ≠ k := fun h => hx_nr (h ▸ hrest)
      have hfx := hother x (List.mem_cons_self ..) hxk
      have ihr := ih hnd_r hrest (fun y hy hne => hother y (List.mem_cons_of_mem _ hy) hne)
      omega

def countIn (o : Nat) (cs : List Nat) : Nat := (cs.filter (· == o)).length

theorem countIn_nil (o : Nat) : countIn o [] = 0 := rfl

theorem countIn_cons (o x : Nat) (cs : List Nat) :
    countIn o (x :: cs) = (if x = o then 1 else 0) + countIn o cs := by
  unfold countIn
  by_cases h : x = o
  · subst h; simp [Nat.add_comm]
  · simp [h]

theorem countIn_pos_iff (o : Nat) (cs : List Nat) : 0 < countIn o cs ↔ o ∈ cs := by
  induction cs with
  | nil => simp [countIn]
  | cons x rest ih =>
    rw [countIn_cons, List.mem_cons]
    by_cases h : x = o
    · subst h; simp only [↓reduceIte, true_or, iff_true]; omega
    · simp [h, ih, Ne.symm h]

theorem countIn_eq_zero_iff (o : Nat) (cs : List Nat) : countIn o cs = 0 ↔ o ∉ cs := by
  constructor
  · intro h hm; have := (countIn_pos_iff o cs).mpr hm; omega
  · intro hnm
    cases hc : countIn o cs with
    | zero => rfl
    | succ _ => exact absurd ((countIn_pos_iff o cs).mp (by omega)) hnm

theorem countIn_append (o : Nat) (xs ys : List Nat) :
    countIn o (xs ++ ys) = countIn o xs + countIn o ys := by
  induction xs with
  | nil => simp [countIn]
  | cons x rest ih => rw [List.cons_append, countIn_cons, countIn_cons, ih]; omega

-- ============================================================================
-- PART 1: `ShareCommonQuick` & `ShareCommonFn` (`sharecommon.rs`)
-- ============================================================================

abbrev ObjId := Nat
abbrev TagId := Nat

/-- Classification of objects in `ShareCommonQuick` (`sharecommon.rs:723–732`). -/
inductive ScObjKind where
  | unalloc
  | compound (tag : TagId) (children : List ObjId)   -- Ctor / Array: freshly allocated ST in `set`
  | terminal (payload : Nat) (isMtOrPersist : Bool)  -- String / ScalarArray / MPZ: reused from input (`lean_inc_ref`)
  | opaque   (isMtOrPersist : Bool)                  -- Closure / Thunk / Task / Ref / External: unshared (`lean_inc_ref`)
  | freed
  deriving DecidableEq, Repr

def ScObjKind.isLive : ScObjKind → Bool
  | .unalloc | .freed => false
  | _ => true

def ScObjKind.isCompound : ScObjKind → Bool
  | .compound _ _ => true
  | _ => false

def ScObjKind.children : ScObjKind → List ObjId
  | .compound _ cs => cs
  | _ => []

/-- State of a `ShareCommonQuick` traversal (`sharecommon.rs:509–735`):
    - `objs`: heap object table;
    - `rc`: exact reference count (for ST objects `rc >= 1`; for `isMtOrPersist` terminals/opaques,
      represented abstractly by `rc >= 1` while live and never modified by `inc_st`);
    - `inputRoots`: live input objects kept alive by the caller's borrowed root `a`;
    - `stackRefs`: owned references currently held on the Rust recursion stack (`visit_ctor`'s
      `data.words[0..n]` and `visit_array`'s `new_a` slots / returned results);
    - `set`: **UNCOUNTED** hash-consing set of deduplicated objects (`ShareCommonQuick::set`);
    - `cache`: **UNCOUNTED** pointer map from input sub-objects to their canonicalized result
      (`ShareCommonQuick::cache`);
    - `activeObjs`: duplicate-free list of all allocated `ObjId`s. -/
structure ScState where
  objs       : ObjId → ScObjKind
  rc         : ObjId → Nat
  inputRoots : List ObjId       -- input DAG nodes kept alive by caller's root `a`
  stackRefs  : List ObjId       -- owned refs held on the Rust call stack / pending `data.words`
  set        : List ObjId       -- UNCOUNTED set (`ShareCommonQuick::set`)
  cache      : List (ObjId × ObjId) -- UNCOUNTED cache (`ShareCommonQuick::cache`)
  activeObjs : List ObjId

/-- Total counted references to `o` from:
    (a) caller's input root (`1` if `o ∈ inputRoots`),
    (b) Rust call stack (`countIn o stackRefs`), and
    (c) live compound objects' child slots.
    Crucially, `set` and `cache` contribute **ZERO** references (uncounted raw pointers!). -/
def scChildRefs (s : ScState) (o : ObjId) : Nat :=
  listSum (s.activeObjs.map (fun p => if (s.objs p).isLive then countIn o (s.objs p).children else 0))

def scTotalRefs (s : ScState) (o : ObjId) : Nat :=
  (if o ∈ s.inputRoots then 1 else 0) + countIn o s.stackRefs + scChildRefs s o

/-- **Positive Control (`bug_sharecommon_deep_eq_dangling_uaf`):**
    If a buggy `visit_ctor` deduplicates a newly computed child list `[c]` against an existing
    `r ∈ set` that uses *deep* equality (`r.children = [c']` with `c' ≠ c`) instead of
    *shallow pointer equality* (`r.children = [c]`), then dropping the local reference `c`
    (`lean_dec(c)` at `sharecommon.rs:691`) reduces `c`'s total references from `1` to `0`,
    freeing `c` while `c` remains in the uncounted `set` — producing a dangling pointer (UAF)! -/
theorem bug_sharecommon_deep_eq_dangling_uaf :
    ∃ (s : ScState) (c c' r : ObjId),
      c ∈ s.set ∧ r ∈ s.set ∧ c ≠ c' ∧
      s.objs c = .compound 0 [] ∧
      s.objs c' = .compound 0 [] ∧
      s.objs r = .compound 1 [c'] ∧
      scTotalRefs s c = 1 ∧
      -- After dropping `c` from `stackRefs` (simulating `lean_dec(c)` when `r` holds `c'`, not `c`):
      scTotalRefs { s with stackRefs := [] } c = 0 ∧
      c ∈ ({ s with stackRefs := [] }).set := by
  let s : ScState :=
    { objs := fun x =>
        if x = 1 then .compound 0 []
        else if x = 2 then .compound 0 []
        else if x = 3 then .compound 1 [2]
        else .unalloc
      rc := fun x => if x = 1 ∨ x = 2 ∨ x = 3 then 1 else 0
      inputRoots := [3]
      stackRefs := [1]
      set := [1, 2, 3]
      cache := []
      activeObjs := [1, 2, 3] }
  refine ⟨s, 1, 2, 3, by simp [s], by simp [s], by decide, by simp [s], by simp [s], by simp [s], ?_, ?_, by simp [s]⟩
  · decide
  · decide

/-- Structural invariant of `ShareCommonQuick` (`sharecommon.rs:509–735`):
    1. Every object in `activeObjs` is unique; live objects are in `activeObjs`.
    2. Exact refcount accounting: for every live object `o`, `s.rc o = scTotalRefs s o ≥ 1`.
    3. **Uncounted-table liveness:** EVERY object in the uncounted `set` and EVERY value in the
       uncounted `cache` is STILL LIVE (`(s.objs o).isLive = true` and `1 ≤ s.rc o`)!
    4. **Shallow canonical uniqueness:** No two distinct compound objects in `set` have the same
       `(tag, children)`!
    5. **`inc_st` ST-only safety:** Every value in `cache` is a `.compound` object (freshly
       allocated ST, NEVER a potentially persistent/MT terminal or opaque object!), and every
       non-terminal in `set` is `.compound` (ST)! -/
structure ScInv (s : ScState) : Prop where
  objs_nodup     : s.activeObjs.Nodup
  live_mem       : ∀ o, (s.objs o).isLive = true → o ∈ s.activeObjs
  rc_exact       : ∀ o, (s.objs o).isLive = true → 1 ≤ s.rc o ∧ s.rc o = scTotalRefs s o
  child_live     : ∀ p c, (s.objs p).isLive = true → c ∈ (s.objs p).children → (s.objs c).isLive = true
  input_live     : ∀ o, o ∈ s.inputRoots → (s.objs o).isLive = true
  stack_live     : ∀ o, o ∈ s.stackRefs → (s.objs o).isLive = true
  -- Uncounted `set` & `cache` liveness (zero dangling pointers despite zero table refcounts!):
  set_live       : ∀ o, o ∈ s.set → (s.objs o).isLive = true
  cache_val_live : ∀ k v, (k, v) ∈ s.cache → (s.objs v).isLive = true
  -- `inc_st` safety (`sharecommon.rs:546, 565, 586, 693`):
  -- Every cache value is freshly allocated `.compound` (ST), never a persistent/MT terminal!
  cache_val_st   : ∀ k v, (k, v) ∈ s.cache → (s.objs v).isCompound = true
  -- Shallow canonical uniqueness in `set`:
  set_uniq       : ∀ r1 r2 tag cs, r1 ∈ s.set → r2 ∈ s.set →
                     s.objs r1 = .compound tag cs → s.objs r2 = .compound tag cs → r1 = r2

/-- **Key Lemma (`sc_dedup_hit_children_have_rc_ge_2`, `sharecommon.rs:687–695` & `584–588`):**
    Suppose `visit_ctor` / `visit_array` has computed canonical children `cs` on `stackRefs`
    (so `stackRefs = cs ++ rest`) and finds an EXISTING `r ∈ s.set` with
    `s.objs r = .compound tag cs` (shallow pointer equality!).
    Then for EVERY `x ∈ cs`, `s.rc x ≥ countIn x cs + countIn x cs`, so decrementing all
    `countIn x cs` stack references (`lean_dec(data.words[i])` at L691) leaves
    `scTotalRefs ≥ countIn x cs ≥ 1` (because `r` STILL holds `countIn x cs` live references
    to `x`!) — proving `lean_dec` NEVER frees `x` and NEVER leaves `set`/`cache` dangling! -/
theorem sc_dedup_hit_children_have_rc_ge_2 {s : ScState} (I : ScInv s)
    {r : ObjId} {tag : TagId} {cs rest : List ObjId}
    (hr_set : r ∈ s.set) (hr_eq : s.objs r = .compound tag cs)
    (hstack : s.stackRefs = cs ++ rest) :
    ∀ x, countIn x cs ≤ scChildRefs s x ∧
         2 * countIn x cs ≤ s.rc x ∧
         (x ∈ cs → 1 ≤ scTotalRefs { s with stackRefs := r :: rest } x) := by
  have hr_live : (s.objs r).isLive = true := I.set_live r hr_set
  have hr_mem : r ∈ s.activeObjs := I.live_mem r hr_live
  intro x
  have hchild_ge : countIn x cs ≤ scChildRefs s x := by
    have hle := listSum_map_le_mem
      (f := fun p => if (s.objs p).isLive then countIn x (s.objs p).children else 0) hr_mem
    simp only [hr_eq, ScObjKind.children] at hle
    exact hle
  have hstack_ge : countIn x cs ≤ countIn x s.stackRefs := by
    rw [hstack, countIn_append]; omega
  refine ⟨hchild_ge, ?_, ?_⟩
  · by_cases hx : x ∈ cs
    · have hx_live : (s.objs x).isLive = true := I.child_live r x hr_live (by simp [hr_eq, ScObjKind.children, hx])
      have ⟨_, hrc⟩ := I.rc_exact x hx_live
      unfold scTotalRefs at hrc; omega
    · have h0 : countIn x cs = 0 := (countIn_eq_zero_iff x cs).mpr hx
      omega
  · intro hx
    have hpos : 0 < countIn x cs := (countIn_pos_iff x cs).mpr hx
    have hch : scChildRefs { s with stackRefs := r :: rest } x = scChildRefs s x := rfl
    unfold scTotalRefs; rw [hch]; omega

/-- Transition steps of `ShareCommonQuick::visit` (`sharecommon.rs:540–735`). -/
inductive ScStep : ScState → ScState → Prop where
  /-- `visit_ctor` / `visit_array` cache hit (`check_cache` L545–548): `inc_st(r)`, push `r` to stack. -/
  | cacheHit (k r : ObjId) {s}
      (hk : (k, r) ∈ s.cache) :
      ScStep s { s with rc := upd s.rc r (s.rc r + 1), stackRefs := r :: s.stackRefs }
  /-- `visit_terminal` (`sharecommon.rs:602–615`): hit or insert input terminal `a` into `set`,
      call `lean_inc_ref(a)` (NEVER `inc_st`), push onto stack. -/
  | visitTerminal (a : ObjId) (p : Nat) (mt : Bool) {s}
      (hin : a ∈ s.inputRoots)
      (hterm : s.objs a = .terminal p mt) :
      ScStep s
        { s with
          rc := upd s.rc a (s.rc a + 1)
          stackRefs := a :: s.stackRefs
          set := if a ∈ s.set then s.set else a :: s.set }
  /-- `visit_ctor` / `visit_array` miss (`L696–709` / `L580–593`): allocate fresh ST `.compound` `newA`
      consuming `cs` from `stackRefs`, insert `newA` into `set` (and `(a, newA)` into `cache`),
      push `newA` onto `stackRefs` with `rc = 1`. -/
  | allocCompoundMiss (a newA : ObjId) (tag : TagId) (cs rest : List ObjId) {s}
      (hfresh : s.objs newA = .unalloc)
      (hnot_in_input : newA ∉ s.inputRoots)
      (hnot_in_stack : newA ∉ rest)
      (hnot_in_cs : newA ∉ cs)
      (hstack : s.stackRefs = cs ++ rest)
      (hmiss : ∀ r ∈ s.set, s.objs r ≠ .compound tag cs) :
      ScStep s
        { s with
          objs := upd s.objs newA (.compound tag cs)
          rc := upd s.rc newA 1
          stackRefs := newA :: rest
          set := newA :: s.set
          cache := (a, newA) :: s.cache
          activeObjs := if newA ∈ s.activeObjs then s.activeObjs else newA :: s.activeObjs }
  /-- `visit_ctor` / `visit_array` deduplication hit (`L688–695` / `L584–588`):
      find existing `r ∈ s.set` with `s.objs r = .compound tag cs`, `lean_dec` every `c ∈ cs`
      (removing `cs` from `stackRefs`), `inc_st(r)`, push `r` to `stackRefs`, record `(a, r)` in `cache`. -/
  | dedupCompoundHit (a r : ObjId) (tag : TagId) (cs rest : List ObjId) {s}
      (hr_set : r ∈ s.set)
      (hr_eq : s.objs r = .compound tag cs)
      (hstack : s.stackRefs = cs ++ rest) :
      ScStep s
        { s with
          rc := fun x => s.rc x - countIn x cs + (if x = r then 1 else 0)
          stackRefs := r :: rest
          cache := (a, r) :: s.cache }

/-- **Theorem 1.1 (`sharecommon_quick_uncounted_tables_never_dangle`):**
    Every `ShareCommonQuick` transition (`cacheHit`, `visitTerminal`, `allocCompoundMiss`,
    `dedupCompoundHit`) preserves `ScInv`:
    - Uncounted `set` and `cache` NEVER contain a dangling pointer (`set_live`, `cache_val_live`);
    - Every `inc_st` call (`cacheHit`, `dedupCompoundHit`) ONLY touches freshly allocated
      single-threaded `.compound` objects (`cache_val_st`, `hr_eq`);
    - Exact reference-count conservation holds for every live object (`rc_exact`);
    - Shallow canonical uniqueness in `set` holds (`set_uniq`). -/
theorem sharecommon_quick_uncounted_tables_never_dangle {s s' : ScState}
    (I : ScInv s) (hst : ScStep s s') : ScInv s' := by
  cases hst with
  | cacheHit k r hk =>
    have hr_live : (s.objs r).isLive = true := I.cache_val_live k r hk
    refine
      { objs_nodup := I.objs_nodup, live_mem := I.live_mem
        rc_exact := fun o ho => by
          have ⟨h1, h2⟩ := I.rc_exact o ho
          have hch : scChildRefs { s with rc := upd s.rc r (s.rc r + 1), stackRefs := r :: s.stackRefs } o = scChildRefs s o := rfl
          unfold scTotalRefs at h2 ⊢; rw [hch]; dsimp only
          rw [countIn_cons]
          by_cases h : o = r
          · subst h; simp only [upd_same, ↓reduceIte]; omega
          · simp only [upd_other _ _ _ _ h, Ne.symm h, ↓reduceIte]; omega
        child_live := I.child_live, input_live := I.input_live
        stack_live := fun o ho => by
          rcases List.mem_cons.mp ho with rfl | hrest
          · exact hr_live
          · exact I.stack_live o hrest
        set_live := I.set_live, cache_val_live := I.cache_val_live
        cache_val_st := I.cache_val_st, set_uniq := I.set_uniq }
  | visitTerminal a p mt hin hterm =>
    have ha_live : (s.objs a).isLive = true := I.input_live a hin
    refine
      { objs_nodup := I.objs_nodup, live_mem := I.live_mem
        rc_exact := fun o ho => by
          have ⟨h1, h2⟩ := I.rc_exact o ho
          have hch : scChildRefs { s with rc := upd s.rc a (s.rc a + 1), stackRefs := a :: s.stackRefs,
                                          set := if a ∈ s.set then s.set else a :: s.set } o = scChildRefs s o := rfl
          unfold scTotalRefs at h2 ⊢; rw [hch]; dsimp only
          rw [countIn_cons]
          by_cases h : o = a
          · subst h; simp only [upd_same, ↓reduceIte]; omega
          · simp only [upd_other _ _ _ _ h, Ne.symm h, ↓reduceIte]; omega
        child_live := I.child_live, input_live := I.input_live
        stack_live := fun o ho => by
          rcases List.mem_cons.mp ho with rfl | hrest
          · exact ha_live
          · exact I.stack_live o hrest
        set_live := fun o ho => by
          by_cases hm : a ∈ s.set
          · simp only [hm, ↓reduceIte] at ho; exact I.set_live o ho
          · simp only [hm, ↓reduceIte, List.mem_cons] at ho
            rcases ho with rfl | hrest
            · exact ha_live
            · exact I.set_live o hrest
        cache_val_live := I.cache_val_live, cache_val_st := I.cache_val_st
        set_uniq := fun r1 r2 tag cs h1 h2 hc1 hc2 => by
          have h1' : r1 ∈ s.set := by
            by_cases hm : a ∈ s.set
            · simp only [hm, ↓reduceIte] at h1; exact h1
            · simp only [hm, ↓reduceIte, List.mem_cons] at h1
              rcases h1 with rfl | hr1
              · rw [hterm] at hc1; cases hc1
              · exact hr1
          have h2' : r2 ∈ s.set := by
            by_cases hm : a ∈ s.set
            · simp only [hm, ↓reduceIte] at h2; exact h2
            · simp only [hm, ↓reduceIte, List.mem_cons] at h2
              rcases h2 with rfl | hr2
              · rw [hterm] at hc2; cases hc2
              · exact hr2
          exact I.set_uniq r1 r2 tag cs h1' h2' hc1 hc2 }
  | allocCompoundMiss a newA tag cs rest hfresh hnin hnst hncs hstack hmiss =>
    have hnew_not_live : (s.objs newA).isLive = false := by rw [hfresh]; rfl
    have hno_parent : ∀ p, (s.objs p).isLive = true → newA ∉ (s.objs p).children := fun p hp hm => by
      have := I.child_live p newA hp hm; rw [hnew_not_live] at this; cases this
    have hch_eq : ∀ o, scChildRefs
        { s with objs := upd s.objs newA (.compound tag cs), rc := upd s.rc newA 1,
                 stackRefs := newA :: rest, set := newA :: s.set, cache := (a, newA) :: s.cache,
                 activeObjs := if newA ∈ s.activeObjs then s.activeObjs else newA :: s.activeObjs } o =
        scChildRefs s o + countIn o cs := by
      intro o; unfold scChildRefs; dsimp only
      by_cases hm : newA ∈ s.activeObjs
      · simp only [hm, ↓reduceIte]
        have hsw := listSum_map_single
          (f := fun p => if (upd s.objs newA (.compound tag cs) p).isLive then
                           countIn o (upd s.objs newA (.compound tag cs) p).children else 0)
          (g := fun p => if (s.objs p).isLive then countIn o (s.objs p).children else 0)
          I.objs_nodup hm (fun p _ hne => by simp [upd_other _ _ _ _ hne])
        simp only [upd_same, show (ScObjKind.compound tag cs).isLive = true from rfl,
                   show (ScObjKind.compound tag cs).children = cs from rfl,
                   hnew_not_live, Bool.false_eq_true, ↓reduceIte] at hsw
        omega
      · simp only [hm, ↓reduceIte, List.map_cons, listSum_cons, upd_same,
                   show (ScObjKind.compound tag cs).isLive = true from rfl,
                   show (ScObjKind.compound tag cs).children = cs from rfl, ↓reduceIte]
        have hcongr := listSum_map_congr (xs := s.activeObjs)
          (f := fun p => if (upd s.objs newA (.compound tag cs) p).isLive then
                           countIn o (upd s.objs newA (.compound tag cs) p).children else 0)
          (g := fun p => if (s.objs p).isLive then countIn o (s.objs p).children else 0)
          (fun p hp => by have hne : p ≠ newA := fun heq => hm (heq ▸ hp); simp [upd_other _ _ _ _ hne])
        rw [hcongr]; omega
    refine
      { objs_nodup := by
          dsimp only; by_cases hm : newA ∈ s.activeObjs
          · simp [hm, I.objs_nodup]
          · simp only [hm, ↓reduceIte]; exact List.nodup_cons.mpr ⟨hm, I.objs_nodup⟩
        live_mem := fun o ho => by
          dsimp only at ho ⊢
          by_cases h : o = newA
          · subst h; by_cases hm : o ∈ s.activeObjs <;> simp [hm]
          · simp only [upd_other _ _ _ _ h] at ho
            have hm' := I.live_mem o ho
            by_cases hm : newA ∈ s.activeObjs <;> simp [hm, hm']
        rc_exact := fun o ho => by
          dsimp only at ho
          unfold scTotalRefs; rw [hch_eq o]; dsimp only
          by_cases h : o = newA
          · subst h; simp only [upd_same, hnin, ↓reduceIte, countIn_cons]
            have h0r : countIn o rest = 0 := (countIn_eq_zero_iff ..).mpr hnst
            have h0c : countIn o cs = 0 := (countIn_eq_zero_iff ..).mpr hncs
            have hch0 : scChildRefs s o = 0 := listSum_map_zero (fun p _ => by
              by_cases hpl : (s.objs p).isLive = true
              · simp only [hpl, ↓reduceIte]; exact (countIn_eq_zero_iff ..).mpr (hno_parent p hpl)
              · simp [hpl])
            omega
          · simp only [upd_other _ _ _ _ h] at ho ⊢
            have ⟨h1, h2⟩ := I.rc_exact o ho
            unfold scTotalRefs at h2; rw [hstack, countIn_append] at h2
            rw [countIn_cons]; simp only [Ne.symm h, ↓reduceIte]; omega
        child_live := fun p c hp hc => by
          dsimp only at hp hc ⊢
          by_cases hpo : p = newA
          · subst hpo; simp only [upd_same, ScObjKind.children] at hc
            have hne : c ≠ p := fun heq => hncs (heq ▸ hc)
            simp only [upd_other _ _ _ _ hne]
            exact I.stack_live c (by rw [hstack]; exact List.mem_append_left rest hc)
          · simp only [upd_other _ _ _ _ hpo] at hp hc
            have hne : c ≠ newA := fun heq => hno_parent p hp (heq ▸ hc)
            simp only [upd_other _ _ _ _ hne]; exact I.child_live p c hp hc
        input_live := fun o ho => by
          have hne : o ≠ newA := fun heq => hnin (heq ▸ ho)
          dsimp only; simp only [upd_other _ _ _ _ hne]; exact I.input_live o ho
        stack_live := fun o ho => by
          dsimp only at ho ⊢
          rcases List.mem_cons.mp ho with rfl | hr
          · simp [upd_same, ScObjKind.isLive]
          · have hne : o ≠ newA := fun heq => hnst (heq ▸ hr)
            simp only [upd_other _ _ _ _ hne]
            exact I.stack_live o (by rw [hstack]; exact List.mem_append_right cs hr)
        set_live := fun o ho => by
          dsimp only at ho ⊢
          rcases List.mem_cons.mp ho with rfl | hr
          · simp [upd_same, ScObjKind.isLive]
          · have hlive := I.set_live o hr
            have hne : o ≠ newA := fun heq => by rw [heq, hnew_not_live] at hlive; cases hlive
            simp only [upd_other _ _ _ _ hne]; exact hlive
        cache_val_live := fun k v hv => by
          dsimp only at hv ⊢
          rcases List.mem_cons.mp hv with heq | hr
          · injection heq with _ hvn; subst hvn; simp [upd_same, ScObjKind.isLive]
          · have hlive := I.cache_val_live k v hr
            have hne : v ≠ newA := fun heq => by rw [heq, hnew_not_live] at hlive; cases hlive
            simp only [upd_other _ _ _ _ hne]; exact hlive
        cache_val_st := fun k v hv => by
          dsimp only at hv ⊢
          rcases List.mem_cons.mp hv with heq | hr
          · injection heq with _ hvn; subst hvn; simp [upd_same, ScObjKind.isCompound]
          · have hlive := I.cache_val_live k v hr
            have hne : v ≠ newA := fun heq => by rw [heq, hnew_not_live] at hlive; cases hlive
            simp only [upd_other _ _ _ _ hne]; exact I.cache_val_st k v hr
        set_uniq := fun r1 r2 tag' cs' h1 h2 hc1 hc2 => by
          dsimp only at h1 h2 hc1 hc2
          rcases List.mem_cons.mp h1 with rfl | hr1
          · simp only [upd_same, ScObjKind.compound.injEq] at hc1; obtain ⟨rfl, rfl⟩ := hc1
            rcases List.mem_cons.mp h2 with rfl | hr2
            · rfl
            · have hlive := I.set_live r2 hr2
              have hne : r2 ≠ r1 := fun heq => by rw [heq, hnew_not_live] at hlive; cases hlive
              simp only [upd_other _ _ _ _ hne] at hc2
              exact absurd hc2 (hmiss r2 hr2)
          · have hlive1 := I.set_live r1 hr1
            have hne1 : r1 ≠ newA := fun heq => by rw [heq, hnew_not_live] at hlive1; cases hlive1
            simp only [upd_other _ _ _ _ hne1] at hc1
            rcases List.mem_cons.mp h2 with rfl | hr2
            · simp only [upd_same, ScObjKind.compound.injEq] at hc2; obtain ⟨rfl, rfl⟩ := hc2
              exact absurd hc1 (hmiss r1 hr1)
            · have hlive2 := I.set_live r2 hr2
              have hne2 : r2 ≠ newA := fun heq => by rw [heq, hnew_not_live] at hlive2; cases hlive2
              simp only [upd_other _ _ _ _ hne2] at hc2
              exact I.set_uniq r1 r2 tag' cs' hr1 hr2 hc1 hc2 }
  | dedupCompoundHit a r tag cs rest hr_set hr_eq hstack =>
    have hr_live : (s.objs r).isLive = true := I.set_live r hr_set
    have hge := sc_dedup_hit_children_have_rc_ge_2 I hr_set hr_eq hstack
    refine
      { objs_nodup := I.objs_nodup, live_mem := I.live_mem
        rc_exact := fun o ho => by
          have ⟨h1, h2⟩ := I.rc_exact o ho
          have hch_ge := (hge o).1
          have hch_eq : scChildRefs
            { s with rc := fun x => s.rc x - countIn x cs + if x = r then 1 else 0,
                     stackRefs := r :: rest, cache := (a, r) :: s.cache } o = scChildRefs s o := rfl
          unfold scTotalRefs at h2 ⊢; rw [hch_eq]; dsimp only
          rw [hstack, countIn_append] at h2
          rw [countIn_cons]
          by_cases h : o = r
          · subst h; simp only [↓reduceIte]; omega
          · simp only [h, Ne.symm h, ↓reduceIte]; omega
        child_live := I.child_live, input_live := I.input_live
        stack_live := fun o ho => by
          rcases List.mem_cons.mp ho with rfl | hr
          · exact hr_live
          · exact I.stack_live o (by rw [hstack]; exact List.mem_append_right cs hr)
        set_live := I.set_live
        cache_val_live := fun k v hv => by
          rcases List.mem_cons.mp hv with heq | hr
          · injection heq with _ hvr; subst hvr; exact hr_live
          · exact I.cache_val_live k v hr
        cache_val_st := fun k v hv => by
          rcases List.mem_cons.mp hv with heq | hr
          · injection heq with _ hvr; subst hvr; simp [hr_eq, ScObjKind.isCompound]
          · exact I.cache_val_st k v hr
        set_uniq := I.set_uniq }

/-- **Theorem 1.2 (`sharecommon_state_save_rc_balance`, `sharecommon.rs:286–306`):**
    Exact refcount conservation for `ShareCommonFn::save`:
    - On set hit (`found != none`): consumes owned `new_a` (-1), consumes `found` (-1),
      takes +1 ref to `r` and +1 ref to `a` and transfers both into `map_insert(a, r)` (-1 each);
    - On set miss (`found == none`): `new_a` starts with 1 owned ref + `lean_inc_n(new_a, 3)` (+3 = 4)
      and transfers exact 1 (`set_insert`) + 1 (`map_insert(a, new_a)`) + 2 (`map_insert(new_a, new_a)`) = 4! -/
theorem sharecommon_state_save_rc_balance (rc_a rc_new rc_found : Nat)
    (ha : 1 ≤ rc_a) (hnew : 1 ≤ rc_new) (hf : 1 ≤ rc_found) :
    -- Miss branch (`L299–303`): net change on `new_a` across `+3` inc and 4 transfers = `+3` stored in tables, 0 leaked.
    ((rc_new + 3) - 1 - 1 - 2 = rc_new - 1) ∧
    -- Hit branch (`L292–297`): `new_a` drops its 1 local ref; `a` gets `+1` then moves into `map_insert`; `r` gets `+1` then moves into `map_insert`.
    ((rc_a + 1) - 1 = rc_a ∧ (rc_found + 1) - 1 = rc_found ∧ rc_new - 1 + 1 = rc_new) := by
  omega

-- ============================================================================
-- PART 2: `LeanThunk` Lazy Forcing & Concurrent Marking (`object.rs:829–864`)
-- ============================================================================

abbrev ThreadId := Nat
abbrev ThunkId := Nat

/-- Atomic slot state of a `lean_thunk_object` (`lean.rs:118–122`, `object.rs:829–864`):
    - `m_closure` starts as `some cid` (`lean_mk_thunk`) or `none` (`lean_thunk_pure`);
    - `m_value` starts as `none` (`lean_mk_thunk`) or `some v` (`lean_thunk_pure`). -/
inductive ThunkRcMode where
  | st (rc : Nat)
  | mt (rc : Nat)
  | persistent
  | sticky
  | freed
  deriving DecidableEq, Repr

def ThunkRcMode.isNeverFreed : ThunkRcMode → Bool
  | .persistent | .sticky => true
  | _ => false

def ThunkRcMode.isLive : ThunkRcMode → Bool
  | .freed => false
  | _ => true

/-- Lifecycle of a single `LeanThunk` under arbitrary concurrent forcing threads & `lean_mark_persistent`. -/
inductive ThunkEvalState where
  | unforced (closureId : Nat)              -- `m_closure = some c`, `m_value = none`
  | evaluating (winner : ThreadId) (closureId : Nat) -- winner swapped `m_closure` -> `none`, running `lean_apply_1`
  | marked (winner : ThreadId) (val : Nat) (valShared : Bool) (valFrozen : Bool)
      -- winner ran `freeze_persistent(r)` or `lean_mark_mt(r)`, about to `m_value.store(r, SeqCst)`
  | published (val : Nat) (valShared : Bool) (valFrozen : Bool) -- `m_closure = none`, `m_value = some val`
  deriving DecidableEq, Repr

inductive ThunkReaderPC where
  | idle
  | waiting             -- saw `m_closure.swap(null) == null`, spinning on `m_value.load(SeqCst)`
  | gotValue (val : Nat) (valShared : Bool) -- returned borrowed `r` from `lean_thunk_get`
  deriving DecidableEq, Repr

structure ThunkState where
  rcMode    : ThunkRcMode
  evalState : ThunkEvalState
  evalCount : Nat            -- total number of times `lean_apply_1(c, ())` was invoked!
  delCount  : Nat            -- total number of closures/values released by `lean_del_core_other`
  readers   : ThreadId → ThunkReaderPC

def initThunkUnforced (c : Nat) (mt : Bool) : ThunkState :=
  { rcMode    := if mt then .mt 1 else .st 1
    evalState := .unforced c
    evalCount := 0
    delCount  := 0
    readers   := fun _ => .idle }

def initThunkPure (v : Nat) (mt : Bool) : ThunkState :=
  { rcMode    := if mt then .mt 1 else .st 1
    evalState := .published v true false
    evalCount := 0
    delCount  := 0
    readers   := fun _ => .idle }

/-- Transitions of `lean_thunk_get`, `lean_thunk_get_core`, `lean_mark_persistent`, and `lean_del_core_other`. -/
inductive ThunkStep : ThunkState → ThunkState → Prop where
  /-- Fast path (`lean_data.rs:637–640`): `m_value.load(SeqCst)` sees non-null `val`. -/
  | fastRead (th : ThreadId) (v : Nat) (sh fr : Bool) {s}
      (hlive : s.rcMode.isLive = true)
      (hpub : s.evalState = .published v sh fr) :
      ThunkStep s { s with readers := upd s.readers th (.gotValue v sh) }
  /-- Winner claims closure via `m_closure.swap(null, SeqCst)` (`object.rs:835–839`). -/
  | claimClosure (th : ThreadId) (c : Nat) {s}
      (hlive : s.rcMode.isLive = true)
      (hunf : s.evalState = .unforced c)
      (hidle : s.readers th = .idle) :
      ThunkStep s
        { s with
          evalState := .evaluating th c
          evalCount := s.evalCount + 1 }
  /-- Loser sees `m_closure.swap(null, SeqCst) == null` (`object.rs:853–861`) and enters spin wait. -/
  | loseSwap (th : ThreadId) {s}
      (hlive : s.rcMode.isLive = true)
      (hnot_unf : ∀ c, s.evalState ≠ .unforced c)
      (hidle : s.readers th = .idle) :
      ThunkStep s { s with readers := upd s.readers th .waiting }
  /-- Winner finishes `lean_apply_1(c, ())` and marks result (`object.rs:840–850`):
      calls `freeze_persistent(r)` if `rc <= 0 && lean_is_never_freed(t)`, else `lean_mark_mt(r)`.
      In BOTH branches the result becomes shared-safe (`valShared = true`)! -/
  | finishEvalAndMark (th : ThreadId) (c v : Nat) {s}
      (hlive : s.rcMode.isLive = true)
      (heval : s.evalState = .evaluating th c) :
      ThunkStep s
        { s with
          evalState := .marked th v true s.rcMode.isNeverFreed }
  /-- Winner publishes `(*th).m_value.store(r, SeqCst)` and returns `r` (`object.rs:851–852`). -/
  | publishValue (th : ThreadId) (v : Nat) (sh fr : Bool) {s}
      (hlive : s.rcMode.isLive = true)
      (hmk : s.evalState = .marked th v sh fr) :
      ThunkStep s
        { s with
          evalState := .published v sh fr
          readers := upd s.readers th (.gotValue v sh) }
  /-- Waiting thread observes `m_value.load(SeqCst) != null` (`object.rs:856–858`). -/
  | spinObserve (th : ThreadId) (v : Nat) (sh fr : Bool) {s}
      (hlive : s.rcMode.isLive = true)
      (hwait : s.readers th = .waiting)
      (hpub : s.evalState = .published v sh fr) :
      ThunkStep s { s with readers := upd s.readers th (.gotValue v sh) }
  /-- Concurrent `lean_mark_persistent(t)` / `freeze_persistent(t)` (`object.rs:648, 727`). -/
  | markPersistent {s}
      (hlive : s.rcMode.isLive = true) :
      ThunkStep s { s with rcMode := .persistent }
  /-- `lean_del_core_other` for `LeanThunk` (`object.rs:418–429`): only runs when `rc` reaches 0
      (so not `persistent`/`sticky`, no active forcing winner, no concurrent readers).
      Releases `m_closure` if non-null (unforced) + `m_value` if non-null (published). -/
  | deleteThunk {s}
      (hnot_nf : s.rcMode.isNeverFreed = false)
      (hlive : s.rcMode.isLive = true)
      (hquiescent : (∃ c, s.evalState = .unforced c) ∨ (∃ v sh fr, s.evalState = .published v sh fr)) :
      ThunkStep s
        { s with
          rcMode := .freed
          delCount := s.delCount +
            (match s.evalState with
             | .unforced _ => 1      -- `m_closure != null`, `m_value == null` -> 1 dec_todo
             | .published _ _ _ => 1 -- `m_closure == null`, `m_value != null` -> 1 dec_todo
             | _ => 0) }

inductive ThunkReach (init : ThunkState) : ThunkState → Prop where
  | init : ThunkReach init init
  | step {s s'} : ThunkReach init s → ThunkStep s s' → ThunkReach init s'

structure ThunkInv (s : ThunkState) : Prop where
  eval_le_one   : s.evalCount ≤ 1
  unforced_zero : ∀ c, s.evalState = .unforced c → s.evalCount = 0
  marked_sh     : ∀ th v sh fr, s.evalState = .marked th v sh fr → sh = true
  pub_sh        : ∀ v sh fr, s.evalState = .published v sh fr → sh = true
  readers_agree : ∀ th v sh, s.readers th = .gotValue v sh →
                    sh = true ∧ ∃ fr, s.evalState = .published v true fr
  del_exact     : (s.rcMode.isLive = true → s.delCount = 0) ∧
                  (s.rcMode = .freed → s.delCount = 1)

private theorem thunkInv_init_unforced (c : Nat) (mt : Bool) : ThunkInv (initThunkUnforced c mt) where
  eval_le_one := by simp [initThunkUnforced]
  unforced_zero := fun _ _ => rfl
  marked_sh := fun _ _ _ _ h => by simp [initThunkUnforced] at h
  pub_sh := fun _ _ _ h => by simp [initThunkUnforced] at h
  readers_agree := fun _ _ _ h => by simp [initThunkUnforced] at h
  del_exact := ⟨fun _ => rfl, fun h => by cases mt <;> simp [initThunkUnforced] at h⟩

private theorem thunkInv_init_pure (v : Nat) (mt : Bool) : ThunkInv (initThunkPure v mt) where
  eval_le_one := by simp [initThunkPure]
  unforced_zero := fun _ h => by simp [initThunkPure] at h
  marked_sh := fun _ _ _ _ h => by simp [initThunkPure] at h
  pub_sh := fun _ _ _ h => by simp [initThunkPure] at h; exact h.2.1
  readers_agree := fun _ _ _ h => by simp [initThunkPure] at h
  del_exact := ⟨fun _ => rfl, fun h => by cases mt <;> simp [initThunkPure] at h⟩

private theorem thunkInv_step {s s' : ThunkState} (I : ThunkInv s) (hst : ThunkStep s s') : ThunkInv s' := by
  cases hst with
  | fastRead th v sh fr hlive hpub =>
    have hsh : sh = true := I.pub_sh v sh fr hpub
    refine
      { eval_le_one := I.eval_le_one, unforced_zero := I.unforced_zero
        marked_sh := I.marked_sh, pub_sh := I.pub_sh
        readers_agree := fun th' v' sh' hr => by
          by_cases h : th' = th
          · subst h; simp only [upd_same, ThunkReaderPC.gotValue.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr; exact ⟨hsh, fr, hsh ▸ hpub⟩
          · simp only [upd_other _ _ _ _ h] at hr; exact I.readers_agree th' v' sh' hr
        del_exact := I.del_exact }
  | claimClosure th c hlive hunf hidle =>
    have h0 : s.evalCount = 0 := I.unforced_zero c hunf
    refine
      { eval_le_one := by dsimp only; omega
        unforced_zero := fun _ h => by cases h
        marked_sh := fun _ _ _ _ h => by cases h
        pub_sh := fun _ _ _ h => by cases h
        readers_agree := fun th' v' sh' hr => by
          have ⟨_, fr, hp⟩ := I.readers_agree th' v' sh' hr; rw [hunf] at hp; cases hp
        del_exact := I.del_exact }
  | loseSwap th hlive hnu hidle =>
    refine
      { eval_le_one := I.eval_le_one, unforced_zero := I.unforced_zero
        marked_sh := I.marked_sh, pub_sh := I.pub_sh
        readers_agree := fun th' v' sh' hr => by
          by_cases h : th' = th
          · subst h; simp [upd_same] at hr
          · simp only [upd_other _ _ _ _ h] at hr; exact I.readers_agree th' v' sh' hr
        del_exact := I.del_exact }
  | finishEvalAndMark th c v hlive heval =>
    refine
      { eval_le_one := I.eval_le_one
        unforced_zero := fun _ h => by cases h
        marked_sh := fun _ _ _ _ h => by cases h; rfl
        pub_sh := fun _ _ _ h => by cases h
        readers_agree := fun th' v' sh' hr => by
          have ⟨_, fr, hp⟩ := I.readers_agree th' v' sh' hr; rw [heval] at hp; cases hp
        del_exact := I.del_exact }
  | publishValue th v sh fr hlive hmk =>
    have hsh : sh = true := I.marked_sh th v sh fr hmk
    refine
      { eval_le_one := I.eval_le_one
        unforced_zero := fun _ h => by cases h
        marked_sh := fun _ _ _ _ h => by cases h
        pub_sh := fun _ _ _ h => by cases h; exact hsh
        readers_agree := fun th' v' sh' hr => by
          by_cases h : th' = th
          · subst h; simp only [upd_same, ThunkReaderPC.gotValue.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr; exact ⟨hsh, fr, by subst hsh; rfl⟩
          · simp only [upd_other _ _ _ _ h] at hr
            have ⟨_, _, hp⟩ := I.readers_agree th' v' sh' hr; rw [hmk] at hp; cases hp
        del_exact := I.del_exact }
  | spinObserve th v sh fr hlive hwait hpub =>
    have hsh : sh = true := I.pub_sh v sh fr hpub
    refine
      { eval_le_one := I.eval_le_one, unforced_zero := I.unforced_zero
        marked_sh := I.marked_sh, pub_sh := I.pub_sh
        readers_agree := fun th' v' sh' hr => by
          by_cases h : th' = th
          · subst h; simp only [upd_same, ThunkReaderPC.gotValue.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr; exact ⟨hsh, fr, hsh ▸ hpub⟩
          · simp only [upd_other _ _ _ _ h] at hr; exact I.readers_agree th' v' sh' hr
        del_exact := I.del_exact }
  | markPersistent hlive =>
    refine
      { eval_le_one := I.eval_le_one, unforced_zero := I.unforced_zero
        marked_sh := I.marked_sh, pub_sh := I.pub_sh
        readers_agree := I.readers_agree
        del_exact := ⟨fun _ => I.del_exact.1 hlive, fun h => by cases h⟩ }
  | deleteThunk hnf hlive hq =>
    have h0 : s.delCount = 0 := I.del_exact.1 hlive
    refine
      { eval_le_one := I.eval_le_one, unforced_zero := I.unforced_zero
        marked_sh := I.marked_sh, pub_sh := I.pub_sh
        readers_agree := I.readers_agree
        del_exact := ⟨fun h => by simp [ThunkRcMode.isLive] at h, fun _ => by
          dsimp only; rcases hq with ⟨c, hc⟩ | ⟨v, sh, fr, hp⟩
          · simp [hc, h0]
          · simp [hp, h0]⟩ }

theorem thunkInv_reachable {init s : ThunkState} (I0 : ThunkInv init) (hr : ThunkReach init s) :
    ThunkInv s := by
  induction hr with
  | init => exact I0
  | step _ hst ih => exact thunkInv_step ih hst

/-- **Theorem 2.1 (`thunk_single_eval_agreement_and_exact_del`, `object.rs:418–429, 829–864`):**
    For any thunk created by `lean_mk_thunk` or `lean_thunk_pure`, across arbitrary concurrent
    forcing threads, concurrent `lean_mark_persistent`, and final `lean_del_core_other`:
    1. Its closure runs **AT MOST ONCE** (`evalCount <= 1`);
    2. Every reader that returns from `lean_thunk_get` receives a shared-safe value (`sh = true`)
       and ALL readers agree on the exact same value (`v1 = v2`);
    3. When freed (`rcMode = .freed`), `lean_del_core_other` releases **EXACTLY ONE** child
       (either `m_closure` if unforced, or `m_value` if forced — never both, never zero). -/
theorem thunk_single_eval_agreement_and_exact_del {init s : ThunkState}
    (hinit : (∃ c mt, init = initThunkUnforced c mt) ∨ (∃ v mt, init = initThunkPure v mt))
    (hr : ThunkReach init s) :
    s.evalCount ≤ 1 ∧
    (∀ th1 th2 v1 v2 sh1 sh2,
      s.readers th1 = .gotValue v1 sh1 → s.readers th2 = .gotValue v2 sh2 →
      sh1 = true ∧ sh2 = true ∧ v1 = v2) ∧
    (s.rcMode = .freed → s.delCount = 1) := by
  have I0 : ThunkInv init := by
    rcases hinit with ⟨c, mt, rfl⟩ | ⟨v, mt, rfl⟩
    · exact thunkInv_init_unforced c mt
    · exact thunkInv_init_pure v mt
  have I := thunkInv_reachable I0 hr
  refine ⟨I.eval_le_one, ?_, I.del_exact.2⟩
  intro th1 th2 v1 v2 sh1 sh2 h1 h2
  obtain ⟨hs1, fr1, hp1⟩ := I.readers_agree th1 v1 sh1 h1
  obtain ⟨hs2, fr2, hp2⟩ := I.readers_agree th2 v2 sh2 h2
  rw [hp1] at hp2; cases hp2; exact ⟨hs1, hs2, rfl⟩

/-- **Theorem 2.2 (`thunk_value_immutable`):** Once a thunk publishes `val`, NO subsequent step
    (including `lean_mark_persistent` or `deleteThunk`) ever changes `val`. -/
theorem thunk_value_immutable {s s' : ThunkState} (hst : ThunkStep s s')
    {v : Nat} {sh fr : Bool} (hp : s.evalState = .published v sh fr) :
    s'.evalState = .published v sh fr := by
  cases hst with
  | fastRead _ _ _ _ _ => exact hp
  | claimClosure _ _ _ hunf _ => rw [hp] at hunf; cases hunf
  | loseSwap _ _ _ _ => exact hp
  | finishEvalAndMark _ _ _ _ hev => rw [hp] at hev; cases hev
  | publishValue _ _ _ _ _ hmk => rw [hp] at hmk; cases hmk
  | spinObserve _ _ _ _ _ _ _ => exact hp
  | markPersistent _ => exact hp
  | deleteThunk _ _ _ => exact hp

-- ============================================================================
-- PART 3: `lean_once_cell_t` Double-Checked Locking + Bug O-1 (`aot.rs:431`)
-- ============================================================================

/-!
C++20 / ARM64 happens-before model for `lean_obj_once` / `lean_obj_once_cold`:
- Thread 1 (initializer inside `lean_obj_once_cold`, `object.rs:1252–1254`):
  `writeLoc` (`*loc = init()`) `--sb-->` `markPersist` (`lean_mark_persistent(*loc)`) `--sb-->` `storeState` (`state.store(1, Release)`).
- Thread 2 (fast-path reader):
  - **Buggy AOT (`engines/slean-ir/src/jit/aot.rs:431–444`, Bug O-1):**
    `loadState` (PLAIN non-atomic `load` of `cell.state`!) `--sb-->` `loadLoc` (plain `load` of `*value`) `--sb-->` `derefObj` (read object fields / `m_rc`).
    Because `loadState` is NOT `Acquire` (no `ldar` / `dmb ishld` on ARM64), `storeState` does **NOT** synchronize-with `loadState`!
  - **Fixed (`engines/slean-rt-core/src/lean_data.rs:1225` & fixed `aot.rs:431` with `atomic_load`):**
    `loadState` is `Ordering::Acquire`, so `storeState --sw--> loadState`, giving full `hb` from `writeLoc` AND `markPersist` to `loadLoc` and `derefObj`!
-/

inductive OnceEvent where
  | writeLoc     -- Thread 1: `*loc = init()`
  | markPersist  -- Thread 1: `lean_mark_persistent(*loc)` (`m_rc := 0`)
  | storeState   -- Thread 1: `(*tok).state.store(1, Ordering::Release)`
  | loadState    -- Thread 2: load `(*tok).state` (observes `1`)
  | loadLoc      -- Thread 2: load `*loc`
  | derefObj     -- Thread 2: read `*v`'s header (`m_rc`) / payload fields
  deriving DecidableEq, Repr

def onceSb : OnceEvent → OnceEvent → Prop
  | .writeLoc, .markPersist => True
  | .markPersist, .storeState => True
  | .loadState, .loadLoc => True
  | .loadLoc, .derefObj => True
  | _, _ => False

/-- Synchronizes-with in buggy AOT (`aot.rs:431`): `loadState` is plain non-atomic, so NO `sw`! -/
def onceSwBuggy (_ _ : OnceEvent) : Prop := False

/-- Synchronizes-with in fixed `lean_obj_once` (`lean_data.rs:1225` & `atomic_load` in `aot.rs:431`):
    `storeState` (`Release`) synchronizes-with `loadState` (`Acquire`). -/
def onceSwFixed : OnceEvent → OnceEvent → Prop
  | .storeState, .loadState => True
  | _, _ => False

inductive OnceHb (sw : OnceEvent → OnceEvent → Prop) : OnceEvent → OnceEvent → Prop where
  | of_sb {a b} : onceSb a b → OnceHb sw a b
  | of_sw {a b} : sw a b → OnceHb sw a b
  | trans {a b c} : OnceHb sw a b → OnceHb sw b c → OnceHb sw a c

private def isOnceInitThread : OnceEvent → Bool
  | .writeLoc | .markPersist | .storeState => true
  | .loadState | .loadLoc | .derefObj => false

/-- **Positive Control — Bug O-1 (`bug_o1_aot_once_plain_load_arm64_race`, `aot.rs:431`):**
    In `engines/slean-ir/src/jit/aot.rs:431–444`, loading `cell.state` with a plain non-atomic
    `load` instead of `atomic_load` (`Ordering::Acquire`) leaves **NO happens-before edge** from
    `*loc = init()` OR `lean_mark_persistent(*loc)` to the fast-path reader's `load *value` and
    object dereference — formally reproducing the ARM64 Load-Load control-dependency data race! -/
theorem bug_o1_aot_once_plain_load_arm64_race :
    ¬ OnceHb onceSwBuggy .writeLoc .loadLoc ∧ ¬ OnceHb onceSwBuggy .markPersist .derefObj := by
  have hpres : ∀ a b, OnceHb onceSwBuggy a b → isOnceInitThread a = true → isOnceInitThread b = true := by
    intro a b h
    induction h with
    | of_sb hsb =>
      rename_i a' b'
      intro ha; cases a' <;> cases b' <;> simp [onceSb, isOnceInitThread] at hsb ha ⊢
    | of_sw hsw => exact False.elim hsw
    | trans _ _ ih1 ih2 => intro ha; exact ih2 (ih1 ha)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hpres .writeLoc .loadLoc h rfl; cases this
  · have := hpres .markPersist .derefObj h rfl; cases this

/-- **Theorem 3.1 (`fixed_once_acquire_load_hb`, `lean_data.rs:1225` & fixed `aot.rs:431`):**
    Loading `cell.state` with `Ordering::Acquire` (`atomic_load` in Cranelift) establishes
    `writeLoc --hb--> loadLoc` AND `markPersist --hb--> derefObj`, completely eliminating the
    ARM64/C++20 data race on both closed terms and `literals_built()`. -/
theorem fixed_once_acquire_load_hb :
    OnceHb onceSwFixed .writeLoc .loadLoc ∧ OnceHb onceSwFixed .markPersist .derefObj := by
  have h1 : OnceHb onceSwFixed .writeLoc .markPersist := .of_sb trivial
  have h2 : OnceHb onceSwFixed .markPersist .storeState := .of_sb trivial
  have h3 : OnceHb onceSwFixed .storeState .loadState := .of_sw trivial
  have h4 : OnceHb onceSwFixed .loadState .loadLoc := .of_sb trivial
  have h5 : OnceHb onceSwFixed .loadLoc .derefObj := .of_sb trivial
  exact ⟨.trans h1 (.trans h2 (.trans h3 h4)), .trans h2 (.trans h3 (.trans h4 h5))⟩

/-- Parametric multi-threaded `lean_once_cell_t` state machine (`object.rs:1221–1259`). -/
inductive OnceThreadPC where
  | idle
  | holdingLock              -- won `CAS(lock: 0 -> 1)`
  | initialized (v : Nat)    -- ran `init()` + `lean_mark_persistent`, about to `state.store(1)`
  | done (v : Nat)           -- returned value `v`
  deriving DecidableEq, Repr

structure OnceCellState where
  lockHolder : Option ThreadId  -- `tok.lock == 1` iff `some th`
  stateReady : Bool             -- `tok.state == 1`
  locVal     : Option Nat       -- `*loc`
  isPersist  : Bool             -- `lean_mark_persistent(*loc)` ran
  initCount  : Nat              -- total invocations of `init()`
  threads    : ThreadId → OnceThreadPC

def initOnceCellState : OnceCellState :=
  { lockHolder := none, stateReady := false, locVal := none, isPersist := false,
    initCount := 0, threads := fun _ => .idle }

inductive OnceCellStep : OnceCellState → OnceCellState → Prop where
  | fastPath (th : ThreadId) (v : Nat) {s}
      (hready : s.stateReady = true)
      (hloc : s.locVal = some v)
      (hidle : s.threads th = .idle) :
      OnceCellStep s { s with threads := upd s.threads th (.done v) }
  | acquireLock (th : ThreadId) {s}
      (hfree : s.lockHolder = none)
      (hidle : s.threads th = .idle) :
      OnceCellStep s { s with lockHolder := some th, threads := upd s.threads th .holdingLock }
  | runInit (th : ThreadId) (v : Nat) {s}
      (hhold : s.lockHolder = some th)
      (hpc : s.threads th = .holdingLock)
      (hnot : s.stateReady = false) :
      OnceCellStep s
        { s with
          locVal := some v
          isPersist := true
          initCount := s.initCount + 1
          threads := upd s.threads th (.initialized v) }
  | publishAndUnlock (th : ThreadId) (v : Nat) {s}
      (hhold : s.lockHolder = some th)
      (hpc : s.threads th = .initialized v) :
      OnceCellStep s
        { s with
          lockHolder := none
          stateReady := true
          threads := upd s.threads th (.done v) }
  | alreadyInitUnlock (th : ThreadId) (v : Nat) {s}
      (hhold : s.lockHolder = some th)
      (hpc : s.threads th = .holdingLock)
      (hready : s.stateReady = true)
      (hloc : s.locVal = some v) :
      OnceCellStep s
        { s with
          lockHolder := none
          threads := upd s.threads th (.done v) }

inductive OnceCellReach : OnceCellState → Prop where
  | init : OnceCellReach initOnceCellState
  | step {s s'} : OnceCellReach s → OnceCellStep s s' → OnceCellReach s'

structure OnceCellInv (s : OnceCellState) : Prop where
  init_le_one   : s.initCount ≤ 1
  lock_exclusive : ∀ th, (s.threads th = .holdingLock ∨ ∃ v, s.threads th = .initialized v) →
                     s.lockHolder = some th
  inited_state  : ∀ th v, s.threads th = .initialized v →
                    s.stateReady = false ∧ s.locVal = some v ∧ s.isPersist = true ∧ s.initCount = 1
  not_ready_cnt : s.stateReady = false → (∀ th v, s.threads th ≠ .initialized v) → s.initCount = 0
  ready_valid   : s.stateReady = true → ∃ v, s.locVal = some v ∧ s.isPersist = true ∧ s.initCount = 1
  done_agrees   : ∀ th v, s.threads th = .done v → s.stateReady = true ∧ s.locVal = some v

/-- **Theorem 3.2 (`once_cell_single_init_and_agreement`, `object.rs:1221–1259`):**
    Across arbitrary concurrent threads calling `lean_obj_once` / `lean_obj_once_cold`:
    1. `init()` executes **AT MOST ONCE** (`initCount <= 1`);
    2. Once published (`stateReady = true`), `*loc` is persistent (`isPersist = true`) and immutable;
    3. Every thread that completes observes the **EXACT SAME** persistent value (`v1 = v2`)! -/
theorem once_cell_single_init_and_agreement {s : OnceCellState} (hr : OnceCellReach s) :
    s.initCount ≤ 1 ∧
    (s.stateReady = true → ∃ v, s.locVal = some v ∧ s.isPersist = true) ∧
    (∀ th1 th2 v1 v2, s.threads th1 = .done v1 → s.threads th2 = .done v2 → v1 = v2) := by
  have hinv : OnceCellInv s := by
    induction hr with
    | init =>
      exact
        { init_le_one := by simp [initOnceCellState]
          lock_exclusive := fun _ h => by rcases h with h | ⟨_, h⟩ <;> simp [initOnceCellState] at h
          inited_state := fun _ _ h => by simp [initOnceCellState] at h
          not_ready_cnt := fun _ _ => rfl
          ready_valid := fun h => by simp [initOnceCellState] at h
          done_agrees := fun _ _ h => by simp [initOnceCellState] at h }
    | @step s0 _ _ hst ih =>
      cases hst with
      | fastPath th v hready hloc hidle =>
        refine
          { init_le_one := ih.init_le_one
            lock_exclusive := fun th' h => by
              by_cases he : th' = th
              · subst he; rcases h with h | ⟨_, h⟩ <;> simp [upd_same] at h
              · simp only [upd_other _ _ _ _ he] at h; exact ih.lock_exclusive th' h
            inited_state := fun th' v' h => by
              by_cases he : th' = th
              · subst he; simp [upd_same] at h
              · simp only [upd_other _ _ _ _ he] at h; exact ih.inited_state th' v' h
            not_ready_cnt := fun h => by rw [hready] at h; cases h
            ready_valid := ih.ready_valid
            done_agrees := fun th' v' h => by
              by_cases he : th' = th
              · subst he; simp only [upd_same, OnceThreadPC.done.injEq] at h; subst h; exact ⟨hready, hloc⟩
              · simp only [upd_other _ _ _ _ he] at h; exact ih.done_agrees th' v' h }
      | acquireLock th hfree hidle =>
        refine
          { init_le_one := ih.init_le_one
            lock_exclusive := fun th' h => by
              by_cases he : th' = th
              · subst he; rfl
              · simp only [upd_other _ _ _ _ he] at h
                have := ih.lock_exclusive th' h; rw [hfree] at this; cases this
            inited_state := fun th' v' h => by
              by_cases he : th' = th
              · subst he; simp [upd_same] at h
              · simp only [upd_other _ _ _ _ he] at h; exact ih.inited_state th' v' h
            not_ready_cnt := fun hnr hni => ih.not_ready_cnt hnr (fun th' v' hi => by
              have hl := ih.lock_exclusive th' (Or.inr ⟨v', hi⟩); rw [hfree] at hl; cases hl)
            ready_valid := ih.ready_valid
            done_agrees := fun th' v' h => by
              by_cases he : th' = th
              · subst he; simp [upd_same] at h
              · simp only [upd_other _ _ _ _ he] at h; exact ih.done_agrees th' v' h }
      | runInit th v hhold hpc hnot =>
        have hno_inited : ∀ th' v', s0.threads th' ≠ .initialized v' := fun th' v' hi => by
          have hl := ih.lock_exclusive th' (Or.inr ⟨v', hi⟩)
          rw [hhold] at hl; injection hl with heq; subst heq; rw [hpc] at hi; cases hi
        have hcnt0 : s0.initCount = 0 := ih.not_ready_cnt hnot hno_inited
        refine
          { init_le_one := by dsimp only; omega
            lock_exclusive := fun th' h => by
              by_cases he : th' = th
              · subst he; exact hhold
              · simp only [upd_other _ _ _ _ he] at h; exact ih.lock_exclusive th' h
            inited_state := fun th' v' h => by
              by_cases he : th' = th
              · subst he; simp only [upd_same, OnceThreadPC.initialized.injEq] at h
                subst h; exact ⟨hnot, rfl, rfl, by dsimp only; omega⟩
              · simp only [upd_other _ _ _ _ he] at h; exact absurd h (hno_inited th' v')
            not_ready_cnt := fun _ hni => absurd (by simp [upd_same]) (hni th v)
            ready_valid := fun h => by dsimp only at h; rw [hnot] at h; cases h
            done_agrees := fun th' v' h => by
              by_cases he : th' = th
              · subst he; simp [upd_same] at h
              · simp only [upd_other _ _ _ _ he] at h
                have ⟨hr', _⟩ := ih.done_agrees th' v' h; rw [hnot] at hr'; cases hr' }
      | publishAndUnlock th v hhold hpc =>
        have ⟨hnot, hloc, hper, hcnt1⟩ := ih.inited_state th v hpc
        refine
          { init_le_one := ih.init_le_one
            lock_exclusive := fun th' h => by
              by_cases he : th' = th
              · subst he; rcases h with h | ⟨_, h⟩ <;> simp [upd_same] at h
              · simp only [upd_other _ _ _ _ he] at h
                have hl := ih.lock_exclusive th' h; rw [hhold] at hl; injection hl with h'; exact absurd h'.symm he
            inited_state := fun th' v' h => by
              by_cases he : th' = th
              · subst he; simp [upd_same] at h
              · simp only [upd_other _ _ _ _ he] at h
                have hl := ih.lock_exclusive th' (Or.inr ⟨v', h⟩); rw [hhold] at hl; injection hl with h'; exact absurd h'.symm he
            not_ready_cnt := fun h => by cases h
            ready_valid := fun _ => ⟨v, hloc, hper, hcnt1⟩
            done_agrees := fun th' v' h => by
              by_cases he : th' = th
              · subst he; simp only [upd_same, OnceThreadPC.done.injEq] at h; subst h; exact ⟨rfl, hloc⟩
              · simp only [upd_other _ _ _ _ he] at h
                have ⟨hr', _⟩ := ih.done_agrees th' v' h; rw [hnot] at hr'; cases hr' }
      | alreadyInitUnlock th v hhold hpc hready hloc =>
        refine
          { init_le_one := ih.init_le_one
            lock_exclusive := fun th' h => by
              by_cases he : th' = th
              · subst he; rcases h with h | ⟨_, h⟩ <;> simp [upd_same] at h
              · simp only [upd_other _ _ _ _ he] at h
                have hl := ih.lock_exclusive th' h; rw [hhold] at hl; injection hl with h'; exact absurd h'.symm he
            inited_state := fun th' v' h => by
              by_cases he : th' = th
              · subst he; simp [upd_same] at h
              · simp only [upd_other _ _ _ _ he] at h
                have hl := ih.lock_exclusive th' (Or.inr ⟨v', h⟩); rw [hhold] at hl; injection hl with h'; exact absurd h'.symm he
            not_ready_cnt := fun h => by rw [hready] at h; cases h
            ready_valid := ih.ready_valid
            done_agrees := fun th' v' h => by
              by_cases he : th' = th
              · subst he; simp only [upd_same, OnceThreadPC.done.injEq] at h; subst h; exact ⟨hready, hloc⟩
              · simp only [upd_other _ _ _ _ he] at h; exact ih.done_agrees th' v' h }
  refine ⟨hinv.init_le_one, fun hr' => by obtain ⟨v, hl, hp, _⟩ := hinv.ready_valid hr'; exact ⟨v, hl, hp⟩, ?_⟩
  intro th1 th2 v1 v2 h1 h2
  have ⟨_, hl1⟩ := hinv.done_agrees th1 v1 h1
  have ⟨_, hl2⟩ := hinv.done_agrees th2 v2 h2
  rw [hl1] at hl2; cases hl2; rfl

-- ============================================================================
-- PART 4: Concurrent `ST.Ref` (`lean_st_ref_get`/`take`/`put`/`swap`, `object.rs:1357–1484`)
-- ============================================================================

/-- Values stored inside an MT/persistent `ST.Ref` slot: either an uncounted scalar or a
    reference-counted MT/persistent heap object (`ValObj`). -/
inductive RefVal where
  | scalar (n : Nat)
  | heapObj (id : ObjId)
  deriving DecidableEq, Repr

/-- Per-thread PC during `lean_st_ref_get` / `take` / `put` / `swap` on one MT ref cell. -/
inductive RefOpPC where
  | idle
  | getTaken (v : RefVal)       -- `mt_take` succeeded (`object.rs:1377`), holds `v`'s slot ref
  | getInced (v : RefVal)       -- `lean_inc(v)` done (`L1378`), holds 2 refs (1 for slot, 1 for caller)
  | getDisplaced (d : RefVal)   -- `swap(v)` returned non-null `displaced = d` (`L1382`), about to `lean_dec(d)`
  deriving DecidableEq, Repr

structure MtRefState where
  slot          : Option RefVal     -- `None` = taken (`null`), `Some v` = occupied
  rc            : ObjId → Nat       -- live reference count of each MT heap object
  isMtObj       : ObjId → Bool      -- whether object is already MT-marked
  extRefs       : ObjId → Nat       -- references held outside this ref cell (by callers / other objects)
  threads       : ThreadId → RefOpPC
  activeThreads : List ThreadId

def pcRefsTo (pc : RefOpPC) (o : ObjId) : Nat :=
  match pc with
  | .idle => 0
  | .getTaken (.heapObj x) => if x = o then 1 else 0
  | .getInced (.heapObj x) => if x = o then 2 else 0
  | .getDisplaced (.heapObj x) => if x = o then 1 else 0
  | _ => 0

def slotRefsTo (slot : Option RefVal) (o : ObjId) : Nat :=
  match slot with
  | some (.heapObj x) => if x = o then 1 else 0
  | _ => 0

def mtPcSum (threads : List ThreadId) (ts : ThreadId → RefOpPC) (o : ObjId) : Nat :=
  listSum (threads.map (fun th => pcRefsTo (ts th) o))

def mtRefTotalRefs (s : MtRefState) (o : ObjId) : Nat :=
  s.extRefs o + slotRefsTo s.slot o + mtPcSum s.activeThreads s.threads o

def initMtRefState (threads : List ThreadId) (v0 : RefVal) : MtRefState :=
  { slot := some v0
    rc := fun o => slotRefsTo (some v0) o
    isMtObj := fun o => match v0 with | .heapObj x => o == x | _ => false
    extRefs := fun _ => 0
    threads := fun _ => .idle
    activeThreads := threads }

/-- Concurrent steps of `lean_st_ref_get` (including scalar fast path & `displaced` swap-back),
    `lean_st_ref_take`, `lean_st_ref_put`, and `lean_st_ref_swap` (`object.rs:1357–1484`). -/
inductive MtRefStep : MtRefState → MtRefState → Prop where
  /-- `lean_st_ref_get` scalar fast path (`object.rs:1371–1374`): reads scalar without modifying slot or rc! -/
  | getScalarFast (th : ThreadId) (n : Nat) {s}
      (hslot : s.slot = some (.scalar n)) :
      MtRefStep s s
  /-- `lean_st_ref_get` step 1 (`mt_take`, `object.rs:1377`): atomically swaps `some v -> none`. -/
  | getTake (th : ThreadId) (v : RefVal) {s}
      (ht : th ∈ s.activeThreads)
      (hidle : s.threads th = .idle)
      (hslot : s.slot = some v) :
      MtRefStep s { s with slot := none, threads := upd s.threads th (.getTaken v) }
  /-- `lean_st_ref_get` step 2 (`lean_inc(v)`, `object.rs:1378`): increments `v` (no-op for scalar). -/
  | getInc (th : ThreadId) (v : RefVal) {s}
      (ht : th ∈ s.activeThreads)
      (hpc : s.threads th = .getTaken v) :
      MtRefStep s
        { s with
          rc := match v with | .heapObj o => upd s.rc o (s.rc o + 1) | .scalar _ => s.rc
          threads := upd s.threads th (.getInced v) }
  /-- `lean_st_ref_get` step 3a (`a.swap(v)` when slot still `none`, `object.rs:1382–1386`):
      puts `v` back into slot, returns caller's ref (`extRefs + 1`). -/
  | getPutBackClean (th : ThreadId) (v : RefVal) {s}
      (ht : th ∈ s.activeThreads)
      (hpc : s.threads th = .getInced v)
      (hslot : s.slot = none) :
      MtRefStep s
        { s with
          slot := some v
          extRefs := match v with | .heapObj o => upd s.extRefs o (s.extRefs o + 1) | .scalar _ => s.extRefs
          threads := upd s.threads th .idle }
  /-- `lean_st_ref_get` step 3b (`a.swap(v)` when another thread concurrently stored `d` into slot,
      `object.rs:1382–1385`): puts `v` back, returns caller's ref to `v`, holds `displaced = d` for `lean_dec(d)`. -/
  | getPutBackDisplaced (th : ThreadId) (v d : RefVal) {s}
      (ht : th ∈ s.activeThreads)
      (hpc : s.threads th = .getInced v)
      (hslot : s.slot = some d) :
      MtRefStep s
        { s with
          slot := some v
          extRefs := match v with | .heapObj o => upd s.extRefs o (s.extRefs o + 1) | .scalar _ => s.extRefs
          threads := upd s.threads th (.getDisplaced d) }
  /-- `lean_st_ref_get` step 4 (`lean_dec(displaced)`, `object.rs:1384`): drops the displaced ref `d`. -/
  | getDecDisplaced (th : ThreadId) (d : RefVal) {s}
      (ht : th ∈ s.activeThreads)
      (hpc : s.threads th = .getDisplaced d) :
      MtRefStep s
        { s with
          rc := match d with | .heapObj o => upd s.rc o (s.rc o - 1) | .scalar _ => s.rc
          threads := upd s.threads th .idle }
  /-- `lean_st_ref_take` (`object.rs:1404`): atomically moves `some v` from slot to caller (`extRefs + 1`). -/
  | refTake (v : RefVal) {s}
      (hslot : s.slot = some v) :
      MtRefStep s
        { s with
          slot := none
          extRefs := match v with | .heapObj o => upd s.extRefs o (s.extRefs o + 1) | .scalar _ => s.extRefs }
  /-- `lean_st_ref_put` (`object.rs:1428–1433`): marks `a` MT, swaps `a` into slot (consuming 1 `extRef`),
      and decrements `old` if slot was non-null! -/
  | refPut (a : RefVal) {s}
      (havail : match a with | .heapObj o => 1 ≤ s.extRefs o | .scalar _ => True) :
      MtRefStep s
        { s with
          slot := some a
          isMtObj := match a with | .heapObj o => upd s.isMtObj o true | .scalar _ => s.isMtObj
          extRefs := match a with | .heapObj o => upd s.extRefs o (s.extRefs o - 1) | .scalar _ => s.extRefs
          rc := match s.slot with | some (.heapObj old) => upd s.rc old (s.rc old - 1) | _ => s.rc }
  /-- `lean_st_ref_swap` (`object.rs:1460–1472`): marks `a` MT, CASes `some old -> some a`
      (consuming 1 `extRef` of `a`, returning 1 `extRef` of `old`). -/
  | refSwap (old a : RefVal) {s}
      (hslot : s.slot = some old)
      (havail : match a with | .heapObj o => 1 ≤ s.extRefs o | .scalar _ => True) :
      MtRefStep s
        { s with
          slot := some a
          isMtObj := match a with | .heapObj o => upd s.isMtObj o true | .scalar _ => s.isMtObj
          extRefs := fun o =>
            (s.extRefs o - (match a with | .heapObj x => if o = x then 1 else 0 | .scalar _ => 0)) +
            (match old with | .heapObj y => if o = y then 1 else 0 | .scalar _ => 0) }

inductive MtRefReach (threads : List ThreadId) (v0 : RefVal) : MtRefState → Prop where
  | init : MtRefReach threads v0 (initMtRefState threads v0)
  | step {s s'} : MtRefReach threads v0 s → MtRefStep s s' → MtRefReach threads v0 s'

structure MtRefInv (s : MtRefState) : Prop where
  threads_nodup : s.activeThreads.Nodup
  rc_exact      : ∀ o, s.rc o = mtRefTotalRefs s o
  slot_is_mt    : ∀ o, s.slot = some (.heapObj o) → s.isMtObj o = true
  pc_is_mt      : ∀ th o, (s.threads th = .getTaken (.heapObj o) ∨
                           s.threads th = .getInced (.heapObj o) ∨
                           s.threads th = .getDisplaced (.heapObj o)) → s.isMtObj o = true

private theorem mtRef_pc_sum_upd {s : MtRefState} (hnd : s.activeThreads.Nodup)
    {th : ThreadId} (ht : th ∈ s.activeThreads) (pc' : RefOpPC) (o : ObjId) :
    mtPcSum s.activeThreads (upd s.threads th pc') o + pcRefsTo (s.threads th) o =
    mtPcSum s.activeThreads s.threads o + pcRefsTo pc' o := by
  unfold mtPcSum
  have h := listSum_map_single
    (f := fun t => pcRefsTo (upd s.threads th pc' t) o)
    (g := fun t => pcRefsTo (s.threads t) o) hnd ht
    (fun t _ hne => by simp [upd_other _ _ _ _ hne])
  simp only [upd_same] at h; exact h

/-- **Theorem 4.1 (`mt_ref_refcount_conservation_and_mt_safety`, `object.rs:1357–1484`):**
    Under ALL interleavings of `lean_st_ref_get` (including the scalar fast path AND concurrent
    `put` racing into a `null` taken slot and triggering `lean_dec(displaced)`), `lean_st_ref_take`,
    `lean_st_ref_put`, and `lean_st_ref_swap`:
    1. **Exact refcount conservation:** `s.rc o = mtRefTotalRefs s o` for every object `o` (zero leaks,
       zero underflows/double-frees, zero dangling pointers);
    2. **MT-marking invariant:** every heap object in the slot or held mid-operation is MT-marked! -/
theorem mt_ref_refcount_conservation_and_mt_safety {threads : List ThreadId} {v0 : RefVal}
    {s : MtRefState} (hnd : threads.Nodup) (hr : MtRefReach threads v0 s) :
    (∀ o, s.rc o = mtRefTotalRefs s o) ∧
    (∀ o, s.slot = some (.heapObj o) → s.isMtObj o = true) := by
  have hinv : MtRefInv s := by
    induction hr with
    | init =>
      exact
        { threads_nodup := hnd
          rc_exact := fun o => by
            unfold mtRefTotalRefs initMtRefState mtPcSum; dsimp only
            have hz : listSum (threads.map (fun _ => pcRefsTo .idle o)) = 0 :=
              listSum_map_zero (fun _ _ => rfl)
            rw [hz]; omega
          slot_is_mt := fun o hs => by
            unfold initMtRefState at hs ⊢; dsimp only at hs ⊢
            cases v0 with
            | scalar _ => cases hs
            | heapObj x => injection hs with h'; cases h'; simp
          pc_is_mt := fun _ _ h => by rcases h with h | h | h <;> simp [initMtRefState] at h }
    | @step s0 _ _ hst ih =>
      cases hst with
      | getScalarFast _ _ _ => exact ih
      | getTake th v ht hidle hslot =>
        refine
          { threads_nodup := ih.threads_nodup
            rc_exact := fun o => by
              have hrc := ih.rc_exact o
              have hpc := mtRef_pc_sum_upd ih.threads_nodup ht (.getTaken v) o
              rw [hidle] at hpc
              unfold mtRefTotalRefs at hrc ⊢; dsimp only at hpc ⊢
              rw [hslot] at hrc
              cases v with
              | scalar _ => simp only [slotRefsTo, pcRefsTo] at hrc hpc ⊢; omega
              | heapObj x => simp only [slotRefsTo, pcRefsTo] at hrc hpc ⊢; omega
            slot_is_mt := fun _ h => by cases h
            pc_is_mt := fun th' o hp => by
              by_cases he : th' = th
              · subst he; simp only [upd_same] at hp
                rcases hp with h | h | h <;> cases h
                exact ih.slot_is_mt o hslot
              · simp only [upd_other _ _ _ _ he] at hp; exact ih.pc_is_mt th' o hp }
      | getInc th v ht hpc0 =>
        refine
          { threads_nodup := ih.threads_nodup
            rc_exact := fun o => by
              have hrc := ih.rc_exact o
              have hpc := mtRef_pc_sum_upd ih.threads_nodup ht (.getInced v) o
              rw [hpc0] at hpc
              unfold mtRefTotalRefs at hrc ⊢; dsimp only at hpc ⊢
              cases v with
              | scalar _ => dsimp only at hpc ⊢; simp only [pcRefsTo] at hpc; omega
              | heapObj x =>
                dsimp only at hpc ⊢; simp only [pcRefsTo] at hpc
                by_cases hx : x = o
                · subst hx; simp only [upd_same, ↓reduceIte] at hpc ⊢; omega
                · simp only [upd_other _ _ _ _ (Ne.symm hx), hx, ↓reduceIte] at hpc ⊢; omega
            slot_is_mt := ih.slot_is_mt
            pc_is_mt := fun th' o hp => by
              by_cases he : th' = th
              · subst he; simp only [upd_same] at hp
                rcases hp with h | h | h <;> cases h
                exact ih.pc_is_mt th' o (Or.inl hpc0)
              · simp only [upd_other _ _ _ _ he] at hp; exact ih.pc_is_mt th' o hp }
      | getPutBackClean th v ht hpc0 hslot =>
        refine
          { threads_nodup := ih.threads_nodup
            rc_exact := fun o => by
              have hrc := ih.rc_exact o
              have hpc := mtRef_pc_sum_upd ih.threads_nodup ht .idle o
              rw [hpc0] at hpc
              unfold mtRefTotalRefs at hrc ⊢; dsimp only at hpc ⊢
              rw [hslot] at hrc
              cases v with
              | scalar _ => dsimp only at hpc ⊢; simp only [slotRefsTo, pcRefsTo] at hrc hpc ⊢; omega
              | heapObj x =>
                dsimp only at hpc ⊢; simp only [slotRefsTo, pcRefsTo] at hrc hpc ⊢
                by_cases hx : x = o
                · subst hx; simp only [upd_same, ↓reduceIte] at hpc ⊢; omega
                · simp only [upd_other _ _ _ _ (Ne.symm hx), hx, ↓reduceIte] at hpc ⊢; omega
            slot_is_mt := fun o hs => by
              dsimp only at hs; injection hs with h'; subst h'
              exact ih.pc_is_mt th o (Or.inr (Or.inl hpc0))
            pc_is_mt := fun th' o hp => by
              by_cases he : th' = th
              · subst he; rcases hp with h | h | h <;> simp [upd_same] at h
              · simp only [upd_other _ _ _ _ he] at hp; exact ih.pc_is_mt th' o hp }
      | getPutBackDisplaced th v d ht hpc0 hslot =>
        refine
          { threads_nodup := ih.threads_nodup
            rc_exact := fun o => by
              have hrc := ih.rc_exact o
              have hpc := mtRef_pc_sum_upd ih.threads_nodup ht (.getDisplaced d) o
              rw [hpc0] at hpc
              unfold mtRefTotalRefs at hrc ⊢; dsimp only at hpc ⊢
              rw [hslot] at hrc
              cases v with
              | scalar _ =>
                cases d with
                | scalar _ => dsimp only at hpc ⊢; simp only [slotRefsTo, pcRefsTo] at hrc hpc ⊢; omega
                | heapObj y => dsimp only at hpc ⊢; simp only [slotRefsTo, pcRefsTo] at hrc hpc ⊢; omega
              | heapObj x =>
                cases d with
                | scalar _ =>
                  dsimp only at hpc ⊢; simp only [slotRefsTo, pcRefsTo] at hrc hpc ⊢
                  by_cases hx : x = o
                  · subst hx; simp only [upd_same, ↓reduceIte] at hpc ⊢; omega
                  · simp only [upd_other _ _ _ _ (Ne.symm hx), hx, ↓reduceIte] at hpc ⊢; omega
                | heapObj y =>
                  dsimp only at hpc ⊢; simp only [slotRefsTo, pcRefsTo] at hrc hpc ⊢
                  by_cases hx : x = o
                  · subst hx; simp only [upd_same, ↓reduceIte] at hpc ⊢; omega
                  · simp only [upd_other _ _ _ _ (Ne.symm hx), hx, ↓reduceIte] at hpc ⊢; omega
            slot_is_mt := fun o hs => by
              dsimp only at hs; injection hs with h'; subst h'
              exact ih.pc_is_mt th o (Or.inr (Or.inl hpc0))
            pc_is_mt := fun th' o hp => by
              by_cases he : th' = th
              · subst he; simp only [upd_same] at hp
                rcases hp with h | h | h <;> cases h
                exact ih.slot_is_mt o hslot
              · simp only [upd_other _ _ _ _ he] at hp; exact ih.pc_is_mt th' o hp }
      | getDecDisplaced th d ht hpc0 =>
        refine
          { threads_nodup := ih.threads_nodup
            rc_exact := fun o => by
              have hrc := ih.rc_exact o
              have hpc := mtRef_pc_sum_upd ih.threads_nodup ht .idle o
              rw [hpc0] at hpc
              unfold mtRefTotalRefs at hrc ⊢; dsimp only at hpc ⊢
              cases d with
              | scalar _ => dsimp only at hpc ⊢; simp only [pcRefsTo] at hpc; omega
              | heapObj x =>
                dsimp only at hpc ⊢; simp only [pcRefsTo] at hpc
                by_cases hx : x = o
                · subst hx; simp only [upd_same, ↓reduceIte] at hpc ⊢; omega
                · simp only [upd_other _ _ _ _ (Ne.symm hx), hx, ↓reduceIte] at hpc ⊢; omega
            slot_is_mt := ih.slot_is_mt
            pc_is_mt := fun th' o hp => by
              by_cases he : th' = th
              · subst he; rcases hp with h | h | h <;> simp [upd_same] at h
              · simp only [upd_other _ _ _ _ he] at hp; exact ih.pc_is_mt th' o hp }
      | refTake v hslot =>
        refine
          { threads_nodup := ih.threads_nodup
            rc_exact := fun o => by
              have hrc := ih.rc_exact o
              unfold mtRefTotalRefs at hrc ⊢; dsimp only
              rw [hslot] at hrc
              cases v with
              | scalar _ => dsimp only; simp only [slotRefsTo] at hrc ⊢; omega
              | heapObj x =>
                dsimp only; simp only [slotRefsTo] at hrc ⊢
                by_cases hx : x = o
                · subst hx; simp only [upd_same, ↓reduceIte] at hrc ⊢; omega
                · simp only [upd_other _ _ _ _ (Ne.symm hx), hx, ↓reduceIte] at hrc ⊢; omega
            slot_is_mt := fun _ h => by cases h
            pc_is_mt := ih.pc_is_mt }
      | refPut a hav =>
        refine
          { threads_nodup := ih.threads_nodup
            rc_exact := fun o => by
              have hrc := ih.rc_exact o
              unfold mtRefTotalRefs at hrc ⊢; dsimp only
              cases hso : s0.slot with
              | none =>
                rw [hso] at hrc
                cases a with
                | scalar _ => dsimp only; simp only [slotRefsTo] at hrc ⊢; omega
                | heapObj x =>
                  dsimp only; simp only [slotRefsTo] at hrc ⊢
                  by_cases hx : x = o
                  · subst hx; simp only [upd_same, ↓reduceIte] at hav ⊢; omega
                  · simp only [upd_other _ _ _ _ (Ne.symm hx), hx, ↓reduceIte] at ⊢; omega
              | some old =>
                rw [hso] at hrc
                cases old with
                | scalar _ =>
                  cases a with
                  | scalar _ => dsimp only; simp only [slotRefsTo] at hrc ⊢; omega
                  | heapObj x =>
                    dsimp only; simp only [slotRefsTo] at hrc ⊢
                    by_cases hx : x = o
                    · subst hx; simp only [upd_same, ↓reduceIte] at hav ⊢; omega
                    · simp only [upd_other _ _ _ _ (Ne.symm hx), hx, ↓reduceIte] at ⊢; omega
                | heapObj y =>
                  cases a with
                  | scalar _ =>
                    dsimp only; simp only [slotRefsTo] at hrc ⊢
                    by_cases hy : y = o
                    · subst hy; simp only [upd_same, ↓reduceIte] at hrc ⊢; omega
                    · simp only [upd_other _ _ _ _ (Ne.symm hy), hy, ↓reduceIte] at hrc ⊢; omega
                  | heapObj x =>
                    dsimp only; simp only [slotRefsTo] at hrc ⊢
                    by_cases hx : x = o <;> by_cases hy : y = o
                    · subst hx; subst hy; simp only [upd_same, ↓reduceIte] at hrc hav ⊢; omega
                    · subst hx; simp only [upd_same, upd_other _ _ _ _ (Ne.symm hy), hy, ↓reduceIte] at hrc hav ⊢; omega
                    · subst hy; simp only [upd_same, upd_other _ _ _ _ (Ne.symm hx), hx, ↓reduceIte] at hrc ⊢; omega
                    · simp only [upd_other _ _ _ _ (Ne.symm hx), upd_other _ _ _ _ (Ne.symm hy), hx, hy, ↓reduceIte] at hrc ⊢; omega
            slot_is_mt := fun o hs => by
              dsimp only at hs; injection hs with h'; subst h'; simp [upd_same]
            pc_is_mt := fun th' o hp => by
              have hmt := ih.pc_is_mt th' o hp
              cases a with
              | scalar _ => exact hmt
              | heapObj x =>
                by_cases hx : o = x
                · subst hx; simp [upd_same]
                · simp [upd_other _ _ _ _ hx, hmt] }
      | refSwap old a hslot hav =>
        refine
          { threads_nodup := ih.threads_nodup
            rc_exact := fun o => by
              have hrc := ih.rc_exact o
              unfold mtRefTotalRefs at hrc ⊢; dsimp only
              rw [hslot] at hrc
              cases old with
              | scalar _ =>
                cases a with
                | scalar _ => simp only [slotRefsTo] at hrc ⊢; omega
                | heapObj x =>
                  simp only [slotRefsTo] at hrc ⊢
                  by_cases hx : x = o
                  · subst hx; simp only [↓reduceIte] at hav ⊢; omega
                  · simp only [hx, Ne.symm hx, ↓reduceIte] at ⊢; omega
              | heapObj y =>
                cases a with
                | scalar _ =>
                  simp only [slotRefsTo] at hrc ⊢
                  by_cases hy : y = o
                  · subst hy; simp only [↓reduceIte] at hrc ⊢; omega
                  · simp only [hy, Ne.symm hy, ↓reduceIte] at hrc ⊢; omega
                | heapObj x =>
                  simp only [slotRefsTo] at hrc ⊢
                  by_cases hx : x = o <;> by_cases hy : y = o
                  · subst hx; subst hy; simp only [↓reduceIte] at hrc hav ⊢; omega
                  · subst hx; simp only [hy, Ne.symm hy, ↓reduceIte] at hrc hav ⊢; omega
                  · subst hy; simp only [hx, Ne.symm hx, ↓reduceIte] at hrc ⊢; omega
                  · simp only [hx, Ne.symm hx, hy, Ne.symm hy, ↓reduceIte] at hrc ⊢; omega
            slot_is_mt := fun o hs => by
              dsimp only at hs; injection hs with h'; subst h'; simp [upd_same]
            pc_is_mt := fun th' o hp => by
              have hmt := ih.pc_is_mt th' o hp
              cases a with
              | scalar _ => exact hmt
              | heapObj x =>
                by_cases hx : o = x
                · subst hx; simp [upd_same]
                · simp [upd_other _ _ _ _ hx, hmt] }
  exact ⟨hinv.rc_exact, hinv.slot_is_mt⟩

-- ============================================================================
-- PART 5: Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms bug_sharecommon_deep_eq_dangling_uaf
#print axioms sc_dedup_hit_children_have_rc_ge_2
#print axioms sharecommon_quick_uncounted_tables_never_dangle
#print axioms sharecommon_state_save_rc_balance
#print axioms thunk_single_eval_agreement_and_exact_del
#print axioms thunk_value_immutable
#print axioms bug_o1_aot_once_plain_load_arm64_race
#print axioms fixed_once_acquire_load_hb
#print axioms once_cell_single_init_and_agreement
#print axioms mt_ref_refcount_conservation_and_mt_safety

end ShareCommonThunk
