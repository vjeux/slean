import System

/-! # What holds of the interner at any time -/

set_option linter.unusedSectionVars false

namespace Interner

variable {N : Type} [DecidableEq N] {hash : N → UInt64}

/-- The entry for `x` is in slot `p` of table `k`. -/
def Mem.isIn (M : Mem N) (k p x : Nat) : Prop := M.slot k p ≠ 0 ∧ idOf (M.slot k p) = x

/-- What holds of what the threads share. (`ins`: the names whose adding is done with.) -/
structure Good (hash : N → UInt64) (M : Mem N) : Prop where
  cells : ∀ i, i < M.ins → ∃ n t, M.cell i = some (n, t)
  one : ∀ i j n t t', M.cell i = some (n, t) → M.cell j = some (n, t') → i = j
  cellT : ∀ i n t, M.cell i = some (n, t) → t ≤ M.now ∧ i + 1 < 2 ^ 32
  noTab : ∀ k, M.tab k = none → ∀ p, M.slot k p = 0
  tabT : ∀ k s, M.tab k = some s → s ≤ M.now
  slots : ∀ k p, M.slot k p ≠ 0 → p < size k ∧ M.slotT k p ≤ M.now ∧ (∃ s, M.tab k = some s ∧ s ≤ M.slotT k p) ∧
    ∃ n t, M.cell (idOf (M.slot k p)) = some (n, t) ∧ t ≤ M.slotT k p ∧ hi (M.slot k p) = hi (hash n)
  once : ∀ k p q x, M.isIn k p x → M.isIn k q x → p = q
  /-- An entry stands in front of the first free slot from its place on. -/
  path : ∀ k p, M.slot k p ≠ 0 → ∃ i, i < size k ∧ place k (M.slot k p) i = p ∧
    ∀ j, j < i → M.slot k (place k (M.slot k p) j) ≠ 0 ∧ M.slotT k (place k (M.slot k p) j) ≤ M.slotT k p
  /-- An entry that a reader can get to is one of a name whose adding is done with. -/
  told : ∀ k p, k ≤ M.cur → M.slot k p ≠ 0 →
    idOf (M.slot k p) < M.ins ∧ M.ready (idOf (M.slot k p)) ≤ max (M.curT k) (M.slotT k p)
  cur0 : M.curT 0 = 0
  curs : ∀ k, 0 < k → k ≤ M.cur → M.curT k ≤ M.now ∧ ∃ s, M.tab k = some s ∧ s ≤ M.curT k
  up : ∀ j k, j < k → k ≤ M.cur → M.curT j < M.curT k
  readyT : ∀ x, x < M.ins → M.ready x ≤ M.now
  /-- Whoever knows of `x` finds it in the table it is sent to, or is sent to a later one. -/
  there : ∀ x k, x < M.ins → k ≤ M.cur →
    k < M.cur ∧ M.curT (k + 1) ≤ M.ready x ∨ ∃ p, M.isIn k p x ∧ M.slotT k p ≤ max (M.ready x) (M.curT k)
  half : M.ins ≤ 2 ^ (M.cur + 10)

/-- What a thread that knows nothing of `M'` but what `M` had goes by is so still: each write is of its own place. -/
structure Grow (M M' : Mem N) : Prop where
  now : M.now ≤ M'.now
  cell : ∀ i n t, M.cell i = some (n, t) → M'.cell i = some (n, t)
  tab : ∀ k s, M.tab k = some s → M'.tab k = some s
  slot : ∀ k p, M.slot k p ≠ 0 → M'.slot k p = M.slot k p ∧ M'.slotT k p = M.slotT k p
  cur : M.cur ≤ M'.cur
  curT : ∀ k, k ≤ M.cur → M'.curT k = M.curT k
  ins : M.ins ≤ M'.ins
  ready : ∀ x, x < M.ins → M'.ready x = M.ready x
  newer : ∀ x, M.ins ≤ x → x < M'.ins → M.now < M'.ready x

theorem Grow.refl (M : Mem N) : Grow M M :=
  ⟨Nat.le_refl _, fun _ _ _ h => h, fun _ _ h => h, fun _ _ _ => ⟨rfl, rfl⟩, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _,
    fun _ _ => rfl, fun x h1 h2 => by omega⟩

/-- `a` asks for one hash: every name that it says yes to has it. -/
def Ask.fair (hash : N → UInt64) (a : Ask N) : Prop := ∀ n, a.is n = true → hash n = a.h

theorem fair (c : Call N) (h : ∀ a, c = .interned a → a.fair hash) : (c.ask hash).fair hash := by
  cases c with
  | interned a => exact h a rfl
  | intern n l => intro m hm; simp only [Call.ask, decide_eq_true_eq] at hm; rw [hm]; rfl

/-- A `find` that began at `s`, whose thread knows of all up to `b`, has not yet passed any name that it asks for and that was
known at `s`: it is the `j`-th slot of table `k` or a later one, and none before it can look free. -/
def Ahead (M : Mem N) (a : Ask N) (s b k i : Nat) : Prop :=
  ∀ x n t, x < M.ins → M.ready x ≤ s → M.cell x = some (n, t) → a.is n = true →
    ∃ j, i ≤ j ∧ j < size k ∧ M.isIn k (place k a.h j) x ∧
      ∀ j', j' ≤ j → M.slot k (place k a.h j') ≠ 0 ∧ M.slotT k (place k a.h j') ≤ b

/-- What holds of a thread in the middle of a `find`. -/
def Seeks (hash : N → UInt64) (M : Mem N) (c : Call N) (s b : Nat) : Pc N → Prop
  | .get _ k => k ≤ M.cur ∧ M.curT k ≤ b ∧ ((c.ask hash).fair hash → Ahead M (c.ask hash) s b k 0)
  | .probe _ k i => k ≤ M.cur ∧ M.curT k ≤ b ∧ ((c.ask hash).fair hash → Ahead M (c.ask hash) s b k i)
  | .check _ k i id => k ≤ M.cur ∧ M.curT k ≤ b ∧ id < M.ins ∧ M.ready id ≤ b ∧
      ∃ m t, M.cell id = some (m, t) ∧ t ≤ b ∧
        ((c.ask hash).is m = false → (c.ask hash).fair hash → Ahead M (c.ask hash) s b k (i + 1))
  | _ => True

def Pc.call? : Pc N → Option (Call N)
  | .load c | .get c _ | .probe c _ _ | .check c _ _ _ => some c
  | _ => none

def Call.locked : Call N → Bool
  | .interned _ => false
  | .intern _ locked => locked

/-- Whether a thread that does this next has the lock. -/
def Pc.holds : Pc N → Bool
  | .cell _ | .count .. | .room .. | .put .. | .store .. | .unlock .. => true
  | pc => match pc.call? with | some c => c.locked | none => false

/-- Nobody is in the middle of adding a name. -/
structure Quiet (M : Mem N) : Prop where
  len : M.len = M.ins
  cell : ∀ i n t, M.cell i = some (n, t) → i < M.ins
  tab : ∀ k, M.cur < k → M.tab k = none
  first : M.tab M.cur = none → M.ins = 0

/-- What holds where the thread that has the lock is. -/
def Holds (M : Mem N) : Pc N → Prop
  | .cell n => Quiet M ∧ ∀ i m t, M.cell i = some (m, t) → m ≠ n
  | .count n id => id = M.ins ∧ M.len = M.ins ∧ (∃ t, M.cell id = some (n, t)) ∧ (∀ i m t, M.cell i = some (m, t) → i ≤ M.ins) ∧
      (∀ k, M.cur < k → M.tab k = none) ∧ (M.tab M.cur = none → M.ins = 0)
  | .room n id => id = M.ins ∧ M.len = M.ins + 1 ∧ (∃ t, M.cell id = some (n, t)) ∧ (∀ i m t, M.cell i = some (m, t) → i ≤ M.ins) ∧
      (∀ k, M.cur < k → M.tab k = none) ∧ (M.tab M.cur = none → M.ins = 0)
  | .put n id k g => id = M.ins ∧ M.len = M.ins + 1 ∧ (∃ t, M.cell id = some (n, t)) ∧
      (∀ i m t, M.cell i = some (m, t) → i ≤ M.ins) ∧ (∀ j, k < j → M.tab j = none) ∧ k = M.cur + g.toNat ∧
      (∃ s, M.tab k = some s) ∧ (∀ p, M.slot k p ≠ 0 → idOf (M.slot k p) < M.ins) ∧
      (∀ x, x < M.ins → ∃ p, M.isIn k p x) ∧ M.ins + 1 ≤ 2 ^ (k + 10)
  | .store n id k => id = M.ins ∧ M.len = M.ins + 1 ∧ (∃ t, M.cell id = some (n, t)) ∧
      (∀ i m t, M.cell i = some (m, t) → i ≤ M.ins) ∧ (∀ j, k < j → M.tab j = none) ∧ k = M.cur + 1 ∧
      (∃ s, M.tab k = some s) ∧ (∀ p, M.slot k p ≠ 0 → idOf (M.slot k p) ≤ M.ins) ∧
      (∀ x, x ≤ M.ins → ∃ p, M.isIn k p x) ∧ M.ins + 1 ≤ 2 ^ (k + 10)
  | .unlock n id => Quiet M ∧ id < M.ins ∧ ∃ t, M.cell id = some (n, t)
  | _ => Quiet M

/-- What has been answered is so. -/
def Right (hash : N → UInt64) (M : Mem N) : Answer N → Prop
  | .gave n id b => id < M.ins ∧ M.ready id ≤ b ∧ ∃ t, M.cell id = some (n, t) ∧ t ≤ b
  | .found a _ b (some id) => id < M.ins ∧ ∃ n t, M.cell id = some (n, t) ∧ t ≤ b ∧ a.is n = true
  | .found a s _ none => s ≤ M.now ∧ (a.fair hash → ∀ x n t, x < M.ins → M.ready x ≤ s → M.cell x = some (n, t) → a.is n = false)

structure Inv (hash : N → UInt64) (S : Sys N) : Prop where
  mem : Good hash S.mem
  bound : ∀ t, (S.thr t).start ≤ (S.thr t).bound ∧ (S.thr t).bound ≤ S.mem.now
  seeks : ∀ t c, (S.thr t).pc.call? = some c → Seeks hash S.mem c (S.thr t).start (S.thr t).bound (S.thr t).pc
  fine : ∀ t, (S.thr t).pc ≠ .panicked
  holder : ∀ t, S.holder = some t ↔ (S.thr t).pc.holds = true
  /-- Whoever has the lock knows of everything. -/
  sees : ∀ t, S.holder = some t → (S.thr t).bound = S.mem.now ∧ Holds S.mem (S.thr t).pc
  again : ∀ t c, S.holder = some t → (S.thr t).pc.call? = some c → (S.thr t).start = S.mem.now
  free : S.holder = none → S.lockB = S.mem.now ∧ Quiet S.mem
  log : ∀ a, a ∈ S.log → Right hash S.mem a

end Interner
