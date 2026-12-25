import Std.Data.DTreeMap.Internal.Operations

/-!
# The tree maps of slean's runtime are Lean's

`engines/slean-rt/src/containers/tree_map.rs` changes a `Std.TreeMap` in place: a node that keeps its key, its value and its
subtrees only gets another size. Lean's `Impl.insert!`, `erase!` and `filter!` say the same of trees that are made anew at each
node. This file has the Rust functions as Lean functions, one for one, and proves that they give Lean's trees, for every tree: any
sizes, any order, balanced or not, since `native_decide` runs them on trees made by hand (spec 002 FR36). `insertWith`, by which
the editor counts a name's uses, is `Const.alter` of every balanced tree, and no other comes there.

What is not proved: that the Rust code is what stands here (`containers_stock.rs` holds it against stock Lean on trees of all
kinds), and that a node is changed in place only where nobody else holds it (`Obj::make_mut`: `SessionRefcount.lean`).
-/

namespace TreeMaps

open Std.DTreeMap.Internal Std.DTreeMap.Internal.Impl

universe u v
variable {α : Type u} {β : α → Type v}

/-- `stays`: the size of `balanceL! k v l r` where that is `inner size k v l r`. -/
def staysL (l r : Impl α β) : Option Nat :=
  match l, r with
  | .inner ls _ _ _ _, .inner rs _ _ _ _ => if ls ≤ delta * rs then some (ls + rs + 1) else none
  | .inner _ _ _ .leaf .leaf, .leaf => some 2
  | .inner _ _ _ _ _, .leaf => none
  | .leaf, .inner rs _ _ _ _ => some (rs + 1)
  | .leaf, .leaf => some 1

/-- `stays` with the sides turned, as `balance_r` asks it. -/
def staysR (l r : Impl α β) : Option Nat := staysL r l

/-- `not_balanced`: Lean's panic, its place included. -/
def notBalanced (f : String) (line col : Nat) : Impl α β :=
  panicWithPosWithDecl "Std.Data.DTreeMap.Internal.Balancing" ("Std.DTreeMap.Internal.Impl." ++ f) line col
    (f ++ " input was not balanced")

/-- `turn_l`, asked only where [`staysL`] says no. -/
def turnL (k : α) (v : β k) (l r : Impl α β) : Impl α β :=
  match l with
  | .leaf => .leaf -- (the Rust ends the process: there is no node to take apart, and `staysL` says yes here)
  | .inner ls lk lv ll lr =>
    match r, ll, lr with
    | .leaf, .leaf, .inner _ lrk lrv _ _ => .inner 3 lrk lrv (.inner 1 lk lv .leaf .leaf) (.inner 1 k v .leaf .leaf)
    | .leaf, .leaf, .leaf => .leaf -- (as above)
    | .leaf, .inner _ _ _ _ _, .leaf => .inner 3 lk lv ll (.inner 1 k v .leaf .leaf)
    | .leaf, .inner _ _ _ _ _, .inner lrs _ _ _ _ => .inner (ls + 1) lk lv ll (.inner (lrs + 1) k v lr .leaf)
    | .inner _ _ _ _ _, .leaf, _ => notBalanced "balanceL!" 183 21
    | .inner _ _ _ _ _, .inner _ _ _ _ _, .leaf => notBalanced "balanceL!" 182 35
    | .inner rs _ _ _ _, .inner lls _ _ _ _, .inner lrs lrk lrv lrl lrr =>
      if lrs < ratio * lls then
        .inner (ls + rs + 1) lk lv ll (.inner (rs + lrs + 1) k v lr r)
      else
        .inner (ls + rs + 1) lrk lrv (.inner (lls + lrl.size + 1) lk lv ll lrl) (.inner (rs + lrr.size + 1) k v lrr r)

/-- `balance_l`. -/
def balanceL (k : α) (v : β k) (l r : Impl α β) : Impl α β :=
  match staysL l r with
  | some size => .inner size k v l r
  | none => turnL k v l r

theorem balanceL_eq (k : α) (v : β k) (l r : Impl α β) : balanceL k v l r = balanceL! k v l r := by
  unfold balanceL balanceL! staysL
  cases r with
  | leaf =>
    cases l with
    | leaf => rfl
    | inner ls lk lv ll lr => cases ll <;> cases lr <;> simp [turnL, Nat.add_comm]
  | inner rs rk rv rl rr =>
    cases l with
    | leaf => simp [Nat.add_comm]
    | inner ls lk lv ll lr =>
      by_cases h : ls ≤ delta * rs
      · have : ¬ ls > delta * rs := by omega
        simp [h, this]; omega
      · have : ls > delta * rs := by omega
        simp only [h, this, ite_true, ite_false]
        cases ll with
        | leaf => rfl
        | inner lls llk llv lll llr =>
          cases lr with
          | leaf => rfl
          | inner lrs lrk lrv lrl lrr => simp only [turnL]; split <;> simp <;> omega

/-- `turn_r`, asked only where [`staysR`] says no. -/
def turnR (k : α) (v : β k) (l r : Impl α β) : Impl α β :=
  match r with
  | .leaf => .leaf -- (the Rust ends the process: `staysR` says yes here)
  | .inner rs rk rv rl rr =>
    match l, rl, rr with
    | .leaf, .leaf, .inner _ _ _ _ _ => .inner 3 rk rv (.inner 1 k v .leaf .leaf) rr
    | .leaf, .leaf, .leaf => .leaf -- (as above)
    | .leaf, .inner _ rlk rlv _ _, .leaf => .inner 3 rlk rlv (.inner 1 k v .leaf .leaf) (.inner 1 rk rv .leaf .leaf)
    | .leaf, .inner rls _ _ _ _, .inner _ _ _ _ _ => .inner (rs + 1) rk rv (.inner (rls + 1) k v .leaf rl) rr
    | .inner _ _ _ _ _, .leaf, _ => notBalanced "balanceR!" 277 21
    | .inner _ _ _ _ _, .inner _ _ _ _ _, .leaf => notBalanced "balanceR!" 276 35
    | .inner ls _ _ _ _, .inner rls rlk rlv rll rlr, .inner rrs _ _ _ _ =>
      if rls < ratio * rrs then
        .inner (ls + rs + 1) rk rv (.inner (ls + rls + 1) k v l rl) rr
      else
        .inner (ls + rs + 1) rlk rlv (.inner (ls + rll.size + 1) k v l rll) (.inner (rrs + rlr.size + 1) rk rv rlr rr)

/-- `balance_r`. -/
def balanceR (k : α) (v : β k) (l r : Impl α β) : Impl α β :=
  match staysR l r with
  | some size => .inner size k v l r
  | none => turnR k v l r

theorem balanceR_eq (k : α) (v : β k) (l r : Impl α β) : balanceR k v l r = balanceR! k v l r := by
  unfold balanceR balanceR! staysR staysL
  cases l with
  | leaf =>
    cases r with
    | leaf => rfl
    | inner rs rk rv rl rr => cases rl <;> cases rr <;> simp [turnR, Nat.add_comm]
  | inner ls lk lv ll lr =>
    cases r with
    | leaf => simp [Nat.add_comm]
    | inner rs rk rv rl rr =>
      by_cases h : rs ≤ delta * ls
      · have : ¬ rs > delta * ls := by omega
        simp [h, this]; omega
      · have : rs > delta * ls := by omega
        simp only [h, this, ite_true, ite_false]
        cases rl with
        | leaf => rfl
        | inner rls rlk rlv rll rlr =>
          cases rr with
          | leaf => rfl
          | inner rrs rrk rrv rrl rrr => simp only [turnR]; split <;> simp <;> omega

/-- `insert_aux` with a value that doesn't ask for the old one. -/
def insert [Ord α] (k : α) (v : β k) : Impl α β → Impl α β
  | .leaf => .inner 1 k v .leaf .leaf
  | .inner sz k' v' l r =>
    match compare k k' with
    | .lt => balanceL k' v' (insert k v l) r
    | .gt => balanceR k' v' l (insert k v r)
    | .eq => .inner sz k v l r

theorem insert_eq [Ord α] (k : α) (v : β k) (t : Impl α β) : insert k v t = insert! k v t := by
  induction t with
  | leaf => rfl
  | inner sz k' v' l r hl hr =>
    simp only [insert, insert!, balanceL_eq, balanceR_eq, hl, hr]
    cases compare k k' <;> rfl

/-- `insert_aux` where the value is made of the one that an equal key has. -/
def insertWith {γ : Type v} [Ord α] (k : α) (v : Option γ → γ) : Impl α (fun _ => γ) → Impl α (fun _ => γ)
  | .leaf => .inner 1 k (v none) .leaf .leaf
  | .inner sz k' v' l r =>
    match compare k k' with
    | .lt => balanceL k' v' (insertWith k v l) r
    | .gt => balanceR k' v' l (insertWith k v r)
    | .eq => .inner sz k (v (some v')) l r

/-- A key makes a balanced tree one larger at most, and leaves it balanced. -/
theorem insertWith_grows {γ : Type v} [Ord α] (k : α) (v : Option γ → γ) (t : Impl α (fun _ => γ)) (h : t.Balanced) :
    (insertWith k v t).Balanced ∧ t.size ≤ (insertWith k v t).size ∧ (insertWith k v t).size ≤ t.size + 1 := by
  induction t with
  | leaf => exact ⟨balanced_one_leaf_leaf, Nat.zero_le _, Nat.le_refl _⟩
  | inner sz k' v' l r hl hr =>
    obtain ⟨bl, gl, ul⟩ := hl h.left
    obtain ⟨br, gr, ur⟩ := hr h.right
    have e := h.eq
    have a := h.at_root
    unfold insertWith
    simp only [balanceL_eq, balanceR_eq]
    cases hc : compare k k' with
    | lt =>
      have p : BalanceLErasePrecond (insertWith k v l).size r.size := by
        revert a gl ul; generalize (insertWith k v l).size = n; intro a gl ul
        simp only [BalancedAtRoot, BalanceLErasePrecond, delta] at *; omega
      have s := size_balanceL! (k := k') (v := v') bl h.right p
      refine ⟨balanced_balanceL! bl h.right p, ?_⟩
      show sz ≤ _ ∧ _ ≤ sz + 1
      rw [s, e]; omega
    | gt =>
      have p : BalanceLErasePrecond (insertWith k v r).size l.size := by
        revert a gr ur; generalize (insertWith k v r).size = n; intro a gr ur
        simp only [BalancedAtRoot, BalanceLErasePrecond, delta] at *; omega
      have s := size_balanceR! (k := k') (v := v') h.left br p
      refine ⟨balanced_balanceR! h.left br p, ?_⟩
      show sz ≤ _ ∧ _ ≤ sz + 1
      rw [s, e]; omega
    | eq => exact ⟨balanced_inner_iff.mpr (balanced_inner_iff.mp h), Nat.le_refl _, Nat.le_succ _⟩

theorem insertWith_eq {γ : Type v} [Ord α] (k : α) (v : Option γ → γ) (t : Impl α (fun _ => γ)) (h : t.Balanced) :
    insertWith k v t = (Const.alter k (fun old => some (v old)) t h).impl := by
  induction t with
  | leaf => rfl
  | inner sz k' v' l r hl hr =>
    obtain ⟨bl, gl, ul⟩ := insertWith_grows k v l h.left
    obtain ⟨br, gr, ur⟩ := insertWith_grows k v r h.right
    have a := h.at_root
    unfold insertWith Const.alter
    simp only [balanceL_eq, balanceR_eq]
    cases hc : compare k k' with
    | lt =>
      have p : BalanceLErasePrecond (insertWith k v l).size r.size := by
        revert a gl ul; generalize (insertWith k v l).size = n; intro a gl ul
        simp only [BalancedAtRoot, BalanceLErasePrecond, delta] at *; omega
      simp only [balance_eq_balance!, ← hl h.left, balanceL!_eq_balance! bl h.right p]
    | gt =>
      have p : BalanceLErasePrecond (insertWith k v r).size l.size := by
        revert a gr ur; generalize (insertWith k v r).size = n; intro a gr ur
        simp only [BalancedAtRoot, BalanceLErasePrecond, delta] at *; omega
      simp only [balance_eq_balance!, ← hr h.right, balanceR!_eq_balance! h.left br p]
    | eq => rfl

/-- `take_min` of the inner node `inner sz k v l r`: its smallest key with the value, and the rest. -/
def takeMin (k : α) (v : β k) : Impl α β → Impl α β → RawView α β
  | .leaf, r => ⟨k, v, r⟩
  | .inner _ k' v' l' r', r =>
    let d := takeMin k' v' l' r'
    ⟨d.k, d.v, balanceR k v d.tree r⟩

theorem takeMin_eq (k : α) (v : β k) (l r : Impl α β) : takeMin k v l r = minView! k v l r := by
  induction l generalizing k v r with
  | leaf => rfl
  | inner _ k' v' l' r' hl _ => simp only [takeMin, minView!, balanceR_eq]; rw [hl]

/-- `take_max`. -/
def takeMax (k : α) (v : β k) (l : Impl α β) : Impl α β → RawView α β
  | .leaf => ⟨k, v, l⟩
  | .inner _ k' v' l' r' =>
    let d := takeMax k' v' l' r'
    ⟨d.k, d.v, balanceL k v l d.tree⟩

theorem takeMax_eq (k : α) (v : β k) (l r : Impl α β) : takeMax k v l r = maxView! k v l r := by
  induction r generalizing k v l with
  | leaf => rfl
  | inner _ k' v' l' r' _ hr => simp only [takeMax, maxView!, balanceL_eq]; rw [hr]

/-- `glue`. -/
def glue (l r : Impl α β) : Impl α β :=
  match l, r with
  | .leaf, r => r
  | l, .leaf => l
  | l@(.inner ls lk lv ll lr), r@(.inner rs rk rv rl rr) =>
    if ls < rs then
      let d := takeMin rk rv rl rr
      balanceL d.k d.v l d.tree
    else
      let d := takeMax lk lv ll lr
      balanceR d.k d.v d.tree r

theorem glue_eq (l r : Impl α β) : glue l r = glue! l r := by
  cases l with
  | leaf => cases r <;> rfl
  | inner =>
    cases r with
    | leaf => rfl
    | inner => simp only [glue, glue!, balanceL_eq, balanceR_eq]; rw [takeMin_eq, takeMax_eq]

/-- `insert_min`. -/
def insertMin (k : α) (v : β k) : Impl α β → Impl α β
  | .leaf => .inner 1 k v .leaf .leaf
  | .inner _ k' v' l r => balanceL k' v' (insertMin k v l) r

theorem insertMin_eq (k : α) (v : β k) (t : Impl α β) : insertMin k v t = insertMin! k v t := by
  induction t with
  | leaf => rfl
  | inner _ _ _ l _ hl _ => simp only [insertMin, insertMin!, balanceL_eq, hl]

/-- `insert_max`. -/
def insertMax (k : α) (v : β k) : Impl α β → Impl α β
  | .leaf => .inner 1 k v .leaf .leaf
  | .inner _ k' v' l r => balanceR k' v' l (insertMax k v r)

theorem insertMax_eq (k : α) (v : β k) (t : Impl α β) : insertMax k v t = insertMax! k v t := by
  induction t with
  | leaf => rfl
  | inner _ _ _ _ r _ hr => simp only [insertMax, insertMax!, balanceR_eq, hr]

/-- `link`. -/
def link (k : α) (v : β k) (l r : Impl α β) : Impl α β :=
  match l, r with
  | .leaf, r => insertMin k v r
  | l, .leaf => insertMax k v l
  | l@(.inner ls lk lv ll lr), r@(.inner rs rk rv rl rr) =>
    if rs > delta * ls then balanceL rk rv (link k v l rl) rr
    else if ls > delta * rs then balanceR lk lv ll (link k v lr r)
    else .inner (ls + rs + 1) k v l r
termination_by sizeOf l + sizeOf r

theorem link_eq (k : α) (v : β k) (l r : Impl α β) : link k v l r = link! k v l r := by
  fun_induction link k v l r with
  | case1 r => simp [link!, insertMin_eq]
  | case2 l h => cases l <;> simp_all [link!, insertMax_eq]
  | case3 ls lk lv ll lr rs rk rv rl rr h ih => rw [link!, balanceL_eq, ih]; split <;> first | rfl | omega
  | case4 ls lk lv ll lr rs rk rv rl rr h h' ih =>
    rw [link!, balanceR_eq, ih]; repeat' split
    all_goals first | rfl | omega
  | case5 ls lk lv ll lr rs rk rv rl rr h h' =>
    rw [link!]; repeat' split
    all_goals first | omega | (simp only [Impl.size]; congr 1; omega)

/-- `link2`. -/
def link2 (l r : Impl α β) : Impl α β :=
  match l, r with
  | .leaf, r => r
  | l, .leaf => l
  | l@(.inner ls lk lv ll lr), r@(.inner rs rk rv rl rr) =>
    if rs > delta * ls then balanceL rk rv (link2 l rl) rr
    else if ls > delta * rs then balanceR lk lv ll (link2 lr r)
    else glue l r
termination_by sizeOf l + sizeOf r

theorem link2_eq (l r : Impl α β) : link2 l r = link2! l r := by
  fun_induction link2 l r with
  | case1 r => simp [link2!]
  | case2 l h => cases l <;> simp_all [link2!]
  | case3 ls lk lv ll lr rs rk rv rl rr h ih => rw [link2!, balanceL_eq, ih]; split <;> first | rfl | omega
  | case4 ls lk lv ll lr rs rk rv rl rr h h' ih =>
    rw [link2!, balanceR_eq, ih]; repeat' split
    all_goals first | rfl | omega
  | case5 ls lk lv ll lr rs rk rv rl rr h h' =>
    rw [link2!, glue_eq]; repeat' split
    all_goals first | rfl | omega

/-- `filter_aux`. -/
def filter (keep : (a : α) → β a → Bool) : Impl α β → Impl α β
  | .leaf => .leaf
  | .inner _ k v l r =>
    if keep k v then link k v (filter keep l) (filter keep r) else link2 (filter keep l) (filter keep r)

theorem filter_eq [Ord α] (keep : (a : α) → β a → Bool) (t : Impl α β) : filter keep t = filter! keep t := by
  induction t with
  | leaf => rfl
  | inner _ k v l r hl hr => simp only [filter, filter!, link_eq, link2_eq, hl, hr]; cases keep k v <;> rfl

/-- `erase_aux`. -/
def erase [Ord α] (k : α) : Impl α β → Impl α β
  | .leaf => .leaf
  | .inner _ k' v' l r =>
    match compare k k' with
    | .lt => balanceR k' v' (erase k l) r
    | .gt => balanceL k' v' l (erase k r)
    | .eq => glue l r

theorem erase_eq [Ord α] (k : α) (t : Impl α β) : erase k t = erase! k t := by
  induction t with
  | leaf => rfl
  | inner _ k' _ l r hl hr =>
    simp only [erase, erase!, balanceL_eq, balanceR_eq, glue_eq, hl, hr]
    cases compare k k' <;> rfl

#print axioms insert_eq
#print axioms insertWith_eq
#print axioms erase_eq
#print axioms filter_eq

end TreeMaps
