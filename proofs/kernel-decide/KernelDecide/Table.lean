import KernelDecide.Copies
/-!
# Terms by numbers

A term's parts are shared, and written out it can have far more of them than in memory. So the checker has them in a table, each once, parts first, and never makes a term: which one a
number stands for (`Table.tm`) is only spoken of in proofs.
-/
namespace Rules

inductive Node where
  | bvar (i : Nat)
  | sort (l : Nat)
  | const (c ls : Nat)
  | num (n : Nat)
  | str (s : Nat)
  | app (f a : Nat)
  | lam (t b : Nat)
  | pi (t b : Nat)
  | letE (t v b : Nat)
  | proj (s i x : Nat)
  | data (m x : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Whether its parts are before `i`. -/
def Node.before (i : Nat) : Node → Bool
  | .app f a => f < i && a < i
  | .lam t b | .pi t b => t < i && b < i
  | .letE t v b => t < i && v < i && b < i
  | .proj _ _ x | .data _ x => x < i
  | _ => true

/-- The variables that it names, as the bits of a number, by those of its parts. -/
def Node.mask (m : Nat → Nat) : Node → Nat
  | .bvar i => 1 <<< i
  | .app f a => m f ||| m a
  | .lam t b | .pi t b => m t ||| (m b >>> 1)
  | .letE t v b => m t ||| m v ||| (m b >>> 1)
  | .proj _ _ x | .data _ x => m x
  | _ => 0

/-- The term, by those of its parts. -/
def Node.tm (T : Nat → Tm) : Node → Tm
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .num n => .num n
  | .str s => .str s
  | .app f a => .app (T f) (T a)
  | .lam t b => .lam (T t) (T b)
  | .pi t b => .pi (T t) (T b)
  | .letE t v b => .letE (T t) (T v) (T b)
  | .proj s i x => .proj s i (T x)
  | .data m x => .data m (T x)

structure Table where
  nodes : Array Node
  masks : Array Nat

/-- What a number stands for. (One without a node, or whose parts aren't before it, stands for a type that nobody asks about.) -/
def Table.view (t : Table) (i : Nat) : Node := match t.nodes[i]? with
  | some n => if n.before i then n else .sort 0
  | none => .sort 0

theorem Table.view_before (t : Table) (i : Nat) : (t.view i).before i = true := by
  unfold Table.view; split
  · split
    · assumption
    · rfl
  · rfl

/-- The term with this number. -/
def Table.tm (t : Table) (i : Nat) : Tm := match _h : t.view i with
  | .bvar j => .bvar j
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .num n => .num n
  | .str s => .str s
  | .app f a => .app (t.tm f) (t.tm a)
  | .lam a b => .lam (t.tm a) (t.tm b)
  | .pi a b => .pi (t.tm a) (t.tm b)
  | .letE a v b => .letE (t.tm a) (t.tm v) (t.tm b)
  | .proj s j x => .proj s j (t.tm x)
  | .data m x => .data m (t.tm x)
termination_by i
decreasing_by all_goals (have b := t.view_before i; rw [_h] at b; simp [Node.before] at b; omega)

theorem Table.tm_eq (t : Table) (i : Nat) : t.tm i = (t.view i).tm t.tm := by
  rw [Table.tm.eq_1]
  split <;> (rename_i h; rw [h]; rfl)

def Table.mask (t : Table) (i : Nat) : Nat := (t.masks[i]?).getD 0

/-- Whether the masks are those of the nodes. -/
def Table.good (t : Table) : Bool := t.masks.size == t.nodes.size && (List.range t.nodes.size).all fun i => t.mask i == (t.view i).mask t.mask

theorem Table.mask_eq {t : Table} (g : t.good = true) (i : Nat) : t.mask i = (t.view i).mask t.mask := by
  simp only [Table.good, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at g
  by_cases h : i < t.nodes.size
  · exact g.2 i h
  · have h1 : t.nodes[i]? = none := Array.getElem?_eq_none (by omega)
    have h2 : t.masks[i]? = none := Array.getElem?_eq_none (by omega)
    simp [Table.mask, Table.view, h1, h2, Node.mask]

/-- `v` is a loose variable of the term. -/
def Tm.Loose : Nat → Tm → Prop
  | v, .bvar i => i = v
  | _, .sort _ | _, .const .. | _, .num _ | _, .str _ => False
  | v, .app f a => f.Loose v ∨ a.Loose v
  | v, .lam t b | v, .pi t b => t.Loose v ∨ b.Loose (v + 1)
  | v, .letE t w b => t.Loose v ∨ w.Loose v ∨ b.Loose (v + 1)
  | v, .proj _ _ x | v, .data _ x => x.Loose v

theorem Table.loose {t : Table} (g : t.good = true) : ∀ (i v : Nat), (t.tm i).Loose v → (t.mask i).testBit v = true := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro v h
    rw [t.tm_eq] at h
    rw [Table.mask_eq g]
    have b := t.view_before i
    cases hv : t.view i with
    | bvar j => rw [hv] at h; simp only [Node.tm, Tm.Loose] at h; subst h; simp [Node.mask, Nat.testBit_shiftLeft]
    | app f a =>
      rw [hv] at h b; simp only [Node.tm, Tm.Loose, Node.before, Bool.and_eq_true, decide_eq_true_eq] at h b
      simp only [Node.mask, Nat.testBit_or, Bool.or_eq_true]
      exact h.imp (ih f b.1 v) (ih a b.2 v)
    | lam a c =>
      rw [hv] at h b; simp only [Node.tm, Tm.Loose, Node.before, Bool.and_eq_true, decide_eq_true_eq] at h b
      simp only [Node.mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight]
      exact h.imp (ih a b.1 v) fun h => by rw [Nat.add_comm]; exact ih c b.2 (v + 1) h
    | pi a c =>
      rw [hv] at h b; simp only [Node.tm, Tm.Loose, Node.before, Bool.and_eq_true, decide_eq_true_eq] at h b
      simp only [Node.mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight]
      exact h.imp (ih a b.1 v) fun h => by rw [Nat.add_comm]; exact ih c b.2 (v + 1) h
    | letE a w c =>
      rw [hv] at h b; simp only [Node.tm, Tm.Loose, Node.before, Bool.and_eq_true, decide_eq_true_eq] at h b
      simp only [Node.mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight]
      rcases h with h | h | h
      · exact .inl (.inl (ih a b.1.1 v h))
      · exact .inl (.inr (ih w b.1.2 v h))
      · exact .inr (by rw [Nat.add_comm]; exact ih c b.2 (v + 1) h)
    | proj s j x => rw [hv] at h b; simp only [Node.tm, Tm.Loose, Node.before, decide_eq_true_eq] at h b; exact ih x b v h
    | data m x => rw [hv] at h b; simp only [Node.tm, Tm.Loose, Node.before, decide_eq_true_eq] at h b; exact ih x b v h
    | _ => rw [hv] at h; exact h.elim

theorem Tm.below_of_loose : ∀ {t : Tm} {d : Nat}, (∀ v, t.Loose v → v < d) → t.Below d := by
  intro t
  induction t with
  | bvar i => intro d h; exact h i rfl
  | app f a ihf iha => intro d h; exact ⟨ihf fun v hv => h v (.inl hv), iha fun v hv => h v (.inr hv)⟩
  | lam t b iht ihb => intro d h; exact ⟨iht fun v hv => h v (.inl hv), ihb fun v hv => by cases v with | zero => omega | succ v => have := h v (.inr hv); omega⟩
  | pi t b iht ihb => intro d h; exact ⟨iht fun v hv => h v (.inl hv), ihb fun v hv => by cases v with | zero => omega | succ v => have := h v (.inr hv); omega⟩
  | letE t w b iht ihw ihb =>
    intro d h
    exact ⟨iht fun v hv => h v (.inl hv), ihw fun v hv => h v (.inr (.inl hv)), ihb fun v hv => by cases v with | zero => omega | succ v => have := h v (.inr (.inr hv)); omega⟩
  | proj s i x ih => intro d h; exact ih h
  | data m x ih => intro d h; exact ih h
  | _ => intro _ _; trivial

theorem Tm.names_of_loose {named : List Nat} : ∀ {t : Tm} {d : Nat}, (∀ v, t.Loose v → v < d ∨ (v - d) ∈ named) → t.NamesOf named d := by
  have up : ∀ {b : Tm} {d : Nat}, (∀ v, b.Loose (v + 1) → v < d ∨ (v - d) ∈ named) → ∀ v, b.Loose v → v < d + 1 ∨ (v - (d + 1)) ∈ named := by
    intro b d h v hv
    cases v with
    | zero => exact .inl (Nat.succ_pos d)
    | succ v => rcases h v hv with h | h
                · exact .inl (Nat.succ_lt_succ h)
                · exact .inr (by rw [Nat.add_sub_add_right]; exact h)
  intro t
  induction t with
  | bvar i => intro d h; exact h i rfl
  | app f a ihf iha => intro d h; exact ⟨ihf fun v hv => h v (.inl hv), iha fun v hv => h v (.inr hv)⟩
  | lam t b iht ihb => intro d h; exact ⟨iht fun v hv => h v (.inl hv), ihb (up fun v hv => h v (.inr hv))⟩
  | pi t b iht ihb => intro d h; exact ⟨iht fun v hv => h v (.inl hv), ihb (up fun v hv => h v (.inr hv))⟩
  | letE t w b iht ihw ihb => intro d h; exact ⟨iht fun v hv => h v (.inl hv), ihw fun v hv => h v (.inr (.inl hv)), ihb (up fun v hv => h v (.inr (.inr hv)))⟩
  | proj s i x ih => intro d h; exact ih h
  | data m x ih => intro d h; exact ih h
  | _ => intro _ _; trivial

/-- A term that names no variable is closed. -/
def Table.isClosed (t : Table) (i : Nat) : Bool := t.mask i == 0

theorem Table.closed {t : Table} (g : t.good = true) {i : Nat} (h : t.isClosed i = true) : (t.tm i).Closed := by
  refine Tm.below_of_loose fun v hv => ?_
  have := Table.loose g i v hv
  rw [Table.isClosed, beq_iff_eq] at h
  rw [h] at this; simp at this

/-- Whether the variables that a term names are among these. -/
def Table.names (t : Table) (i : Nat) (named : List Nat) : Bool := (List.range (t.mask i).log2.succ).all fun v => !(t.mask i).testBit v || named.contains v

theorem Table.names_ok {t : Table} (g : t.good = true) {i : Nat} {named : List Nat} (h : t.names i named = true) : (t.tm i).NamesOf named 0 := by
  refine Tm.names_of_loose fun v hv => .inr ?_
  have b := Table.loose g i v hv
  simp only [Table.names, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.contains_iff_mem] at h
  have lt : v < (t.mask i).log2.succ := by
    have : 2 ^ v ≤ t.mask i := Nat.ge_two_pow_of_testBit b
    have ne : t.mask i ≠ 0 := by have := Nat.two_pow_pos v; omega
    exact Nat.lt_succ_of_le ((Nat.le_log2 ne).2 this)
  rcases h v lt with h | h
  · rw [b] at h; cases h
  · simpa using h

end Rules
