import KernelDecide.Decides
/-!
# The checker: whether a program keeps to the rules

The machine's program after a run, as it is: what's said here is found again from the terms alone, instruction by instruction. The checker is proved right: what it accepts keeps to the
rules (`Made`), so `decides` holds for that program.

Where the maker chooses (what's put into a function, what's a call of its own), the checker goes by what stands in the code: it looks at the next instruction and asks which rule can have
made it.
-/
namespace Rules
variable {O : Type}

abbrev Err := Except String

theorem bind_ok {α β : Type} {x : Err α} {f : α → Err β} {b : β} (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

def need (b : Bool) (s : String) : Err Unit := if b then .ok () else .error s

theorem need_ok {b : Bool} {s : String} {u : Unit} (h : need b s = .ok u) : b = true := by
  unfold need at h; split at h
  · assumption
  · cases h

def get {α : Type} (o : Option α) (s : String) : Err α := match o with
  | some a => .ok a
  | none => .error s

theorem get_ok {α : Type} {o : Option α} {s : String} {a : α} (h : get o s = .ok a) : o = some a := by
  cases o with
  | none => cases h
  | some b => cases h; rfl

/-- Whether every loose variable is below `d`. -/
def Tm.isBelow (d : Nat) : Tm → Bool
  | .bvar i => decide (i < d)
  | .sort _ | .const .. | .num _ | .str _ => true
  | .app f a => f.isBelow d && a.isBelow d
  | .lam t b | .pi t b => t.isBelow d && b.isBelow (d + 1)
  | .letE t v b => t.isBelow d && v.isBelow d && b.isBelow (d + 1)
  | .proj _ _ x | .data _ x => x.isBelow d

theorem Tm.isBelow_ok : ∀ {t : Tm} {d : Nat}, t.isBelow d = true → t.Below d := by
  intro t
  induction t with
  | bvar i => intro d h; exact show i < d from of_decide_eq_true h
  | app f a ihf iha => intro d h; simp only [isBelow, Bool.and_eq_true] at h; exact ⟨ihf h.1, iha h.2⟩
  | lam t b iht ihb => intro d h; simp only [isBelow, Bool.and_eq_true] at h; exact ⟨iht h.1, ihb h.2⟩
  | pi t b iht ihb => intro d h; simp only [isBelow, Bool.and_eq_true] at h; exact ⟨iht h.1, ihb h.2⟩
  | letE t v b iht ihv ihb => intro d h; simp only [isBelow, Bool.and_eq_true] at h; exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | proj s i x ih => intro d h; exact ih h
  | data m x ih => intro d h; exact ih h
  | _ => intro _ _; trivial

/-- Whether the loose variables from `d` on are among these. -/
def Tm.namesOf (named : List Nat) : Nat → Tm → Bool
  | d, .bvar i => decide (i < d) || named.contains (i - d)
  | _, .sort _ | _, .const .. | _, .num _ | _, .str _ => true
  | d, .app f a => f.namesOf named d && a.namesOf named d
  | d, .lam t b | d, .pi t b => t.namesOf named d && b.namesOf named (d + 1)
  | d, .letE t v b => t.namesOf named d && v.namesOf named d && b.namesOf named (d + 1)
  | d, .proj _ _ x | d, .data _ x => x.namesOf named d

theorem Tm.namesOf_ok {named : List Nat} : ∀ {t : Tm} {d : Nat}, t.namesOf named d = true → t.NamesOf named d := by
  intro t
  induction t with
  | bvar i => intro d h; simp only [namesOf, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h; exact h
  | app f a ihf iha => intro d h; simp only [namesOf, Bool.and_eq_true] at h; exact ⟨ihf h.1, iha h.2⟩
  | lam t b iht ihb => intro d h; simp only [namesOf, Bool.and_eq_true] at h; exact ⟨iht h.1, ihb h.2⟩
  | pi t b iht ihb => intro d h; simp only [namesOf, Bool.and_eq_true] at h; exact ⟨iht h.1, ihb h.2⟩
  | letE t v b iht ihv ihb => intro d h; simp only [namesOf, Bool.and_eq_true] at h; exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | proj s i x ih => intro d h; exact ih h
  | data m x ih => intro d h; exact ih h
  | _ => intro _ _; trivial

end Rules
