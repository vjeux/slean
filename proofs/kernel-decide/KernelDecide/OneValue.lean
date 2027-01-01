import KernelDecide.Objects
/-! # Whether two words have one value (`Machine::same`), once all that has to be computed for it is there -/
open Std
namespace Rules
variable {O : Type} {P : Program Nat O}

/-- The objects that were found to have one value, two by two. -/
def Found (P : Program Nat O) (m : Mem) : Type := { s : HashSet (Nat × Nat) // ∀ x, s.contains x = true → OneValue P m.abs.heap (.words (.ref x.1) (.ref x.2)) }

def Found.none (P : Program Nat O) (m : Mem) : Found P m := ⟨{}, fun x h => by simp at h⟩

def Found.add {m : Mem} (s : Found P m) (x y : Nat) (h : OneValue P m.abs.heap (.words (.ref x) (.ref y))) : Found P m := ⟨s.1.insert (x, y), fun z hz => by
  rw [HashSet.contains_insert, Bool.or_eq_true] at hz
  rcases hz with e | hz
  · have := eq_of_beq e; subst this; exact h
  · exact s.2 z hz⟩

/-- `n`: more steps than there are parts. -/
def Mem.oneValue (m : Mem) (P : Program Nat O) : Nat → Found P m → (two : Two) → Found P m × Option (PLift (OneValue P m.abs.heap two))
  | n + 1, s, .words a b =>
    let to : OneValue P m.abs.heap (.words (m.now a) (m.now b)) → OneValue P m.abs.heap (.words a b) := .follow (m.now_ok a) (m.now_ok b)
    if h : m.now a = m.now b ∧ m.now a ≠ .hole then (s, some ⟨to (by rw [← h.1]; exact .word h.2)⟩) else
    match hx : m.now a, hy : m.now b with
    | .ref x, .ref y =>
      if h : s.1.contains (x, y) = true then (s, some ⟨to (by rw [hx, hy]; exact s.2 _ h)⟩) else
      match ex : m.heap[x]?, ey : m.heap[y]? with
      | some (.number p), some (.number q) => if h : p = q then (s, some ⟨to (by rw [hx, hy]; exact .number (.long ex) (.long (h ▸ ey)))⟩) else (s, none)
      | some (.con c as), some (.con d bs) => if h : c = d then match m.oneValue P n s (.fields c 0 as bs) with
          | (s, some ⟨all⟩) => have is : OneValue P m.abs.heap (.words (.ref x) (.ref y)) := .con ex (h ▸ ey) all
            (s.add x y is, some ⟨to (by rw [hx, hy]; exact is)⟩)
          | (s, none) => (s, none)
        else (s, none)
      | _, _ => (s, none)
    | _, _ => (s, none)
  | n + 1, s, .fields c k (a :: as) (b :: bs) =>
    if h : P.proofs c k = true then match m.oneValue P n s (.fields c (k + 1) as bs) with
      | (s, some ⟨more⟩) => (s, some ⟨.proof h more⟩)
      | (s, none) => (s, none)
    else match m.oneValue P n s (.words a b) with
      | (s, some ⟨is⟩) => match m.oneValue P n s (.fields c (k + 1) as bs) with
        | (s, some ⟨more⟩) => (s, some ⟨.cons is more⟩)
        | (s, none) => (s, none)
      | (s, none) => (s, none)
  | _, s, .fields _ _ [] [] => (s, some ⟨.nil⟩)
  | _, s, _ => (s, none)

/-- What the machine had to compute for it, one after the other, until something runs. -/
def Mem.asks (m : Mem) (P : Program Nat O) (pc base : Nat) : List Word → Err Got
  | [] => .ok (.is m .hole)
  | w :: ws => do match ← m.value P pc base w with
    | .is m' _ => m'.asks P pc base ws
    | .runs m' md => do
      need ws.isEmpty "something runs, and more is asked for"
      .ok (.runs m' md)

theorem Mem.asks_ok {pc base : Nat} : ∀ {ws : List Word} {m : Mem} {g : Got}, m.asks P pc base ws = .ok g → match g with
    | .is m' _ => Steps P (m.abs, .code pc base) (m'.abs, .code pc base) ∧ m'.stack = m.stack
    | .runs m' md => Steps P (m.abs, .code pc base) (m'.abs, md)
  | [], m, g, h => by cases h; exact ⟨.none, rfl⟩
  | w :: ws, m, g, h => by
    obtain ⟨g1, h1, h⟩ := bind_ok h
    have v := Mem.value_ok h1
    cases g1 with
    | is m1 w1 =>
      have q := Mem.asks_ok (ws := ws) h
      cases g with
      | is m2 w2 => exact ⟨v.1.trans q.1, q.2.trans v.2.2.1⟩
      | runs m2 md => exact v.1.trans q
    | runs m1 md =>
      obtain ⟨_, _, h⟩ := bind_ok h
      cases h; exact v

end Rules
