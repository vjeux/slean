import KernelDecide.Memory
/-! # Words, calls and copies in a run that's followed -/
open Std
namespace Rules
variable {O : Type} {P : Program Nat O}

/-! ## What a word is by now -/

/-- What waited there has this value (`value_of`): `n` is more than there are steps. -/
def follow (h : HashMap Nat (Obj Nat)) : Nat → Word → Word
  | n + 1, .ref a => match h[a]? with
    | some (.was x) => follow h n x
    | _ => .ref a
  | _, w => w

theorem follow_ok {h : HashMap Nat (Obj Nat)} : ∀ (n : Nat) (w : Word), Follow (fun a => h[a]?) w (follow h n w)
  | 0, w => by cases w <;> exact .here
  | n + 1, w => by
    cases w with
    | ref a =>
      simp only [follow]
      split
      · rename_i x e; exact .was e (follow_ok n x)
      · exact .here
    | _ => exact .here

/-- (No chain is as long.) -/
def far : Nat := 1 <<< 40

theorem value_of_obj {h : Heap Nat} {a : Nat} {o : Obj Nat} (e : h a = some o) (is : o.isValue = true) : IsValue h (.ref a) := by
  refine ⟨o, e, ?_, ?_, ?_⟩
  · intro x h; subst h; cases is
  · intro f as b h; subst h; cases is
  · intro k b h; subst h; cases is

/-- What a word is, if it has its value. -/
def Mem.isValue (m : Mem) : Word → Bool
  | .ref a => match m.heap[a]? with
    | some o => o.isValue
    | none => false
  | _ => true

theorem Mem.isValue_ok {m : Mem} {w : Word} (h : m.isValue w = true) : IsValue m.abs.heap w := by
  cases w with
  | ref a =>
    simp only [Mem.isValue] at h
    split at h
    · rename_i o e; exact value_of_obj e h
    · cases h
  | _ => trivial

/-- The number that a word is. -/
def Mem.number? (m : Mem) : Word → Option Nat
  | .num n => some n
  | .ref a => match m.heap[a]? with
    | some (.number n) => some n
    | _ => none
  | _ => none

theorem Mem.number_ok {m : Mem} {w : Word} {n : Nat} (h : m.number? w = some n) : IsNumber m.abs.heap n w := by
  cases w with
  | num k => cases h; exact .small
  | ref a =>
    simp only [Mem.number?] at h
    split at h
    · rename_i e; cases h; exact .long e
    · cases h
  | _ => cases h

/-- The constructor that a word is, and its fields. -/
def Mem.con? (m : Mem) : Word → Option (Nat × List Word)
  | .con0 _ c => some (c, [])
  | .ref a => match m.heap[a]? with
    | some (.con c ws) => some (c, ws)
    | _ => none
  | _ => none

theorem Mem.con_ok {m : Mem} {w : Word} {c : Nat} {ws : List Word} (h : m.con? w = some (c, ws)) : IsCon m.abs.heap w c ws := by
  cases w with
  | con0 k d => cases h; exact .small
  | ref a =>
    simp only [Mem.con?] at h
    split at h
    · rename_i e; cases h; exact .object e
    · cases h
  | _ => cases h

/-! ## Variables -/

/-- The words of these variables. -/
def Mem.args (m : Mem) (base : Nat) : List Nat → Err (List Word)
  | [] => .ok []
  | x :: xs => do
    let w ← get m.stack[base + x]? "no such variable"
    let ws ← m.args base xs
    .ok (w :: ws)

theorem Mem.get_ok {m : Mem} {base x : Nat} {w : Word} (h : m.stack[base + x]? = some w) : (m.abs.stack.drop base)[x]? = some w := by
  rw [List.getElem?_drop]; simpa [Mem.abs] using h

theorem Mem.args_ok {m : Mem} {base : Nat} : ∀ {xs : List Nat} {ws : List Word}, m.args base xs = .ok ws → At (m.abs.stack.drop base) xs ws
  | [], ws, h => by cases h; rfl
  | x :: xs, ws, h => by
    obtain ⟨w, h1, h⟩ := bind_ok h
    obtain ⟨ws', h2, h⟩ := bind_ok h
    cases h
    have := Mem.args_ok h2
    simp only [At, List.map_cons, Mem.get_ok (Rules.get_ok h1)] at this ⊢
    rw [this]

/-- The variable `x` gets the word. -/
def Mem.set (m : Mem) (base x : Nat) (w : Word) : Mem := { m with stack := m.stack.setIfInBounds (base + x) w }

theorem Mem.set_abs (m : Mem) (base x : Nat) (w : Word) : (m.set base x w).abs = { m.abs with stack := m.abs.stack.set (base + x) w } := by
  simp [Mem.set, Mem.abs]

/-! ## A function begins -/

def Mem.enter (m : Mem) (P : Program Nat O) (f pc : Nat) : Err (Mem × Mode) := do
  let base := m.stack.size - P.params f
  need (m.stack.size ≤ base + P.vars f) "fewer variables than parameters"
  .ok ({ m with stack := m.stack ++ Array.replicate (base + P.vars f - m.stack.size) Word.hole }, .code pc base)

theorem Mem.enter_ok {m m' : Mem} {f pc : Nat} {md : Mode} (h : m.enter P f pc = .ok (m', md)) : (m'.abs, md) = m.abs.enter P f pc := by
  obtain ⟨_, h1, h⟩ := bind_ok h
  have l := of_decide_eq_true (need_ok h1)
  cases h
  have hs : m.abs.stack.length = m.stack.size := by simp [Mem.abs]
  simp only [State.enter, resize, hs]
  have : (m.stack ++ Array.replicate (m.stack.size - P.params f + P.vars f - m.stack.size) Word.hole).toList =
      List.take (m.stack.size - P.params f + P.vars f) m.abs.stack ++ List.replicate (m.stack.size - P.params f + P.vars f - m.stack.size) Word.hole := by
    rw [Array.toList_append, Array.toList_replicate, List.take_of_length_le (by rw [hs]; exact l)]; rfl
  simp only [Mem.abs] at this ⊢
  rw [this]

/-- The function whose number is `f` begins. -/
def Mem.begin (m : Mem) (P : Program Nat O) (f : Nat) : Err (Mem × Mode) := do
  let pc ← get (P.start f) "a function without code"
  m.enter P f pc

theorem Mem.begin_ok {m m' : Mem} {f : Nat} {md : Mode} (h : m.begin P f = .ok (m', md)) : ∃ pc, P.start f = some pc ∧ (m'.abs, md) = m.abs.enter P f pc := by
  obtain ⟨pc, h1, h⟩ := bind_ok h
  exact ⟨pc, Rules.get_ok h1, Mem.enter_ok h⟩

/-! ## Arguments for a function -/

/-- `w` gets as arguments what's on the stack from `low` on (`apply`). -/
def Mem.apply (m : Mem) (P : Program Nat O) (w : Word) (low : Nat) : Err (Mem × Mode) := do
  let .ref b := w | .error "arguments for what's no function"
  let some (.closure g its) := m.heap[b]? | .error "arguments for what's no function"
  need (low ≤ m.stack.size) "no such place"
  let args := (m.stack.extract low m.stack.size).toList
  let all := its.length + args.length
  if all < P.params g then
    let (m', a) ← ({ m with stack := m.stack.extract 0 low } : Mem).new (.closure g (its ++ args)) all
    .ok (m', .gives (.ref a))
  else if all = P.params g then
    ({ m with stack := m.stack.extract 0 low ++ (its ++ args).toArray } : Mem).begin P g
  else
    need (its.length < P.params g) "a function with all its arguments"
    let k := P.params g - its.length
    ({ m with stack := m.stack.extract 0 low ++ (args.drop k ++ (its ++ args.take k)).toArray, waits := .more low :: m.waits } : Mem).begin P g

theorem split_at (s : Array Word) {low : Nat} (h : low ≤ s.size) : s.toList = (s.extract 0 low).toList ++ (s.extract low s.size).toList ∧ (s.extract 0 low).toList.length = low := by
  constructor
  · have a : (s.extract 0 low).toList = s.toList.take low := by simp [List.extract_eq_take_drop]
    have b : (s.extract low s.size).toList = s.toList.drop low := by
      rw [Array.toList_extract, List.extract_eq_take_drop, List.take_of_length_le (by simp)]
    rw [a, b, List.take_append_drop]
  · simp; omega

theorem Mem.apply_ok {m m' : Mem} {w : Word} {low : Nat} {md : Mode} (h : m.apply P w low = .ok (m', md)) : Applies P m.abs w low (m'.abs, md) := by
  unfold Mem.apply at h
  split at h
  case h_2 => cases h
  rename_i b
  split at h
  case h_2 => cases h
  rename_i g its there
  obtain ⟨_, h1, h⟩ := bind_ok h
  have l := of_decide_eq_true (need_ok h1)
  obtain ⟨e1, e2⟩ := split_at m.stack l
  dsimp only at h
  split at h
  · rename_i less
    obtain ⟨⟨m1, a⟩, h2, h⟩ := bind_ok h
    cases h
    obtain ⟨free, ab, _⟩ := Mem.new_ok h2
    have := Applies.few (P := P) (S := m.abs) (low := (m.stack.extract 0 low).toList) (args := (m.stack.extract low m.stack.size).toList) there e1 less free
    rw [e2] at this
    rw [ab]
    exact this
  · split at h
    · rename_i all
      obtain ⟨pc, start, e⟩ := Mem.begin_ok h
      have := Applies.all (P := P) (S := m.abs) (low := (m.stack.extract 0 low).toList) (args := (m.stack.extract low m.stack.size).toList) there e1 all start
      rw [e2] at this
      rw [e]
      simpa [Mem.abs] using this
    · rename_i n1 n2
      obtain ⟨_, h2, h⟩ := bind_ok h
      have few := of_decide_eq_true (need_ok h2)
      obtain ⟨pc, start, e⟩ := Mem.begin_ok h
      generalize ha : (m.stack.extract low m.stack.size).toList = args at *
      have := Applies.more (P := P) (S := m.abs) (low := (m.stack.extract 0 low).toList) (some_ := args.take (P.params g - its.length)) (others := args.drop (P.params g - its.length)) there
        (by rw [List.take_append_drop]; exact e1) (by rw [List.length_take]; omega) start
      rw [e2] at this
      rw [e]
      simpa [Mem.abs] using this

end Rules
