import KernelDecide.Words
/-!
# The run that's followed, instruction by instruction

What the machine wrote down of an instruction (`Told`) says which way it went where there are two: whether a call was found, and what it gave. Everything else is worked out here.
-/
open Std
namespace Rules
variable {O : Type} {P : Program Nat O}

/-- Numbers below this are words. -/
def small : Nat := 1 <<< 61

/-- The word for the number `n` (`number`). -/
def Mem.numeral (m : Mem) (n : Nat) : Err (Mem × Word) :=
  if n < small then .ok (m, .num n) else do
    let (m', a) ← m.new (.number n) (n.log2 / 64 + 1)
    .ok (m', .ref a)

theorem Mem.numeral_ok {m m' : Mem} {n : Nat} {w : Word} (h : m.numeral n = .ok (m', w)) :
    ∃ h', Number m.abs.heap n w h' ∧ m'.abs = { m.abs with heap := h' } ∧ m'.looked = m.looked ∧ m'.kept = m.kept ∧ m'.stack = m.stack ∧ m'.waits = m.waits := by
  unfold Mem.numeral at h
  split at h
  · cases h; exact ⟨_, .small, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨⟨m1, a⟩, h1, h⟩ := bind_ok h
    cases h
    obtain ⟨free, ab, l⟩ := Mem.new_ok h1
    exact ⟨_, .long free, ab, l⟩

theorem Mem.numeral_grows {m m' : Mem} {n : Nat} {w : Word} (h : m.numeral n = .ok (m', w)) : Grows m m' := by
  unfold Mem.numeral at h
  split at h
  · cases h; exact .refl m
  · obtain ⟨⟨m1, a⟩, h1, h⟩ := bind_ok h
    cases h
    exact Mem.new_grows h1

/-- A word as it is by now. -/
def Mem.now (m : Mem) (w : Word) : Word := follow m.heap far w

theorem Mem.now_ok (m : Mem) (w : Word) : Follow m.abs.heap w (m.now w) := follow_ok far w

theorem Mem.nows (m : Mem) : ∀ ws : List Word, All (Follow m.abs.heap) ws (ws.map m.now)
  | [] => .nil
  | w :: ws => .cons (m.now_ok w) (m.nows ws)

/-! ## What calls gave -/

/-- That the call of `f` with these gave `w`, if none of them is a hole by now. (The machine keeps fewer: what it finds has to be here.) -/
def Mem.keep (m : Mem) (f : Nat) (ws : List Word) (w : Word) : Mem :=
  let now := ws.map m.now
  if now.contains .hole then m else { m with kept := m.kept.insert (f, now) (w :: (m.kept[(f, now)]?).getD []) }

theorem Mem.keep_ok (m : Mem) (f : Nat) (ws : List Word) (w : Word) : Keeps m.abs.heap m.abs.kept (m.keep f ws w).abs.kept f ws w ∧
    (m.keep f ws w).heap = m.heap ∧ (m.keep f ws w).looked = m.looked ∧ (m.keep f ws w).stack = m.stack ∧ (m.keep f ws w).waits = m.waits ∧ (m.keep f ws w).next = m.next := by
  unfold Mem.keep
  dsimp only
  split
  · exact ⟨fun g bs y e => .inl e, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i nh
    refine ⟨fun g bs y e => ?_, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨l, e, hy⟩ := e
    simp only [HashMap.getElem?_insert] at e
    split at e
    · rename_i k
      have k := eq_of_beq k
      cases k; cases e
      rcases List.mem_cons.1 hy with rfl | hy
      · exact .inr ⟨rfl, rfl, m.nows ws, by simpa [List.contains_iff_mem] using nh⟩
      · cases hk : m.kept[(f, ws.map m.now)]? with
        | none => rw [hk] at hy; simp at hy
        | some l => rw [hk] at hy; exact .inl ⟨l, hk, hy⟩
    · exact .inl ⟨l, e, hy⟩

/-- Whether the call of `f` with these words, as they are by now, gave `w`. -/
def Mem.gave (m : Mem) (f : Nat) (ws : List Word) (w : Word) : Bool := match m.kept[(f, ws.map m.now)]? with
  | some l => l.contains w
  | none => false

theorem Mem.gave_ok {m : Mem} {f : Nat} {ws : List Word} {w : Word} (h : m.gave f ws w = true) : m.abs.kept f (ws.map m.now) w := by
  unfold Mem.gave at h
  split at h
  · rename_i l e; exact ⟨l, e, by simpa [List.contains_iff_mem] using h⟩
  · cases h

/-! ## Closed terms: what they are at their first look (`see`) -/

/-- The words of a closed constructor's fields, the closed terms among them met. -/
def Mem.fields (m : Mem) : List (Word ⊕ Nat) → Err (Mem × List Word)
  | [] => .ok (m, [])
  | .inl w :: xs => do
    let (m', ws) ← m.fields xs
    .ok (m', w :: ws)
  | .inr k :: xs => do
    let (m1, w) ← m.closed k
    let (m', ws) ← m1.fields xs
    .ok (m', w :: ws)

theorem Mem.fields_ok (pc base : Nat) : ∀ {xs : List (Word ⊕ Nat)} {m m' : Mem} {ws : List Word}, m.fields xs = .ok (m', ws) →
    (∀ n, Grows m n → ∀ k, .inr k ∈ xs → Names P n.abs pc k) →
    Steps P (m.abs, .code pc base) (m'.abs, .code pc base) ∧ Grows m m' ∧ All (fun x w => match x with | .inl y => w = y | .inr j => m'.abs.looked j = some w) xs ws
  | [], m, m', ws, h, _ => by cases h; exact ⟨.none, .refl m, .nil⟩
  | .inl w :: xs, m, m', ws, h, hn => by
    obtain ⟨⟨m1, ws'⟩, h1, h⟩ := bind_ok h
    cases h
    obtain ⟨s, g, a⟩ := Mem.fields_ok pc base h1 fun n g k m => hn n g k (List.mem_cons_of_mem _ m)
    exact ⟨s, g, .cons rfl a⟩
  | .inr k :: xs, m, m', ws, h, hn => by
    obtain ⟨⟨m1, w⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨m2, ws'⟩, h2, h⟩ := bind_ok h
    cases h
    obtain ⟨s1, g1, l⟩ := Mem.closed_ok (P := P) h1 pc base (hn m (.refl m) k (List.mem_cons_self ..))
    obtain ⟨s2, g2, a⟩ := Mem.fields_ok pc base h2 fun n g k m => hn n (g1.trans g) k (List.mem_cons_of_mem _ m)
    exact ⟨s1.trans s2, g1.trans g2, .cons (g2.looked k w l) a⟩

/-- The object `a` has the value `w`, and the closed term `k` has that word. -/
def Mem.became (m : Mem) (a k : Nat) (w : Word) : Mem := { m with heap := m.heap.insert a (.was w), looked := m.looked.insert k w }

theorem Mem.became_abs (m : Mem) (a k : Nat) (w : Word) :
    (m.became a k w).abs = { m.abs with heap := put m.abs.heap a (.was w), looked := upd m.abs.looked k (some w) } := by
  simp only [Mem.became, Mem.abs, insert_put, insert_upd]

/-- What the object `a`, the closed term `k`, is by its first look, if that's a value. -/
def Mem.see (m : Mem) (a k : Nat) : Look Nat → Err (Mem × Word)
  | .con c xs => do
    let (m1, ws) ← m.fields xs
    let (m2, b) ← m1.new (.con c ws) ws.length
    .ok (m2.became a k (.ref b), .ref b)
  | .number n => do
    let (m1, w) ← m.numeral n
    .ok (m1.became a k w, w)
  | .closure f => do
    let (m1, b) ← m.new (.closure f []) 0
    .ok (m1.became a k (.ref b), .ref b)
  | .is _ => .error "a closed term that a function gives"

theorem Mem.see_ok {m m' : Mem} {a k : Nat} {l : Look Nat} {w : Word} (h : m.see a k l = .ok (m', w)) (there : m.heap[a]? = some (.term k false)) (look : P.look k = some l)
    (pc base : Nat) : Steps P (m.abs, .code pc base) (m'.abs, .code pc base) ∧ m'.stack = m.stack ∧ m'.waits = m.waits ∧
    m'.abs.heap a = some (.was w) ∧ ∀ (b : Nat) (o : Obj Nat), b ≠ a → m.abs.heap b = some o → m'.abs.heap b = some o := by
  have was : ∀ (n : Mem) (w : Word), Grows m n → (n.became a k w).abs.heap a = some (.was w) ∧ ∀ (b : Nat) (o : Obj Nat), b ≠ a → m.abs.heap b = some o → (n.became a k w).abs.heap b = some o := by
    intro n w g
    rw [Mem.became_abs]
    exact ⟨by simp [put], fun b o ne e => by simp [put, ne]; exact g.heap b o e⟩
  cases l with
  | con c xs =>
    obtain ⟨⟨m1, ws⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨m2, b⟩, h2, h⟩ := bind_ok h
    cases h
    obtain ⟨s, g, al⟩ := Mem.fields_ok (P := P) pc base h1 fun n g j hj => .inr ⟨a, k, c, xs, g.heap a _ there, look, hj⟩
    obtain ⟨free, ab, hl, _, hs, hw⟩ := Mem.new_ok h2
    refine ⟨s.trans (.one ?_), hs.trans g.stack, hw.trans g.waits, was m2 _ (g.trans (Mem.new_grows h2))⟩
    rw [Mem.became_abs, ab]
    exact .see_con (g.heap a _ there) look al free
  | number n =>
    obtain ⟨⟨m1, w1⟩, h1, h⟩ := bind_ok h
    cases h
    obtain ⟨h', num, ab, _, _, hs, hw⟩ := Mem.numeral_ok h1
    refine ⟨.one ?_, hs, hw, was m1 _ (Mem.numeral_grows h1)⟩
    rw [Mem.became_abs, ab]
    exact .see_number there look num
  | closure f =>
    obtain ⟨⟨m1, b⟩, h1, h⟩ := bind_ok h
    cases h
    obtain ⟨free, ab, _, _, hs, hw⟩ := Mem.new_ok h1
    refine ⟨.one ?_, hs, hw, was m1 _ (Mem.new_grows h1)⟩
    rw [Mem.became_abs, ab]
    exact .see_closure there look free
  | is f => cases h

/-! ## What an instruction needs the value of -/

/-- What led to an object that waited leads to its value once it has one. -/
theorem chain {h h' : Heap Nat} {a k : Nat} {v : Word} {w y : Word} (f : Follow h w y) (hy : y = .ref a) (there : h a = some (.term k false)) (at_ : h' a = some (.was v))
    (rest : ∀ (b : Nat) (o : Obj Nat), b ≠ a → h b = some o → h' b = some o) : Follow h' w v := by
  induction f with
  | here => subst hy; exact .was at_ .here
  | @was b x y e _ ih =>
    have : b ≠ a := by rintro rfl; rw [there] at e; cases e
    exact .was (rest b _ this e) (ih hy)

theorem Follow.trans {h : Heap Nat} {a b c : Word} (f : Follow h a b) (f' : Follow h b c) : Follow h a c := by
  induction f with
  | here => exact f'
  | was e _ ih => exact .was e (ih f')

/-- What had its value has it still. -/
theorem Follow.still {h h' : Heap Nat} (k : ∀ (b : Nat) (x : Word), h b = some (.was x) → h' b = some (.was x)) {a b : Word} (f : Follow h a b) : Follow h' a b := by
  induction f with
  | here => exact .here
  | was e _ ih => exact .was (k _ _ e) ih

/-- The value of `w`, or the state in which it's being computed (`now!`). -/
inductive Got where
  | is (m : Mem) (w : Word)
  | runs (m : Mem) (md : Mode)

def Mem.value (m : Mem) (P : Program Nat O) (pc base : Nat) (w : Word) : Err Got :=
  let w := m.now w
  if m.isValue w then .ok (.is m w) else do
    let .ref a := w | .error "no value"
    match m.heap[a]? with
    | some (.later f as false) => do
      let (m', md) ← ({ m with heap := m.heap.insert a (.later f as true), stack := m.stack ++ as.toArray, waits := .later (.ref a) :: .again pc base :: m.waits } : Mem).begin P f
      .ok (.runs m' md)
    | some (.term k false) => do
      let l ← get (P.look k) "a closed term that nobody has looked at"
      match l with
      | .is f => do
        let (m', md) ← ({ m with heap := m.heap.insert a (.term k true), waits := .term k :: .later (.ref a) :: .again pc base :: m.waits } : Mem).begin P f
        .ok (.runs m' md)
      | l => do
        let (m', w) ← m.see a k l
        .ok (.is m' w)
    | _ => .error "it needs its own value"

theorem Mem.value_ok {m : Mem} {pc base : Nat} {w : Word} {g : Got} (h : m.value P pc base w = .ok g) :
    match g with
    | .is m' w' => Steps P (m.abs, .code pc base) (m'.abs, .code pc base) ∧ Follow m'.abs.heap w w' ∧ m'.stack = m.stack ∧
      ∀ (b : Nat) (x : Word), m.abs.heap b = some (.was x) → m'.abs.heap b = some (.was x)
    | .runs m' md => Steps P (m.abs, .code pc base) (m'.abs, md) := by
  unfold Mem.value at h
  dsimp only at h
  split at h
  · cases h; exact ⟨.none, m.now_ok w, rfl, fun _ _ h => h⟩
  · split at h
    case h_2 => cases h
    rename_i a hw
    split at h
    · rename_i f as there
      obtain ⟨⟨m', md⟩, h1, h⟩ := bind_ok h
      cases h
      obtain ⟨to, start, e⟩ := Mem.begin_ok h1
      refine .one ?_
      rw [e]
      have := Step.force (P := P) (S := m.abs) (pc := pc) (base := base) there start
      simpa [Mem.abs, insert_put] using this
    · rename_i k there
      obtain ⟨l, h1, h⟩ := bind_ok h
      have look := Rules.get_ok h1
      split at h
      · rename_i f
        obtain ⟨⟨m', md⟩, h2, h⟩ := bind_ok h
        cases h
        obtain ⟨to, start, e⟩ := Mem.begin_ok h2
        refine .one ?_
        rw [e]
        have := Step.force_term (P := P) (S := m.abs) (pc := pc) (base := base) there look start
        simpa [Mem.abs, insert_put] using this
      · obtain ⟨⟨m', w'⟩, h2, h⟩ := bind_ok h
        cases h
        obtain ⟨s, hs, _, at_, rest⟩ := Mem.see_ok h2 there look pc base
        refine ⟨s, chain (m.now_ok w) hw there at_ rest, hs, fun b x e => rest b _ ?_ e⟩
        rintro rfl; have there : m.abs.heap b = _ := there; rw [there] at e; cases e
    · cases h

/-- What waits is computed for a function that ends with it (`Ret`): nothing of the function is left. -/
def Mem.ret (m : Mem) (P : Program Nat O) (base : Nat) (w : Word) : Err (Mem × Mode) :=
  let w' := m.now w
  if m.isValue w' then .ok ({ m with stack := m.stack.extract 0 base }, .gives w') else do
    -- (an object that has become another one: the machine follows it first)
    let .ref a := w | .error "no value"
    match m.heap[a]? with
    | some (.later f as false) =>
      ({ m with heap := m.heap.insert a (.later f as true), stack := m.stack.extract 0 base ++ as.toArray, waits := .later (.ref a) :: m.waits } : Mem).begin P f
    | some (.term k false) => do
      let l ← get (P.look k) "a closed term that nobody has looked at"
      match l with
      | .is f => ({ m with heap := m.heap.insert a (.term k true), stack := m.stack.extract 0 base, waits := .term k :: .later (.ref a) :: m.waits } : Mem).begin P f
      | l => do
        let (m', w) ← m.see a k l
        let w := m'.now w
        need (m'.isValue w) "no value"
        .ok ({ m' with stack := m'.stack.extract 0 base }, .gives w)
    | _ => .error "it needs its own value"

theorem extract_take (s : Array Word) (n : Nat) : (s.extract 0 n).toList = s.toList.take n := by simp [List.extract_eq_take_drop]

theorem Mem.ret_ok {m m' : Mem} {pc base x : Nat} {w : Word} {md : Mode} (h : m.ret P base w = .ok (m', md)) (c : P.code pc = some (.ret x))
    (ex : (m.abs.stack.drop base)[x]? = some w) : Steps P (m.abs, .code pc base) (m'.abs, md) := by
  unfold Mem.ret at h
  dsimp only at h
  split at h
  · rename_i v
    cases h
    refine .one ?_
    have := Step.ret (P := P) (S := m.abs) c ex (m.now_ok w) (Mem.isValue_ok v)
    simpa [Mem.abs, extract_take] using this
  · split at h
    case h_2 => cases h
    rename_i a _
    split at h
    · rename_i f as there
      obtain ⟨to, start, e⟩ := Mem.begin_ok h
      refine .one ?_
      rw [e]
      have := Step.ret_force (P := P) (S := m.abs) c ex there start
      simpa [Mem.abs, insert_put, extract_take] using this
    · rename_i k there
      obtain ⟨l, h1, h⟩ := bind_ok h
      have look := Rules.get_ok h1
      split at h
      · rename_i f
        obtain ⟨to, start, e⟩ := Mem.begin_ok h
        refine .one ?_
        rw [e]
        have := Step.ret_force_term (P := P) (S := m.abs) c ex there look start
        simpa [Mem.abs, insert_put, extract_take] using this
      · obtain ⟨⟨m1, w1⟩, h2, h⟩ := bind_ok h
        obtain ⟨_, h3, h⟩ := bind_ok h
        cases h
        obtain ⟨s, hs, hw, at_, _⟩ := Mem.see_ok h2 there look pc base
        refine s.trans (.one ?_)
        have ex' : (m1.abs.stack.drop base)[x]? = some (.ref a) := by
          have : m1.abs.stack = m.abs.stack := by simp [Mem.abs, hs]
          rw [this]; exact ex
        have := Step.ret (P := P) (S := m1.abs) c ex' (.was at_ (m1.now_ok w1)) (Mem.isValue_ok (need_ok h3))
        simpa [Mem.abs, extract_take] using this
    · cases h

end Rules
