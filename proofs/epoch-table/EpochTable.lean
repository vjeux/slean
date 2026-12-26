/-! # The tables by number of `engines/slean-term/src/by_number.rs`

Each function as it is there, and the proof that an `EpochTable` answers as a map does, whatever is asked of it in whatever order
(`table_is_map`), and a `Sparse` as a map and two sets do (`sparse_is_maps`). A number is one of 32 bits. -/

namespace EpochTable

/-! ## `ByNumber`: a place for each number, in pages -/

/-- What's an overlay's number (`LOCAL_BIT`), and which it is there. -/
def isLocal (id : Nat) : Bool := decide (2 ^ 31 ≤ id)
def index (id : Nat) : Nat := id % 2 ^ 31

/-- The pages, those of a base's numbers and those of its overlay's: 64 places each, or not there yet. -/
def Pages (T : Type) : Type := Bool → Nat → Option (Nat → T)

variable {T V : Type}

/-- `ByNumber::get` -/
def Pages.get (t : Pages T) (id : Nat) : Option T :=
  (t (isLocal id) (index id / 64)).map fun page => page (index id % 64)

/-- `ByNumber::entry`, whose caller changes what's there by `f`: the pages then, and what was there. A new page's places hold `d`. -/
def Pages.entry (t : Pages T) (d : T) (id : Nat) (f : T → T) : Pages T × T :=
  let page := (t (isLocal id) (index id / 64)).getD fun _ => d
  let was := page (index id % 64)
  (fun l p => if l = isLocal id ∧ p = index id / 64 then some fun i => if i = index id % 64 then f was else page i else t l p, was)

/-! ## `EpochTable`: each entry with the epoch in which it was made -/

structure Table (V : Type) where
  epoch : Nat
  entries : Pages (Nat × V)

/-- `EpochTable::default` -/
def Table.new : Table V := { epoch := 1, entries := fun _ _ => none }

/-- `EpochTable::get` -/
def Table.get (t : Table V) (id : Nat) : Option V :=
  match t.entries.get id with
  | none => none
  | some (epoch, v) => if epoch = t.epoch then some v else none

/-- `EpochTable::entry`, whose caller changes what's there by `f`: the table then, and the value that was there. -/
def Table.update (t : Table V) (d : V) (id : Nat) (f : V → V) : Table V × V :=
  let now (x : Nat × V) : V := if x.1 = t.epoch then x.2 else d
  let (entries, was) := t.entries.entry (0, d) id fun x => (t.epoch, f (now x))
  ({ t with entries }, now was)

/-- `EpochTable::clear`: the next epoch, a number of 32 bits; after the last one a new table. -/
def Table.clear (t : Table V) : Table V :=
  if t.epoch + 1 = 2 ^ 32 then .new else { t with epoch := t.epoch + 1 }

/-! ## What is asked of it, and of a map -/

inductive Call (V : Type) where
  | get (id : Nat)
  | update (id : Nat) (f : V → V)
  | clear

/-- The number that a call names is one of 32 bits. -/
def Call.Fits : Call V → Prop
  | .get id | .update id _ => id < 2 ^ 32
  | .clear => True

/-- The table after a call, and what the call gives. -/
def Table.step (d : V) (t : Table V) : Call V → Table V × Option V
  | .get id => (t, t.get id)
  | .update id f => let (t, v) := t.update d id f; (t, some v)
  | .clear => (t.clear, none)

/-- The same call of a map from numbers to values. -/
def mapStep (d : V) (m : Nat → Option V) : Call V → (Nat → Option V) × Option V
  | .get id => (m, m id)
  | .update id f => let v := (m id).getD d; (fun q => if q = id then some (f v) else m q, some v)
  | .clear => (fun _ => none, none)

/-- What the calls give, one after the other. -/
def answers {S : Type} (step : S → Call V → S × Option V) (s : S) : List (Call V) → List (Option V)
  | [] => []
  | c :: cs => (step s c).2 :: answers step (step s c).1 cs

/-! ## The proof -/

/-- Two numbers have the same place only if they're the same. -/
theorem place_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (l : isLocal a = isLocal b)
    (p : index a / 64 = index b / 64) (i : index a % 64 = index b % 64) : a = b := by
  simp only [isLocal, index, decide_eq_decide] at *
  omega

/-- What's at a place: `d` where there's no page. -/
def Pages.look (t : Pages T) (d : T) (id : Nat) : T := (t.get id).getD d

theorem entry_was (t : Pages T) (d : T) (id : Nat) (f : T → T) : (t.entry d id f).2 = t.look d id := by
  cases h : t (isLocal id) (index id / 64) <;> simp [Pages.entry, Pages.look, Pages.get, h]

theorem get_entry (t : Pages T) (d : T) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (f : T → T) :
    (t.entry d a f).1.look d b = if b = a then f (t.look d a) else t.look d b := by
  by_cases h : b = a
  · subst h
    cases h : t (isLocal b) (index b / 64) <;> simp [Pages.entry, Pages.look, Pages.get, h]
  · by_cases p : isLocal b = isLocal a ∧ index b / 64 = index a / 64
    · have i : index b % 64 ≠ index a % 64 := fun i => h (place_inj hb ha p.1 p.2 i)
      cases q : t (isLocal a) (index a / 64) <;> simp [Pages.entry, Pages.look, Pages.get, h, p, i, q]
    · simp [Pages.entry, Pages.look, Pages.get, h, p]

/-- The table has the map's values: `m` says what `get` gives. No entry is of an epoch to come. -/
def Table.Is (t : Table V) (d : V) (m : Nat → Option V) : Prop :=
  0 < t.epoch ∧ ∀ id < 2 ^ 32, (t.entries.look (0, d) id).1 ≤ t.epoch ∧
    m id = if (t.entries.look (0, d) id).1 = t.epoch then some (t.entries.look (0, d) id).2 else none

theorem get_eq {t : Table V} {d : V} {m : Nat → Option V} (h : t.Is d m) {id : Nat} (hid : id < 2 ^ 32) : t.get id = m id := by
  obtain ⟨pos, h⟩ := h
  rw [(h id hid).2, Table.get, Pages.look]
  cases t.entries.get id with
  | none => simp; omega
  | some x => simp

theorem step_is {t : Table V} {d : V} {m : Nat → Option V} (h : t.Is d m) (c : Call V) (fits : c.Fits) :
    (t.step d c).2 = (mapStep d m c).2 ∧ (t.step d c).1.Is d (mapStep d m c).1 := by
  match c with
  | .get id => exact ⟨get_eq h fits, h⟩
  | .clear =>
    refine ⟨rfl, ?_⟩
    simp only [Table.step, mapStep, Table.clear]
    split
    · refine ⟨Nat.one_pos, fun id _ => ?_⟩
      simp [Table.new, Pages.look, Pages.get]
    · refine ⟨Nat.succ_pos _, fun id hid => ?_⟩
      have := (h.2 id hid).1
      have past : ¬(t.entries.look (0, d) id).1 = t.epoch + 1 := by omega
      exact ⟨Nat.le_succ_of_le this, by simp [past]⟩
  | .update id f =>
    have was := entry_was t.entries (0, d) id fun x => (t.epoch, f (if x.1 = t.epoch then x.2 else d))
    have same : (if (t.entries.look (0, d) id).1 = t.epoch then (t.entries.look (0, d) id).2 else d) = (m id).getD d := by
      rw [(h.2 id fits).2]
      split <;> rfl
    refine ⟨?_, h.1, fun q hq => ?_⟩
    · simp only [Table.step, mapStep, Table.update, was, same]
    · have e := get_entry t.entries (0, d) fits hq fun x => (t.epoch, f (if x.1 = t.epoch then x.2 else d))
      simp only [Table.step, mapStep, Table.update, e]
      by_cases hqi : q = id
      · simp [hqi, same]
      · simp only [hqi, ite_false]
        exact h.2 q hq

/-- Whatever is asked, one call after another, the table gives what a map gives. -/
theorem table_is_map (d : V) (cs : List (Call V)) (fits : ∀ c ∈ cs, c.Fits) :
    answers (Table.step d) .new cs = answers (mapStep d) (fun _ => none) cs := by
  have from_ : ∀ (cs : List (Call V)) (t : Table V) (m : Nat → Option V), (∀ c ∈ cs, c.Fits) → t.Is d m →
      answers (Table.step d) t cs = answers (mapStep d) m cs := by
    intro cs
    induction cs with
    | nil => intros; rfl
    | cons c cs ih =>
      intro t m fits h
      have s := step_is h c (fits c (List.mem_cons_self ..))
      rw [answers, answers, s.1, ih _ _ (fun c hc => fits c (List.mem_cons_of_mem _ hc)) s.2]
  refine from_ cs .new _ fits ⟨Nat.one_pos, fun id _ => ?_⟩
  simp [Table.new, Pages.look, Pages.get]

/-! ## `Sparse`: a value apart from its number's place, and two marks beside it -/

/-- `Sparse::FIRST` and `Sparse::SECOND` are `2 ^ k.bit`. -/
inductive Mark where
  | first
  | second

def Mark.bit : Mark → Nat
  | .first => 31
  | .second => 30

/-- A place is a number of 32 bits: the highest two are the marks, the others say where the value is, and one more. -/
structure Sparse (T : Type) where
  places : Pages Nat
  values : Array T

/-- `Sparse::default` -/
def Sparse.new : Sparse T := { places := fun _ _ => none, values := #[] }

/-- `Sparse::get` -/
def Sparse.get (t : Sparse T) (id : Nat) : Option T :=
  match t.places.get id with
  | none => none
  | some place => if place % 2 ^ 30 = 0 then none else t.values[place % 2 ^ 30 - 1]?

/-- `Sparse::has` -/
def Sparse.has (t : Sparse T) (id : Nat) (k : Mark) : Bool :=
  match t.places.get id with
  | none => false
  | some place => place &&& 2 ^ k.bit != 0

/-- `Sparse::mark`: the table then, and whether the number had the mark. -/
def Sparse.mark (t : Sparse T) (id : Nat) (k : Mark) : Sparse T × Bool :=
  let (places, was) := t.places.entry 0 id (· ||| 2 ^ k.bit)
  ({ t with places }, was &&& 2 ^ k.bit != 0)

/-- `Sparse::set`: the table then, and the value that was there. `none`: there are too many (`assert!`). -/
def Sparse.set (t : Sparse T) (id : Nat) (v : T) : Option (Sparse T × Option T) :=
  let values := t.values.push v
  let (places, was) := t.places.entry 0 id fun place => if place % 2 ^ 30 = 0 then place ||| values.size else place
  if was % 2 ^ 30 = 0 then
    if values.size < 2 ^ 30 then some ({ places, values }, none) else none
  else some ({ places, values := t.values.setIfInBounds (was % 2 ^ 30 - 1) v }, t.values[was % 2 ^ 30 - 1]?)

/-- What's asked of it. -/
inductive Ask (T : Type) where
  | get (id : Nat)
  | has (id : Nat) (k : Mark)
  | mark (id : Nat) (k : Mark)
  | set (id : Nat) (v : T)

/-- The number that a question names is one of 32 bits. -/
def Ask.Fits : Ask T → Prop
  | .get id | .has id _ | .mark id _ | .set id _ => id < 2 ^ 32

/-- What it says: a value or none, or yes or no. -/
abbrev Said (T : Type) := Option T ⊕ Bool

/-- The table after a question, and what it says; `none` where it panics. -/
def Sparse.step (t : Sparse T) : Ask T → Option (Sparse T × Said T)
  | .get id => some (t, .inl (t.get id))
  | .has id k => some (t, .inr (t.has id k))
  | .mark id k => let (t, had) := t.mark id k; some (t, .inr had)
  | .set id v => (t.set id v).map fun (t, old) => (t, .inl old)

/-- A map from numbers to values, and which numbers have which mark. -/
structure Maps (T : Type) where
  value : Nat → Option T
  has : Nat → Mark → Bool

/-- The same question to these. -/
def Maps.step (m : Maps T) : Ask T → Maps T × Said T
  | .get id => (m, .inl (m.value id))
  | .has id k => (m, .inr (m.has id k))
  | .mark id k => ({ m with has := fun q j => m.has q j || (q == id && j.bit == k.bit) }, .inr (m.has id k))
  | .set id v => ({ m with value := fun q => if q = id then some v else m.value q }, .inl (m.value id))

/-- What it says to one question after the other; `none` once it panics. -/
def Sparse.says (t : Sparse T) : List (Ask T) → Option (List (Said T))
  | [] => some []
  | c :: cs => (t.step c).bind fun (t, a) => (t.says cs).map (a :: ·)

def Maps.say (m : Maps T) : List (Ask T) → List (Said T)
  | [] => []
  | c :: cs => (m.step c).2 :: (m.step c).1.say cs

/-- The table has what the maps have: a place's low bits are 0 for a number without a value, and no two others have the same. -/
structure Sparse.Is (t : Sparse T) (m : Maps T) : Prop where
  few : t.values.size < 2 ^ 30
  value : ∀ id < 2 ^ 32, m.value id =
    if t.places.look 0 id % 2 ^ 30 = 0 then none else t.values[t.places.look 0 id % 2 ^ 30 - 1]?
  within : ∀ id < 2 ^ 32, t.places.look 0 id % 2 ^ 30 ≤ t.values.size
  has : ∀ id < 2 ^ 32, ∀ k : Mark, (t.places.look 0 id).testBit k.bit = m.has id k
  apart : ∀ a < 2 ^ 32, ∀ b < 2 ^ 32, a ≠ b → t.places.look 0 a % 2 ^ 30 = t.places.look 0 b % 2 ^ 30 →
    t.places.look 0 a % 2 ^ 30 = 0

theorem and_bit (n k : Nat) : (n &&& 2 ^ k != 0) = n.testBit k := by
  rw [Bool.eq_iff_iff, bne_iff_ne, Ne, ← Decidable.not_iff_not, Decidable.not_not, Bool.not_eq_true]
  constructor
  · intro none
    have := congrArg (·.testBit k) none
    simpa using this
  · intro bit
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases e : k = i
    · rw [← e, bit, Bool.false_and]
    · rw [decide_eq_false e, Bool.and_false]

theorem low_mark (n : Nat) (k : Mark) : (n ||| 2 ^ k.bit) % 2 ^ 30 = n % 2 ^ 30 := by
  rw [Nat.or_mod_two_pow]
  cases k <;> simp [Mark.bit]

theorem low_size {n s : Nat} (hn : n % 2 ^ 30 = 0) (hs : s < 2 ^ 30) : (n ||| s) % 2 ^ 30 = s := by
  rw [Nat.or_mod_two_pow, hn, Nat.mod_eq_of_lt hs, Nat.zero_or]

theorem high_size {s : Nat} (hs : s < 2 ^ 30) (n : Nat) (k : Mark) : (n ||| s).testBit k.bit = n.testBit k.bit := by
  have : s.testBit k.bit = false := Nat.testBit_lt_two_pow <| Nat.lt_of_lt_of_le hs <| by cases k <;> decide
  rw [Nat.testBit_or, this, Bool.or_false]

theorem new_is : (Sparse.new : Sparse T).Is ⟨fun _ => none, fun _ _ => false⟩ := by
  constructor <;> simp [Sparse.new, Pages.look, Pages.get]

theorem get_said {t : Sparse T} {m : Maps T} (h : t.Is m) {id : Nat} (hid : id < 2 ^ 32) : t.get id = m.value id := by
  rw [h.value id hid, Sparse.get, Pages.look]
  cases t.places.get id <;> simp

theorem has_said {t : Sparse T} {m : Maps T} (h : t.Is m) {id : Nat} (hid : id < 2 ^ 32) (k : Mark) : t.has id k = m.has id k := by
  rw [← h.has id hid, Sparse.has, Pages.look]
  cases t.places.get id <;> simp [and_bit]

theorem mark_is {t : Sparse T} {m : Maps T} (h : t.Is m) {id : Nat} (hid : id < 2 ^ 32) (k : Mark) :
    (t.mark id k).2 = m.has id k ∧ (t.mark id k).1.Is (m.step (.mark id k)).1 := by
  have was := entry_was t.places 0 id (· ||| 2 ^ k.bit)
  have now {q : Nat} (hq : q < 2 ^ 32) := get_entry t.places 0 hid hq (· ||| 2 ^ k.bit)
  have low {q : Nat} (hq : q < 2 ^ 32) :
      (t.places.entry 0 id (· ||| 2 ^ k.bit)).1.look 0 q % 2 ^ 30 = t.places.look 0 q % 2 ^ 30 := by
    rw [now hq]
    split
    · next e => rw [low_mark, e]
    · rfl
  refine ⟨by simp only [Sparse.mark, was, and_bit, h.has id hid], h.few, fun q hq => ?_, fun q hq => ?_, fun q hq j => ?_,
    fun a ha b hb ne => ?_⟩
  · simp only [Sparse.mark, Maps.step, low hq, h.value q hq]
  · simp only [Sparse.mark, low hq, h.within q hq]
  · simp only [Sparse.mark, Maps.step, now hq]
    split
    · next e => rw [Nat.testBit_or, h.has id hid, e, Nat.testBit_two_pow]; cases k <;> cases j <;> simp [Mark.bit]
    · next e => rw [h.has q hq]; simp [e]
  · simp only [Sparse.mark, low ha, low hb]
    exact h.apart a ha b hb ne

theorem set_is {t : Sparse T} {m : Maps T} (h : t.Is m) {id : Nat} (hid : id < 2 ^ 32) (v : T) :
    match t.set id v with
    | some (t', old) => old = m.value id ∧ t'.Is (m.step (.set id v)).1
    | none => t.values.size + 1 = 2 ^ 30 := by
  let f (place : Nat) := if place % 2 ^ 30 = 0 then place ||| (t.values.size + 1) else place
  let places := (t.places.entry 0 id f).1
  let at_ := t.places.look 0 id
  have now {q : Nat} (hq : q < 2 ^ 32) : places.look 0 q = if q = id then f at_ else t.places.look 0 q :=
    get_entry t.places 0 hid hq f
  have is : t.set id v =
      if at_ % 2 ^ 30 = 0 then if t.values.size + 1 < 2 ^ 30 then some ({ places, values := t.values.push v }, none) else none
      else some ({ places, values := t.values.setIfInBounds (at_ % 2 ^ 30 - 1) v }, t.values[at_ % 2 ^ 30 - 1]?) := by
    simp only [Sparse.set, Array.size_push, entry_was, places, at_, f]
  have few := h.few
  have own := h.value id hid
  have within := h.within id hid
  rw [is]
  by_cases free : at_ % 2 ^ 30 = 0
  · rw [ite_eq_left free]
    by_cases room : t.values.size + 1 < 2 ^ 30
    · rw [ite_eq_left room]
      have low {q : Nat} (hq : q < 2 ^ 32) :
          places.look 0 q % 2 ^ 30 = if q = id then t.values.size + 1 else t.places.look 0 q % 2 ^ 30 := by
        rw [now hq]
        split
        · simp only [f, free, ite_true]
          exact low_size free room
        · rfl
      refine ⟨by rw [own, ite_eq_left free], by simpa using room, fun q hq => ?_, fun q hq => ?_, fun q hq j => ?_, fun a ha b hb ne => ?_⟩
      · simp only [Maps.step, low hq]
        by_cases e : q = id
        · simp [e]
        · have := h.within q hq
          simp only [e, ite_false, h.value q hq]
          split
          · rfl
          · rw [Array.getElem?_push_lt (by omega)]
            exact Array.getElem?_eq_getElem (by omega)
      · have := h.within q hq
        simp only [low hq, Array.size_push]
        split <;> omega
      · simp only [Maps.step, now hq]
        split
        · next e => simp only [f, free, ite_true]; rw [high_size room, e]; exact h.has id hid j
        · exact h.has q hq j
      · have := h.within a ha
        have := h.within b hb
        have := h.apart a ha b hb ne
        simp only [low ha, low hb]
        split <;> split <;> omega
    · rw [ite_eq_right room]
      exact Nat.le_antisymm few (by omega)
  · rw [ite_eq_right free]
    have same {q : Nat} (hq : q < 2 ^ 32) : places.look 0 q = t.places.look 0 q := by
      rw [now hq]
      split
      · next e => simp only [f, free, ite_false, e]; rfl
      · rfl
    refine ⟨by rw [own, ite_eq_right free], by simpa using few, fun q hq => ?_, fun q hq => ?_, fun q hq j => ?_, fun a ha b hb ne => ?_⟩
    · simp only [Maps.step, same hq]
      by_cases e : q = id
      · subst e
        have lt : at_ % 2 ^ 30 - 1 < t.values.size := by omega
        simp [at_] at free lt ⊢
        simp [free, lt]
      · have other := h.apart q hq id hid e
        have := h.within q hq
        simp only [e, ite_false, h.value q hq]
        split
        · rfl
        · next taken =>
          rw [Array.getElem?_setIfInBounds_ne]
          intro eq
          exact taken (other (by omega))
    · simp only [same hq, Array.size_setIfInBounds]
      exact h.within q hq
    · simp only [Maps.step, same hq]
      exact h.has q hq j
    · simp only [same ha, same hb]
      exact h.apart a ha b hb ne

/-- Whatever is asked, one question after the other, the table says what the maps say: until it has as many values as 30 bits
number, where it panics. -/
theorem sparse_is_maps (cs : List (Ask T)) (fits : ∀ c ∈ cs, c.Fits) :
    Sparse.new.says cs = some (Maps.say ⟨fun _ => none, fun _ _ => false⟩ cs) ∨ Sparse.new.says cs = none ∧ 2 ^ 30 ≤ cs.length + 1 := by
  have from_ : ∀ (cs : List (Ask T)) (t : Sparse T) (m : Maps T), (∀ c ∈ cs, c.Fits) → t.Is m →
      t.says cs = some (m.say cs) ∨ t.says cs = none ∧ 2 ^ 30 ≤ t.values.size + cs.length + 1 := by
    intro cs
    induction cs with
    | nil => intros; exact .inl rfl
    | cons c cs ih =>
      intro t m fits h
      have fit := fits c (List.mem_cons_self ..)
      have rest := fun c hc => fits c (List.mem_cons_of_mem _ hc)
      have next (t' : Sparse T) (a : Said T) (step : t.step c = some (t', a)) (said : a = (m.step c).2) (is : t'.Is (m.step c).1)
          (size : t'.values.size ≤ t.values.size + 1) :
          t.says (c :: cs) = some (m.say (c :: cs)) ∨ t.says (c :: cs) = none ∧ 2 ^ 30 ≤ t.values.size + (c :: cs).length + 1 := by
        simp only [Sparse.says, step, Maps.say, Option.bind_some, List.length_cons]
        rcases ih t' (m.step c).1 rest is with e | ⟨e, many⟩
        · exact .inl (by rw [e, said]; rfl)
        · exact .inr ⟨by rw [e]; rfl, by omega⟩
      match c with
      | .get id => exact next t _ rfl (by rw [get_said h fit]; rfl) h (Nat.le_succ _)
      | .has id k => exact next t _ rfl (by rw [has_said h fit]; rfl) h (Nat.le_succ _)
      | .mark id k =>
        have s := mark_is h fit k
        exact next (t.mark id k).1 (.inr (t.mark id k).2) rfl (congrArg Sum.inr s.1) s.2 (Nat.le_succ _)
      | .set id v =>
        have s := set_is h fit v
        have size : ∀ t' old, t.set id v = some (t', old) → t'.values.size ≤ t.values.size + 1 := by
          intro t' old e
          simp only [Sparse.set] at e
          split at e
          · split at e <;> simp at e
            rw [← e.1]; simp
          · simp at e
            rw [← e.1]; simp
        match e : t.set id v with
        | some (t', old) =>
          rw [e] at s
          exact next t' (.inl old) (by simp [Sparse.step, e]) (by rw [s.1]; rfl) s.2 (size t' old e)
        | none =>
          rw [e] at s
          exact .inr ⟨by simp [Sparse.says, Sparse.step, e], by simp only [List.length_cons]; omega⟩
  simpa [Sparse.new] using from_ cs .new _ fits new_is

end EpochTable

#print axioms EpochTable.table_is_map
#print axioms EpochTable.sparse_is_maps
