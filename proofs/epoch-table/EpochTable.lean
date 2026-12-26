/-! # The tables by number of `engines/slean-term/src/by_number.rs`

Each function as it is there, and the proof that an `EpochTable` answers as a map does, whatever is asked of it in whatever order
(`table_is_map`). A number is one of 32 bits. -/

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

end EpochTable

#print axioms EpochTable.table_is_map
