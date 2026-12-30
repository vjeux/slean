import RowsOfAFile.Order

/-!
# Metadata and syntax

A row of `MData` or of `Syntax` is bytes in the file. How they're written (`encode_mdata`, `encode_syntax`) and read (`TermTables::mdata`, `TermTables::syntax`; `Rec`), in `terms.rs`: whoever reads what was written has the same, and of any bytes whoever reads them has an error, or a row whose numbers are those of rows that there are.
-/

namespace RowsOfAFile

open Out

/-! ## Reading one after the other (`Rec`) -/

/-- What reads some of the bytes: what it makes of them, and what's left. -/
def Take (α : Type) := Bytes → Out (α × Bytes)

namespace Take

def bind {α β : Type} (x : Take α) (f : α → Take β) : Take β := fun b => x b >>= fun r => f r.1 r.2
instance : Monad Take where
  pure a := fun b => ok (a, b)
  bind := bind

/-- `Err(r.err())`. -/
def fail {α : Type} : Take α := fun _ => no

/-- What it gives of the bytes `w`, whatever comes behind them. -/
def Reads {α : Type} (x : Take α) (w : Bytes) (a : α) : Prop := ∀ rest, x (w ++ rest) = ok (a, rest)

/-- Of any bytes: no panic, and what comes of them is such a one. -/
def Gives {α : Type} (x : Take α) (P : α → Prop) : Prop := ∀ b, Calm (x b) ∧ ∀ a r, x b = ok (a, r) → P a

theorem Reads.pure {α : Type} (a : α) : Reads (Pure.pure a : Take α) [] a := fun _ => rfl
theorem Reads.bind {α β : Type} {x : Take α} {f : α → Take β} {w w' : Bytes} {a : α} {b : β} (h : x.Reads w a) (h' : (f a).Reads w' b) : (x >>= f).Reads (w ++ w') b := fun rest => by
  show x (w ++ w' ++ rest) >>= _ = _
  rw [List.append_assoc, h]
  exact h' rest

theorem Gives.pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Gives (Pure.pure a : Take α) P := fun b => ⟨calm_ok _, fun a' r e => by cases e; exact h⟩
theorem Gives.fail {α : Type} {P : α → Prop} : Gives (Take.fail : Take α) P := fun b => ⟨calm_no, fun a r e => by cases e⟩
theorem Gives.bind {α β : Type} {x : Take α} {f : α → Take β} {P : α → Prop} {Q : β → Prop} (h : x.Gives P) (h' : ∀ a, P a → (f a).Gives Q) : (x >>= f).Gives Q := fun b => by
  obtain ⟨c, k⟩ := h b
  constructor
  · exact calm_then c fun r e => (h' r.1 (k r.1 r.2 e) r.2).1
  · intro a r e
    obtain ⟨⟨y, b'⟩, e1, e2⟩ := then_ok.mp e
    exact (h' y (k y b' e1) b').2 a r e2
theorem Gives.mono {α : Type} {x : Take α} {P Q : α → Prop} (h : x.Gives P) (m : ∀ a, P a → Q a) : x.Gives Q := fun b => ⟨(h b).1, fun a r e => m a ((h b).2 a r e)⟩

/-- `Rec::byte`. -/
def byte : Take UInt8 := fun
  | [] => no
  | b :: l => ok (b, l)

/-- The loop in `Rec::var`, `left` rounds more: `v` so far, the next bits at `shift`. -/
def varLoop : (left shift v : Nat) → Take Nat
  | 0, _, _ => fail
  | left + 1, shift, v => do
    let c ← byte
    if shift = 63 ∧ c.toNat > 1 then fail else
      let v := v ||| (c.toNat % 2 ^ 7) <<< shift % 2 ^ 64
      if c.toNat < 2 ^ 7 then return v else varLoop left (shift + 7) v

theorem varLoop_next (left shift v : Nat) (c : UInt8) (rest : Bytes) : varLoop (left + 1) shift v (c :: rest) = if shift = 63 ∧ c.toNat > 1 then no else
    if c.toNat < 2 ^ 7 then ok (v ||| (c.toNat % 2 ^ 7) <<< shift % 2 ^ 64, rest) else varLoop left (shift + 7) (v ||| (c.toNat % 2 ^ 7) <<< shift % 2 ^ 64) rest := by
  show (if shift = 63 ∧ c.toNat > 1 then fail else if c.toNat < 2 ^ 7 then (Pure.pure (v ||| (c.toNat % 2 ^ 7) <<< shift % 2 ^ 64) : Take Nat) else varLoop left (shift + 7) (v ||| (c.toNat % 2 ^ 7) <<< shift % 2 ^ 64)) rest = _
  split
  · rfl
  · split <;> rfl

/-- `Rec::var`. -/
def var : Take Nat := varLoop 10 0 0

/-- `Rec::id`: `len` is how many rows there are. -/
def id (len : Nat) : Take Nat := do
  let v ← var
  if v ≥ len then fail else return v

/-- `for _ in 0..n { all.push(…) }`. -/
def times {α : Type} (x : Take α) : (n : Nat) → Take (List α)
  | 0 => return []
  | n + 1 => do
    let a ← x
    let l ← times x n
    return a :: l

/-- `Rec::done`, behind what's read. -/
def all {α : Type} (x : Take α) (b : Bytes) : Out α := x b >>= fun r => if r.2 = [] then ok r.1 else no

theorem byte_is (b : UInt8) : byte.Reads [b] b := fun _ => rfl
theorem byte_gives : byte.Gives fun _ => True := fun b => by cases b <;> exact ⟨nofun, fun _ _ _ => trivial⟩

theorem varLoop_gives (left shift v : Nat) : (varLoop left shift v).Gives fun _ => True := by
  induction left generalizing shift v with
  | zero => exact .fail
  | succ left ih =>
    refine .bind byte_gives fun c _ => ?_
    split
    · exact .fail
    · dsimp only
      split
      · exact .pure trivial
      · exact ih _ _

theorem id_gives (len : Nat) : (id len).Gives fun v => v < len := by
  refine .bind (varLoop_gives _ _ _) fun v _ => ?_
  split
  · exact .fail
  · exact .pure (by omega)

theorem times_gives {α : Type} {x : Take α} {P : α → Prop} (h : x.Gives P) (n : Nat) : (times x n).Gives fun l => ∀ a ∈ l, P a := by
  induction n with
  | zero => exact .pure (by simp)
  | succ n ih => exact .bind h fun a ha => .bind ih fun l hl => .pure (by simpa using ⟨ha, hl⟩)

theorem times_is {α : Type} {x : Take α} {w : α → Bytes} {l : List α} (h : ∀ a ∈ l, x.Reads (w a) a) : (times x l.length).Reads (l.map w).flatten l := by
  induction l with
  | nil => exact .pure _
  | cons a l ih =>
    have := Reads.bind (f := fun a => times x l.length >>= fun l => Pure.pure (a :: l)) (h a (List.mem_cons_self ..)) (Reads.bind (f := fun l => Pure.pure (a :: l)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb)) (Reads.pure (a :: l)))
    rw [List.append_nil] at this
    exact this

theorem all_is {α : Type} {x : Take α} {w : Bytes} {a : α} (h : x.Reads w a) : x.all w = ok a := by
  have := h []
  rw [List.append_nil] at this
  unfold all
  rw [this]; rfl
theorem all_gives {α : Type} {x : Take α} {P : α → Prop} (h : x.Gives P) (b : Bytes) : Calm (x.all b) ∧ ∀ a, x.all b = ok a → P a := by
  obtain ⟨c, k⟩ := h b
  constructor
  · refine calm_then c fun r _ => ?_
    split
    · exact calm_ok _
    · exact calm_no
  · intro a e
    obtain ⟨⟨y, r⟩, e1, e2⟩ := then_ok.mp e
    split at e2
    · cases e2; exact k _ _ e1
    · cases e2

end Take

/-! ## Numbers -/

/-- `put_var`. -/
def putVar (v : Nat) : Bytes := if v < 2 ^ 7 then [UInt8.ofNat v] else UInt8.ofNat (v % 2 ^ 8 ||| 2 ^ 7) :: putVar (v / 2 ^ 7)
termination_by v
decreasing_by omega

theorem low_or (v : Nat) : (v % 2 ^ 8 ||| 2 ^ 7) = v % 2 ^ 7 + 2 ^ 7 := by
  have lt : v % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by decide)
  have one : v % 2 ^ 7 ||| 2 ^ 7 = v % 2 ^ 7 + 2 ^ 7 := or_beside (x := 1) lt
  by_cases c : v % 2 ^ 8 < 2 ^ 7
  · rw [show v % 2 ^ 8 = v % 2 ^ 7 by omega, one]
  · rw [show v % 2 ^ 8 = v % 2 ^ 7 + 2 ^ 7 by omega, ← one, Nat.or_assoc, Nat.or_self]

theorem varLoop_is {left shift v acc : Nat} (len : shift + 7 * left = 70) (some_ : 0 < left) (small : acc < 2 ^ shift) (fits : acc + v * 2 ^ shift < 2 ^ 64) : (Take.varLoop left shift acc).Reads (putVar v) (acc + v * 2 ^ shift) := by
  induction left generalizing shift v acc with
  | zero => cases some_
  | succ left ih =>
    have pos := Nat.two_pow_pos shift
    rw [putVar]
    split
    · next c =>
      -- the last one
      intro rest
      have e : (UInt8.ofNat v).toNat = v := by rw [ofNat_is]; omega
      show Take.varLoop (left + 1) shift acc (UInt8.ofNat v :: rest) = _
      rw [Take.varLoop_next, e]
      have low : ¬(shift = 63 ∧ v > 1) := by
        rintro ⟨rfl, h⟩
        have := Nat.mul_le_mul_right (2 ^ 63) (show 2 ≤ v from h)
        omega
      rw [ite_eq_right low, ite_eq_left c, Nat.mod_eq_of_lt c, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq, or_shift small, Nat.shiftLeft_eq]
    · next c =>
      have big : 2 ^ 7 * 2 ^ shift ≤ v * 2 ^ shift := Nat.mul_le_mul_right _ (by omega)
      rw [← Nat.pow_add] at big
      have low : 7 + shift < 64 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt big (by omega))
      have e : (UInt8.ofNat (v % 2 ^ 8 ||| 2 ^ 7)).toNat = v % 2 ^ 7 + 2 ^ 7 := by rw [low_or, ofNat_is]; omega
      have split_ : v * 2 ^ shift = v % 2 ^ 7 * 2 ^ shift + v / 2 ^ 7 * 2 ^ (shift + 7) := by
        rw [Nat.pow_add, Nat.mul_comm (2 ^ shift), ← Nat.mul_assoc, ← Nat.add_mul]
        congr 1; omega
      have part : v % 2 ^ 7 * 2 ^ shift < 2 ^ (shift + 7) := by
        rw [Nat.pow_add, Nat.mul_comm (2 ^ shift)]
        exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) pos
      intro rest
      show Take.varLoop (left + 1) shift acc (UInt8.ofNat (v % 2 ^ 8 ||| 2 ^ 7) :: (putVar (v / 2 ^ 7) ++ rest)) = _
      rw [Take.varLoop_next, e, ite_eq_right (by omega), ite_eq_right (by omega), show (v % 2 ^ 7 + 2 ^ 7) % 2 ^ 7 = v % 2 ^ 7 by omega, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq, or_shift small, split_, ← Nat.add_assoc]
      exact ih (by omega) (by omega) (by
        have : (v % 2 ^ 7 + 1) * 2 ^ shift ≤ 2 ^ 7 * 2 ^ shift := Nat.mul_le_mul_right _ (Nat.mod_lt _ (by decide))
        rw [Nat.pow_add, Nat.mul_comm (2 ^ shift)]
        rw [Nat.add_mul, Nat.one_mul] at this
        omega) (by omega) rest

/-- **What's read of any bytes is a number of 64 bits, and none of its bits was lost on the way:** where the tenth byte says one more there's an error (spec 017 FR71). -/
theorem varLoop_low (left shift v : Nat) (len : shift + 7 * left = 70) (small : v < 2 ^ shift) : (Take.varLoop left shift v).Gives fun n => n < 2 ^ 64 := by
  induction left generalizing shift v with
  | zero => exact .fail
  | succ left ih =>
    refine .bind Take.byte_gives fun c _ => ?_
    split
    · exact .fail
    · next k =>
      dsimp only
      have low : c.toNat % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by decide)
      -- (what's cut there is nothing)
      have whole : c.toNat % 2 ^ 7 * 2 ^ shift < 2 ^ 64 := by
        rcases Nat.lt_or_ge shift 63 with h | h
        · have h1 : shift ≤ 56 := by omega
          have h2 : 2 ^ shift ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) h1
          calc c.toNat % 2 ^ 7 * 2 ^ shift ≤ c.toNat % 2 ^ 7 * 2 ^ 56 := Nat.mul_le_mul_left _ h2
            _ < 2 ^ 7 * 2 ^ 56 := Nat.mul_lt_mul_of_pos_right low (by decide)
            _ < 2 ^ 64 := by decide
        · have : shift = 63 := by omega
          subst this
          have : c.toNat ≤ 1 := by omega
          omega
      have next : v ||| (c.toNat % 2 ^ 7) <<< shift % 2 ^ 64 = v + c.toNat % 2 ^ 7 * 2 ^ shift := by
        rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt whole, ← Nat.shiftLeft_eq, or_shift small, Nat.shiftLeft_eq]
      have grown : v + c.toNat % 2 ^ 7 * 2 ^ shift < 2 ^ (shift + 7) := by
        have h1 : (c.toNat % 2 ^ 7 + 1) * 2 ^ shift ≤ 2 ^ 7 * 2 ^ shift := Nat.mul_le_mul_right _ low
        rw [Nat.pow_add, Nat.mul_comm (2 ^ shift)]
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      rw [next]
      split
      · refine .pure ?_
        rcases Nat.lt_or_ge shift 63 with h | h
        · exact Nat.lt_of_lt_of_le grown (Nat.pow_le_pow_right (by decide) (by omega))
        · have : shift = 63 := by omega
          subst this
          have : c.toNat ≤ 1 := by omega
          omega
      · exact ih _ _ (by omega) grown

theorem var_low : Take.var.Gives fun n => n < 2 ^ 64 := varLoop_low 10 0 0 rfl (by decide)

/-- A control: a tenth byte that says the 65th bit. -/
example (rest : Bytes) : Take.var (List.replicate 9 128 ++ 2 :: rest) = no := rfl

/-- **A number is read as it was written.** -/
theorem var_is {v : Nat} (h : v < 2 ^ 64) : Take.var.Reads (putVar v) v := by
  have := varLoop_is (left := 10) (shift := 0) (v := v) (acc := 0) rfl (by decide) (by decide) (by simpa using h)
  rw [Nat.pow_zero, Nat.mul_one, Nat.zero_add] at this
  exact this

theorem id_is {v len : Nat} (h : v < len) (small : len ≤ 2 ^ 64) : (Take.id len).Reads (putVar v) v := by
  have := Take.Reads.bind (var_is (v := v) (by omega)) (f := fun v => if v ≥ len then Take.fail else return v) (w' := []) (b := v) (by rw [ite_eq_right (by omega)]; exact .pure _)
  rw [List.append_nil] at this
  exact this

/-! ## Metadata -/

open Take

/-- `nat_value`. -/
def putNat : NatOf → Bytes
  | .small n => 0 :: putVar n
  | .big n => 1 :: putVar n
/-- `*x as u8`. -/
def putBool (b : Bool) : Bytes := [if b then 1 else 0]
/-- What `encode_mdata` writes of a value. -/
def putData : Data → Bytes
  | .str s => 0 :: putVar s
  | .bool b => 1 :: putBool b
  | .name n => 2 :: putVar n
  | .nat v => 3 :: putNat v
  | .int neg v => 4 :: (putBool neg ++ putNat v)
  | .syn s => 5 :: putVar s
/-- `encode_mdata`. -/
def putMData (l : List (Nat × Data)) : Bytes := putVar l.length ++ (l.map fun x => putVar x.1 ++ putData x.2).flatten

/-- `TermTables::nat_value`: `count` is how many rows each table has. -/
def takeNat (count : Nat → Nat) : Take NatOf := do
  let b ← byte
  if b = 0 then NatOf.small <$> var else if b = 1 then NatOf.big <$> id (count 5) else fail
def takeBool : Take Bool := (fun b => decide (b ≠ 0)) <$> byte
def takeData (count : Nat → Nat) : Take Data := do
  let b ← byte
  if b = 0 then Data.str <$> id (count 1) else if b = 1 then Data.bool <$> takeBool else if b = 2 then Data.name <$> id (count 0) else if b = 3 then Data.nat <$> takeNat count else
  if b = 4 then (do let neg ← takeBool; Data.int neg <$> takeNat count) else if b = 5 then Data.syn <$> id (count 7) else fail
/-- `TermTables::mdata`, of the row's bytes. -/
def takeMData (count : Nat → Nat) (b : Bytes) : Out (List (Nat × Data)) := Take.all (do
  let n ← var
  times (do let k ← id (count 0); Prod.mk k <$> takeData count) n) b

/-! ### What was written is what's read -/

theorem map_reads {α β : Type} {x : Take α} {w : Bytes} {a : α} (f : α → β) (h : x.Reads w a) : (f <$> x : Take β).Reads w (f a) := by
  have := h.bind (f := fun a => Pure.pure (f a)) (Reads.pure (f a))
  rw [List.append_nil] at this
  exact this
theorem map_gives {α β : Type} {x : Take α} {P : α → Prop} {Q : β → Prop} {f : α → β} (h : x.Gives P) (h' : ∀ a, P a → Q (f a)) : (f <$> x : Take β).Gives Q := h.bind fun a ha => .pure (h' a ha)

/-- Behind a byte that says what comes. -/
theorem tag_reads {α : Type} {f : UInt8 → Take α} {c : UInt8} {w : Bytes} {a : α} (h : (f c).Reads w a) : (do let b ← byte; f b : Take α).Reads (c :: w) a := (byte_is c).bind h

/-- What a value or a row refers to is there: `count` rows of each table. -/
def There (count : Nat → Nat) (l : List Spot) : Prop := ∀ s ∈ l, s.2 < count s.1
def Few (count : Nat → Nat) : Prop := ∀ t, t < 10 → count t ≤ 2 ^ 64

/-- The numbers in metadata and in syntax that are no rows' have 64 bits. -/
def NatOf.Small : NatOf → Prop
  | .small n => n < 2 ^ 64
  | .big _ => True
def Data.Small : Data → Prop
  | .nat v | .int _ v => v.Small
  | _ => True

theorem nat_reads {count : Nat → Nat} (few : Few count) {v : NatOf} (h : There count v.refers) (small : v.Small) : (takeNat count).Reads (putNat v) v := by
  cases v with
  | small n => exact tag_reads (map_reads _ (var_is small))
  | big n => exact tag_reads (map_reads _ (id_is (h (5, n) (by simp [NatOf.refers])) (few 5 (by decide))))
theorem bool_reads (b : Bool) : takeBool.Reads (putBool b) b := by cases b <;> exact map_reads _ (byte_is _)
theorem data_reads {count : Nat → Nat} (few : Few count) {v : Data} (h : There count v.refers) (small : v.Small) : (takeData count).Reads (putData v) v := by
  cases v with
  | str s => exact tag_reads (map_reads _ (id_is (h (1, s) (by simp [Data.refers])) (few 1 (by decide))))
  | bool b => exact tag_reads (map_reads _ (bool_reads b))
  | name n => exact tag_reads (map_reads _ (id_is (h (0, n) (by simp [Data.refers])) (few 0 (by decide))))
  | nat v => exact tag_reads (map_reads _ (nat_reads few h small))
  | int neg v => exact tag_reads ((bool_reads neg).bind (map_reads _ (nat_reads few h small)))
  | syn s => exact tag_reads (map_reads _ (id_is (h (7, s) (by simp [Data.refers])) (few 7 (by decide))))

/-- **Metadata is read as it was written.** -/
theorem mdata_is {count : Nat → Nat} (few : Few count) {l : List (Nat × Data)} (h : There count (RawRow.mdata l).refers) (small : ∀ x ∈ l, x.2.Small) (len : l.length < 2 ^ 64) : takeMData count (putMData l) = ok l := by
  refine all_is ((var_is len).bind (times_is fun x hx => ?_))
  have its : ∀ s ∈ (0, x.1) :: x.2.refers, s.2 < count s.1 := fun s hs => h s (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, hs⟩)
  exact (id_is (its (0, x.1) (List.mem_cons_self ..)) (few 0 (by decide))).bind (map_reads _ (data_reads few (fun s hs => its s (List.mem_cons_of_mem _ hs)) (small x hx)))

theorem nat_gives (count : Nat → Nat) : (takeNat count).Gives fun v => There count v.refers := by
  refine byte_gives.bind fun b _ => ?_
  split
  · exact map_gives (varLoop_gives _ _ _) fun n _ => by simp [There, NatOf.refers]
  · split
    · exact map_gives (id_gives _) fun n hn => by simpa [There, NatOf.refers] using hn
    · exact .fail
theorem data_gives (count : Nat → Nat) : (takeData count).Gives fun v => There count v.refers := by
  refine byte_gives.bind fun b _ => ?_
  split
  · exact map_gives (id_gives _) fun n hn => by simpa [There, Data.refers] using hn
  split
  · exact map_gives (map_gives byte_gives fun _ _ => trivial : takeBool.Gives fun _ => True) fun n _ => by simp [There, Data.refers]
  split
  · exact map_gives (id_gives _) fun n hn => by simpa [There, Data.refers] using hn
  split
  · exact map_gives (nat_gives count) fun n hn => hn
  split
  · exact (map_gives byte_gives fun _ _ => trivial : takeBool.Gives fun _ => True).bind fun neg _ => map_gives (nat_gives count) fun n hn => hn
  split
  · exact map_gives (id_gives _) fun n hn => by simpa [There, Data.refers] using hn
  · exact .fail

/-- **Whatever the bytes are,** reading metadata of them gives an error, or some whose numbers are those of rows that there are. -/
theorem mdata_gives (count : Nat → Nat) (b : Bytes) : Calm (takeMData count b) ∧ ∀ l, takeMData count b = ok l → There count (RawRow.mdata l).refers := by
  have one : (do let k ← id (count 0); Prod.mk k <$> takeData count : Take (Nat × Data)).Gives fun x => x.1 < count 0 ∧ There count x.2.refers := (id_gives _).bind fun k hk => map_gives (data_gives count) fun v hv => ⟨hk, hv⟩
  obtain ⟨c, k⟩ := all_gives ((varLoop_gives 10 0 0).bind fun n _ => times_gives one n) b
  refine ⟨c, fun l e s hs => ?_⟩
  obtain ⟨_, h1, h2⟩ := List.mem_flatten.mp hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1
  obtain ⟨k1, k2⟩ := k l e x hx
  rcases List.mem_cons.mp h2 with h | h
  · subst h; exact k1
  · exact k2 s h

/-! ## Syntax -/

/-- `substring`. -/
def putSub (s : Sub) : Bytes := putVar s.str ++ (putVar s.start ++ putVar s.stop)
/-- `source_info`. -/
def putInfo : Info → Bytes
  | .original l p t e => 0 :: (putSub l ++ (putVar p ++ (putSub t ++ putVar e)))
  | .synthetic p e c => 1 :: (putVar p ++ (putVar e ++ putBool c))
  | .none => [2]
/-- What `encode_syntax` writes of a name that's resolved before. -/
def putPre : Pre → Bytes
  | .space n => 0 :: putVar n
  | .decl n l => 1 :: (putVar n ++ (putVar l.length ++ (l.map putVar).flatten))
/-- `encode_syntax`. -/
def putSyn : Syn → Bytes
  | .missing => [0]
  | .node i k args => 1 :: (putInfo i ++ (putVar k ++ (putVar args.length ++ (args.map putVar).flatten)))
  | .atom i v => 2 :: (putInfo i ++ putVar v)
  | .ident i r v pre => 3 :: (putInfo i ++ (putSub r ++ (putVar v ++ (putVar pre.length ++ (pre.map putPre).flatten))))

/-- `TermTables::substring`. -/
def takeSub (count : Nat → Nat) : Take Sub := do
  let s ← id (count 1)
  let a ← var
  Sub.mk s a <$> var
/-- `TermTables::source_info`. -/
def takeInfo (count : Nat → Nat) : Take Info := do
  let b ← byte
  if b = 0 then (do let l ← takeSub count; let p ← var; let t ← takeSub count; Info.original l p t <$> var) else
  if b = 1 then (do let p ← var; let e ← var; Info.synthetic p e <$> takeBool) else if b = 2 then return .none else fail
/-- The loop over the names that are resolved before. -/
def takePre (count : Nat → Nat) : Take Pre := do
  let b ← byte
  if b = 0 then Pre.space <$> id (count 0) else if b = 1 then (do let n ← id (count 0); let k ← var; Pre.decl n <$> times (id (count 1)) k) else fail
/-- `TermTables::syntax`, of the bytes of the row `row`. -/
def takeSyn (count : Nat → Nat) (row : Nat) (b : Bytes) : Out Syn := Take.all (do
  let b ← byte
  if b = 0 then return .missing else
  if b = 1 then (do let i ← takeInfo count; let k ← id (count 0); let n ← var; Syn.node i k <$> times (id row) n) else
  if b = 2 then (do let i ← takeInfo count; Syn.atom i <$> id (count 1)) else
  if b = 3 then (do let i ← takeInfo count; let r ← takeSub count; let v ← id (count 0); let n ← var; Syn.ident i r v <$> times (takePre count) n) else fail) b

/-- The places in a text have 64 bits, and so has how many there are of anything. -/
def Sub.Small (s : Sub) : Prop := s.start < 2 ^ 64 ∧ s.stop < 2 ^ 64
def Info.Small : Info → Prop
  | .original l p t e => l.Small ∧ p < 2 ^ 64 ∧ t.Small ∧ e < 2 ^ 64
  | .synthetic p e _ => p < 2 ^ 64 ∧ e < 2 ^ 64
  | .none => True
def Pre.Small : Pre → Prop
  | .space _ => True
  | .decl _ l => l.length < 2 ^ 64
def Syn.Small : Syn → Prop
  | .missing => True
  | .node i _ args => i.Small ∧ args.length < 2 ^ 64
  | .atom i _ => i.Small
  | .ident i r _ pre => i.Small ∧ r.Small ∧ pre.length < 2 ^ 64 ∧ ∀ x ∈ pre, x.Small

theorem sub_reads {count : Nat → Nat} (few : Few count) {s : Sub} (h : s.str < count 1) (small : s.Small) : (takeSub count).Reads (putSub s) s :=
  (id_is h (few 1 (by decide))).bind ((var_is small.1).bind (map_reads _ (var_is small.2)))
theorem info_reads {count : Nat → Nat} (few : Few count) {i : Info} (h : There count i.refers) (small : i.Small) : (takeInfo count).Reads (putInfo i) i := by
  cases i with
  | original l p t e =>
    obtain ⟨s1, s2, s3, s4⟩ := small
    exact tag_reads ((sub_reads few (h (1, l.str) (by simp [Info.refers])) s1).bind ((var_is s2).bind ((sub_reads few (h (1, t.str) (by simp [Info.refers])) s3).bind (map_reads _ (var_is s4)))))
  | synthetic p e c => exact tag_reads ((var_is small.1).bind ((var_is small.2).bind (map_reads _ (bool_reads c))))
  | none => exact tag_reads (Reads.pure _)
theorem pre_reads {count : Nat → Nat} (few : Few count) {x : Pre} (h : There count x.refers) (small : x.Small) : (takePre count).Reads (putPre x) x := by
  cases x with
  | space n => exact tag_reads (map_reads _ (id_is (h (0, n) (by simp [Pre.refers])) (few 0 (by decide))))
  | decl n l => exact tag_reads ((id_is (h (0, n) (by simp [Pre.refers])) (few 0 (by decide))).bind ((var_is small).bind (map_reads _ (times_is fun f hf => id_is (h (1, f) (by simp [Pre.refers, hf])) (few 1 (by decide))))))

/-- **Syntax is read as it was written.** -/
theorem syn_is {count : Nat → Nat} (few : Few count) {row : Nat} (hr : row ≤ 2 ^ 64) {s : Syn} (h : There count s.refers) (earlier : ∀ x, ((7, x) : Spot) ∈ s.refers → x < row) (small : s.Small) : takeSyn count row (putSyn s) = ok s := by
  refine all_is ?_
  cases s with
  | missing => exact tag_reads (Reads.pure _)
  | node i k args =>
    have hi : There count i.refers := fun x hx => h x (by simp [Syn.refers, hx])
    exact tag_reads ((info_reads few hi small.1).bind ((id_is (h (0, k) (by simp [Syn.refers])) (few 0 (by decide))).bind ((var_is small.2).bind (map_reads _ (times_is fun a ha => id_is (earlier a (by simp [Syn.refers, ha])) hr)))))
  | atom i v =>
    have hi : There count i.refers := fun x hx => h x (by simp [Syn.refers, hx])
    exact tag_reads ((info_reads few hi small).bind (map_reads _ (id_is (h (1, v) (by simp [Syn.refers])) (few 1 (by decide)))))
  | ident i r v pre =>
    have hi : There count i.refers := fun x hx => h x (by simp [Syn.refers, hx])
    obtain ⟨s1, s2, s3, s4⟩ := small
    refine tag_reads ((info_reads few hi s1).bind ((sub_reads few (h (1, r.str) (by simp [Syn.refers])) s2).bind ((id_is (h (0, v) (by simp [Syn.refers])) (few 0 (by decide))).bind ((var_is s3).bind (map_reads _ (times_is fun x hx => ?_))))))
    refine pre_reads few (fun y hy => h y ?_) (s4 x hx)
    simp only [Syn.refers, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map]
    exact .inr (.inr (.inr ⟨_, ⟨x, hx, rfl⟩, hy⟩))

theorem var_gives : var.Gives fun _ => True := varLoop_gives _ _ _
theorem bool_gives : takeBool.Gives fun _ => True := map_gives byte_gives fun _ _ => trivial
theorem sub_gives (count : Nat → Nat) : (takeSub count).Gives fun s => s.str < count 1 := (id_gives _).bind fun _ h => var_gives.bind fun _ _ => map_gives var_gives fun _ _ => h
theorem info_gives (count : Nat → Nat) : (takeInfo count).Gives fun i => There count i.refers := by
  refine byte_gives.bind fun b _ => ?_
  split
  · exact (sub_gives count).bind fun l hl => var_gives.bind fun p _ => (sub_gives count).bind fun t ht => map_gives var_gives fun e _ => by
      intro s hs
      simp only [Info.refers, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with e | e <;> subst e
      · exact hl
      · exact ht
  split
  · exact var_gives.bind fun p _ => var_gives.bind fun e _ => map_gives bool_gives fun c _ => by simp [There, Info.refers]
  split
  · exact .pure (by simp [There, Info.refers])
  · exact .fail
theorem pre_gives (count : Nat → Nat) : (takePre count).Gives fun x => There count x.refers := by
  refine byte_gives.bind fun b _ => ?_
  split
  · exact map_gives (id_gives _) fun n hn => by simpa [There, Pre.refers] using hn
  split
  · exact (id_gives _).bind fun n hn => var_gives.bind fun k _ => map_gives (times_gives (id_gives _) k) fun l hl => by
      intro s hs
      simp only [Pre.refers, List.mem_cons, List.mem_map] at hs
      rcases hs with e | ⟨f, hf, e⟩ <;> subst e
      · exact hn
      · exact hl f hf
  · exact .fail

/-- **Whatever the bytes are,** reading syntax of them gives an error, or a node whose numbers are those of rows that there are, and whose parts come before it. -/
theorem syn_gives (count : Nat → Nat) {row : Nat} (hr : row < count 7) (b : Bytes) : Calm (takeSyn count row b) ∧ ∀ s, takeSyn count row b = ok s → There count s.refers ∧ ∀ x, ((7, x) : Spot) ∈ s.refers → x < row := by
  have no7 : ∀ {i : Info} {x : Nat}, ((7, x) : Spot) ∉ i.refers := fun {i x} h => by cases i <;> simp [Info.refers] at h
  refine all_gives (P := fun (s : Syn) => There count s.refers ∧ ∀ x, ((7, x) : Spot) ∈ s.refers → x < row) ?_ b
  refine byte_gives.bind fun b _ => ?_
  split
  · exact .pure (by simp [There, Syn.refers])
  split
  · refine (info_gives count).bind fun i hi => (id_gives _).bind fun k hk => var_gives.bind fun n _ => map_gives (times_gives (id_gives _) n) fun args ha => ⟨fun s hs => ?_, fun x hx => ?_⟩
    · simp only [Syn.refers, List.mem_append, List.mem_cons, List.mem_map] at hs
      rcases hs with e | e | ⟨a, h, e⟩
      · exact hi s e
      · subst e; exact hk
      · subst e; exact Nat.lt_trans (ha a h) hr
    · simp only [Syn.refers, List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq] at hx
      rcases hx with e | e | ⟨a, h, e⟩
      · exact absurd e no7
      · omega
      · rw [← e.2]; exact ha a h
  split
  · refine (info_gives count).bind fun i hi => map_gives (id_gives _) fun v hv => ⟨fun s hs => ?_, fun x hx => ?_⟩
    · simp only [Syn.refers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with e | e
      · exact hi s e
      · subst e; exact hv
    · simp only [Syn.refers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
      rcases hx with e | e
      · exact absurd e no7
      · omega
  split
  · refine (info_gives count).bind fun i hi => (sub_gives count).bind fun r hr' => (id_gives _).bind fun v hv => var_gives.bind fun n _ => map_gives (times_gives (pre_gives count) n) fun pre hp => ⟨fun s hs => ?_, fun x hx => ?_⟩
    · simp only [Syn.refers, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map] at hs
      rcases hs with e | e | e | ⟨_, ⟨a, h, rfl⟩, e⟩
      · exact hi s e
      · subst e; exact hr'
      · subst e; exact hv
      · exact hp a h s e
    · simp only [Syn.refers, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map, Prod.mk.injEq] at hx
      rcases hx with e | e | e | ⟨_, ⟨a, h, rfl⟩, e⟩
      · exact absurd e no7
      · omega
      · omega
      · cases a <;> simp [Pre.refers] at e
  · exact .fail

end RowsOfAFile
