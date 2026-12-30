import RowsOfAFile.Said

/-!
# Expressions

`Source::exprs` of `write.rs`, `Exprs` of `rows.rs`.
-/

namespace RowsOfAFile

open Out

/-- An expression's row (`ExprView`): the numbers of its parts. `i` is a binder's kind, 0 to 3. -/
inductive Expr where
  | app (f a : Nat)
  | lam (x t b i : Nat)
  | pi (x t b i : Nat)
  | let_ (x t v b : Nat) (have_ : Bool)
  | const (c ls : Nat)
  | proj (s k x : Nat)
  | mdata (d x : Nat)
  | bvar (k : Nat)
  | sort (l : Nat)
  | nat (n : Nat)
  | bigNat (n : Nat)
  | str (s : Nat)
  | fvar (f : Nat)
  | mvar (x : Nat)
deriving Repr, DecidableEq

/-- `expr::NAME`. -/
def NAME : Nat := 2 ^ 31

/-! ## As they're written -/

/-- What's written of a row: `Row` in `Source::exprs`. -/
structure ExprRow where
  what : Nat
  which : Nat := 0
  first : Said
  second : Said
  more : List Nat := []

/-- The row `r`. (`expr::APP` 0, `LAM` 1, `PI` 5, `LET` 9, `HAVE` 10, `CONST` 11, `PROJ` 12, `MDATA` 13, `OTHER` 15; there `BVAR` 0, `SORT` 1, `NAT` 2, `BIG_NAT` 3, `STR` 4, `FVAR` 5, `MVAR` 6.) -/
def exprRowOf (r : Nat) : Expr → ExprRow
  | .app f a => { what := 0, first := .before r f, second := .before r a }
  | .lam x t b i => { what := 1 + i, first := .before r t, second := .before r b, more := [x ||| NAME] }
  | .pi x t b i => { what := 5 + i, first := .before r t, second := .before r b, more := [x ||| NAME] }
  | .let_ x t v b have_ => { what := if have_ then 10 else 9, first := .before r t, second := .before r v, more := [x ||| NAME, b] }
  | .const c ls => { what := 11, first := .far (c ||| NAME), second := .plain ls }
  | .proj s k x => { what := 12, first := .plain k, second := .before r x, more := [s ||| NAME] }
  | .mdata d x => { what := 13, first := .plain d, second := .before r x }
  | .bvar k => { what := 15, which := 0, first := .plain k, second := .here 0 }
  | .sort l => { what := 15, which := 1, first := .plain l, second := .here 0 }
  | .nat n => { what := 15, which := 2, first := .plain (n &&& 0xFFFFFFFF), second := .plain (n >>> 32) }
  | .bigNat n => { what := 15, which := 3, first := .plain n, second := .here 0 }
  | .str s => { what := 15, which := 4, first := .plain s, second := .here 0 }
  | .fvar f => { what := 15, which := 5, first := .plain f, second := .here 0 }
  | .mvar x => { what := 15, which := 6, first := .plain x, second := .here 0 }

namespace ExprRow

/-- The far numbers of the row. -/
def gather (r : ExprRow) : List Nat := r.first.gather ++ r.second.gather ++ r.more
/-- Its control byte. -/
def control (r : ExprRow) : UInt8 := UInt8.ofNat (r.what <<< 4 ||| r.first.class_ <<< 2 ||| r.second.class_)
/-- The byte before the numbers of one that's `OTHER`. -/
def pre (r : ExprRow) : Bytes := if r.what = 15 then [UInt8.ofNat r.which] else []
/-- Its numbers. -/
def put (all : List Nat) (r : ExprRow) : Bytes :=
  r.pre ++ r.first.put all ++ r.second.put all ++ (r.more.map fun v => bytes (width all.length) (place all v)).flatten

theorem pre_none {r : ExprRow} (h : r.what ≠ 15) : r.pre = [] := ite_eq_right h
theorem pre_other {r : ExprRow} (h : r.what = 15) : r.pre = [UInt8.ofNat r.which] := ite_eq_left h

end ExprRow

/-- The rows from the row `from_` on. -/
def exprRows : (from_ : Nat) → List Expr → List ExprRow
  | _, [] => []
  | r, e :: es => exprRowOf r e :: exprRows (r + 1) es

/-- `Source::exprs`. -/
def putExprs (from_ : Nat) (es : List Expr) : Bytes :=
  let rows := exprRows from_ es
  let far := done (rows.map ExprRow.gather).flatten
  putFar far SHORT ++ rows.map ExprRow.control ++ (rows.map (ExprRow.put far)).flatten

/-! ## As they're read -/

/-- `more` in `expr_lengths`: how many bytes a row has beside its first and its second number. -/
def moreLength (width what : Nat) : Nat := if 1 ≤ what ∧ what < 9 ∨ what = 12 then width else if what = 9 ∨ what = 10 then 2 * width else if what = 15 then 1 else 0

/-- `expr_lengths`: how many bytes a row's numbers have, by its control byte. -/
def exprLength (width c : Nat) : Nat := long4 width (c >>> 2 &&& 3) + long4 width (c &&& 3) + moreLength width (c >>> 4)

theorem moreLength_binder {width what : Nat} (h : 1 ≤ what ∧ what < 9) : moreLength width what = width := ite_eq_left (.inl h)

/-- `EXPR_LENGTHS[width - 1][c]`. -/
def lengthOf (width c : Nat) : Out Nat := if 1 ≤ width ∧ width ≤ 3 ∧ c < 256 then ok (exprLength width c) else panics

/-- `Exprs::far_at`. -/
def exprFarAt (rows : Nat) : Nat := 4 + (rows + 1) / 2

/-- `Exprs::size`. -/
def exprSize (b : Bytes) (rows : Nat) : Out Nat := do
  let (n, _) ← readCount b 0
  ok (4 * (exprFarAt rows + 1 + n))

/-- How much the rows before each one have. -/
def befores : Nat → List Nat → List Nat
  | _, [] => []
  | before, l :: ls => before :: befores (before + l) ls

/-- `Exprs::work`: what it wrote, as many bytes of `to` as it says. -/
def exprWork (b : Bytes) (rows : Nat) (to : Bytes) : Out Bytes := do
  let (n, p) ← readCount b 0
  let farAt := exprFarAt rows
  -- (`to.split_at_mut(4 * far_at)`, and `far[4..]`)
  if to.length < 4 * farAt + 4 then panics else
  let (far, p) ← far32 b p n
  let to ← setAll 4 to (4 * farAt + 4) far
  let width := width n
  let to ← setAll 4 to 0 [p, p + rows, width, farAt]
  let controls ← own b p rows
  let lengths := controls.map fun c => exprLength width c.toNat
  let to ← setAll 2 to 16 (befores 0 lengths)
  let before := lengths.sum
  let _ ← own b (p + rows) before
  if p + rows + before + SPARE = b.length then ok (to.take (4 * (farAt + 1 + n))) else no

/-- What whoever reads knows of the other tables: which numbers there are (`RowCheck`). -/
structure Checks where
  expr : Nat → Bool
  name : Nat → Bool
  level : Nat → Bool
  levels : Nat → Bool
  nat : Nat → Bool
  str : Nat → Bool
  mdata : Nat → Bool

/-- A number that there has to be, and one of which `has` knows. -/
def checked (has : Nat → Bool) (x : Option Nat) : Out Nat := do
  let x ← of x
  let _ ← when (has x)
  ok x

/-- A name's number, which has the top bit. -/
def named (c : Checks) (x : Option Nat) : Out Nat := do
  let x ← of x
  if x &&& NAME = 0 then no else
  checked c.name (some (x &&& (2 ^ 32 - 1 - NAME)))

/-! The arms of the `match` in `Exprs::row`. `f` are the far numbers behind one more word, `width` how many bytes a place among them has, `word` is the word that the row's numbers begin with, `more` the one behind its first and its
second number, and `first` and `second` say how these two are said. -/

def exprApp (f : Bytes) (width id : Nat) (c : Checks) (first second word : Nat) : Out Expr := do
  let (x, word) := nextBefore f width first id word
  let (a, _) := nextBefore f width second id word
  ok (.app (← checked c.expr x) (← checked c.expr a))

def exprBinder (f : Bytes) (width id : Nat) (c : Checks) (what first second word : Nat) (more : Out Nat) : Out Expr := do
  let (t, word) := nextBefore f width first id word
  let (e, _) := nextBefore f width second id word
  let more ← more
  let n ← named c (far32At f width more).1
  let t ← checked c.expr t
  let e ← checked c.expr e
  ok (if what < 5 then .lam n t e ((what - 1) &&& 3) else .pi n t e ((what - 5) &&& 3))

def exprLet (f : Bytes) (width id : Nat) (c : Checks) (what first second word : Nat) (more : Out Nat) : Out Expr := do
  let (t, word) := nextBefore f width first id word
  let (v, _) := nextBefore f width second id word
  let more ← more
  let (n, more) := far32At f width more
  let n ← named c n
  let (e, _) := far32At f width more
  ok (.let_ n (← checked c.expr t) (← checked c.expr v) (← checked c.expr e) (what = 10))

def exprConst (f : Bytes) (width : Nat) (c : Checks) (first second word : Nat) : Out Expr := do
  let (n, word) := next32 f width first word
  let n ← named c n
  let (ls, _) := next32 f width second word
  ok (.const n (← checked c.levels ls))

def exprProj (f : Bytes) (width id : Nat) (c : Checks) (first second word : Nat) (more : Out Nat) : Out Expr := do
  let (k, word) := next32 f width first word
  let k ← of k
  let (x, _) := nextBefore f width second id word
  let more ← more
  let s ← named c (far32At f width more).1
  ok (.proj s k (← checked c.expr x))

def exprMData (f : Bytes) (width id : Nat) (c : Checks) (first second word : Nat) : Out Expr := do
  let (d, word) := next32 f width first word
  let (x, _) := nextBefore f width second id word
  let d ← checked c.mdata d
  ok (.mdata d (← checked c.expr x))

/-- What the byte before the numbers says of a row that's `OTHER`. -/
def otherOf (c : Checks) (which x y : Nat) : Out Expr :=
  if which = 2 then ok (.nat (x ||| y <<< 32))
  else if y ≠ 0 then no
  else if which = 0 then ok (.bvar x)
  else if which = 1 then .sort <$> checked c.level (some x)
  else if which = 3 then .bigNat <$> checked c.nat (some x)
  else if which = 4 then .str <$> checked c.str (some x)
  else if which = 5 then .fvar <$> checked c.name (some x)
  else if which = 6 then .mvar <$> checked c.name (some x)
  else no

def exprOther (f : Bytes) (width : Nat) (c : Checks) (first second word : Nat) : Out Expr := do
  let (which, word) := nextBytes word 1
  let (x, word) := next32 f width first word
  let x ← of x
  let (y, _) := next32 f width second word
  let y ← of y
  otherOf c which x y

/-- Which of them it is, by the upper half of the control byte. -/
def exprOf (f : Bytes) (width id : Nat) (c : Checks) (what first second word : Nat) (more : Out Nat) : Out Expr :=
  if what = 0 then exprApp f width id c first second word
  else if what < 9 then exprBinder f width id c what first second word more
  else if what < 11 then exprLet f width id c what first second word more
  else if what = 11 then exprConst f width c first second word
  else if what = 12 then exprProj f width id c first second word more
  else if what = 13 then exprMData f width id c first second word
  else if what = 15 then exprOther f width c first second word
  else no

/-- `Exprs::row`: row `i` of the piece, the table's row `id`. -/
def exprRow (b w : Bytes) (id i : Nat) (c : Checks) : Out Expr := do
  let control ← wordOf 4 w 0
  let width ← wordOf 4 w 2
  let numbers ← wordOf 4 w 1
  let before ← le <$> cut w (16 + 2 * i) 2
  let at_ := numbers + before
  let farAt ← wordOf 4 w 3
  if w.length < 4 * farAt then panics else
  let f := w.drop (4 * farAt)
  let its ← byteAt b (control + i)
  let word ← wordAt b at_
  exprOf f width id c (its >>> 4) (its >>> 2 &&& 3) (its &&& 3) word (do wordAt b (at_ + (← lengthOf width (its &&& 15))))

/-! ## What `work` leaves -/

/-- The bytes that each row's numbers have. -/
def exprLengths (n : Nat) (cs : Bytes) : List Nat := cs.map fun c => exprLength (width n) c.toNat

theorem length_befores (n : Nat) (l : List Nat) : (befores n l).length = l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => simp [befores, ih]

theorem befores_at {l : List Nat} {n i : Nat} (h : i < l.length) : (befores n l)[i]? = some (n + (l.take i).sum) := by
  induction l generalizing n i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp [befores]
    | succ i =>
      rw [befores, List.getElem?_cons_succ, ih (by simpa using h)]
      simp [Nat.add_assoc]

theorem mem_le_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with e | m
    · omega
    · have := ih m; omega

theorem sum_take_le (l : List Nat) (i : Nat) : (l.take i).sum ≤ l.sum := by
  conv => rhs; rw [← List.take_append_drop i l, List.sum_append]
  omega

theorem sum_take_succ {l : List Nat} {i a : Nat} (h : l[i]? = some a) : (l.take i).sum + a ≤ l.sum := by
  have := sum_take_le l (i + 1)
  rw [List.take_add_one, h] at this
  simpa using this

/-- What there is beside a piece `b` once it's worked out: `far` are its far numbers, `cs` its control bytes, which begin at `q`. -/
structure ExprWorked (b w : Bytes) (rows : Nat) (far : List Nat) (q : Nat) (cs : Bytes) : Prop where
  control : wordOf 4 w 0 = ok q
  numbers : wordOf 4 w 1 = ok (q + rows)
  width : wordOf 4 w 2 = ok (width far.length)
  far_at : wordOf 4 w 3 = ok (exprFarAt rows)
  fits : 4 * exprFarAt rows ≤ w.length
  has_far : HasFar (w.drop (4 * exprFarAt rows)) far
  before : ∀ i, i < rows → le <$> cut w (16 + 2 * i) 2 = ok (((exprLengths far.length cs).take i).sum % 2 ^ 16)
  stands : Stands b q cs
  count : cs.length = rows
  ends : q + rows + (exprLengths far.length cs).sum + 16 = b.length

/-- **What `Exprs::work` comes to,** whatever the bytes are: where the numbers of all rows end where the piece ends, it leaves what [`ExprWorked`] says; else there's no such piece. It doesn't panic. -/
theorem exprWork_is {b to : Bytes} {rows n p : Nat} (h1 : readCount b 0 = ok (n, p)) (hs : to.length = 4 * (exprFarAt rows + 1 + n)) (hb : b.length < 2 ^ 32 + 16) :
    (exprWork b rows to = no ∧ ∀ far q cs, far32 b p n = ok (far, q) → own b q rows = ok cs → q + rows + (exprLengths far.length cs).sum + 16 ≠ b.length) ∨
    ∃ w far q cs, exprWork b rows to = ok w ∧ far32 b p n = ok (far, q) ∧ own b q rows = ok cs ∧ ExprWorked b w rows far q cs := by
  unfold exprWork
  rw [h1]
  simp only [ok_then]
  rw [ite_eq_right (by omega)]
  obtain ⟨calm, k⟩ := far32_ok b p n
  cases hf : far32 b p n with
  | no => exact .inl ⟨rfl, nofun⟩
  | panics => exact absurd hf calm
  | ok r =>
    obtain ⟨far, q⟩ := r
    obtain ⟨len, lt, _⟩ := k far q hf
    simp only [ok_then]
    have fa : 4 + rows / 2 ≤ exprFarAt rows ∧ 2 * exprFarAt rows ≥ 8 + rows := by unfold exprFarAt; omega
    obtain ⟨t1, e1, l1, s1, o1⟩ := setAll_is (n := 4) (l := far) (to := to) (p := 4 * exprFarAt rows + 4) (by rw [len]; omega)
    rw [e1]
    simp only [ok_then]
    obtain ⟨t2, e2, l2, s2, o2⟩ := setAll_is (n := 4) (l := [q, q + rows, width n, exprFarAt rows]) (to := t1) (p := 0) (by simp; omega)
    rw [e2]
    simp only [ok_then]
    cases ho : own b q rows with
    | no => exact .inl ⟨rfl, fun _ _ _ e1 e2 => by cases e1; rw [ho] at e2; cases e2⟩
    | panics => exact absurd ho (own_calm _ _ _)
    | ok cs =>
      obtain ⟨o3, o4, o5⟩ := own_ok ho
      simp only [ok_then]
      rw [show (cs.map fun c => exprLength (width n) c.toNat) = exprLengths far.length cs by rw [len]; rfl]
      have lc : (exprLengths far.length cs).length = rows := by simp [exprLengths, o5]
      obtain ⟨t3, e3, l3, s3, o3'⟩ := setAll_is (n := 2) (l := befores 0 (exprLengths far.length cs)) (to := t2) (p := 16) (by rw [length_befores, lc]; omega)
      rw [e3]
      simp only [ok_then]
      cases ho2 : own b (q + rows) (exprLengths far.length cs).sum with
      | panics => exact absurd ho2 (own_calm _ _ _)
      | no =>
        refine .inl ⟨rfl, fun _ _ _ e1 e2 e3 => ?_⟩
        cases e1; rw [ho] at e2; cases e2
        unfold own SPARE at ho2
        rw [ite_eq_left (by omega)] at ho2; cases ho2
      | ok ns =>
        simp only [ok_then]
        split
        · next e =>
          unfold SPARE at e
          refine .inr ⟨_, far, q, cs, rfl, rfl, ho, ?_⟩
          have take : t3.take (4 * (exprFarAt rows + 1 + n)) = t3 := List.take_of_length_le (by omega)
          rw [take]
          have heads : Stands t3 0 (words 4 [q, q + rows, width n, exprFarAt rows]) := o3' _ _ (.inl (by simp)) s2
          have fars : Stands t3 (4 * exprFarAt rows + 4) (words 4 far) := o3' _ _ (.inr (by rw [length_befores, lc]; omega)) (o2 _ _ (.inr (by simp; omega)) s1)
          have hq : q + rows < 2 ^ 32 := by omega
          have hw := width_is n
          have hfa : exprFarAt rows < 2 ^ 32 := by unfold exprFarAt; omega
          have word : ∀ k v, [q, q + rows, width n, exprFarAt rows][k]? = some v → v < 256 ^ 4 → wordOf 4 t3 k = ok v := fun k v h1 h2 => by
            have := heads.nth h1
            rw [Nat.zero_add] at this
            exact this.wordOf h2
          refine ⟨word 0 _ rfl (by simp; omega), word 1 _ rfl (by simpa using hq), ?_, word 3 _ rfl (by simpa using hfa), by omega, ?_, fun i hi => ?_, ?_, o5, e⟩
          · rw [len]; exact word 2 _ rfl (by simp; omega)
          · refine HasFar.of ?_ lt
            have := fars.behind (q := 4 * exprFarAt rows) (by omega)
            rwa [Nat.add_sub_cancel_left] at this
          · have hv := befores_at (n := 0) (l := exprLengths far.length cs) (i := i) (by omega)
            have := s3.nth hv
            have := this.cut
            rw [length_bytes] at this
            rw [this, map_ok, le_bytes, Nat.zero_add]
          · rw [o4]
            exact ⟨b.take q, (b.drop q).drop rows, by rw [List.append_assoc, List.take_append_drop, List.take_append_drop], by simp; omega⟩
        · next e =>
          refine .inl ⟨rfl, fun _ _ _ e1 e2 => ?_⟩
          cases e1; rw [ho] at e2; cases e2
          unfold SPARE at e; exact e

/-! ## Whatever the bytes are -/

/-- Each number in the row is one that `c` knows of. -/
def Expr.Known (c : Checks) : Expr → Prop
  | .app f a => c.expr f = true ∧ c.expr a = true
  | .lam x t b _ | .pi x t b _ => c.name x = true ∧ c.expr t = true ∧ c.expr b = true
  | .let_ x t v b _ => c.name x = true ∧ c.expr t = true ∧ c.expr v = true ∧ c.expr b = true
  | .const n ls => c.name n = true ∧ c.levels ls = true
  | .proj s _ x => c.name s = true ∧ c.expr x = true
  | .mdata d x => c.mdata d = true ∧ c.expr x = true
  | .bvar _ | .nat _ => True
  | .sort l => c.level l = true
  | .bigNat n => c.nat n = true
  | .str s => c.str s = true
  | .fvar f => c.name f = true
  | .mvar x => c.name x = true

theorem checked_ok {has : Nat → Bool} {x : Option Nat} {y : Nat} (h : checked has x = ok y) : x = some y ∧ has y = true := by
  cases x with
  | none => cases h
  | some x =>
    simp only [checked, of_some, ok_then] at h
    obtain ⟨u, h1, h2⟩ := then_ok.mp h
    cases h2
    exact ⟨rfl, when_ok.mp h1⟩

theorem checked_calm (has : Nat → Bool) (x : Option Nat) : Calm (checked has x) := by
  cases x with
  | none => nofun
  | some x =>
    simp only [checked, of_some, ok_then]
    exact calm_then (calm_when _) fun _ _ => calm_ok _

theorem named_ok {c : Checks} {x : Option Nat} {y : Nat} (h : named c x = ok y) : c.name y = true := by
  cases x with
  | none => cases h
  | some x =>
    simp only [named, of_some, ok_then] at h
    split at h
    · cases h
    · exact (checked_ok h).2

theorem named_calm (c : Checks) (x : Option Nat) : Calm (named c x) := by
  cases x with
  | none => nofun
  | some x =>
    simp only [named, of_some, ok_then]
    split
    · nofun
    · exact checked_calm _ _

theorem and3 (n : Nat) : n &&& 3 ≤ 3 := Nat.and_le_right

theorem long4_le {w k : Nat} (h : w ≤ 3) : long4 w k ≤ 3 := by
  unfold long4
  match k with
  | 0 | 1 | 2 => simp
  | 3 => simpa using h
  | k + 4 => simp

theorem exprLength_low {w c : Nat} (hw : w ≤ 3) : exprLength w (c &&& 15) ≤ 6 := by
  have h : c &&& 15 ≤ 15 := Nat.and_le_right
  have z : (c &&& 15) >>> 4 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
  unfold exprLength
  rw [z]
  have := long4_le (k := (c &&& 15) >>> 2 &&& 3) hw
  have := long4_le (k := (c &&& 15) &&& 3) hw
  simp [moreLength]
  omega

theorem exprOf_ok (f : Bytes) (width id : Nat) (c : Checks) (what first second word : Nat) (m : Nat) :
    Calm (exprOf f width id c what first second word (ok m)) ∧ ∀ e, exprOf f width id c what first second word (ok m) = ok e → e.Known c := by
  unfold exprOf
  split
  · refine ⟨calm_then (checked_calm _ _) fun _ _ => calm_then (checked_calm _ _) fun _ _ => calm_ok _, fun e he => ?_⟩
    obtain ⟨_, h1, he⟩ := then_ok.mp he
    obtain ⟨_, h2, he⟩ := then_ok.mp he
    cases he
    exact ⟨(checked_ok h1).2, (checked_ok h2).2⟩
  split
  · refine ⟨calm_then (calm_ok _) fun _ _ => calm_then (named_calm _ _) fun _ _ => calm_then (checked_calm _ _) fun _ _ => calm_then (checked_calm _ _) fun _ _ => calm_ok _, fun e he => ?_⟩
    obtain ⟨_, _, he⟩ := then_ok.mp he
    obtain ⟨_, h1, he⟩ := then_ok.mp he
    obtain ⟨_, h2, he⟩ := then_ok.mp he
    obtain ⟨_, h3, he⟩ := then_ok.mp he
    cases he
    split <;> exact ⟨named_ok h1, (checked_ok h2).2, (checked_ok h3).2⟩
  split
  · refine ⟨calm_then (calm_ok _) fun _ _ => calm_then (named_calm _ _) fun _ _ => calm_then (checked_calm _ _) fun _ _ => calm_then (checked_calm _ _) fun _ _ => calm_then (checked_calm _ _) fun _ _ => calm_ok _, fun e he => ?_⟩
    obtain ⟨_, _, he⟩ := then_ok.mp he
    obtain ⟨_, h1, he⟩ := then_ok.mp he
    obtain ⟨_, h2, he⟩ := then_ok.mp he
    obtain ⟨_, h3, he⟩ := then_ok.mp he
    obtain ⟨_, h4, he⟩ := then_ok.mp he
    cases he
    exact ⟨named_ok h1, (checked_ok h2).2, (checked_ok h3).2, (checked_ok h4).2⟩
  split
  · refine ⟨calm_then (named_calm _ _) fun _ _ => calm_then (checked_calm _ _) fun _ _ => calm_ok _, fun e he => ?_⟩
    obtain ⟨_, h1, he⟩ := then_ok.mp he
    obtain ⟨_, h2, he⟩ := then_ok.mp he
    cases he
    exact ⟨named_ok h1, (checked_ok h2).2⟩
  split
  · refine ⟨calm_then (calm_of _) fun _ _ => calm_then (calm_ok _) fun _ _ => calm_then (named_calm _ _) fun _ _ => calm_then (checked_calm _ _) fun _ _ => calm_ok _, fun e he => ?_⟩
    obtain ⟨_, _, he⟩ := then_ok.mp he
    obtain ⟨_, _, he⟩ := then_ok.mp he
    obtain ⟨_, h1, he⟩ := then_ok.mp he
    obtain ⟨_, h2, he⟩ := then_ok.mp he
    cases he
    exact ⟨named_ok h1, (checked_ok h2).2⟩
  split
  · refine ⟨calm_then (checked_calm _ _) fun _ _ => calm_then (checked_calm _ _) fun _ _ => calm_ok _, fun e he => ?_⟩
    obtain ⟨_, h1, he⟩ := then_ok.mp he
    obtain ⟨_, h2, he⟩ := then_ok.mp he
    cases he
    exact ⟨(checked_ok h1).2, (checked_ok h2).2⟩
  split
  · refine ⟨calm_then (calm_of _) fun _ _ => calm_then (calm_of _) fun _ _ => ?_, fun e he => ?_⟩
    · unfold otherOf
      repeat' split
      all_goals first | exact calm_ok _ | exact calm_no | exact calm_map (checked_calm _ _)
    · obtain ⟨_, _, he⟩ := then_ok.mp he
      obtain ⟨_, _, he⟩ := then_ok.mp he
      unfold otherOf at he
      have map : ∀ {has : Nat → Bool} {x : Option Nat} {g : Nat → Expr}, g <$> checked has x = ok e → ∃ y, e = g y ∧ has y = true := fun {has x g} he => by
        cases h : checked has x with
        | ok y => rw [h] at he; cases he; exact ⟨y, rfl, (checked_ok h).2⟩
        | no => rw [h] at he; cases he
        | panics => rw [h] at he; cases he
      repeat' split at he
      all_goals first
        | (cases he; done)
        | (cases he; trivial)
        | (obtain ⟨y, rfl, h1⟩ := map he; exact h1)
  · exact ⟨calm_no, nofun⟩

/-- Where row `i` begins, and what's asked of the piece there. -/
theorem exprRow_is {b w : Bytes} {rows q i : Nat} {far : List Nat} {cs : Bytes} (h : ExprWorked b w rows far q cs) (hi : i < rows) (id : Nat) (c : Checks) :
    ∃ x word more, cs[i]? = some x ∧ wordAt b (q + rows + ((exprLengths far.length cs).take i).sum % 2 ^ 16) = ok word ∧
      wordAt b (q + rows + ((exprLengths far.length cs).take i).sum % 2 ^ 16 + exprLength (width far.length) (x.toNat &&& 15)) = ok more ∧
      exprRow b w id i c = exprOf (w.drop (4 * exprFarAt rows)) (width far.length) id c (x.toNat >>> 4) (x.toNat >>> 2 &&& 3) (x.toNat &&& 3) word (ok more) := by
  have hw := width_is far.length
  have hb : q + rows + ((exprLengths far.length cs).take i).sum % 2 ^ 16 + 16 ≤ b.length := by
    have := sum_take_le (exprLengths far.length cs) i
    have := h.ends
    have := Nat.mod_le ((exprLengths far.length cs).take i).sum (2 ^ 16)
    omega
  have hx : cs[i]? = some cs[i]! := by
    have : i < cs.length := by have := h.count; omega
    simp [this]
  have hx' : b[q + i]? = some cs[i]! := by
    have := (stands_iff.mp h.stands).2 i (by have := h.count; omega)
    rw [this, hx]
  refine ⟨cs[i]!, ?_⟩
  generalize cs[i]! = x at *
  unfold exprRow
  rw [h.control, h.width, h.numbers, h.before i hi, h.far_at]
  simp only [ok_then]
  rw [ite_eq_right (by have := h.fits; omega)]
  simp only [byteAt, hx', ok_then]
  generalize ((exprLengths far.length cs).take i).sum % 2 ^ 16 = before at *
  have cw : ∀ p, p + 8 ≤ b.length → ∃ v, wordAt b p = ok v := fun p hp => ⟨_, by rw [wordAt, cut_of hp]; rfl⟩
  obtain ⟨v, hv⟩ := cw (q + rows + before) (by omega)
  have ll : lengthOf (width far.length) (x.toNat &&& 15) = ok (exprLength (width far.length) (x.toNat &&& 15)) := by
    have : x.toNat &&& 15 ≤ 15 := Nat.and_le_right
    rw [lengthOf, ite_eq_left (by omega)]
  have low := exprLength_low (c := x.toNat) hw.2.1
  obtain ⟨m, hm⟩ := cw (q + rows + before + exprLength (width far.length) (x.toNat &&& 15)) (by omega)
  exact ⟨v, m, hx, hv, hm, by rw [hv, ll]; simp only [ok_then, hm]⟩

/-- **A row of a piece that `work` has let pass** is one whose numbers are all known, or none; and it's never a panic. -/
theorem exprRow_ok {b w : Bytes} {rows q i : Nat} {far : List Nat} {cs : Bytes} (h : ExprWorked b w rows far q cs) (hi : i < rows) (id : Nat) (c : Checks) :
    Calm (exprRow b w id i c) ∧ ∀ e, exprRow b w id i c = ok e → e.Known c := by
  obtain ⟨x, v, m, -, -, -, e⟩ := exprRow_is h hi id c
  rw [e]
  exact exprOf_ok _ _ _ _ _ _ _ _ _

/-! ## What was written is what's read -/

/-- What the row `r` may be: its parts come before it, and each number has no more bits than there's room for. -/
def Expr.Fits (r : Nat) : Expr → Prop
  | .app f a => f < r ∧ a < r
  | .lam x t b i | .pi x t b i => x < 2 ^ 31 ∧ t < r ∧ b < r ∧ i < 4
  | .let_ x t v b _ => x < 2 ^ 31 ∧ t < r ∧ v < r ∧ b < r
  | .const n ls => n < 2 ^ 31 ∧ ls < 2 ^ 32
  | .proj s k x => s < 2 ^ 31 ∧ k < 2 ^ 32 ∧ x < r
  | .mdata d x => d < 2 ^ 32 ∧ x < r
  | .nat n => n < 2 ^ 64
  | .bvar x | .sort x | .bigNat x | .str x | .fvar x | .mvar x => x < 2 ^ 32

theorem named_is {c : Checks} {x : Nat} (h : x < 2 ^ 31) (k : c.name x = true) : named c (some (x ||| NAME)) = ok x := by
  have e : x ||| NAME = x + 2 ^ 31 * 1 := by rw [show NAME = 2 ^ 31 * 1 from rfl, or_beside h]
  have n : (x + 2 ^ 31 * 1) &&& NAME = 2 ^ 31 := by
    rw [show NAME = 0 + 2 ^ 31 * 1 from rfl, and_split h (by decide)]; simp
  have m : (x + 2 ^ 31 * 1) &&& (2 ^ 32 - 1 - NAME) = x := by
    rw [show (2 ^ 32 - 1 - NAME) = 2 ^ 31 - 1 from rfl, and_low]; omega
  simp only [named, of_some, ok_then]
  rw [e, n, m, ite_eq_right (by decide)]
  simp [checked, k]

theorem checked_is {has : Nat → Bool} {x : Nat} (h : has x = true) : checked has (some x) = ok x := by simp [checked, h]

theorem name_lt {x : Nat} (h : x < 2 ^ 31) : x ||| NAME < 2 ^ 32 := by
  have e : x ||| NAME = x + 2 ^ 31 * 1 := by rw [show NAME = 2 ^ 31 * 1 from rfl, or_beside h]
  omega

/-- **An arm of the `match` gives the row that was written.** -/
theorem exprOf_is {f : Bytes} {all : List Nat} {r word more : Nat} {c : Checks} {e : Expr} (hf : HasFar f all) (l : all.length ≤ 2 ^ 24) (hr : r < 2 ^ 32) (fits : e.Fits r) (known : e.Known c)
    (h : ∀ x ∈ (exprRowOf r e).gather, x ∈ all)
    (b1 : Begins word ((exprRowOf r e).pre ++ (exprRowOf r e).first.put all ++ (exprRowOf r e).second.put all))
    (b2 : Begins more ((exprRowOf r e).more.map fun v => bytes (width all.length) (place all v)).flatten) :
    exprOf f (width all.length) r c (exprRowOf r e).what (exprRowOf r e).first.class_ (exprRowOf r e).second.class_ word (ok more) = ok e := by
  -- a row of two parts, or of a number and a part, which begin at the word
  have two : ∀ {p1 p2 : Nat}, p1 < r → p2 < r → (∀ x ∈ (Said.before r p1).gather, x ∈ all) → (∀ x ∈ (Said.before r p2).gather, x ∈ all) → Begins word ((Said.before r p1).put all ++ (Said.before r p2).put all) →
      (nextBefore f (width all.length) (Said.before r p1).class_ r word).1 = some p1 ∧ (nextBefore f (width all.length) (Said.before r p2).class_ r (nextBefore f (width all.length) (Said.before r p1).class_ r word).2).1 = some p2 := by
    intro p1 p2 h1 h2 g1 g2 b
    obtain ⟨k1, k2⟩ := nextBefore_is hf h1 hr g1 l b
    exact ⟨k1, (nextBefore_is (y := []) hf h2 hr g2 l (by simpa using k2)).1⟩
  have plain : ∀ {v w : Nat} {y : Bytes}, (∀ x ∈ (Said.plain v).gather, x ∈ all) → Begins w ((Said.plain v).put all ++ y) →
      (next32 f (width all.length) (Said.plain v).class_ w).1 = some v ∧ Begins (next32 f (width all.length) (Said.plain v).class_ w).2 y := fun h b => next32_is hf h l b
  have zero : Said.here 0 = Said.plain 0 := rfl
  have far1 : ∀ {v : Nat}, v ∈ all → Begins more (bytes (width all.length) (place all v)) → (far32At f (width all.length) more).1 = some v := fun h b => (far32At_is (y := []) hf h l (by simpa using b)).1
  -- a row that's `OTHER`
  have other : ∀ {which v v' : Nat}, which < 256 → (∀ x ∈ (Said.plain v).gather, x ∈ all) → (∀ x ∈ (Said.plain v').gather, x ∈ all) → Begins word ([UInt8.ofNat which] ++ (Said.plain v).put all ++ (Said.plain v').put all) →
      exprOther f (width all.length) c (Said.plain v).class_ (Said.plain v').class_ word = otherOf c which v v' := by
    intro which v v' hw g1 g2 b
    rw [List.append_assoc] at b
    obtain ⟨k1, k2⟩ := nextBytes_of (n := 1) b (by decide) rfl
    have k1 : (nextBytes word 1).1 = which := by rw [k1]; simp only [le, ofNat_is]; omega
    obtain ⟨k3, k4⟩ := plain g1 k2
    obtain ⟨k5, -⟩ := plain (y := []) g2 (by simpa using k4)
    simp only [exprOther, k1, k3, of_some, ok_then, k5]
  cases e with
  | app p1 p2 =>
    rw [ExprRow.pre_none (by simp [exprRowOf])] at b1
    simp only [exprRowOf, ExprRow.gather, List.append_nil, List.mem_append, or_imp, forall_and] at h b1
    obtain ⟨k1, k2⟩ := two fits.1 fits.2 h.1 h.2 (by simpa using b1)
    simp only [exprRowOf]
    rw [exprOf, ite_eq_left rfl]
    simp only [exprApp, k1, k2, checked_is known.1, checked_is known.2, ok_then]
  | lam x t b i =>
    obtain ⟨h1, h2, h3, h4⟩ := fits
    rw [ExprRow.pre_none (by simp only [exprRowOf]; omega)] at b1
    simp only [exprRowOf, ExprRow.gather, List.mem_append, or_imp, forall_and] at h b1 b2
    obtain ⟨k1, k2⟩ := two h2 h3 h.1.1 h.1.2 (by simpa using b1)
    have k3 := far1 (h.2 _ List.mem_cons_self) (by simpa using b2)
    simp only [exprRowOf]
    rw [exprOf, ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [exprBinder, ok_then, k1, k2, k3, named_is h1 known.1, checked_is known.2.1, checked_is known.2.2]
    rw [ite_eq_left (by omega), show (1 + i - 1) &&& 3 = i by rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, and_low]; omega]
  | pi x t b i =>
    obtain ⟨h1, h2, h3, h4⟩ := fits
    rw [ExprRow.pre_none (by simp only [exprRowOf]; omega)] at b1
    simp only [exprRowOf, ExprRow.gather, List.mem_append, or_imp, forall_and] at h b1 b2
    obtain ⟨k1, k2⟩ := two h2 h3 h.1.1 h.1.2 (by simpa using b1)
    have k3 := far1 (h.2 _ List.mem_cons_self) (by simpa using b2)
    simp only [exprRowOf]
    rw [exprOf, ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [exprBinder, ok_then, k1, k2, k3, named_is h1 known.1, checked_is known.2.1, checked_is known.2.2]
    rw [ite_eq_right (by omega), show (5 + i - 5) &&& 3 = i by rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, and_low]; omega]
  | let_ x t v b have_ =>
    obtain ⟨h1, h2, h3, h4⟩ := fits
    have hw : (if have_ = true then 10 else 9) = 9 ∨ (if have_ = true then 10 else 9) = 10 := by cases have_ <;> simp
    rw [ExprRow.pre_none (by simp only [exprRowOf]; omega)] at b1
    simp only [exprRowOf, ExprRow.gather, List.mem_append, or_imp, forall_and] at h b1 b2
    obtain ⟨k1, k2⟩ := two h2 h3 h.1.1 h.1.2 (by simpa using b1)
    obtain ⟨k3, k4⟩ := far32At_is hf (h.2 (x ||| NAME) (by simp)) l (by simpa using b2)
    have k5 := (far32At_is (y := []) hf (h.2 b (by simp)) l (by simpa using k4)).1
    simp only [exprRowOf]
    rw [exprOf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [exprLet, ok_then, k1, k2, k3, k5, named_is h1 known.1, checked_is known.2.1, checked_is known.2.2.1, checked_is known.2.2.2]
    cases have_ <;> simp
  | const n ls =>
    obtain ⟨h1, h2⟩ := fits
    rw [ExprRow.pre_none (by simp [exprRowOf])] at b1
    simp only [exprRowOf, ExprRow.gather, List.append_nil, List.mem_append, or_imp, forall_and] at h b1
    obtain ⟨k1, k2⟩ := far32At_is hf (h.1 (n ||| NAME) (by simp [Said.gather])) l (by rw [List.nil_append] at b1; exact b1)
    obtain ⟨k3, -⟩ := plain (y := []) h.2 (by simpa using k2)
    have e1 : ∀ w, next32 f (width all.length) (Said.far (n ||| NAME)).class_ w = far32At f (width all.length) w := fun w => by simp [next32, Said.class_]
    simp only [exprRowOf]
    rw [exprOf, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    simp only [exprConst, e1, k1, k3, named_is h1 known.1, checked_is known.2, ok_then]
  | proj s k x =>
    obtain ⟨h1, h2, h3⟩ := fits
    rw [ExprRow.pre_none (by simp [exprRowOf])] at b1
    simp only [exprRowOf, ExprRow.gather, List.mem_append, or_imp, forall_and] at h b1 b2
    obtain ⟨k1, k2⟩ := plain h.1.1 (by simpa using b1)
    obtain ⟨k3, -⟩ := nextBefore_is (y := []) hf h3 hr h.1.2 l (by simpa using k2)
    have k4 := far1 (h.2 _ List.mem_cons_self) (by simpa using b2)
    simp only [exprRowOf]
    rw [exprOf, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    simp only [exprProj, k1, k3, k4, of_some, named_is h1 known.1, checked_is known.2, ok_then]
  | mdata d x =>
    obtain ⟨h1, h2⟩ := fits
    rw [ExprRow.pre_none (by simp [exprRowOf])] at b1
    simp only [exprRowOf, ExprRow.gather, List.append_nil, List.mem_append, or_imp, forall_and] at h b1
    obtain ⟨k1, k2⟩ := plain h.1 (by simpa using b1)
    obtain ⟨k3, -⟩ := nextBefore_is (y := []) hf h2 hr h.2 l (by simpa using k2)
    simp only [exprRowOf]
    rw [exprOf, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    simp only [exprMData, k1, k3, checked_is known.1, checked_is known.2, ok_then]
  | nat n =>
    rw [ExprRow.pre_other rfl] at b1
    simp only [exprRowOf, ExprRow.gather, List.append_nil, List.mem_append, or_imp, forall_and] at h b1
    simp only [exprRowOf]
    rw [exprOf, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    rw [other (by decide) h.1 h.2 b1, otherOf, ite_eq_left rfl]
    have : n &&& 0xFFFFFFFF ||| n >>> 32 <<< 32 = n := by
      rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, and_low, or_shift (Nat.mod_lt _ (by decide)), Nat.shiftRight_eq_div_pow]; omega
    rw [this]
  | bvar x | sort x | bigNat x | str x | fvar x | mvar x =>
    rw [ExprRow.pre_other rfl] at b1
    simp only [exprRowOf, zero, ExprRow.gather, List.append_nil, List.mem_append, or_imp, forall_and] at h b1
    simp only [exprRowOf, zero]
    rw [exprOf, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    rw [other (by decide) h.1 h.2 b1]
    simp only [Expr.Known] at known
    simp [otherOf, checked, known]

theorem exprRowOf_what (r : Nat) (e : Expr) (h : e.Fits r) : (exprRowOf r e).what < 16 := by
  cases e with
  | lam x t b i => obtain ⟨-, -, -, h⟩ := h; simp only [exprRowOf]; omega
  | pi x t b i => obtain ⟨-, -, -, h⟩ := h; simp only [exprRowOf]; omega
  | let_ x t v b have_ => cases have_ <;> simp [exprRowOf]
  | _ => simp [exprRowOf]

theorem control_is {r : ExprRow} (h : r.what < 16) : r.control.toNat >>> 4 = r.what ∧ r.control.toNat >>> 2 &&& 3 = r.first.class_ ∧ r.control.toNat &&& 3 = r.second.class_ ∧
    r.control.toNat &&& 15 = r.first.class_ <<< 2 ||| r.second.class_ := by
  have key : ∀ a : Fin 16, ∀ b c : Fin 4, (UInt8.ofNat (a.val <<< 4 ||| b.val <<< 2 ||| c.val)).toNat >>> 4 = a.val ∧ (UInt8.ofNat (a.val <<< 4 ||| b.val <<< 2 ||| c.val)).toNat >>> 2 &&& 3 = b.val ∧
      (UInt8.ofNat (a.val <<< 4 ||| b.val <<< 2 ||| c.val)).toNat &&& 3 = c.val ∧ (UInt8.ofNat (a.val <<< 4 ||| b.val <<< 2 ||| c.val)).toNat &&& 15 = b.val <<< 2 ||| c.val := by decide
  exact key ⟨r.what, h⟩ ⟨_, r.first.class_lt⟩ ⟨_, r.second.class_lt⟩

theorem low_length {w : Nat} (a b : Said) : exprLength w (a.class_ <<< 2 ||| b.class_) = long4 w a.class_ + long4 w b.class_ := by
  have key : ∀ b c : Fin 4, (b.val <<< 2 ||| c.val) >>> 4 = 0 ∧ (b.val <<< 2 ||| c.val) >>> 2 &&& 3 = b.val ∧ (b.val <<< 2 ||| c.val) &&& 3 = c.val := by decide
  obtain ⟨h1, h2, h3⟩ := key ⟨_, a.class_lt⟩ ⟨_, b.class_lt⟩
  simp only at h1 h2 h3
  unfold exprLength
  rw [h1, h2, h3]
  simp [moreLength]

/-- **A row's control byte says how many bytes its numbers have.** -/
theorem length_of_row {all : List Nat} {r : Nat} {e : Expr} (h : e.Fits r) : exprLength (width all.length) (exprRowOf r e).control.toNat = ((exprRowOf r e).put all).length := by
  obtain ⟨h1, h2, h3, -⟩ := control_is (exprRowOf_what r e h)
  unfold exprLength
  rw [h1, h2, h3]
  simp only [ExprRow.put, List.length_append, Said.length_put]
  have more : ∀ l : List Nat, ((l.map fun v => bytes (width all.length) (place all v)).flatten).length = l.length * width all.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Nat.add_mul, Nat.add_comm]
  rw [more]
  cases e with
  | lam x t b i =>
    obtain ⟨-, -, -, h⟩ := h
    rw [ExprRow.pre_none (by simp only [exprRowOf]; omega)]
    simp only [exprRowOf, List.length_nil, List.length_singleton]
    rw [moreLength_binder (by omega)]; omega
  | pi x t b i =>
    obtain ⟨-, -, -, h⟩ := h
    rw [ExprRow.pre_none (by simp only [exprRowOf]; omega)]
    simp only [exprRowOf, List.length_nil, List.length_singleton]
    rw [moreLength_binder (by omega)]; omega
  | let_ x t v b have_ => cases have_ <;> rw [ExprRow.pre_none (by simp [exprRowOf])] <;> simp [exprRowOf, moreLength]
  | app f a => rw [ExprRow.pre_none (by simp [exprRowOf])]; simp [exprRowOf, moreLength]
  | const n ls => rw [ExprRow.pre_none (by simp [exprRowOf])]; simp [exprRowOf, moreLength]
  | proj s k x => rw [ExprRow.pre_none (by simp [exprRowOf])]; simp [exprRowOf, moreLength]
  | mdata d x => rw [ExprRow.pre_none (by simp [exprRowOf])]; simp [exprRowOf, moreLength]
  | _ => rw [ExprRow.pre_other rfl]; simp [exprRowOf, moreLength]; omega

theorem exprRows_at {es : List Expr} {from_ i : Nat} {e : Expr} (h : es[i]? = some e) : (exprRows from_ es)[i]? = some (exprRowOf (from_ + i) e) := by
  induction es generalizing from_ i with
  | nil => simp at h
  | cons a es ih =>
    cases i with
    | zero => simp at h; subst h; simp [exprRows]
    | succ i =>
      rw [exprRows, List.getElem?_cons_succ, ih (by simpa using h)]
      rw [Nat.add_assoc, Nat.add_comm 1 i]

theorem length_exprRows (from_ : Nat) (es : List Expr) : (exprRows from_ es).length = es.length := by
  induction es generalizing from_ with
  | nil => rfl
  | cons a es ih => simp [exprRows, ih]

/-- Where the `i`-th of some stretches of bytes begins that lie one behind the other. -/
theorem Stands.piece {b : Bytes} {p i : Nat} {xs : List Bytes} {x : Bytes} (h : Stands b p xs.flatten) (hx : xs[i]? = some x) : Stands b (p + ((xs.map List.length).take i).sum) x := by
  induction xs generalizing p i with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := h.split
    cases i with
    | zero => simp at hx; subst hx; simpa using h1
    | succ i =>
      have := ih h2 (by simpa using hx)
      simpa [Nat.add_assoc] using this

theorem gathered_lt {r : Nat} {e : Expr} (h : e.Fits r) (hr : r < 2 ^ 32) : ∀ x ∈ (exprRowOf r e).gather, x < 2 ^ 32 := by
  have b : ∀ {p : Nat}, p < r → ∀ x ∈ (Said.before r p).gather, x < 2 ^ 32 := fun {p} h x hx => by
    unfold Said.before at hx; split at hx <;> simp [Said.gather] at hx; omega
  have q : ∀ {v : Nat}, v < 2 ^ 32 → ∀ x ∈ (Said.plain v).gather, x < 2 ^ 32 := fun {p} h x hx => by
    unfold Said.plain at hx; split at hx <;> simp [Said.gather] at hx; omega
  have z : ∀ x ∈ (Said.here 0).gather, x < 2 ^ 32 := by simp [Said.gather]
  cases e with
  | app p1 p2 => simp only [exprRowOf, ExprRow.gather, List.append_nil, List.mem_append, or_imp, forall_and]; exact ⟨b h.1, b h.2⟩
  | lam x t b' i => simp only [exprRowOf, ExprRow.gather, List.mem_append, or_imp, forall_and, List.mem_singleton, forall_eq]; exact ⟨⟨b h.2.1, b h.2.2.1⟩, name_lt h.1⟩
  | pi x t b' i => simp only [exprRowOf, ExprRow.gather, List.mem_append, or_imp, forall_and, List.mem_singleton, forall_eq]; exact ⟨⟨b h.2.1, b h.2.2.1⟩, name_lt h.1⟩
  | let_ x t v b' have_ =>
    simp only [exprRowOf, ExprRow.gather, List.mem_append, or_imp, forall_and, List.mem_cons, List.not_mem_nil, false_implies, and_true, forall_eq]
    exact ⟨⟨b h.2.1, b h.2.2.1⟩, name_lt h.1, by have := h.2.2.2; omega⟩
  | const n ls => simp only [exprRowOf, ExprRow.gather, List.append_nil, List.mem_append, or_imp, forall_and, Said.gather, List.mem_singleton, forall_eq]; exact ⟨name_lt h.1, q h.2⟩
  | proj s k x => simp only [exprRowOf, ExprRow.gather, List.mem_append, or_imp, forall_and, List.mem_singleton, forall_eq]; exact ⟨⟨q h.2.1, b h.2.2⟩, name_lt h.1⟩
  | mdata d x => simp only [exprRowOf, ExprRow.gather, List.append_nil, List.mem_append, or_imp, forall_and]; exact ⟨q h.1, b h.2⟩
  | nat n =>
    simp only [exprRowOf, ExprRow.gather, List.append_nil, List.mem_append, or_imp, forall_and]
    simp only [Expr.Fits] at h
    refine ⟨q ?_, q ?_⟩
    · rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, and_low]; exact Nat.mod_lt _ (by decide)
    · rw [Nat.shiftRight_eq_div_pow]; omega
  | _ => simp only [exprRowOf, ExprRow.gather, List.append_nil, List.mem_append, or_imp, forall_and]; exact ⟨q h, z⟩

theorem length_gather (r : Nat) (e : Expr) : (exprRowOf r e).gather.length ≤ 4 := by
  have g : ∀ s : Said, s.gather.length ≤ 1 := fun s => by cases s <;> simp [Said.gather]
  have h : (exprRowOf r e).more.length ≤ 2 := by cases e <;> simp [exprRowOf]
  have := g (exprRowOf r e).first
  have := g (exprRowOf r e).second
  simp only [ExprRow.gather, List.length_append]; omega

theorem length_putAll {lengths far : List Nat} (h : ∀ m ∈ steps none far, 1 ≤ lengths.getD (how lengths m) 0) : far.length ≤ (putAll lengths far).length := by
  have key : ∀ l : List Nat, (∀ m ∈ l, 1 ≤ lengths.getD (how lengths m) 0) → l.length ≤ ((l.map (one lengths)).flatten).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hl
      have := ih h2; have := length_one lengths a
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]; omega
  have := key _ h
  rw [length_steps] at this
  simp only [putAll, List.length_append]; omega

/-- **Expressions: whoever reads what was written gets the same rows,** each of them. The piece is one of up to 8,192 rows (`shift`), and of no more than 65,536 bytes where it has more than one (`pieces`). -/
theorem exprs_are_read {from_ : Nat} {es : List Expr} {spare : Bytes} (hs : spare.length = SPARE) (fits : ∀ (i : Nat) (e : Expr), es[i]? = some e → e.Fits (from_ + i)) (rows : es.length ≤ 2 ^ 13)
    (top : from_ + es.length ≤ 2 ^ 32) (small : es.length = 1 ∨ (putExprs from_ es).length ≤ 2 ^ 16) (len : (putExprs from_ es).length < 2 ^ 32) :
    ∃ size, exprSize (putExprs from_ es ++ spare) es.length = ok size ∧ ∀ to : Bytes, to.length = size → ∃ w, exprWork (putExprs from_ es ++ spare) es.length to = ok w ∧ ∀ (i : Nat) (e : Expr) (c : Checks), es[i]? = some e → e.Known c → exprRow (putExprs from_ es ++ spare) w (from_ + i) i c = ok e := by
  -- the far numbers
  have hrow : ∀ r ∈ exprRows from_ es, ∃ i e, es[i]? = some e ∧ r = exprRowOf (from_ + i) e := by
    intro r hr
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    have li : i < es.length := by rw [← length_exprRows from_ es]; exact (List.getElem?_eq_some_iff.mp hi).1
    have := exprRows_at (from_ := from_) (List.getElem?_eq_getElem li)
    rw [hi] at this
    exact ⟨i, _, List.getElem?_eq_getElem li, Option.some.inj this⟩
  have hlt : ∀ i e, es[i]? = some e → from_ + i < 2 ^ 32 := fun i e h => by have := (List.getElem?_eq_some_iff.mp h).1; omega
  unfold putExprs at small len ⊢
  simp only at small len ⊢
  generalize hfar : done ((exprRows from_ es).map ExprRow.gather).flatten = far at *
  have rising : Rising far := hfar ▸ rising_done _
  have members : ∀ r ∈ exprRows from_ es, ∀ x ∈ r.gather, x ∈ far := by
    intro r hr x hx
    rw [← hfar, mem_done]
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, hx⟩
  have lt32 : ∀ x ∈ far, x < 2 ^ 32 := by
    intro x hx
    rw [← hfar, mem_done] at hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    obtain ⟨i, e, he, rfl⟩ := hrow r hr
    exact gathered_lt (fits i e he) (hlt i e he) x hx
  have few : far.length ≤ 2 ^ 24 := by
    have h1 := length_done ((exprRows from_ es).map ExprRow.gather).flatten
    rw [hfar] at h1
    have h2 : ∀ l : List ExprRow, (∀ r ∈ l, r.gather.length ≤ 4) → ((l.map ExprRow.gather).flatten).length ≤ 4 * l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        obtain ⟨h3, h4⟩ := List.forall_mem_cons.mp hl
        have := ih h4
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]; omega
    have := h2 (exprRows from_ es) fun r hr => by obtain ⟨i, e, _, rfl⟩ := hrow r hr; exact length_gather _ _
    rw [length_exprRows] at this
    omega
  -- where everything stands
  let controls := (exprRows from_ es).map ExprRow.control
  let numbers := (exprRows from_ es).map (ExprRow.put far)
  have lc : controls.length = es.length := by simp [controls, length_exprRows]
  have ln : numbers.length = es.length := by simp [numbers, length_exprRows]
  show ∃ size, exprSize (putFar far SHORT ++ controls ++ numbers.flatten ++ spare) es.length = ok size ∧ ∀ to : Bytes, to.length = size → ∃ w, exprWork (putFar far SHORT ++ controls ++ numbers.flatten ++ spare) es.length to = ok w ∧ _
  change es.length = 1 ∨ (putFar far SHORT ++ controls ++ numbers.flatten).length ≤ 2 ^ 16 at small
  change (putFar far SHORT ++ controls ++ numbers.flatten).length < 2 ^ 32 at len
  generalize hb : putFar far SHORT ++ controls ++ numbers.flatten ++ spare = b at *
  have st : Stands b 0 (putFar far SHORT ++ controls ++ numbers.flatten) := hb ▸ .whole _ _
  have lb : b.length = (putFar far SHORT).length + es.length + numbers.flatten.length + 16 := by rw [← hb]; simp only [List.length_append, lc, hs, SPARE]
  simp only [List.length_append, lc] at small len
  obtain ⟨st1, st3⟩ := st.split
  obtain ⟨st1, st2⟩ := st1.split
  unfold putFar at st1
  obtain ⟨sa, sb⟩ := st1.split
  have lf : (putFar far SHORT).length = (putNumber far.length).length + (putAll SHORT far).length := by simp [putFar]
  have more : far.length ≤ (putAll SHORT far).length := length_putAll fun m hm => by have := (how_short (steps_lt lt32 m hm)).2.1; omega
  have n1 := (putNumber_length (v := far.length) (by omega)).1
  have rc : readCount b 0 = ok (far.length, (putNumber far.length).length) := by
    have := readCount_put sa (by omega) (by omega) (by omega)
    rwa [Nat.zero_add] at this
  rw [Nat.zero_add] at sb st2 st3
  have fa : far32 b (putNumber far.length).length far.length = ok (far, (putFar far SHORT).length) := by rw [far32_is rising lt32 sb (by unfold SPARE; omega), lf]
  have ow : own b (putFar far SHORT).length es.length = ok controls := by have := st2.own (by rw [lc]; unfold SPARE; omega); rwa [lc] at this
  -- each control byte says how long its row is
  have lens : exprLengths far.length controls = numbers.map List.length := by
    simp only [exprLengths, controls, numbers, List.map_map]
    refine List.map_congr_left fun r hr => ?_
    obtain ⟨i, e, he, rfl⟩ := hrow r hr
    exact length_of_row (fits i e he)
  have total : (exprLengths far.length controls).sum = numbers.flatten.length := by rw [lens, List.length_flatten]
  refine ⟨4 * (exprFarAt es.length + 1 + far.length), by unfold exprSize; rw [rc]; rfl, fun to size => ?_⟩
  rcases exprWork_is rc size (by omega) with ⟨-, no⟩ | ⟨w, far', q, cs, e1, e2, e3, worked⟩
  · exact absurd (by rw [total]; omega) (no far _ controls fa ow)
  · rw [fa] at e2; cases e2
    rw [ow] at e3; cases e3
    refine ⟨w, e1, fun i e c he known => ?_⟩
    have hi : i < es.length := (List.getElem?_eq_some_iff.mp he).1
    have rowi := exprRows_at (from_ := from_) he
    obtain ⟨x, word, m, h1, h2, h3, h4⟩ := exprRow_is worked hi (from_ + i) c
    have hx : x = (exprRowOf (from_ + i) e).control := by
      have : controls[i]? = some (exprRowOf (from_ + i) e).control := by simp [controls, rowi]
      rw [this] at h1; exact (Option.some.inj h1).symm
    subst hx
    have hn : numbers[i]? = some ((exprRowOf (from_ + i) e).put far) := by simp [numbers, rowi]
    have here := st3.piece hn
    rw [← lens] at here
    -- (what 16 bits say of it is all there is)
    have fits16 : ((exprLengths far.length controls).take i).sum % 2 ^ 16 = ((exprLengths far.length controls).take i).sum := by
      refine Nat.mod_eq_of_lt ?_
      rcases small with s | s
      · have : i = 0 := by omega
        subst this; simp
      · have := sum_take_le (exprLengths far.length controls) i; omega
    rw [fits16] at h2 h3
    rw [List.length_append, lc] at here
    have mem : exprRowOf (from_ + i) e ∈ exprRows from_ es := List.mem_of_getElem? rowi
    have g := members _ mem
    obtain ⟨c1, c2, c3, c4⟩ := control_is (exprRowOf_what _ _ (fits i e he))
    rw [h4, c1, c2, c3]
    rw [c4, low_length, ← Said.length_put, ← Said.length_put] at h3
    have bound := here.fits
    have sum_le : (putFar far SHORT).length + es.length + ((exprLengths far.length controls).take i).sum + ((exprRowOf (from_ + i) e).put far).length ≤ (putFar far SHORT).length + es.length + numbers.flatten.length := by
      have := sum_take_succ (l := exprLengths far.length controls) (i := i) (a := ((exprRowOf (from_ + i) e).put far).length) (by rw [lens]; simp [hn])
      omega
    have hw := width_is far.length
    have p3 : ∀ s : Said, (s.put far).length ≤ 3 := fun s => by rw [Said.length_put]; exact long4_le hw.2.1
    have pre1 : (exprRowOf (from_ + i) e).pre.length ≤ 1 := by unfold ExprRow.pre; split <;> simp
    have hpre : (exprRowOf (from_ + i) e).pre = [] ∨ (exprRowOf (from_ + i) e).more = [] := by
      cases e with
      | lam x t b k => have := (fits i _ he).2.2.2; exact .inl (ExprRow.pre_none (by simp only [exprRowOf]; omega))
      | pi x t b k => have := (fits i _ he).2.2.2; exact .inl (ExprRow.pre_none (by simp only [exprRowOf]; omega))
      | let_ x t v b have_ => exact .inl (ExprRow.pre_none (by cases have_ <;> simp [exprRowOf]))
      | proj s k x => exact .inl (ExprRow.pre_none (by simp [exprRowOf]))
      | _ => exact .inr rfl
    obtain ⟨here1, here2⟩ := Stands.split (x := (exprRowOf (from_ + i) e).pre ++ (exprRowOf (from_ + i) e).first.put far ++ (exprRowOf (from_ + i) e).second.put far) (y := ((exprRowOf (from_ + i) e).more.map fun v => bytes (width far.length) (place far v)).flatten) here
    obtain ⟨word', g1, b1⟩ := here1.word (by omega) (by simp only [List.length_append]; have := p3 (exprRowOf (from_ + i) e).first; have := p3 (exprRowOf (from_ + i) e).second; omega)
    rw [h2] at g1; cases g1
    refine exprOf_is worked.has_far few (hlt i e he) (fits i e he) known g b1 ?_
    rcases hpre with hp | hp
    · simp only [hp, List.nil_append, List.length_append] at here2
      have l6 : (((exprRowOf (from_ + i) e).more.map fun v => bytes (width far.length) (place far v)).flatten).length ≤ 6 := by
        have h : (exprRowOf (from_ + i) e).more.length ≤ 2 := by cases e <;> simp [exprRowOf]
        have : ∀ l : List Nat, ((l.map fun v => bytes (width far.length) (place far v)).flatten).length = l.length * width far.length := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih => simp [ih, Nat.add_mul, Nat.add_comm]
        rw [this]
        have := Nat.mul_le_mul h hw.2.1
        omega
      have parts : ((exprRowOf (from_ + i) e).put far).length = ((exprRowOf (from_ + i) e).first.put far).length + ((exprRowOf (from_ + i) e).second.put far).length +
          (((exprRowOf (from_ + i) e).more.map fun v => bytes (width far.length) (place far v)).flatten).length := by simp only [ExprRow.put, hp, List.nil_append, List.length_append]
      obtain ⟨m', g2, b2⟩ := here2.word (by omega) (by omega)
      have := h3
      rw [Nat.add_assoc] at h3 g2
      rw [h3] at g2; cases g2
      exact b2
    · rw [hp]; exact Begins.nil _

end RowsOfAFile
