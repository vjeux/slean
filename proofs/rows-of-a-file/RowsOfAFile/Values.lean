import RowsOfAFile.Long
import RowsOfAFile.Words

/-!
# Values

`Source::values`, `shape` and `kind_of` of `write.rs`; `Values`, `Counted` and `References` of `rows.rs`; `value::most`, `value::width` and `value::object_words` of `layout.rs`.
-/

namespace RowsOfAFile

open Out

/-- `Ref`: what a value refers to. -/
inductive Ref where
  | scalar (v : Nat)
  | value (v : Nat)
  | name (n : Nat)
  | level (l : Nat)
  | expr (e : Nat)
  | str (s : Nat)
  | nat (v : Nat)
deriving Repr, DecidableEq

namespace Ref

/-- `kind_of`. -/
def kind : Ref → Nat
  | scalar _ => 0
  | value _ => 1
  | name _ => 2
  | level _ => 3
  | expr _ => 4
  | str _ => 5
  | nat _ => 6

def number : Ref → Nat
  | scalar v | value v | name v | level v | expr v | str v | nat v => v

/-- What the row `r` would say for it by itself: `here` in `Source::values`. -/
def here (r : Nat) : Ref → Option Nat
  | value v | nat v => some (r - v - 1)
  | scalar v | level v => some v
  | _ => none

/-- `Ref::encode`: a scalar has the word's highest bit, all others what they are in the bits from 56 on. -/
def encode : Ref → Nat
  | scalar v => 2 ^ 63 + v
  | value i => 2 ^ 56 + i
  | name i => 2 * 2 ^ 56 + i
  | level i => 3 * 2 ^ 56 + i
  | expr i => 4 * 2 ^ 56 + i
  | str i => 5 * 2 ^ 56 + i
  | nat i => 6 * 2 ^ 56 + i

/-- `Ref::decode`. -/
def decode (w : Nat) : Option Ref :=
  let v := w % 2 ^ 56
  let row (f : Nat → Ref) : Option Ref := if v < 2 ^ 32 then some (f v) else none
  if w / 2 ^ 63 = 1 then some (scalar (w % 2 ^ 63)) else match w / 2 ^ 56 with
    | 0x7f => some (scalar v)
    | 1 => row value
    | 2 => row name
    | 3 => row level
    | 4 => row expr
    | 5 => row str
    | 6 => row nat
    | _ => none

/-- What the types of Rust say of it, and `Ref::scalar` of a scalar. -/
def Small : Ref → Prop
  | scalar v => v < 2 ^ 63
  | value i | name i | level i | expr i | str i | nat i => i < 2 ^ 32

/-- **What a table of values keeps of a reference is that reference:** where it has no room for it in 32 bits, it's this word that it keeps. -/
theorem decode_encode {r : Ref} (h : r.Small) : decode r.encode = some r := by
  -- a word of the kind `c` that has the number `i`
  have parts : ∀ c i : Nat, i < 2 ^ 32 → c < 8 → (c * 2 ^ 56 + i) / 2 ^ 56 = c ∧ (c * 2 ^ 56 + i) % 2 ^ 56 = i ∧ (c * 2 ^ 56 + i) / 2 ^ 63 ≠ 1 := fun c i h k => by omega
  cases r with
  | scalar v =>
    have h : v < 2 ^ 63 := h
    show decode (2 ^ 63 + v) = _
    unfold decode
    rw [ite_eq_left (by omega), show (2 ^ 63 + v) % 2 ^ 63 = v by omega]
  | value i =>
    obtain ⟨k1, k2, k3⟩ := parts 1 i h (by decide)
    show decode (2 ^ 56 + i) = _
    rw [show 2 ^ 56 + i = 1 * 2 ^ 56 + i by omega]
    unfold decode
    simp only [k1, k2, k3, ↓reduceIte, show i < 2 ^ 32 from h]
  | name i | level i | expr i | str i | nat i =>
    first
      | obtain ⟨k1, k2, k3⟩ := parts 2 i h (by decide); show decode (2 * 2 ^ 56 + i) = some (.name i); unfold decode; simp only [k1, k2, k3, ↓reduceIte, show i < 2 ^ 32 from h]
      | obtain ⟨k1, k2, k3⟩ := parts 3 i h (by decide); show decode (3 * 2 ^ 56 + i) = some (.level i); unfold decode; simp only [k1, k2, k3, ↓reduceIte, show i < 2 ^ 32 from h]
      | obtain ⟨k1, k2, k3⟩ := parts 4 i h (by decide); show decode (4 * 2 ^ 56 + i) = some (.expr i); unfold decode; simp only [k1, k2, k3, ↓reduceIte, show i < 2 ^ 32 from h]
      | obtain ⟨k1, k2, k3⟩ := parts 5 i h (by decide); show decode (5 * 2 ^ 56 + i) = some (.str i); unfold decode; simp only [k1, k2, k3, ↓reduceIte, show i < 2 ^ 32 from h]
      | obtain ⟨k1, k2, k3⟩ := parts 6 i h (by decide); show decode (6 * 2 ^ 56 + i) = some (.nat i); unfold decode; simp only [k1, k2, k3, ↓reduceIte, show i < 2 ^ 32 from h]

/-- So two of them with one word are one, and values that a table finds alike are. -/
theorem encode_one {r q : Ref} (h : r.Small) (k : q.Small) (e : r.encode = q.encode) : r = q := by
  have := decode_encode h
  rw [e, decode_encode k] at this
  exact (Option.some.inj this).symm

end Ref

/-- A value's row (`ValueView`). -/
structure Value where
  kind : Nat
  tag : Nat
  refs : List Ref
  scalars : Bytes
deriving Repr, DecidableEq

/-! ## Shapes -/

/-- `value_kind::{CTOR, ARRAY, THUNK}`. -/
def CTOR : Nat := 0
def ARRAY : Nat := 1
def THUNK : Nat := 3

/-- `value::{GIVEN, RARE, EACH, ALL, MIXED, KINDS}`. -/
def GIVEN : Nat := 2 ^ 16 - 1
def RARE : Nat := 255
def EACH : Nat := 0
def ALL : Nat := 1
def MIXED : Nat := 2
def KINDS : Nat := 32

/-- `value::object_words`: how many words of 8 bytes the object of a value has that's of the kind `kind`, with so many references and so many bytes of scalars. -/
def objectWords (kind refs scalars : Nat) : Nat := (if kind = CTOR then 1 else 3) + refs + (scalars + 7) / 8

/-- Those of a value's. -/
def Value.words (v : Value) : Nat := objectWords v.kind v.refs.length v.scalars.length

/-- `ShapeRow`. -/
structure Shape where
  kind : Nat
  tag : Nat
  refs : Nat
  scalars : Nat
  how : Nat
  kinds : List Nat
deriving Repr, DecidableEq

/-- `small(n).unwrap_or(GIVEN)`. -/
def small (n : Nat) : Nat := if n < 2 ^ 16 ∧ n ≠ GIVEN then n else GIVEN

/-- `kinds[i / 2] |= kind << (4 * (i % 2))`. -/
def pack2 : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: l => (a ||| b <<< 4) :: pack2 l

/-- The sixteen bytes of kinds. -/
def kindsOf (l : List Nat) : List Nat := pack2 l ++ List.replicate (16 - (pack2 l).length) 0

/-- `refs.first().map_or(value::VALUE, |r| kind_of(*r))`. -/
def firstKind : List Ref → Nat
  | [] => 1
  | f :: _ => f.kind

/-- What `shape` asks of a value: an array has no scalars, and only a constructor's object, a thunk and an array refer to something. It's an error where that isn't so (a file that somebody has changed can have such a value): a piece with one
would be damaged for whoever reads it, and with it all other rows there. -/
def Value.Whole (v : Value) : Prop := (v.kind = ARRAY → v.scalars = []) ∧ (v.kind ≠ CTOR → v.kind ≠ THUNK → v.kind ≠ ARRAY → v.refs = [])
instance (v : Value) : Decidable v.Whole := by unfold Value.Whole; exact inferInstance

/-- `shape`, of a value for which it's no error. -/
def shapeOf (v : Value) : Shape :=
  if v.kind = CTOR ∨ v.kind = THUNK then
    if v.refs.length ≤ KINDS then ⟨v.kind, v.tag, v.refs.length, small v.scalars.length, EACH, kindsOf (v.refs.map Ref.kind)⟩
    else ⟨v.kind, v.tag, GIVEN, small v.scalars.length, MIXED, kindsOf []⟩
  else if v.kind = ARRAY then
    if v.refs.all fun f => f.kind = firstKind v.refs then ⟨v.kind, v.tag, GIVEN, 0, ALL, kindsOf [firstKind v.refs]⟩ else ⟨v.kind, v.tag, GIVEN, 0, MIXED, kindsOf []⟩
  else ⟨v.kind, v.tag, 0, GIVEN, EACH, kindsOf []⟩

/-! ## As they're written -/

/-- `value::most`: the highest number that a control byte and `more` bytes behind it say. -/
def most (more : Nat) : Nat := 1 <<< (4 + 8 * more) - 1

/-- `value::width`. -/
def valueWidth (n : Nat) : Nat := 1 + (if n > 2 ^ 12 then 1 else 0) + (if n > 2 ^ 20 then 1 else 0)

/-- What's written of a reference: its kind, its number, and whether it's a far one. -/
structure RefRow where
  kind : Nat
  number : Nat
  isFar : Bool

/-- A reference of the row `r`: `match here.filter(|n| *n <= value::most(2))`. -/
def refRowOf (r : Nat) (f : Ref) : RefRow :=
  match f.here r with
  | some here => if here ≤ most 2 then ⟨f.kind, here, false⟩ else ⟨f.kind, f.number, true⟩
  | none => ⟨f.kind, f.number, true⟩

/-- Those of all rows from the row `r` on, one behind the other. -/
def refRows : Nat → List Value → List RefRow
  | _, [] => []
  | r, v :: vs => v.refs.map (refRowOf r) ++ refRows (r + 1) vs

/-- The far numbers of the kind `k`. -/
def farOf (rows : List RefRow) (k : Nat) : List Nat := done ((rows.filter fun x => x.isFar && x.kind == k).map RefRow.number)

/-- `far::of_kind`. -/
def ofKind (k : Nat) : List Nat := if k = 0 then LONG else SHORT

/-- How many bytes stand behind the control byte of a near one: `(0..2).find(..).unwrap_or(2)`. -/
def moreOf (v : Nat) : Nat := if v ≤ most 0 then 0 else if v ≤ most 1 then 1 else 2

/-- Of a reference how it's said, the number that's said, and how many bytes of that stand behind the control byte. -/
def saidOf (far : Nat → List Nat) (width : Nat) (x : RefRow) : Nat × Nat × Nat :=
  if x.isFar then (3, place (far x.kind) x.number, width) else (moreOf x.number, x.number, moreOf x.number)

/-- `class << 4 | (v >> (8 * more)) as u8`. -/
def refControl (s : Nat × Nat × Nat) : UInt8 := UInt8.ofNat (s.1 <<< 4 ||| s.2.1 >>> (8 * s.2.2) % 256)
/-- `v.to_le_bytes()[..more]`. -/
def refBytes (s : Nat × Nat × Nat) : Bytes := bytes s.2.2 s.2.1

/-- The counts that a row says for itself. -/
def countsOf (shapes : List Shape) (v : Value) : Bytes :=
  (if shapes.idxOf (shapeOf v) ≥ RARE then putNumber (shapes.idxOf (shapeOf v)) else []) ++ (if (shapeOf v).refs = GIVEN then putNumber v.refs.length else []) ++
    (if (shapeOf v).scalars = GIVEN then putNumber v.scalars.length else [])

/-- The kinds that a row says for itself. -/
def ownKinds (v : Value) : Bytes := if (shapeOf v).how = MIXED then v.refs.map fun f => UInt8.ofNat f.kind else []

/-- How many far numbers the kind has that has most. -/
def mostFar (far : Nat → List Nat) : Nat := ((List.range 8).map fun k => (far k).length).foldl max 0

/-- `Source::values`, where the file has the shapes `shapes`. -/
def putValues (shapes : List Shape) (from_ : Nat) (vs : List Value) : Bytes :=
  let rows := refRows from_ vs
  let far := farOf rows
  let said := rows.map (saidOf far (valueWidth (mostFar far)))
  ((List.range 8).map fun k => putNumber (far k).length).flatten ++ ((List.range 8).map fun k => putAll (ofKind k) (far k)).flatten ++
    vs.map (fun v => UInt8.ofNat (min (shapes.idxOf (shapeOf v)) RARE)) ++ (vs.map (countsOf shapes)).flatten ++ (vs.map ownKinds).flatten ++ said.map refControl ++ (said.map refBytes).flatten ++
    (vs.map Value.scalars).flatten

/-! ## As they're read -/

/-- `Counted`: how much the rows before one have. -/
structure Counted where
  counts : Nat
  refs : Nat
  mixed : Nat
  scalars : Nat
  objects : Nat
deriving Repr, DecidableEq

/-- `said` in `Counted::read`: a count that the shape says, or the row itself. -/
def given (b : Bytes) (n p : Nat) : Out (Nat × Nat) := if n = GIVEN then readCount b p else ok (n, p)

/-- `Counted::read`: over a row that says `said` as its shape. (`checked_add`: past 64 bits there's no such piece. `saturating_add`: the words of the objects stay at the largest number that there is, which no front says of a piece.) -/
def Counted.read (b : Bytes) (shapes : List Shape) (a : Counted) (said : Nat) : Out (Shape × Nat × Nat × Counted) := do
  let (k, p) ← (if said = RARE then readNumber b a.counts else ok (said, a.counts))
  let shape ← of shapes[k]?
  let (refs, p) ← given b shape.refs p
  let (scalars, p) ← given b shape.scalars p
  let objects := objectWords shape.kind refs scalars
  let _ ← when (a.refs + refs < 2 ^ 64 ∧ a.scalars + scalars < 2 ^ 64)
  ok (shape, refs, scalars, ⟨p, a.refs + refs, if shape.how = MIXED then a.mixed + refs else a.mixed, a.scalars + scalars, min (a.objects + objects) (2 ^ 64 - 1)⟩)

/-! `EVERY`, `REFS`, `PARTS` and `COUNTED`: the numbers themselves. -/
macro "EVERY" : term => `((8 : Nat))
macro "REFS" : term => `((16 : Nat))
macro "PARTS" : term => `((15 : Nat))
macro "COUNTED" : term => `((5 : Nat))

/-- `words`: how many words a far number of the kind has. -/
def wordsOf (kind : Nat) : Nat := if kind = 0 then 2 else 1

/-- The counts in `Values::far`, of `k` kinds more. -/
def farCounts (b : Bytes) : (k p : Nat) → Out (List Nat × Nat)
  | 0, p => ok ([], p)
  | k + 1, p => do
    let (n, p) ← readCount b p
    let (l, p) ← farCounts b k p
    ok (n :: l, p)

/-- How many words far numbers so many of each kind have, the first of them of the kind `k`. -/
def farWords : (k : Nat) → List Nat → Nat
  | _, [] => 0
  | k, n :: l => wordsOf k * n + farWords (k + 1) l

/-- `PARTS + COUNTED * rows.div_ceil(EVERY)`. -/
def firstFar (rows : Nat) : Nat := PARTS + COUNTED * ((rows + 7) / EVERY)

/-- `Values::far`: how many far numbers of each kind there are, the word behind the last of them, which has 32 bits, and where the piece goes on. -/
def valueFar (b : Bytes) (rows : Nat) : Out (List Nat × Nat × Nat) := do
  let (n, p) ← farCounts b 8 0
  let end_ := firstFar rows + farWords 0 n
  if end_ < 2 ^ 32 then ok (n, end_, p) else no

/-- `Values::size`, in words. -/
def valueSize (b : Bytes) (rows : Nat) : Out Nat := do
  let (_, end_, _) ← valueFar b rows
  ok (end_ + (b.length + 15) / REFS)

/-- The far numbers of one kind: `match words(kind)`. -/
def farPiece (b : Bytes) (kind p n : Nat) : Out (List Nat × Nat) := if kind = 0 then far64 b p n else far32 b p n

/-- The words of far numbers: of two each, or of one. -/
def farAsWords (kind : Nat) (far : List Nat) : List Nat := if kind = 0 then (far.map two).flatten else far

/-- The first loop in `Values::work`: of the kind `kind` and those behind it the far numbers. -/
def farLists (b : Bytes) : (kind : Nat) → (n : List Nat) → (p next : Nat) → Words → Out (Nat × Nat × Words)
  | _, [], p, next, w => ok (p, next, w)
  | kind, n :: l, p, next, w => do
    let w ← w.set (6 + kind) next
    if next + wordsOf kind * n > w.len then panics else
    let (far, p) ← farPiece b kind p n
    let w ← w.setAll next (farAsWords kind far)
    farLists b (kind + 1) l p (next + wordsOf kind * n) w

/-- The second one, over the rows from the `i`-th on. -/
def countRows (b : Bytes) (shapes : List Shape) : (i : Nat) → (says : Bytes) → Counted → Words → Out (Counted × Words)
  | _, [], a, w => ok (a, w)
  | i, s :: says, a, w => do
    let w ← (if i % EVERY = 0 then w.setAll (PARTS + COUNTED * (i / EVERY)) [a.counts, a.refs, a.mixed, a.scalars, a.objects] else ok w)
    let (_, _, _, a) ← a.read b shapes s.toNat
    countRows b shapes (i + 1) says a w

/-- The third one: where the numbers of every 16th reference begin, `n` of them from the `i`-th on. `controls` is where the control bytes begin. -/
def placesOf (b : Bytes) (controls refs width places : Nat) : (n i p : Nat) → Words → Out (Nat × Words)
  | 0, _, p, w => ok (p, w)
  | n + 1, i, p, w => do
    let w ← w.set (places + i) p
    if controls + i * REFS > b.length then no else
    let l ← long (b.drop (controls + i * REFS)) (min (refs - i * REFS) REFS) width
    placesOf b controls refs width places n (i + 1) (p + l) w

/-- `Values::work`, of values whose objects have `objects` words, as the front says: what it wrote. -/
def valueWork (b : Bytes) (rows : Nat) (shapes : List Shape) (objects : Nat) (to : Words) : Out Words := do
  let (n, places, p) ← valueFar b rows
  let (p, next, w) ← farLists b 0 n p (firstFar rows) to
  let w ← w.set 14 next
  let itsShapes := p
  let says ← own b p rows
  let (all, w) ← countRows b shapes 0 says ⟨p + rows, 0, 0, 0, 0⟩ w
  let _ ← when (all.objects = objects)
  let _ ← own b all.counts all.mixed
  let controls := all.counts + all.mixed
  let _ ← own b controls all.refs
  let width := valueWidth (n.foldl max 0)
  let (p, w) ← placesOf b controls all.refs width places ((all.refs + 15) / REFS) 0 (controls + all.refs) w
  let _ ← own b p all.scalars
  let w ← w.setAll 0 [itsShapes, all.counts, controls, p, width, places]
  if p + all.scalars + SPARE = b.length then ok (w.cut (places + (all.refs + 15) / REFS)) else no

/-- What `Values::row` finds of a value: its shape, and of its references (`References`) how many they are, how many the piece has before them, where their numbers begin and where their kinds would; and its scalars. -/
structure Found where
  shape : Shape
  n : Nat
  first : Nat
  numbers : Nat
  kinds : Nat
  scalars : Bytes

/-- The loop in `Values::before`: over `n` rows, whose shapes' bytes begin at `p`. -/
def overRows (b : Bytes) (shapes : List Shape) : (n p : Nat) → Counted → Out Counted
  | 0, _, a => ok a
  | n + 1, p, a => do
    let (_, _, _, a) ← a.read b shapes (← byteAt b p)
    overRows b shapes n (p + 1) a

/-- `Values::before`: how much the rows before the row `i` have. -/
def valuesBefore (b : Bytes) (shapes : List Shape) (w : Words) (i : Nat) : Out Counted := do
  let known := PARTS + COUNTED * (i / EVERY)
  let a : Counted := ⟨← w.get known, ← w.get (known + 1), ← w.get (known + 2), ← w.get (known + 3), ← w.get (known + 4)⟩
  let itsShapes ← w.get 0
  overRows b shapes (i % EVERY) (itsShapes + i / EVERY * EVERY) a

/-- `Values::begins`: how many words the objects of the rows before the row `i` have. -/
def valueBegins (b : Bytes) (shapes : List Shape) (w : Words) (i : Nat) : Out Nat := do
  let all ← valuesBefore b shapes w i
  ok all.objects

/-- `Values::row`, row `i` of the piece. -/
def valueRow (b : Bytes) (shapes : List Shape) (w : Words) (i : Nat) : Out Found := do
  let before ← valuesBefore b shapes w i
  let itsShapes ← w.get 0
  let (shape, n, scalars, _) ← before.read b shapes (← byteAt b (itsShapes + i))
  let from_ := (← w.get 3) + before.scalars
  let places ← w.get 5
  let controls ← w.get 2
  let block := before.refs / REFS * REFS
  let numbers ← (if n = 0 then ok 0 else do
    if controls + block > b.length then panics else
    let its ← long (b.drop (controls + block)) (before.refs - block) (← w.get 4)
    ok ((← w.get (places + before.refs / REFS)) + its))
  let kinds := (← w.get 1) + before.mixed
  let scalars ← RowsOfAFile.cut b from_ scalars
  ok ⟨shape, n, before.refs, numbers, kinds, scalars⟩

/-- `Ref::scalar`, and the rest of the last `match` in `References::read`. -/
def refOf (kind v : Nat) : Option Ref :=
  if kind = 0 then (if v < 2 ^ 63 then some (.scalar v) else none)
  else if v ≥ 2 ^ 32 then none
  else if kind = 1 then some (.value v)
  else if kind = 2 then some (.name v)
  else if kind = 3 then some (.level v)
  else if kind = 4 then some (.expr v)
  else if kind = 5 then some (.str v)
  else if kind = 6 then some (.nat v)
  else none

/-- The kind of reference `i`: `match self.shape.how`. -/
def refKind (b : Bytes) (f : Found) (i : Nat) : Out Nat :=
  if f.shape.how = EACH then do
    let k ← of f.shape.kinds[i / 2]?
    ok (k >>> (4 * (i % 2)) &&& 15)
  else if f.shape.how = ALL then
    match f.shape.kinds[0]? with
    | some k => ok (k &&& 15)
    | none => panics
  else byteAt b (f.kinds + i)

/-- The far number of the kind `kind` whose place is `v`. -/
def refFar (w : Words) (kind v : Nat) : Out Nat := do
  let from_ ← w.get (6 + (kind &&& 7))
  let to ← w.get (7 + (kind &&& 7))
  let words := if kind = 0 then 2 else 1
  let word := from_ + words * v
  if word ≥ to then no else
  let low ← w.get word
  if words = 2 then do ok (low ||| (← w.get (word + 1)) <<< 32) else ok low

/-- `References::read`: reference `i` of the row `id`, whose control byte is `control` and whose number is at `p`; and where the next one's is. -/
def refRead (b : Bytes) (w : Words) (f : Found) (id i control p width : Nat) : Out (Ref × Nat) := do
  let kind ← refKind b f i
  let how := howOf control
  let more := long4 width how
  let v := (← wordAt b p) &&& lowest more
  let v := v ||| (control &&& 15) <<< (8 * more)
  let v ← (if how = 3 then refFar w kind v else if kind = 1 ∨ kind = 6 then (if v + 1 > id then no else ok (id - (v + 1))) else ok v)
  let r ← of (refOf kind v)
  ok (r, p + more)

/-- `References::number_at`: where the number of reference `i` begins. -/
def refNumber (b : Bytes) (w : Words) (f : Found) (i : Nat) : Out Nat := do
  let controls ← w.get 2
  let width ← w.get 4
  let k := f.first + i
  if i < REFS then do
    if controls + f.first > b.length then panics else
    ok (f.numbers + (← long (b.drop (controls + f.first)) i width))
  else do
    if controls + k / REFS * REFS > b.length then panics else
    let its ← long (b.drop (controls + k / REFS * REFS)) (k % REFS) width
    ok ((← w.get ((← w.get 5) + k / REFS)) + its)

/-- `References::get`. -/
def refGet (b : Bytes) (w : Words) (f : Found) (id i : Nat) : Out Ref := do
  if i ≥ f.n then no else
  let controls ← w.get 2
  let width ← w.get 4
  let p ← refNumber b w f i
  let (r, _) ← refRead b w f id i (← byteAt b (controls + (f.first + i))) p width
  ok r

/-- `References::may_be`. -/
def refMayBe (f : Found) (kind : Nat) : Bool :=
  let kindOf (i : Nat) := f.shape.kinds[i / 2]?.map fun k => k >>> (4 * (i % 2)) &&& 15
  if f.shape.how = EACH then (List.range (min f.n 32)).any fun i => kindOf i == some kind
  else if f.shape.how = ALL then f.n > 0 && kindOf 0 == some kind
  else true

/-- The references from the `i`-th on, whose control bytes are `cs` and the first one's number is at `p`: what `References::one_by_one_from` gives, one after the other. -/
def refsFrom (b : Bytes) (w : Words) (f : Found) (id width : Nat) : (i : Nat) → (cs : Bytes) → (p : Nat) → Out (List Ref)
  | _, [], _ => ok []
  | i, c :: cs, p => do
    let (r, p) ← refRead b w f id i c.toNat p width
    ok (r :: (← refsFrom b w f id width (i + 1) cs p))

def refsAll (b : Bytes) (w : Words) (f : Found) (id : Nat) : Out (List Ref) := do
  let controls ← w.get 2
  let width ← w.get 4
  let cs ← RowsOfAFile.cut b (controls + f.first) f.n
  refsFrom b w f id width 0 cs f.numbers

/-- `References::one_by_one_from`. -/
def refsOn (b : Bytes) (w : Words) (f : Found) (id from_ : Nat) : Out (List Ref) := do
  let controls ← w.get 2
  let width ← w.get 4
  let p ← (if from_ > 0 ∧ from_ < f.n then refNumber b w f from_ else ok f.numbers)
  let cs ← RowsOfAFile.cut b (controls + f.first) f.n
  refsFrom b w f id width from_ (cs.drop from_) p

/-- `References::one_by_one_from` from the first one on. -/
theorem refsOn_zero (b : Bytes) (w : Words) (f : Found) (id : Nat) : refsOn b w f id 0 = refsAll b w f id := by
  unfold refsOn refsAll
  simp only [Nat.lt_irrefl, gt_iff_lt, false_and, ite_false, ok_then, List.drop_zero]

end RowsOfAFile
