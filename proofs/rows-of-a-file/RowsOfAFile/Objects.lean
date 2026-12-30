import RowsOfAFile.Gathered

/-!
# Which object a row is

A module's own file is made of Lean's objects (`walk.rs`, `own.rs`), and objects are made of its rows again: by an import (`pack_read.rs`), a page at a time (`slean-pages`), and for the official files (`encode.rs`, `adapter.rs`). Here's what an object is, and which one each of these makes of a row.
-/

namespace RowsOfAFile

open Out

/-! ## Objects -/

/-- An object, with all that hangs from it: a number in the word itself, or what there is in the heap. A constructor's scalars are whole words here, as Lean's allocator makes them: a shorter one's last word is filled up with zeros. A large number is its limbs, 64 bits each, the lowest first, none of them a 0 above the others, and 0 isn't below 0 (`numObj`): so Lean's runtime makes one, and one that somebody wrote otherwise into the memory is the same number here. -/
inductive Obj where
  | scalar (n : Nat)
  | ctor (tag : Nat) (fields : List Obj) (scalars : Bytes)
  | array (l : List Obj)
  | sarray (size : Nat) (data : Bytes)
  | str (text : Bytes)
  | num (neg : Bool) (limbs : List Nat)
  | thunk (o : Obj)
  | task (o : Obj)

/-- `writer::Child`. (The code has the word of a number, twice it and one more.) -/
inductive Child (I : Type) where
  | scalar (n : Nat)
  | obj (i : I)
deriving DecidableEq

/-- `writer::Node`. The last one is a cell, a promise or a closure. -/
inductive Node (I : Type) where
  | ctor (tag : Nat) (fields : List (Child I)) (scalars : Bytes)
  | array (l : List (Child I))
  | sarray (size : Nat) (data : Bytes)
  | str (text : Bytes)
  | mpz (neg : Bool) (limbs : List Nat)
  | thunk (c : Child I)
  | task (c : Child I)
  | other

/-- `writer::ObjGraph`: objects by their names. `heldOnce` is whether nothing holds the object but what led to it: nothing that's proved goes by it. -/
structure Graph (I : Type) where
  node : I → Out (Node I)
  heldOnce : I → Bool

/-- Zeros up to a whole word: `scalars.resize(whole, 0)`, `pad`. -/
def wholeWords (b : Bytes) : Bytes := b ++ List.replicate ((8 - b.length % 8) % 8) 0

/-- The limbs without the zeros above the others: `mag::trim`. -/
def trimmed (limbs : List Nat) : List Nat := (limbs.reverse.dropWhile (· = 0)).reverse
/-- The object of a number of this sign and these limbs (`Integer::new`, `Natural::from_limbs`). -/
def numObj (neg : Bool) (limbs : List Nat) : Obj := .num (neg && !(trimmed limbs).isEmpty) (trimmed limbs)

theorem numObj_is {neg : Bool} {limbs : List Nat} (some_ : limbs ≠ []) (top : limbs.getLast? ≠ some 0) : numObj neg limbs = .num neg limbs := by
  have : trimmed limbs = limbs := by
    unfold trimmed
    rw [← List.head?_reverse] at top
    cases h : limbs.reverse with
    | nil => rw [← List.reverse_reverse limbs, h]; rfl
    | cons x l =>
      rw [h] at top
      have : x ≠ 0 := fun e => top (by rw [e]; rfl)
      rw [List.dropWhile_cons_of_neg (by simpa using this), ← h, List.reverse_reverse]
  unfold numObj
  rw [this]
  cases limbs with
  | nil => exact absurd rfl some_
  | cons => simp

/-- `c` is this object in `g`. -/
inductive Is {I : Type} (g : Graph I) : Child I → Obj → Prop where
  | scalar (n : Nat) : Is g (.scalar n) (.scalar n)
  | ctor {i : I} {tag : Nat} {fields : List (Child I)} {scalars : Bytes} {l : List Obj} (node : g.node i = ok (.ctor tag fields scalars)) (count : l.length = fields.length) (each : ∀ (k : Nat) (c : Child I) (t : Obj), fields[k]? = some c → l[k]? = some t → Is g c t) : Is g (.obj i) (.ctor tag l (wholeWords scalars))
  | array {i : I} {cs : List (Child I)} {l : List Obj} (node : g.node i = ok (.array cs)) (count : l.length = cs.length) (each : ∀ (k : Nat) (c : Child I) (t : Obj), cs[k]? = some c → l[k]? = some t → Is g c t) : Is g (.obj i) (.array l)
  | sarray {i : I} {size : Nat} {data : Bytes} (node : g.node i = ok (.sarray size data)) : Is g (.obj i) (.sarray size data)
  | str {i : I} {text : Bytes} (node : g.node i = ok (.str text)) : Is g (.obj i) (.str text)
  | num {i : I} {neg : Bool} {limbs : List Nat} (node : g.node i = ok (.mpz neg limbs)) : Is g (.obj i) (numObj neg limbs)
  | thunk {i : I} {c : Child I} {t : Obj} (node : g.node i = ok (.thunk c)) (its : Is g c t) : Is g (.obj i) (.thunk t)
  | task {i : I} {c : Child I} {t : Obj} (node : g.node i = ok (.task c)) (its : Is g c t) : Is g (.obj i) (.task t)

/-- What the types of Rust say of the numbers in objects: a word has 64 bits, one of which says that it's a number. -/
def Child.Typed {I : Type} : Child I → Prop
  | .scalar n => n < 2 ^ 63
  | .obj _ => True
/-- `Node::children`. -/
def Node.children {I : Type} : Node I → List (Child I)
  | .ctor _ fields _ => fields
  | .array l => l
  | .thunk c | .task c => [c]
  | _ => []
def Node.Typed {I : Type} : Node I → Prop
  | .ctor tag _ _ => tag < 2 ^ 8
  | .sarray size _ => size < 2 ^ 8
  | .mpz _ limbs => ∀ x ∈ limbs, x < 2 ^ 64
  | .array l => l.length < 2 ^ 64
  | _ => True
def Graph.Typed {I : Type} (g : Graph I) : Prop := ∀ i n, g.node i = ok n → n.Typed ∧ ∀ c ∈ n.children, c.Typed

/-! ## Numbers -/

/-- The number of these limbs. -/
def numberOf : List Nat → Nat
  | [] => 0
  | x :: l => x + 2 ^ 64 * numberOf l

/-- The limbs of a number, none of them a 0 above the others: `Natural::limbs`. -/
def limbsOf (n : Nat) : List Nat := if n = 0 then [] else n % 2 ^ 64 :: limbsOf (n / 2 ^ 64)
termination_by n
decreasing_by omega

/-- The bytes of a number, none of them a 0 above the others: `nat_bytes`, `Natural::to_le_bytes`. -/
def natBytes (n : Nat) : Bytes := if n = 0 then [] else UInt8.ofNat n :: natBytes (n / 256)
termination_by n
decreasing_by omega

theorem numberOf_limbsOf (n : Nat) : numberOf (limbsOf n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [limbsOf]
    split
    · next h => rw [h]; rfl
    · rw [numberOf, ih _ (by omega)]; omega

/-- **The limbs that a number was made of are its limbs,** where no 0 stands above the others. -/
theorem limbsOf_numberOf {l : List Nat} (small : ∀ x ∈ l, x < 2 ^ 64) (top : l.getLast? ≠ some 0) : limbsOf (numberOf l) = l := by
  induction l with
  | nil => rw [numberOf, limbsOf]; rfl
  | cons x l ih =>
    have hx := small x (by simp)
    have some_ : numberOf (x :: l) ≠ 0 := by
      cases l with
      | nil => simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at top; simpa [numberOf] using top
      | cons y l =>
        have t : (y :: l).getLast? ≠ some 0 := by simpa [List.getLast?_cons_cons] using top
        have k := ih (fun z hz => small z (List.mem_cons_of_mem _ hz)) t
        intro h
        rw [numberOf] at h
        have none_ : numberOf (y :: l) = 0 := by omega
        rw [none_, limbsOf, ite_eq_left rfl] at k
        cases k
    rw [limbsOf, ite_eq_right some_, numberOf, show (x + 2 ^ 64 * numberOf l) % 2 ^ 64 = x by omega, show (x + 2 ^ 64 * numberOf l) / 2 ^ 64 = numberOf l by omega]
    rw [ih (fun z hz => small z (List.mem_cons_of_mem _ hz)) fun h => by
      cases l with
      | nil => simp at h
      | cons y l => exact top (by simpa [List.getLast?_cons_cons] using h)]

theorem le_natBytes (n : Nat) : le (natBytes n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [natBytes]
    split
    · next h => rw [h]; rfl
    · rw [le, ih _ (by omega), ofNat_is]; omega

theorem natBytes_inj {n m : Nat} (h : natBytes n = natBytes m) : n = m := by rw [← le_natBytes n, h, le_natBytes]

/-- The object of a natural number (`nat_small`, `Mpz` of its limbs): in the word itself below 2^63. -/
def natObj (n : Nat) : Obj := if n < 2 ^ 63 then .scalar n else .num false (limbsOf n)

/-- That of an integer, `m` or `-m` (`Encoder::int`): in the word itself where it has room in 32 bits, by just these. -/
def intObj (neg : Bool) (m : Nat) : Obj :=
  if neg then if m ≤ 2 ^ 31 then .scalar ((2 ^ 32 - m) % 2 ^ 32) else .num true (limbsOf m)
  else if m < 2 ^ 31 then .scalar m else .num false (limbsOf m)

/-- That of a list. -/
def listObj : List Obj → Obj
  | [] => .scalar 0
  | x :: l => .ctor 1 [x, listObj l] []

theorem listObj_inj {l l' : List Obj} (h : listObj l = listObj l') : l = l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons => simp [listObj] at h
  | cons x l ih => cases l' with
    | nil => simp [listObj] at h
    | cons y l' =>
      simp only [listObj, Obj.ctor.injEq, List.cons.injEq, and_true, true_and] at h
      rw [h.1, ih h.2]

/-! ## What Lean keeps beside its objects -/

/-- The functions that make it: a name's hash of its prefix's and of its last part's, the word `data` of a level and of an expression of its parts' (`slean_base::names`, `slean_base::term_data`), and a number's digits. Whoever makes a row of an object asks the same functions as whoever makes an object of the row, and nothing here goes by
what they give. `none`: the term is too large for Lean. -/
structure Beside where
  /-- Where a table has no room for one row more, or something else hasn't (`Error::Full`): there's an error then, and nothing goes by when that is. -/
  full : Tables → RawRow → Bool
  anonymous : Nat
  mix : Nat → Nat → Nat
  text : Bytes → Nat
  big : Nat
  /-- Whether the bytes are UTF-8. -/
  isText : Bytes → Bool
  digits : Nat → Bytes
  digits_text : ∀ n, isText (digits n) = true
  empty_text : isText [] = true
  /-- (`proofs/big-numbers`: `toDecimal_right`.) -/
  digits_inj : ∀ n m, digits n = digits m → n = m
  zero : Nat
  succ : Nat → Option Nat
  max : Nat → Nat → Option Nat
  imax : Nat → Nat → Option Nat
  param : Nat → Nat
  levelMvar : Nat → Nat
  /-- `Levels::NONE`, `Levels::and`. -/
  Levels : Type
  noLevels : Levels
  and : Levels → Nat → Levels
  bvar : Nat → Option Nat
  fvar : Nat → Nat
  mvar : Nat → Nat
  sort : Nat → Nat
  const : Nat → Levels → Nat
  app : Nat → Nat → Nat
  lam : Nat → Nat → Nat
  pi : Nat → Nat → Nat
  let_ : Nat → Nat → Nat → Bool → Nat
  /-- `Literal.natHash` of Lean v4.37: a number's hash as a literal, all its digits in it. -/
  number : Nat → Nat
  lit : Nat → Nat
  mdata : Nat → Nat
  proj : Nat → Nat → Nat → Nat

/-! ## The object of a row -/

/-- A row, as whoever asks for it gets it. -/
abbrev Reader := Nat → Nat → Option RawRow

/-- Whoever asks `q` gets all that `p` gives. -/
def Reader.Le (p q : Reader) : Prop := ∀ t r x, p t r = some x → q t r = some x

theorem Reader.Le.refl (p : Reader) : p.Le p := fun _ _ _ h => h
theorem Reader.Le.trans {p q r : Reader} (h : p.Le q) (h' : q.Le r) : p.Le r := fun t i x e => h' t i x (h t i x e)

theorem Each.nil {α β : Type} {R : α → β → Prop} : Each R [] [] := ⟨rfl, by simp⟩
theorem Each.snoc {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} {a : α} {b : β} (h : Each R l l') (r : R a b) : Each R (l ++ [a]) (l' ++ [b]) := by
  refine ⟨by simp [h.1], fun k x y hx hy => ?_⟩
  rcases Nat.lt_trichotomy k l.length with c | c | c
  · rw [List.getElem?_append_left c] at hx
    rw [List.getElem?_append_left (by rw [h.1]; exact c)] at hy
    exact h.2 k x y hx hy
  · rw [c, List.getElem?_concat_length] at hx
    rw [c, ← h.1, List.getElem?_concat_length] at hy
    cases hx; cases hy; exact r
  · rw [List.getElem?_eq_none (by simp; omega)] at hx; cases hx
theorem Each.cons {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} {a : α} {b : β} : Each R (a :: l) (b :: l') ↔ R a b ∧ Each R l l' := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨h2 0 a b rfl rfl, by simpa using h1, fun k x y hx hy => h2 (k + 1) x y (by simpa using hx) (by simpa using hy)⟩
  · intro ⟨r, h1, h2⟩
    refine ⟨by simpa using h1, fun k x y hx hy => ?_⟩
    cases k with
    | zero => simp at hx hy; subst hx; subst hy; exact r
    | succ k => exact h2 k x y (by simpa using hx) (by simpa using hy)
theorem Each.one {α β : Type} {R : α → β → Prop} {l : List α} {a b : List β} (h : Each R l a) (h' : Each R l b) (u : ∀ x y z, R x y → R x z → y = z) : a = b := by
  apply List.ext_getElem?
  intro k
  rcases Nat.lt_or_ge k l.length with c | c
  · have la : k < a.length := by rw [h.1]; exact c
    have lb : k < b.length := by rw [h'.1]; exact c
    have ha := List.getElem?_eq_getElem la
    have hb := List.getElem?_eq_getElem lb
    have hl := List.getElem?_eq_getElem c
    rw [ha, hb, u _ _ _ (h.2 k _ _ hl ha) (h'.2 k _ _ hl hb)]
  · rw [List.getElem?_eq_none (by rw [h.1]; exact c), List.getElem?_eq_none (by rw [h'.1]; exact c)]


section
variable (K : Beside) (p : Reader)

/-- The object of a name's row, and its hash (`objects::name`, `Encoder::hashed_name`). -/
inductive NameIs : Nat → Obj → Nat → Prop where
  | anonymous {r : Nat} (row : p 0 r = some (.name .anonymous)) : NameIs r (.scalar 0) K.anonymous
  | str {r a s h : Nat} {o : Obj} {b : Bytes} (row : p 0 r = some (.name (.str a s))) (above : NameIs a o h) (text : p 1 s = some (.str b)) : NameIs r (.ctor 1 [o, .str b] (bytes 8 (K.mix h (K.text b)))) (K.mix h (K.text b))
  | num {r a n h : Nat} {o : Obj} (row : p 0 r = some (.name (.num a n))) (above : NameIs a o h) : NameIs r (.ctor 2 [o, natObj n] (bytes 8 (K.mix h n))) (K.mix h n)
  | big {r a s n h : Nat} {o : Obj} (row : p 0 r = some (.name (.bigNum a s))) (above : NameIs a o h) (digits : p 1 s = some (.str (K.digits n))) (large : 2 ^ 64 ≤ n) : NameIs r (.ctor 2 [o, natObj n] (bytes 8 (K.mix h K.big))) (K.mix h K.big)

/-- That of a level's row, and its word (`objects::level`, `Encoder::level`). -/
inductive LevelIs : Nat → Obj → Nat → Prop where
  | zero {r : Nat} (row : p 2 r = some (.level .zero)) : LevelIs r (.scalar 0) K.zero
  | succ {r a v w : Nat} {o : Obj} (row : p 2 r = some (.level (.succ a))) (its : LevelIs a o v) (word : K.succ v = some w) : LevelIs r (.ctor 1 [o] (bytes 8 w)) w
  | max {r a b v v' w : Nat} {o o' : Obj} (row : p 2 r = some (.level (.max a b))) (one : LevelIs a o v) (two : LevelIs b o' v') (word : K.max v v' = some w) : LevelIs r (.ctor 2 [o, o'] (bytes 8 w)) w
  | imax {r a b v v' w : Nat} {o o' : Obj} (row : p 2 r = some (.level (.imax a b))) (one : LevelIs a o v) (two : LevelIs b o' v') (word : K.imax v v' = some w) : LevelIs r (.ctor 3 [o, o'] (bytes 8 w)) w
  | param {r n h : Nat} {o : Obj} (row : p 2 r = some (.level (.param n))) (name : NameIs K p n o h) : LevelIs r (.ctor 4 [o] (bytes 8 (K.param h))) (K.param h)
  | mvar {r n h : Nat} {o : Obj} (row : p 2 r = some (.level (.mvar n))) (name : NameIs K p n o h) : LevelIs r (.ctor 5 [o] (bytes 8 (K.levelMvar h))) (K.levelMvar h)

/-- That of a list of levels, and what they bring into a constant's word (`Encoder::levels`, `Builder::level_list`). -/
inductive LevelsIs : Nat → Obj → K.Levels → Prop where
  | mk {r : Nat} {ls : List Nat} {l : List (Obj × Nat)} (row : p 3 r = some (.levels ls)) (each : Each (fun a x => LevelIs K p a x.1 x.2) ls l) : LevelsIs r (listObj (l.map Prod.fst)) ((l.map Prod.snd).foldl K.and K.noLevels)

/-- Which number that is. -/
inductive NatIs : NatOf → Nat → Prop where
  | small {n : Nat} (short : n < 2 ^ 64) : NatIs (.small n) n
  | big {r n : Nat} (row : p 5 r = some (.nat (natBytes n))) (large : 2 ^ 64 ≤ n) : NatIs (.big r) n

/-! ### Syntax and metadata (`Encoder::{substring, source_info, syntax, syntax_leaf, mdata}`, `Builder`'s) -/

/-- A `Bool` beside an object's fields. -/
def flagBytes (b : Bool) : Bytes := wholeWords [if b then 1 else 0]

inductive SubIs : Sub → Obj → Prop where
  | mk {s : Sub} {b : Bytes} (text : p 1 s.str = some (.str b)) : SubIs s (.ctor 0 [.str b, natObj s.start, natObj s.stop] [])
inductive InfoIs : Info → Obj → Prop where
  | original {l t : Sub} {pos stop : Nat} {a b : Obj} (leading : SubIs p l a) (trailing : SubIs p t b) : InfoIs (.original l pos t stop) (.ctor 0 [a, natObj pos, b, natObj stop] [])
  | synthetic {pos stop : Nat} {canonical : Bool} : InfoIs (.synthetic pos stop canonical) (.ctor 1 [natObj pos, natObj stop] (flagBytes canonical))
  | none : InfoIs .none (.scalar 2)
inductive PreIs : Pre → Obj → Prop where
  | space {n h : Nat} {o : Obj} (name : NameIs K p n o h) : PreIs (.space n) (.ctor 0 [o] [])
  | decl {n h : Nat} {o : Obj} {fields : List Nat} {texts : List Bytes} (name : NameIs K p n o h) (each : Each (fun s b => p 1 s = some (.str b)) fields texts) : PreIs (.decl n fields) (.ctor 1 [o, listObj (texts.map .str)] [])
inductive SynIs : Nat → Obj → Prop where
  | missing {r : Nat} (row : p 7 r = some (.syn .missing)) : SynIs r (.scalar 0)
  | node {r k h : Nat} {i : Info} {args : List Nat} {a b : Obj} {l : List Obj} (row : p 7 r = some (.syn (.node i k args))) (info : InfoIs p i a) (kind : NameIs K p k b h) (count : l.length = args.length) (each : ∀ (j : Nat) (x : Nat) (t : Obj), args[j]? = some x → l[j]? = some t → SynIs x t) : SynIs r (.ctor 1 [a, b, .array l] [])
  | atom {r v : Nat} {i : Info} {a : Obj} {b : Bytes} (row : p 7 r = some (.syn (.atom i v))) (info : InfoIs p i a) (text : p 1 v = some (.str b)) : SynIs r (.ctor 2 [a, .str b] [])
  | ident {r v h : Nat} {i : Info} {s : Sub} {pre : List Pre} {a b c : Obj} {l : List Obj} (row : p 7 r = some (.syn (.ident i s v pre))) (info : InfoIs p i a) (raw : SubIs p s b) (name : NameIs K p v c h) (each : Each (PreIs K p) pre l) : SynIs r (.ctor 3 [a, b, c, listObj l] [])
inductive DataIs : Data → Obj → Prop where
  | str {s : Nat} {b : Bytes} (text : p 1 s = some (.str b)) : DataIs (.str s) (.ctor 0 [.str b] [])
  | bool {b : Bool} : DataIs (.bool b) (.ctor 1 [] (flagBytes b))
  | name {n h : Nat} {o : Obj} (name : NameIs K p n o h) : DataIs (.name n) (.ctor 2 [o] [])
  | nat {v : NatOf} {n : Nat} (its : NatIs p v n) : DataIs (.nat v) (.ctor 3 [natObj n] [])
  | int {neg : Bool} {v : NatOf} {n : Nat} (its : NatIs p v n) : DataIs (.int neg v) (.ctor 4 [intObj neg n] [])
  | syn {s : Nat} {o : Obj} (its : SynIs K p s o) : DataIs (.syn s) (.ctor 5 [o] [])
/-- A key and its value. -/
inductive EntryIs : Nat × Data → Obj → Prop where
  | mk {k h : Nat} {v : Data} {a b : Obj} (key : NameIs K p k a h) (value : DataIs K p v b) : EntryIs (k, v) (.ctor 0 [a, b] [])
inductive MDataIs : Nat → Obj → Prop where
  | mk {r : Nat} {m : List (Nat × Data)} {l : List Obj} (row : p 6 r = some (.mdata m)) (each : Each (EntryIs K p) m l) : MDataIs r (listObj l)

/-! ### Expressions and everything else -/

/-- The object of an expression's row, and its word (`objects::expr`, `Encoder::{leaf, above}`). -/
inductive ExprIs : Nat → Obj → Nat → Prop where
  | bvar {r k w : Nat} (row : p 4 r = some (.expr (.bvar k))) (word : K.bvar k = some w) : ExprIs r (.ctor 0 [natObj k] (bytes 8 w)) w
  | fvar {r n h : Nat} {o : Obj} (row : p 4 r = some (.expr (.fvar n))) (name : NameIs K p n o h) : ExprIs r (.ctor 1 [o] (bytes 8 (K.fvar h))) (K.fvar h)
  | mvar {r n h : Nat} {o : Obj} (row : p 4 r = some (.expr (.mvar n))) (name : NameIs K p n o h) : ExprIs r (.ctor 2 [o] (bytes 8 (K.mvar h))) (K.mvar h)
  | sort {r l v : Nat} {o : Obj} (row : p 4 r = some (.expr (.sort l))) (level : LevelIs K p l o v) : ExprIs r (.ctor 3 [o] (bytes 8 (K.sort v))) (K.sort v)
  | const {r n ls h : Nat} {o o' : Obj} {v : K.Levels} (row : p 4 r = some (.expr (.const n ls))) (name : NameIs K p n o h) (levels : LevelsIs K p ls o' v) : ExprIs r (.ctor 4 [o, o'] (bytes 8 (K.const h v))) (K.const h v)
  | app {r f a v w : Nat} {o o' : Obj} (row : p 4 r = some (.expr (.app f a))) (one : ExprIs f o v) (two : ExprIs a o' w) : ExprIs r (.ctor 5 [o, o'] (bytes 8 (K.app v w))) (K.app v w)
  | lam {r n t b i h v w : Nat} {x o o' : Obj} (row : p 4 r = some (.expr (.lam n t b i))) (name : NameIs K p n x h) (one : ExprIs t o v) (two : ExprIs b o' w) : ExprIs r (.ctor 6 [x, o, o'] (wholeWords (bytes 8 (K.lam v w) ++ [UInt8.ofNat i]))) (K.lam v w)
  | pi {r n t b i h v w : Nat} {x o o' : Obj} (row : p 4 r = some (.expr (.pi n t b i))) (name : NameIs K p n x h) (one : ExprIs t o v) (two : ExprIs b o' w) : ExprIs r (.ctor 7 [x, o, o'] (wholeWords (bytes 8 (K.pi v w) ++ [UInt8.ofNat i]))) (K.pi v w)
  | let_ {r n t e b h u v w : Nat} {nondep : Bool} {x o o' o'' : Obj} (row : p 4 r = some (.expr (.let_ n t e b nondep))) (name : NameIs K p n x h) (one : ExprIs t o u) (two : ExprIs e o' v) (three : ExprIs b o'' w) :
      ExprIs r (.ctor 8 [x, o, o', o''] (wholeWords (bytes 8 (K.let_ u v w nondep) ++ [if nondep then 1 else 0]))) (K.let_ u v w nondep)
  | nat {r n : Nat} (row : p 4 r = some (.expr (.nat n))) (short : n < 2 ^ 64) : ExprIs r (.ctor 9 [.ctor 0 [natObj n] []] (bytes 8 (K.lit (K.number n)))) (K.lit (K.number n))
  | bigNat {r s n : Nat} (row : p 4 r = some (.expr (.bigNat s))) (its : NatIs p (.big s) n) : ExprIs r (.ctor 9 [.ctor 0 [natObj n] []] (bytes 8 (K.lit (K.number n)))) (K.lit (K.number n))
  | str {r s : Nat} {b : Bytes} (row : p 4 r = some (.expr (.str s))) (text : p 1 s = some (.str b)) : ExprIs r (.ctor 9 [.ctor 1 [.str b] []] (bytes 8 (K.lit (K.text b)))) (K.lit (K.text b))
  | mdata {r m e v : Nat} {o o' : Obj} (row : p 4 r = some (.expr (.mdata m e))) (its : MDataIs K p m o) (one : ExprIs e o' v) : ExprIs r (.ctor 10 [o, o'] (bytes 8 (K.mdata v))) (K.mdata v)
  | proj {r n k e h v : Nat} {o o' : Obj} (row : p 4 r = some (.expr (.proj n k e))) (name : NameIs K p n o h) (one : ExprIs e o' v) : ExprIs r (.ctor 11 [o, natObj k, o'] (bytes 8 (K.proj h k v))) (K.proj h k v)

/-- `value_kind::SARRAY`, `NAT`, and the tags of a thunk's and of a task's object. -/
def SARRAY : Nat := 2
def NAT : Nat := 4
def TAG_THUNK : Nat := 251
def TAG_TASK : Nat := 252

/-- `is_an_element`: how many bytes an element of a scalar array has. -/
def isAnElement (n : Nat) : Bool := decide (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)

/-- The object of what a value holds (`Back::value`, `Builder::obj` and `value`). -/
inductive RefIs : Ref → Obj → Prop where
  | scalar {n : Nat} : RefIs (.scalar n) (.scalar n)
  | name {n h : Nat} {o : Obj} (its : NameIs K p n o h) : RefIs (.name n) o
  | level {l v : Nat} {o : Obj} (its : LevelIs K p l o v) : RefIs (.level l) o
  | expr {e v : Nat} {o : Obj} (its : ExprIs K p e o v) : RefIs (.expr e) o
  | str {s : Nat} {b : Bytes} (text : p 1 s = some (.str b)) : RefIs (.str s) (.str b)
  | ctor {r tag : Nat} {scalars : Bytes} {refs : List Ref} {l : List Obj} (row : p 8 r = some (.value CTOR tag scalars refs)) (count : l.length = refs.length) (each : ∀ (j : Nat) (f : Ref) (t : Obj), refs[j]? = some f → l[j]? = some t → RefIs f t) : RefIs (.value r) (.ctor tag l scalars)
  | array {r tag : Nat} {scalars : Bytes} {refs : List Ref} {l : List Obj} (row : p 8 r = some (.value ARRAY tag scalars refs)) (count : l.length = refs.length) (each : ∀ (j : Nat) (f : Ref) (t : Obj), refs[j]? = some f → l[j]? = some t → RefIs f t) : RefIs (.value r) (.array l)
  | sarray {r size : Nat} {data : Bytes} {refs : List Ref} (row : p 8 r = some (.value SARRAY size data refs)) (size_ : isAnElement size = true) : RefIs (.value r) (.sarray size data)
  | thunk {r : Nat} {scalars : Bytes} {f : Ref} {o : Obj} (row : p 8 r = some (.value THUNK TAG_THUNK scalars [f])) (its : RefIs f o) : RefIs (.value r) (.thunk o)
  | task {r : Nat} {scalars : Bytes} {f : Ref} {o : Obj} (row : p 8 r = some (.value THUNK TAG_TASK scalars [f])) (its : RefIs f o) : RefIs (.value r) (.task o)
  | num {r : Nat} {neg : Bool} {limbs : List Nat} {refs : List Ref} (row : p 8 r = some (.value NAT (if neg then 1 else 0) (limbs.map (bytes 8)).flatten refs)) (small : ∀ x ∈ limbs, x < 2 ^ 64) : RefIs (.nat r) (numObj neg limbs)
end

end RowsOfAFile
