import Std.Data.String.ToNat

/-!
# Whether two terms are the same, by the rows that they're made of (`slean-pages/src/same.rs`, spec 011 FR32, spec 017 FR83)

An import asks of each name that two modules have whether both say the same type: `Expr.eqv` of the two, by which all counts but the names and the infos of binders. Asked of the
objects, that would have the pages of both made (spec 017 FR83), and nobody else reads most of them. `Two::exprs` asks it of the rows of the files instead. So it is with the copies of functions that modules have
(spec 017 FR101), of which two can be made for one call.

* `yes_is_right`, `no_is_right`: where it says yes, the two terms are the same in that way, and where it says no they aren't. So the import goes on as if it had asked the objects.
* `it_ends`: it comes to an end, for any two rows of any two files, whatever is in them.
* `outline_same`: two terms of which something else is seen at the first look aren't the same. So of thousands of them only a few need be compared.

It says neither where both have metadata at one place, nor where a row can't be read: then the objects are asked, as before.

An import also asks of each parser, macro and elaborator that a module declares whether its type is a constant of a certain name (`Lean.ParserDescr`, `Lean.Elab.Term.TermElab`), and most often nobody reads these types
besides. `type_is` asks that of the type's row: `type_is_right`. Of an imported constant that nobody has made yet, `type_among` finds that row by the constant's own, in the file.

The walk looks at each pair of rows once, and doesn't wait for what comes of it: a pair that was looked at counts as the same from then on, though its parts are still to be looked at.
That's right only in the end, when none is left: `closed_is_right`.

## What it takes for granted, and who sees to that

* **What a row says** (`File`): a row that can be read refers to rows that are there, and to earlier ones of its own table (`File.Fits`): `any_bytes_do_no_harm` of
  `proofs/rows-of-a-file`, whatever is in the file. A name's number from 2^64 on stands there in decimal digits, written in the one way that Lean writes it (`Num.Is`: a string of any other kind is
  refused), and a literal from 2^64 on has a row of its own, which a smaller one hasn't.
* **The object of a region that lies where an expression's row has its place is that expression** (`Region::expr_at`; `Layout` of `proofs/PagesMadeWhenRead.lean`).
* **`Expr.eqv` is `Eqv`.** Lean's (`src/kernel/expr_eq_fn.cpp`, without binders' infos) goes by the terms' hashes first, which say nothing of a binder's name or info either, and by the pairs that it has
  seen. Official Lean 4.36.0 was asked of a pair of each kind that differs in one thing alone: a `let`'s `nondep` counts, and metadata does; a binder's name and info don't.

| here | in the code | as read |
|---|---|---|
| `exprs`, `exprsLoop` | `engines/slean-pages/src/same.rs` `Two::exprs` | `5fc74cea` |
| `names`, `namesLoop` | `engines/slean-pages/src/same.rs` `Two::names` | `2961bc9d` |
| `numbers` | `engines/slean-pages/src/same.rs` `Two::numbers` | `f1a58352` |
| `levelsLoop` | `engines/slean-pages/src/same.rs` `Two::levels` | `0eebcf8c` |
| `levelLists`, `levelsEach` | `engines/slean-pages/src/same.rs` `Two::level_lists` | `a506ddee` |
| `one`, `Right.none` | `engines/slean-pages/src/same.rs` `Two::new` | `1ca08c9c` |
| `Num.digits` | `engines/slean-pack/src/terms.rs` `TermTables::name_number_digits` | `f10e7816` |
| `Num.Is`, of a number from 2^64 on | `engines/slean-pack/src/terms.rs` `TermTables::name` | `24397eac` |
| `IsExpr.big`: from 2^64 on | `engines/slean-pack/src/terms.rs` `big_natural` | `05296219` |
| whose rows are asked, and where they say nothing | `engines/slean-pages/src/region.rs` `same` | `8e829080` |
| the row of an object | `engines/slean-pages/src/region.rs` `Region::expr_at` | `7728a69c` |
| who asks, and asks the objects where the rows say nothing | `engines/slean-olean-abi/src/import.rs` `subsumes` | `af52b73f` |
| the same, of two copies of functions | `ports/slean-tables/src/copies.rs` `Copied::has_key_of` | `49e18c3d` |
| `outline`, of whatever it's read of | `ports/slean-tables/src/copies.rs` `outline` | `2648fc3d` |
| the same: of a row, or of the object where there's none | `ports/slean-tables/src/copies.rs` `outline_of` | `f10a3f12` |
| `Eqv`, of the objects | `engines/slean-olean-abi/src/import.rs` `Eqv::eq` | `be8b74e7` |
| `constant` | `engines/slean-pack/src/terms.rs` `TermTables::constant` | `0cbcea14` |
| the same, of the row of an object | `engines/slean-pages/src/region.rs` `Region::constant_at` | `94d976bc` |
| `type_is_right`: who asks that of a constant's type, and asks the object where the row says nothing | `ports/slean-lean/src/data/vocab/declaration.rs` `type_is` | `2478671f` |
| the same of a constant that `ByName::row` finds in a file (`proofs/FoundByOneLook.lean`), of several names in their order: the type's row stands in the constant's | `ports/slean-lean/src/env/pack_read/by_name.rs` `ByName::type_among` | `15ca9bc8` |
| the same: the imports' constant first, where they have one, as `find` does; else the object that this finds, by `type_is` | `ports/slean-lean/src/env/environment.rs` `type_among` | `282477f8` |
| the same: whether the name's row is the name (`Pack.cmp_is` of `proofs/EntriesByName.lean`) | `ports/slean-lean/src/env/pack_read.rs` `cmp_name` | `6224437f` |
-/

namespace SameByRows

/-! ## Terms -/

inductive Name where
  | anonymous
  | str (above : Name) (s : String)
  | num (above : Name) (n : Nat)
deriving DecidableEq

inductive Level where
  | zero
  | succ (a : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (n : Name)
  | mvar (n : Name)
deriving DecidableEq

/-- `I`: what a binder's info is, `M`: what metadata is. -/
inductive Expr (I M : Type) where
  | bvar (i : Nat)
  | fvar (n : Name)
  | mvar (n : Name)
  | sort (l : Level)
  | const (n : Name) (ls : List Level)
  | app (f a : Expr I M)
  | lam (x : Name) (i : I) (t b : Expr I M)
  | pi (x : Name) (i : I) (t b : Expr I M)
  | let_ (x : Name) (t v b : Expr I M) (nondep : Bool)
  | nat (n : Nat)
  | text (s : String)
  | mdata (m : M) (e : Expr I M)
  | proj (s : Name) (i : Nat) (e : Expr I M)

/-- Lean's `Expr.eqv`: the same but for the names and the infos of binders. -/
def Eqv {I M : Type} : Expr I M → Expr I M → Prop
  | .bvar i, .bvar j => i = j
  | .fvar n, .fvar m => n = m
  | .mvar n, .mvar m => n = m
  | .sort l, .sort k => l = k
  | .const n ls, .const m ks => n = m ∧ ls = ks
  | .app f a, .app g b => Eqv f g ∧ Eqv a b
  | .lam _ _ t b, .lam _ _ u c => Eqv t u ∧ Eqv b c
  | .pi _ _ t b, .pi _ _ u c => Eqv t u ∧ Eqv b c
  | .let_ _ t v b d, .let_ _ u w c e => Eqv t u ∧ Eqv v w ∧ Eqv b c ∧ d = e
  | .nat n, .nat m => n = m
  | .text s, .text t => s = t
  | .mdata m e, .mdata k f => m = k ∧ Eqv e f
  | .proj s i e, .proj t j f => s = t ∧ i = j ∧ Eqv e f
  | _, _ => False

/-! ## Rows -/

/-- A number: in the row itself, or, from 2^64 on, elsewhere. -/
inductive Num where
  | small (n : Nat)
  | big (at_ : Nat)

inductive NameRow where
  | anonymous
  | str (above s : Nat)
  | num (above : Nat) (n : Num)

inductive LevelRow where
  | zero
  | succ (a : Nat)
  | max (a b : Nat)
  | imax (a b : Nat)
  | param (n : Nat)
  | mvar (n : Nat)

inductive ExprRow (I : Type) where
  | bvar (i : Nat)
  | fvar (n : Nat)
  | mvar (n : Nat)
  | sort (l : Nat)
  | const (n ls : Nat)
  | app (f a : Nat)
  | lam (x : Nat) (i : I) (t b : Nat)
  | pi (x : Nat) (i : I) (t b : Nat)
  | let_ (x t v b : Nat) (nondep : Bool)
  | nat (n : Num)
  | text (s : Nat)
  | mdata (m e : Nat)
  | proj (s i e : Nat)

/-- A file's rows, as whoever asks for one gets them: `none` for one that can't be read. -/
structure File (I M : Type) where
  str : Nat → Option String
  name : Nat → Option NameRow
  level : Nat → Option LevelRow
  levels : Nat → Option (List Nat)
  expr : Nat → Option (ExprRow I)
  nat : Nat → Option Nat
  mdata : Nat → Option M

variable {I M : Type}

/-! ### What hangs from a row -/

/-- Which number that is at a name's end: one from 2^64 on has its decimal digits in a string. -/
def Num.Is (f : File I M) : Num → Nat → Prop
  | .small n, k => n = k
  | .big s, k => f.str s = some (toString k)

inductive IsName (f : File I M) : Nat → Name → Prop where
  | anonymous {i} : f.name i = some .anonymous → IsName f i .anonymous
  | str {i p s n t} : f.name i = some (.str p s) → IsName f p n → f.str s = some t → IsName f i (.str n t)
  | num {i p k n v} : f.name i = some (.num p k) → IsName f p n → k.Is f v → IsName f i (.num n v)

inductive IsLevel (f : File I M) : Nat → Level → Prop where
  | zero {i} : f.level i = some .zero → IsLevel f i .zero
  | succ {i a l} : f.level i = some (.succ a) → IsLevel f a l → IsLevel f i (.succ l)
  | max {i a b l k} : f.level i = some (.max a b) → IsLevel f a l → IsLevel f b k → IsLevel f i (.max l k)
  | imax {i a b l k} : f.level i = some (.imax a b) → IsLevel f a l → IsLevel f b k → IsLevel f i (.imax l k)
  | param {i n x} : f.level i = some (.param n) → IsName f n x → IsLevel f i (.param x)
  | mvar {i n x} : f.level i = some (.mvar n) → IsName f n x → IsLevel f i (.mvar x)

/-- The levels of a list. -/
inductive AreLevels (f : File I M) : List Nat → List Level → Prop where
  | nil : AreLevels f [] []
  | cons {a as l ls} : IsLevel f a l → AreLevels f as ls → AreLevels f (a :: as) (l :: ls)

/-- (A literal in the row has 64 bits, and one that isn't there is from 2^64 on.) -/
inductive IsExpr (f : File I M) : Nat → Expr I M → Prop where
  | bvar {i k} : f.expr i = some (.bvar k) → IsExpr f i (.bvar k)
  | fvar {i n x} : f.expr i = some (.fvar n) → IsName f n x → IsExpr f i (.fvar x)
  | mvar {i n x} : f.expr i = some (.mvar n) → IsName f n x → IsExpr f i (.mvar x)
  | sort {i l x} : f.expr i = some (.sort l) → IsLevel f l x → IsExpr f i (.sort x)
  | const {i n ls as x xs} : f.expr i = some (.const n ls) → IsName f n x → f.levels ls = some as → AreLevels f as xs → IsExpr f i (.const x xs)
  | app {i a b t u} : f.expr i = some (.app a b) → IsExpr f a t → IsExpr f b u → IsExpr f i (.app t u)
  | lam {i n k a b x t u} : f.expr i = some (.lam n k a b) → IsName f n x → IsExpr f a t → IsExpr f b u → IsExpr f i (.lam x k t u)
  | pi {i n k a b x t u} : f.expr i = some (.pi n k a b) → IsName f n x → IsExpr f a t → IsExpr f b u → IsExpr f i (.pi x k t u)
  | let_ {i n a b c d x t u v} : f.expr i = some (.let_ n a b c d) → IsName f n x → IsExpr f a t → IsExpr f b u → IsExpr f c v → IsExpr f i (.let_ x t u v d)
  | small {i k} : f.expr i = some (.nat (.small k)) → k < 2 ^ 64 → IsExpr f i (.nat k)
  | big {i r k} : f.expr i = some (.nat (.big r)) → f.nat r = some k → 2 ^ 64 ≤ k → IsExpr f i (.nat k)
  | text {i s t} : f.expr i = some (.text s) → f.str s = some t → IsExpr f i (.text t)
  | mdata {i m a x t} : f.expr i = some (.mdata m a) → f.mdata m = some x → IsExpr f a t → IsExpr f i (.mdata x t)
  | proj {i n k a x t} : f.expr i = some (.proj n k a) → IsName f n x → IsExpr f a t → IsExpr f i (.proj x k t)

/-! ## What the code does

A loop has so many steps (`fuel`), and says `stuck` where it has none left: `it_ends`. -/

/-- The names that were found to be the same, by their rows in the two files (`Two::names`). -/
abbrev Memo := List (Nat × Nat)

/-- What comes of asking: `none` where it takes more steps than were given, `some none` where a row can't be read. -/
def Ask (α : Type) := Memo → Option (Option (α × Memo))

namespace Ask
def is (a : α) : Ask α := fun m => some (some (a, m))
def stuck : Ask α := fun _ => none
/-- `x`, or that it can't be read. -/
def read (x : Option α) : Ask α := fun m => some (x.map fun a => (a, m))
def next (x : Ask α) (f : α → Ask β) : Ask β := fun m => match x m with
  | none => none
  | some none => some none
  | some (some (a, m')) => f a m'
end Ask

/-- The digits of a number that ends a name (`TermTables::name_number_digits`). -/
def Num.digits (f : File I M) : Num → Option String
  | .small n => some (toString n)
  | .big s => f.str s

/-- `Two::numbers`. -/
def numbers (A B : File I M) : Num → Num → Option Bool
  | .small a, .small b => some (decide (a = b))
  | a, b => match a.digits A, b.digits B with
    | some x, some y => some (decide (x = y))
    | _, _ => none

/-- The loop of `Two::names`: from the last parts on. -/
def namesLoop (A B : File I M) : (fuel : Nat) → Nat → Nat → Option (Option Bool)
  | 0, _, _ => none
  | fuel + 1, a, b => match A.name a, B.name b with
    | some .anonymous, some .anonymous => some (some true)
    | some (.str p s), some (.str q t) => match A.str s, B.str t with
      | some x, some y => if x = y then namesLoop A B fuel p q else some (some false)
      | _, _ => some none
    | some (.num p n), some (.num q k) => match numbers A B n k with
      | some true => namesLoop A B fuel p q
      | some false => some (some false)
      | none => some none
    | some _, some _ => some (some false)
    | _, _ => some none

section
variable (one : Bool) (A B : File I M) (steps : Nat)

/-- `Two::names`. `one`: both are one file, and a row is the same as itself. -/
def names (a b : Nat) : Ask Bool := fun m =>
  if (one && a == b) || m.contains (a, b) then some (some (true, m))
  else match namesLoop A B steps a b with
    | none => none
    | some none => some none
    | some (some r) => some (some (r, if r then (a, b) :: m else m))

/-- The loop of `Two::levels`: what's left to be compared, the next one first. -/
def levelsLoop : (fuel : Nat) → List (Nat × Nat) → Ask Bool
  | 0, _ => .stuck
  | _ + 1, [] => .is true
  | fuel + 1, (a, b) :: left =>
    if one && a == b then levelsLoop fuel left
    else (Ask.read (A.level a)).next fun x => (Ask.read (B.level b)).next fun y => match x, y with
      | .zero, .zero => levelsLoop fuel left
      | .succ u, .succ v => levelsLoop fuel ((u, v) :: left)
      | .max u x, .max v y => levelsLoop fuel ((x, y) :: (u, v) :: left)
      | .imax u x, .imax v y => levelsLoop fuel ((x, y) :: (u, v) :: left)
      | .param n, .param k => (names one A B steps n k).next fun same => if same then levelsLoop fuel left else .is false
      | .mvar n, .mvar k => (names one A B steps n k).next fun same => if same then levelsLoop fuel left else .is false
      | _, _ => .is false

/-- `Two::levels`, for each two of two lists. -/
def levelsEach : List (Nat × Nat) → Ask Bool
  | [] => .is true
  | (a, b) :: l => (levelsLoop one A B steps steps [(a, b)]).next fun same => if same then levelsEach l else .is false

/-- `Two::level_lists`. -/
def levelLists (a b : Nat) : Ask Bool :=
  if one && a == b then .is true
  else (Ask.read (A.levels a)).next fun as => (Ask.read (B.levels b)).next fun bs =>
    if as.length = bs.length then levelsEach one A B steps (as.zip bs) else .is false

/-- The loop of `Two::exprs`: what's left to be compared, the next one first, and the pairs that were looked at. `none`: both have metadata at one place. -/
def exprsLoop : (fuel : Nat) → (left seen : List (Nat × Nat)) → Ask (Option Bool)
  | 0, _, _ => .stuck
  | _ + 1, [], _ => .is (some true)
  | fuel + 1, (a, b) :: left, seen =>
    if (one && a == b) || seen.contains (a, b) then exprsLoop fuel left seen
    else
      let go (left : List (Nat × Nat)) (same : Bool) : Ask (Option Bool) := if same then exprsLoop fuel left ((a, b) :: seen) else .is (some false)
      (Ask.read (A.expr a)).next fun x => (Ask.read (B.expr b)).next fun y => match x, y with
      | .bvar i, .bvar j => go left (decide (i = j))
      | .fvar n, .fvar k => (names one A B steps n k).next (go left)
      | .mvar n, .mvar k => (names one A B steps n k).next (go left)
      | .sort u, .sort v => (levelsLoop one A B steps steps [(u, v)]).next (go left)
      | .const n us, .const k vs => (names one A B steps n k).next fun same => if same then (levelLists one A B steps us vs).next (go left) else .is (some false)
      | .app f x, .app g y => go ((x, y) :: (f, g) :: left) true
      | .lam _ _ t x, .lam _ _ u y => go ((t, u) :: (x, y) :: left) true
      | .pi _ _ t x, .pi _ _ u y => go ((t, u) :: (x, y) :: left) true
      | .let_ _ t v x d, .let_ _ u w y e => go ((t, u) :: (v, w) :: (x, y) :: left) (d == e)
      | .nat (.small n), .nat (.small k) => go left (decide (n = k))
      | .nat (.big n), .nat (.big k) => (Ask.read (A.nat n)).next fun n => (Ask.read (B.nat k)).next fun k => go left (decide (n = k))
      | .nat _, .nat _ => .is (some false)
      | .text s, .text t => (Ask.read (A.str s)).next fun s => (Ask.read (B.str t)).next fun t => go left (decide (s = t))
      | .proj n i x, .proj k j y => if i = j then (names one A B steps n k).next (go ((x, y) :: left)) else .is (some false)
      | .mdata .., .mdata .. => .is none
      | _, _ => .is (some false)

/-- `Two::exprs`. -/
def exprs (a b : Nat) : Ask (Option Bool) := exprsLoop one A B steps steps [(a, b)] []

end

/-! ## What hangs from a row is one term -/

theorem Num.Is.digits {f : File I M} {n : Num} {k : Nat} (h : n.Is f k) : n.digits f = some (toString k) := by
  cases n with
  | small => cases h; rfl
  | big => exact h

theorem Num.Is.one {f : File I M} {n : Num} {k j : Nat} (h : n.Is f k) (h' : n.Is f j) : k = j :=
  Nat.repr_injective (Option.some.inj (h.digits.symm.trans h'.digits))

theorem IsName.one {f : File I M} {i : Nat} {n m : Name} (h : IsName f i n) (h' : IsName f i m) : n = m := by
  induction h generalizing m with
  | anonymous e => cases h' <;> simp_all
  | str e _ s ih =>
    cases h' with
    | str e' g s' => rw [e] at e'; cases e'; rw [s] at s'; cases s'; rw [ih g]
    | _ => simp_all
  | num e _ v ih =>
    cases h' with
    | num e' g v' => rw [e] at e'; cases e'; rw [ih g, v.one v']
    | _ => simp_all

theorem IsLevel.one {f : File I M} {i : Nat} {l k : Level} (h : IsLevel f i l) (h' : IsLevel f i k) : l = k := by
  induction h generalizing k with
  | zero e => cases h' <;> simp_all
  | succ e _ ih =>
    cases h' with
    | succ e' g => rw [e] at e'; cases e'; rw [ih g]
    | _ => simp_all
  | max e _ _ i1 i2 =>
    cases h' with
    | max e' g1 g2 => rw [e] at e'; cases e'; rw [i1 g1, i2 g2]
    | _ => simp_all
  | imax e _ _ i1 i2 =>
    cases h' with
    | imax e' g1 g2 => rw [e] at e'; cases e'; rw [i1 g1, i2 g2]
    | _ => simp_all
  | param e n =>
    cases h' with
    | param e' n' => rw [e] at e'; cases e'; rw [n.one n']
    | _ => simp_all
  | mvar e n =>
    cases h' with
    | mvar e' n' => rw [e] at e'; cases e'; rw [n.one n']
    | _ => simp_all

theorem AreLevels.one {f : File I M} {is : List Nat} {ls ks : List Level} (h : AreLevels f is ls) (h' : AreLevels f is ks) : ls = ks := by
  induction h generalizing ks with
  | nil => cases h'; rfl
  | cons l _ ih => cases h' with
    | cons l' g => rw [l.one l', ih g]

theorem IsExpr.one {f : File I M} {i : Nat} {t u : Expr I M} (h : IsExpr f i t) (h' : IsExpr f i u) : t = u := by
  induction h generalizing u with
  | bvar e => cases h' <;> simp_all
  | fvar e n =>
    cases h' with
    | fvar e' n' => rw [e] at e'; cases e'; rw [n.one n']
    | _ => simp_all
  | mvar e n =>
    cases h' with
    | mvar e' n' => rw [e] at e'; cases e'; rw [n.one n']
    | _ => simp_all
  | sort e l =>
    cases h' with
    | sort e' l' => rw [e] at e'; cases e'; rw [l.one l']
    | _ => simp_all
  | const e n a l =>
    cases h' with
    | const e' n' a' l' => rw [e] at e'; cases e'; rw [a] at a'; cases a'; rw [n.one n', l.one l']
    | _ => simp_all
  | app e _ _ i1 i2 =>
    cases h' with
    | app e' g1 g2 => rw [e] at e'; cases e'; rw [i1 g1, i2 g2]
    | _ => simp_all
  | lam e n _ _ i1 i2 =>
    cases h' with
    | lam e' n' g1 g2 => rw [e] at e'; cases e'; rw [n.one n', i1 g1, i2 g2]
    | _ => simp_all
  | pi e n _ _ i1 i2 =>
    cases h' with
    | pi e' n' g1 g2 => rw [e] at e'; cases e'; rw [n.one n', i1 g1, i2 g2]
    | _ => simp_all
  | let_ e n _ _ _ i1 i2 i3 =>
    cases h' with
    | let_ e' n' g1 g2 g3 => rw [e] at e'; cases e'; rw [n.one n', i1 g1, i2 g2, i3 g3]
    | _ => simp_all
  | small e => cases h' <;> simp_all
  | big e r _ =>
    cases h' with
    | big e' r' _ => rw [e] at e'; cases e'; rw [r] at r'; cases r'; rfl
    | _ => simp_all
  | text e s =>
    cases h' with
    | text e' s' => rw [e] at e'; cases e'; rw [s] at s'; cases s'; rfl
    | _ => simp_all
  | mdata e m _ ih =>
    cases h' with
    | mdata e' m' g => rw [e] at e'; cases e'; rw [m] at m'; cases m'; rw [ih g]
    | _ => simp_all
  | proj e n _ ih =>
    cases h' with
    | proj e' n' g => rw [e] at e'; cases e'; rw [n.one n', ih g]
    | _ => simp_all

/-! ## Which constant a row is -/

/-- `TermTables::constant`: the row of the name of the constant that the row `i` is, or none if it's another expression. `none`: the row can't be read. -/
def constant (f : File I M) (i : Nat) : Option (Option Nat) :=
  (f.expr i).map fun
    | .const n _ => some n
    | _ => none

/-- **Theorem.** Where the row can be read, the expression is a constant named `asked` exactly if the row says a constant whose name's row is that name. -/
theorem type_is_right {f : File I M} {i : Nat} {t : Expr I M} (h : IsExpr f i t) (asked : Name) :
    (∃ r, constant f i = some (some r) ∧ IsName f r asked) ↔ ∃ ls, t = .const asked ls := by
  constructor
  · rintro ⟨r, is, named⟩
    cases h with
    | const e n _ _ =>
      simp only [constant, e, Option.map_some, Option.some.injEq] at is
      subst is
      exact ⟨_, by rw [n.one named]⟩
    | _ e => simp only [constant, e, Option.map_some, Option.some.injEq, reduceCtorEq] at is
  · rintro ⟨ls, rfl⟩
    cases h with
    | const e n _ _ => exact ⟨_, by simp only [constant, e, Option.map_some], n⟩

/-- And it says no more than that nothing can be said only where the row can't be read. -/
theorem constant_says {f : File I M} {i : Nat} {t : Expr I M} (h : IsExpr f i t) : (constant f i).isSome := by
  cases h <;> simp only [constant, Option.isSome_map, *, Option.isSome_some]

theorem Eqv.refl : ∀ t : Expr I M, Eqv t t
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .nat _ | .text _ => rfl
  | .const .. => ⟨rfl, rfl⟩
  | .app f a => ⟨refl f, refl a⟩
  | .lam _ _ t b | .pi _ _ t b => ⟨refl t, refl b⟩
  | .let_ _ t v b _ => ⟨refl t, refl v, refl b, rfl⟩
  | .mdata _ e => ⟨rfl, refl e⟩
  | .proj _ _ e => ⟨rfl, rfl, refl e⟩

/-! ## What's seen of a term without going through it

The copies of functions that an import has are found by their keys (`proofs/CopiesByTheirKeys.lean`), and only those are compared with the one that's asked for that look like it: that have as many functions, definitions and
applications around the constant that stands there in the end, in the same order, and that constant. -/

/-- `outline`. `mix`: any way to put two numbers into one; `hash`: a name's. -/
def outline (mix : Nat → Nat → Nat) (hash : Name → Nat) : Expr I M → (seen : Nat) → Nat
  | .lam _ _ _ b, seen => outline mix hash b (mix seen 1)
  | .pi _ _ _ b, seen => outline mix hash b (mix seen 2)
  | .let_ _ _ _ b _, seen => outline mix hash b (mix seen 3)
  | .app f _, seen => outline mix hash f (mix seen 4)
  | .mdata _ e, seen => outline mix hash e (mix seen 5)
  | .proj _ _ e, seen => outline mix hash e (mix seen 6)
  | .const n _, seen => mix seen (hash n)
  | _, seen => seen

/-- **Theorem.** Terms that are the same look the same. -/
theorem outline_same (mix : Nat → Nat → Nat) (hash : Name → Nat) {t u : Expr I M} (h : Eqv t u) (seen : Nat) : outline mix hash t seen = outline mix hash u seen := by
  induction t generalizing u seen with
  | bvar | fvar | mvar | sort | nat | text => cases u <;> first | exact False.elim h | rfl
  | const => cases u <;> first | exact False.elim h | exact h.1 ▸ rfl
  | app _ _ i _ => cases u <;> first | exact False.elim h | exact i h.1 _
  | lam _ _ _ _ _ i | pi _ _ _ _ _ i => cases u <;> first | exact False.elim h | exact i h.2 _
  | let_ _ _ _ _ _ _ _ i => cases u <;> first | exact False.elim h | exact i h.2.2.1 _
  | mdata _ _ i => cases u <;> first | exact False.elim h | exact i h.2 _
  | proj _ _ _ i => cases u <;> first | exact False.elim h | exact i h.2.2 _

/-! ## What's said is right -/

theorem numbers_right {A B : File I M} {n k : Num} {v w : Nat} {r : Bool} (h : numbers A B n k = some r) (hn : n.Is A v) (hk : k.Is B w) :
    r = true ↔ v = w := by
  have far (h : (match n.digits A, k.digits B with | some x, some y => some (decide (x = y)) | _, _ => none) = some r) : r = true ↔ v = w := by
    rw [hn.digits, hk.digits] at h
    cases h
    exact ⟨fun h => Nat.repr_injective (of_decide_eq_true h), fun h => decide_eq_true (by rw [h])⟩
  cases n with
  | big => exact far h
  | small n =>
    cases k with
    | big => exact far h
    | small k => cases hn; cases hk; cases h; exact decide_eq_true_iff

theorem namesLoop_right {A B : File I M} : ∀ {fuel a b : Nat} {x y : Name} {r : Bool}, namesLoop A B fuel a b = some (some r) → IsName A a x → IsName B b y →
    (r = true ↔ x = y)
  | 0, _, _, _, _, _, h, _, _ => by cases h
  | fuel + 1, a, b, x, y, r, h, hx, hy => by
    cases hx with
    | anonymous e =>
      cases hy with
      | anonymous e' => simp only [namesLoop, e, e'] at h; cases h; simp
      | str e' _ _ => simp only [namesLoop, e, e'] at h; cases h; simp
      | num e' _ _ => simp only [namesLoop, e, e'] at h; cases h; simp
    | @str _ p s n t e g st =>
      cases hy with
      | anonymous e' => simp only [namesLoop, e, e'] at h; cases h; simp
      | num e' _ _ => simp only [namesLoop, e, e'] at h; cases h; simp
      | @str _ q s' n' t' e' g' st' =>
        simp only [namesLoop, e, e', st, st'] at h
        split at h
        · rename_i q; subst q
          rw [namesLoop_right h g g']; simp
        · rename_i q; cases h; simp [q]
    | @num _ p k n v e g is =>
      cases hy with
      | anonymous e' => simp only [namesLoop, e, e'] at h; cases h; simp
      | str e' _ _ => simp only [namesLoop, e, e'] at h; cases h; simp
      | @num _ q k' n' v' e' g' is' =>
        simp only [namesLoop, e, e'] at h
        split at h
        · rename_i q; rw [namesLoop_right h g g']; simp [(numbers_right q is is').mp rfl]
        · rename_i q; cases h
          have := numbers_right q is is'
          simp only [Bool.false_eq_true, false_iff] at this ⊢
          simp [this]
        · cases h

/-- What the names that were found the same are. -/
def Right (A B : File I M) (m : Memo) : Prop := ∀ p ∈ m, ∀ x y, IsName A p.1 x → IsName B p.2 y → x = y

section
variable {one : Bool} {A B : File I M} {steps : Nat}

theorem next_some {x : Ask α} {f : α → Ask β} {m : Memo} {r : β × Memo} (h : x.next f m = some (some r)) : ∃ a m', x m = some (some (a, m')) ∧ f a m' = some (some r) := by
  simp only [Ask.next] at h
  split at h
  · cases h
  · cases h
  · exact ⟨_, _, by assumption, h⟩

theorem read_next {x : Option α} {a : α} (e : x = some a) (f : α → Ask β) (m : Memo) : (Ask.read x).next f m = f a m := by
  subst e; rfl

theorem names_right (same : one = true → A = B) {a b : Nat} {m m' : Memo} {r : Bool} (h : names one A B steps a b m = some (some (r, m'))) (g : Right A B m) :
    Right A B m' ∧ ∀ x y, IsName A a x → IsName B b y → (r = true ↔ x = y) := by
  simp only [names] at h
  split at h
  · rename_i c
    cases h
    refine ⟨g, fun x y hx hy => ⟨fun _ => ?_, fun _ => rfl⟩⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at c
    rcases c with ⟨o, rfl⟩ | c
    · cases same o; exact hx.one hy
    · exact g _ c x y hx hy
  · split at h
    · cases h
    · cases h
    · rename_i q
      cases h
      refine ⟨?_, fun x y hx hy => namesLoop_right q hx hy⟩
      cases r with
      | false => exact g
      | true =>
        intro p hp x y hx hy
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (namesLoop_right q hx hy).mp rfl
        · exact g p hp x y hx hy

/-- Two rows are levels, -/
def HasLevel (A B : File I M) (p : Nat × Nat) : Prop := (∃ l, IsLevel A p.1 l) ∧ ∃ k, IsLevel B p.2 k
/-- and the same one. -/
def SameLevel (A B : File I M) (p : Nat × Nat) : Prop := ∃ l, IsLevel A p.1 l ∧ IsLevel B p.2 l

theorem same_level {a b : Nat} {l k : Level} (hl : IsLevel A a l) (hk : IsLevel B b k) : SameLevel A B (a, b) ↔ l = k :=
  ⟨fun ⟨_, h, h'⟩ => (hl.one h).trans (hk.one h').symm, fun e => ⟨l, hl, e ▸ hk⟩⟩

theorem levelsLoop_right (same : one = true → A = B) {fuel : Nat} : ∀ {left : List (Nat × Nat)} {m m' : Memo} {r : Bool},
    levelsLoop one A B steps fuel left m = some (some (r, m')) → Right A B m → (∀ p ∈ left, HasLevel A B p) → Right A B m' ∧ (r = true ↔ ∀ p ∈ left, SameLevel A B p) := by
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel ih =>
    intro left m m' r h g there
    match left with
    | [] => cases h; exact ⟨g, by simp⟩
    | (a, b) :: left =>
      obtain ⟨⟨l, hl⟩, k, hk⟩ := there (a, b) (by simp)
      have rest : ∀ p ∈ left, HasLevel A B p := fun p hp => there p (List.mem_cons_of_mem _ hp)
      simp only [levelsLoop] at h
      split at h
      · rename_i c
        simp only [Bool.and_eq_true, beq_iff_eq] at c
        obtain ⟨o, rfl⟩ := c
        cases same o
        obtain ⟨g', i⟩ := ih h g rest
        exact ⟨g', by rw [i]; simp [(same_level hl hk).mpr (hl.one hk)]⟩
      · -- (with other parts in its place, which are the same just where the two are)
        have goes {kids : List (Nat × Nat)} (h : levelsLoop one A B steps fuel (kids ++ left) m = some (some (r, m'))) (hs : ∀ p ∈ kids, HasLevel A B p)
            (iff_ : l = k ↔ ∀ p ∈ kids, SameLevel A B p) : Right A B m' ∧ (r = true ↔ ∀ p ∈ (a, b) :: left, SameLevel A B p) := by
          obtain ⟨g', i⟩ := ih h g fun p hp => (List.mem_append.mp hp).elim (hs p) (rest p)
          exact ⟨g', by rw [i]; simp only [List.forall_mem_append, List.forall_mem_cons, same_level hl hk, iff_]⟩
        have never (h : Ask.is false m = some (some (r, m'))) (n : l ≠ k) : Right A B m' ∧ (r = true ↔ ∀ p ∈ (a, b) :: left, SameLevel A B p) := by
          cases h
          exact ⟨g, by simp only [List.forall_mem_cons, same_level hl hk]; simp [n]⟩
        have named {n k' : Nat} {x y : Name} (hx : IsName A n x) (hy : IsName B k' y) (iff_ : l = k ↔ x = y)
            (h : ((names one A B steps n k').next fun same => if same then levelsLoop one A B steps fuel left else .is false) m = some (some (r, m'))) :
            Right A B m' ∧ (r = true ↔ ∀ p ∈ (a, b) :: left, SameLevel A B p) := by
          obtain ⟨s, m₁, h1, h2⟩ := next_some h
          obtain ⟨g₁, i⟩ := names_right same h1 g
          have i := i x y hx hy
          cases s with
          | true =>
            obtain ⟨g', j⟩ := ih h2 g₁ rest
            exact ⟨g', by rw [j]; simp only [List.forall_mem_cons, same_level hl hk]; simp [iff_, i.mp rfl]⟩
          | false =>
            cases h2
            refine ⟨g₁, ?_⟩
            simp only [Bool.false_eq_true, false_iff] at i ⊢
            simp only [List.forall_mem_cons, same_level hl hk]; simp [iff_, i]
        have two {u v x y : Nat} {l1 k1 l2 k2 : Level} (h1 : IsLevel A u l1) (h2 : IsLevel B v k1) (h3 : IsLevel A x l2) (h4 : IsLevel B y k2) (iff_ : l = k ↔ l1 = k1 ∧ l2 = k2)
            (h : levelsLoop one A B steps fuel ((x, y) :: (u, v) :: left) m = some (some (r, m'))) : Right A B m' ∧ (r = true ↔ ∀ p ∈ (a, b) :: left, SameLevel A B p) := by
          refine goes (kids := [(x, y), (u, v)]) h (by simp only [List.forall_mem_cons]; exact ⟨⟨⟨_, h3⟩, _, h4⟩, ⟨⟨_, h1⟩, _, h2⟩, by simp⟩) ?_
          simp only [List.forall_mem_cons, same_level h1 h2, same_level h3 h4, iff_]; simp [and_comm]
        cases hl with
        | zero e =>
          rw [read_next e] at h
          cases hk with
          | zero e' => rw [read_next e'] at h; exact goes (kids := []) h (by simp) (by simp)
          | succ e' | max e' | imax e' | param e' | mvar e' => rw [read_next e'] at h; exact never h (by simp)
        | succ e h1 =>
          rw [read_next e] at h
          cases hk with
          | succ e' h2 =>
            rw [read_next e'] at h
            refine goes (kids := [(_, _)]) h (by simp only [List.forall_mem_cons]; exact ⟨⟨⟨_, h1⟩, _, h2⟩, by simp⟩) ?_
            simp only [List.forall_mem_cons, same_level h1 h2]; simp
          | zero e' | max e' | imax e' | param e' | mvar e' => rw [read_next e'] at h; exact never h (by simp)
        | max e h1 h3 =>
          rw [read_next e] at h
          cases hk with
          | max e' h2 h4 => rw [read_next e'] at h; exact two h1 h2 h3 h4 (by simp) h
          | zero e' | succ e' | imax e' | param e' | mvar e' => rw [read_next e'] at h; exact never h (by simp)
        | imax e h1 h3 =>
          rw [read_next e] at h
          cases hk with
          | imax e' h2 h4 => rw [read_next e'] at h; exact two h1 h2 h3 h4 (by simp) h
          | zero e' | succ e' | max e' | param e' | mvar e' => rw [read_next e'] at h; exact never h (by simp)
        | param e n =>
          rw [read_next e] at h
          cases hk with
          | param e' n' => rw [read_next e'] at h; exact named n n' (by simp) h
          | zero e' | succ e' | max e' | imax e' | mvar e' => rw [read_next e'] at h; exact never h (by simp)
        | mvar e n =>
          rw [read_next e] at h
          cases hk with
          | mvar e' n' => rw [read_next e'] at h; exact named n n' (by simp) h
          | zero e' | succ e' | max e' | imax e' | param e' => rw [read_next e'] at h; exact never h (by simp)

theorem levelsEach_right (same : one = true → A = B) : ∀ {as bs : List Nat} {ls ks : List Level} {m m' : Memo} {r : Bool}, as.length = bs.length →
    levelsEach one A B steps (as.zip bs) m = some (some (r, m')) → Right A B m → AreLevels A as ls → AreLevels B bs ks → Right A B m' ∧ (r = true ↔ ls = ks)
  | [], [], _, _, _, _, _, _, h, g, hl, hk => by cases h; cases hl; cases hk; exact ⟨g, by simp⟩
  | a :: as, b :: bs, _, _, m, m', r, e, h, g, .cons hl hls, .cons hk hks => by
    simp only [List.zip_cons_cons, levelsEach] at h
    obtain ⟨s, m₁, h1, h2⟩ := next_some h
    obtain ⟨g₁, i⟩ := levelsLoop_right same h1 g (by simp only [List.forall_mem_cons]; exact ⟨⟨⟨_, hl⟩, _, hk⟩, by simp⟩)
    simp only [List.forall_mem_cons, same_level hl hk] at i
    cases s with
    | true =>
      obtain ⟨g', j⟩ := levelsEach_right same (by simpa using e) h2 g₁ hls hks
      exact ⟨g', by rw [j]; simp [(i.mp rfl).1]⟩
    | false =>
      cases h2
      refine ⟨g₁, ?_⟩
      simp only [Bool.false_eq_true, false_iff] at i ⊢
      intro q; cases q; exact i ⟨rfl, by simp⟩

theorem AreLevels.length {f : File I M} {is : List Nat} {ls : List Level} (h : AreLevels f is ls) : ls.length = is.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem levelLists_right (same : one = true → A = B) {a b : Nat} {as bs : List Nat} {ls ks : List Level} {m m' : Memo} {r : Bool}
    (h : levelLists one A B steps a b m = some (some (r, m'))) (g : Right A B m) (ha : A.levels a = some as) (hl : AreLevels A as ls)
    (hb : B.levels b = some bs) (hk : AreLevels B bs ks) : Right A B m' ∧ (r = true ↔ ls = ks) := by
  simp only [levelLists] at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨o, rfl⟩ := c
    cases same o; cases h
    rw [ha] at hb; cases hb
    exact ⟨g, by simp [hl.one hk]⟩
  · rw [read_next ha, read_next hb] at h
    split at h
    · rename_i e; exact levelsEach_right same e h g hl hk
    · rename_i n; cases h
      refine ⟨g, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro q; subst q; exact n (hl.length.symm.trans hk.length)

/-- Two rows are expressions, -/
def HasExpr (A B : File I M) (p : Nat × Nat) : Prop := (∃ t, IsExpr A p.1 t) ∧ ∃ u, IsExpr B p.2 u
/-- and the same one. -/
def SameExpr (A B : File I M) (p : Nat × Nat) : Prop := ∃ t u, IsExpr A p.1 t ∧ IsExpr B p.2 u ∧ Eqv t u

theorem same_expr {a b : Nat} {t u : Expr I M} (ht : IsExpr A a t) (hu : IsExpr B b u) : SameExpr A B (a, b) ↔ Eqv t u :=
  ⟨fun ⟨_, _, h, h', e⟩ => by rw [ht.one h, hu.one h']; exact e, fun e => ⟨t, u, ht, hu, e⟩⟩

/-- What's so of the pair of rows once it was looked at: the two are the same if those of their parts are that the pairs `S` say. -/
inductive Local (A B : File I M) (S : Nat × Nat → Prop) : Nat × Nat → Prop where
  | same {p} : SameExpr A B p → Local A B S p
  | app {a b f x g y} : A.expr a = some (.app f x) → B.expr b = some (.app g y) → S (f, g) → S (x, y) → Local A B S (a, b)
  | lam {a b n i t x k j u y} : A.expr a = some (.lam n i t x) → B.expr b = some (.lam k j u y) → S (t, u) → S (x, y) → Local A B S (a, b)
  | pi {a b n i t x k j u y} : A.expr a = some (.pi n i t x) → B.expr b = some (.pi k j u y) → S (t, u) → S (x, y) → Local A B S (a, b)
  | let_ {a b n t v x k u w y d} : A.expr a = some (.let_ n t v x d) → B.expr b = some (.let_ k u w y d) → S (t, u) → S (v, w) → S (x, y) → Local A B S (a, b)
  | proj {a b n i x k y} : A.expr a = some (.proj n i x) → B.expr b = some (.proj k i y) → (∀ v w, IsName A n v → IsName B k w → v = w) → S (x, y) → Local A B S (a, b)

/-- Whether a row has parts that are looked at behind it. -/
def ExprRow.goesOn : ExprRow I → Prop
  | .app .. | .lam .. | .pi .. | .let_ .. | .proj .. => True
  | _ => False

theorem Local.leaf {S : Nat × Nat → Prop} {a b : Nat} {row : ExprRow I} (h : Local A B S (a, b)) (e : A.expr a = some row) (n : ¬ row.goesOn) : SameExpr A B (a, b) := by
  cases h with
  | same h => exact h
  | app e1 | lam e1 | pi e1 | let_ e1 | proj e1 => rw [e] at e1; cases e1; exact (n trivial).elim

/-- **Pairs of rows, each of which was looked at, are the same terms**, however they lead to one another. -/
theorem closed_is_right {S : Nat × Nat → Prop} (closed : ∀ p, S p → Local A B S p) {a : Nat} {t : Expr I M} (ht : IsExpr A a t) :
    ∀ {b : Nat} {u : Expr I M}, S (a, b) → IsExpr B b u → Eqv t u := by
  have done {a b : Nat} {t u : Expr I M} (ht : IsExpr A a t) (hu : IsExpr B b u) (h : SameExpr A B (a, b)) : Eqv t u := (same_expr ht hu).mp h
  induction ht with
  | app e h1 h2 i1 i2 =>
    intro b u hs hu
    cases closed _ hs with
    | same h => exact done (.app e h1 h2) hu h
    | app e1 e2 s1 s2 =>
      rw [e] at e1; cases e1
      cases hu with
      | app e' g1 g2 => rw [e'] at e2; cases e2; exact ⟨i1 s1 g1, i2 s2 g2⟩
      | _ => simp_all
    | lam e1 | pi e1 | let_ e1 | proj e1 => rw [e] at e1; cases e1
  | lam e n h1 h2 i1 i2 =>
    intro b u hs hu
    cases closed _ hs with
    | same h => exact done (.lam e n h1 h2) hu h
    | lam e1 e2 s1 s2 =>
      rw [e] at e1; cases e1
      cases hu with
      | lam e' _ g1 g2 => rw [e'] at e2; cases e2; exact ⟨i1 s1 g1, i2 s2 g2⟩
      | _ => simp_all
    | app e1 | pi e1 | let_ e1 | proj e1 => rw [e] at e1; cases e1
  | pi e n h1 h2 i1 i2 =>
    intro b u hs hu
    cases closed _ hs with
    | same h => exact done (.pi e n h1 h2) hu h
    | pi e1 e2 s1 s2 =>
      rw [e] at e1; cases e1
      cases hu with
      | pi e' _ g1 g2 => rw [e'] at e2; cases e2; exact ⟨i1 s1 g1, i2 s2 g2⟩
      | _ => simp_all
    | app e1 | lam e1 | let_ e1 | proj e1 => rw [e] at e1; cases e1
  | let_ e n h1 h2 h3 i1 i2 i3 =>
    intro b u hs hu
    cases closed _ hs with
    | same h => exact done (.let_ e n h1 h2 h3) hu h
    | let_ e1 e2 s1 s2 s3 =>
      rw [e] at e1; cases e1
      cases hu with
      | let_ e' _ g1 g2 g3 => rw [e'] at e2; cases e2; exact ⟨i1 s1 g1, i2 s2 g2, i3 s3 g3, rfl⟩
      | _ => simp_all
    | app e1 | lam e1 | pi e1 | proj e1 => rw [e] at e1; cases e1
  | proj e n h1 i1 =>
    intro b u hs hu
    cases closed _ hs with
    | same h => exact done (.proj e n h1) hu h
    | proj e1 e2 s s1 =>
      rw [e] at e1; cases e1
      cases hu with
      | proj e' n' g1 => rw [e'] at e2; cases e2; exact ⟨s _ _ n n', rfl, i1 s1 g1⟩
      | _ => simp_all
    | app e1 | lam e1 | pi e1 | let_ e1 => rw [e] at e1; cases e1
  | bvar e => intro b u hs hu; exact done (.bvar e) hu ((closed _ hs).leaf e id)
  | fvar e n => intro b u hs hu; exact done (.fvar e n) hu ((closed _ hs).leaf e id)
  | mvar e n => intro b u hs hu; exact done (.mvar e n) hu ((closed _ hs).leaf e id)
  | sort e l => intro b u hs hu; exact done (.sort e l) hu ((closed _ hs).leaf e id)
  | const e n l ls => intro b u hs hu; exact done (.const e n l ls) hu ((closed _ hs).leaf e id)
  | small e l => intro b u hs hu; exact done (.small e l) hu ((closed _ hs).leaf e id)
  | big e r l => intro b u hs hu; exact done (.big e r l) hu ((closed _ hs).leaf e id)
  | text e s => intro b u hs hu; exact done (.text e s) hu ((closed _ hs).leaf e id)
  | mdata e m h _ => intro b u hs hu; exact done (.mdata e m h) hu ((closed _ hs).leaf e id)

/-- What comes of one round of the loop, that looks at the pair `(a, b)`. -/
inductive Round (one : Bool) (A B : File I M) (steps fuel a b : Nat) (left seen : List (Nat × Nat)) (m' : Memo) : Option Bool → Prop where
  /-- Both have metadata there. -/
  | cant : Round one A B steps fuel a b left seen m' none
  | no : ¬ SameExpr A B (a, b) → Round one A B steps fuel a b left seen m' (some false)
  /-- They may be the same, and are if those of their parts are that are still to be looked at. -/
  | goes {r kids m₁} : Right A B m₁ → exprsLoop one A B steps fuel (kids ++ left) ((a, b) :: seen) m₁ = some (some (r, m')) → (∀ p ∈ kids, HasExpr A B p) →
      (∀ S : Nat × Nat → Prop, (∀ p ∈ kids, S p) → Local A B S (a, b)) → (SameExpr A B (a, b) → ∀ p ∈ kids, SameExpr A B p) → Round one A B steps fuel a b left seen m' r

theorem round (same : one = true → A = B) {fuel a b : Nat} {left seen : List (Nat × Nat)} {m m' : Memo} {r : Option Bool}
    (h : exprsLoop one A B steps (fuel + 1) ((a, b) :: left) seen m = some (some (r, m'))) (c : ((one && a == b) || seen.contains (a, b)) = false)
    (g : Right A B m) (there : HasExpr A B (a, b)) : Round one A B steps fuel a b left seen m' r := by
  obtain ⟨⟨t, ht⟩, u, hu⟩ := there
  simp only [exprsLoop, c, Bool.false_eq_true, ↓reduceIte] at h
  have is : SameExpr A B (a, b) ↔ Eqv t u := same_expr ht hu
  -- (where it's all the same but for these parts,)
  have goes {m₁} {kids : List (Nat × Nat)} {q : Bool} (g₁ : Right A B m₁)
      (h : (if q = true then exprsLoop one A B steps fuel (kids ++ left) ((a, b) :: seen) else .is (some false)) m₁ = some (some (r, m'))) (hs : ∀ p ∈ kids, HasExpr A B p)
      (l : q = true → ∀ S : Nat × Nat → Prop, (∀ p ∈ kids, S p) → Local A B S (a, b)) (n : Eqv t u → q = true ∧ ∀ p ∈ kids, SameExpr A B p) :
      Round one A B steps fuel a b left seen m' r := by
    cases q with
    | true => exact .goes g₁ h hs (l rfl) fun e => (n (is.mp e)).2
    | false => cases h; exact .no fun e => by cases (n (is.mp e)).1
  -- (where there are none,)
  have leaf {m₁} {q : Bool} (g₁ : Right A B m₁)
      (h : (if q = true then exprsLoop one A B steps fuel left ((a, b) :: seen) else .is (some false)) m₁ = some (some (r, m'))) (e : q = true ↔ Eqv t u) :
      Round one A B steps fuel a b left seen m' r :=
    goes (kids := []) g₁ h (by simp) (fun q _ _ => .same (is.mpr (e.mp q))) fun h => ⟨e.mpr h, by simp⟩
  -- (and where they aren't the same)
  have never {m₁} (h : Ask.is (some false) m₁ = some (some (r, m'))) (n : ¬ Eqv t u) : Round one A B steps fuel a b left seen m' r := by
    cases h; exact .no fun e => n (is.mp e)
  have both {f x g y : Nat} {t1 t2 u1 u2 : Expr I M} (h1 : IsExpr A f t1) (h2 : IsExpr A x t2) (h3 : IsExpr B g u1) (h4 : IsExpr B y u2) :
      (∀ p ∈ [(f, g), (x, y)], HasExpr A B p) ∧ (Eqv t1 u1 ∧ Eqv t2 u2 → ∀ p ∈ [(f, g), (x, y)], SameExpr A B p) := by
    simp only [List.forall_mem_cons, same_expr h1 h3, same_expr h2 h4]
    exact ⟨⟨⟨⟨_, h1⟩, _, h3⟩, ⟨⟨_, h2⟩, _, h4⟩, by simp⟩, fun e => ⟨e.1, e.2, by simp⟩⟩
  cases ht with
  | bvar e =>
    rw [read_next e] at h
    cases hu with
    | bvar e' => rw [read_next e'] at h; exact leaf g h decide_eq_true_iff
    | fvar e' | mvar e' | sort e' | const e' | app e' | lam e' | pi e' | let_ e' | small e' | big e' | text e' | mdata e' | proj e' =>
      rw [read_next e'] at h; exact never h id
  | fvar e n =>
    rw [read_next e] at h
    cases hu with
    | fvar e' n' =>
      rw [read_next e'] at h
      obtain ⟨s, m₁, h1, h2⟩ := next_some h
      obtain ⟨g₁, i⟩ := names_right same h1 g
      exact leaf g₁ h2 (i _ _ n n')
    | bvar e' | mvar e' | sort e' | const e' | app e' | lam e' | pi e' | let_ e' | small e' | big e' | text e' | mdata e' | proj e' =>
      rw [read_next e'] at h; exact never h id
  | mvar e n =>
    rw [read_next e] at h
    cases hu with
    | mvar e' n' =>
      rw [read_next e'] at h
      obtain ⟨s, m₁, h1, h2⟩ := next_some h
      obtain ⟨g₁, i⟩ := names_right same h1 g
      exact leaf g₁ h2 (i _ _ n n')
    | bvar e' | fvar e' | sort e' | const e' | app e' | lam e' | pi e' | let_ e' | small e' | big e' | text e' | mdata e' | proj e' =>
      rw [read_next e'] at h; exact never h id
  | sort e l =>
    rw [read_next e] at h
    cases hu with
    | sort e' l' =>
      rw [read_next e'] at h
      obtain ⟨s, m₁, h1, h2⟩ := next_some h
      obtain ⟨g₁, i⟩ := levelsLoop_right same h1 g (by simp only [List.forall_mem_cons]; exact ⟨⟨⟨_, l⟩, _, l'⟩, by simp⟩)
      exact leaf g₁ h2 (i.trans (by simp only [List.forall_mem_cons, same_level l l']; simp [Eqv]))
    | bvar e' | fvar e' | mvar e' | const e' | app e' | lam e' | pi e' | let_ e' | small e' | big e' | text e' | mdata e' | proj e' =>
      rw [read_next e'] at h; exact never h id
  | const e n a l =>
    rw [read_next e] at h
    cases hu with
    | const e' n' a' l' =>
      rw [read_next e'] at h
      obtain ⟨s, m₁, h1, h2⟩ := next_some h
      obtain ⟨g₁, i⟩ := names_right same h1 g
      have i := i _ _ n n'
      cases s with
      | false => exact never h2 fun q => by cases i.mpr q.1
      | true =>
        obtain ⟨s, m₂, h3, h4⟩ := next_some h2
        obtain ⟨g₂, j⟩ := levelLists_right same h3 g₁ a l a' l'
        exact leaf g₂ h4 (j.trans ⟨fun q => ⟨i.mp rfl, q⟩, And.right⟩)
    | bvar e' | fvar e' | mvar e' | sort e' | app e' | lam e' | pi e' | let_ e' | small e' | big e' | text e' | mdata e' | proj e' =>
      rw [read_next e'] at h; exact never h id
  | app e h1 h2 =>
    rw [read_next e] at h
    cases hu with
    | app e' h3 h4 =>
      rw [read_next e'] at h
      have i := both h2 h1 h4 h3
      exact goes (q := true) (kids := [(_, _), (_, _)]) g h i.1 (fun _ S s => .app e e' (s _ (by simp)) (s _ (by simp))) fun q => ⟨rfl, i.2 ⟨q.2, q.1⟩⟩
    | bvar e' | fvar e' | mvar e' | sort e' | const e' | lam e' | pi e' | let_ e' | small e' | big e' | text e' | mdata e' | proj e' =>
      rw [read_next e'] at h; exact never h id
  | lam e _ h1 h2 =>
    rw [read_next e] at h
    cases hu with
    | lam e' _ h3 h4 =>
      rw [read_next e'] at h
      have i := both h1 h2 h3 h4
      exact goes (q := true) (kids := [(_, _), (_, _)]) g h i.1 (fun _ S s => .lam e e' (s _ (by simp)) (s _ (by simp))) fun q => ⟨rfl, i.2 q⟩
    | bvar e' | fvar e' | mvar e' | sort e' | const e' | app e' | pi e' | let_ e' | small e' | big e' | text e' | mdata e' | proj e' =>
      rw [read_next e'] at h; exact never h id
  | pi e _ h1 h2 =>
    rw [read_next e] at h
    cases hu with
    | pi e' _ h3 h4 =>
      rw [read_next e'] at h
      have i := both h1 h2 h3 h4
      exact goes (q := true) (kids := [(_, _), (_, _)]) g h i.1 (fun _ S s => .pi e e' (s _ (by simp)) (s _ (by simp))) fun q => ⟨rfl, i.2 q⟩
    | bvar e' | fvar e' | mvar e' | sort e' | const e' | app e' | lam e' | let_ e' | small e' | big e' | text e' | mdata e' | proj e' =>
      rw [read_next e'] at h; exact never h id
  | let_ e _ h1 h2 h3 =>
    rw [read_next e] at h
    cases hu with
    | let_ e' _ h4 h5 h6 =>
      rw [read_next e'] at h
      have i := both h2 h3 h5 h6
      refine goes (kids := [(_, _), (_, _), (_, _)]) g h ?_ (fun q S s => ?_) fun q => ⟨by rw [q.2.2.2]; exact beq_self_eq_true _, ?_⟩
      · rw [List.forall_mem_cons]; exact ⟨⟨⟨_, h1⟩, _, h4⟩, i.1⟩
      · have q := eq_of_beq q; subst q
        exact .let_ e e' (s _ (by simp)) (s _ (by simp)) (s _ (by simp))
      · rw [List.forall_mem_cons, same_expr h1 h4]; exact ⟨q.1, i.2 ⟨q.2.1, q.2.2.1⟩⟩
    | bvar e' | fvar e' | mvar e' | sort e' | const e' | app e' | lam e' | pi e' | small e' | big e' | text e' | mdata e' | proj e' =>
      rw [read_next e'] at h; exact never h id
  | small e l =>
    rw [read_next e] at h
    cases hu with
    | small e' _ => rw [read_next e'] at h; exact leaf g h decide_eq_true_iff
    | big e' _ l' => rw [read_next e'] at h; exact never h fun (q : _ = _) => by omega
    | bvar e' | fvar e' | mvar e' | sort e' | const e' | app e' | lam e' | pi e' | let_ e' | text e' | mdata e' | proj e' =>
      rw [read_next e'] at h; exact never h id
  | big e n l =>
    rw [read_next e] at h
    cases hu with
    | small e' l' => rw [read_next e'] at h; exact never h fun (q : _ = _) => by omega
    | big e' n' _ =>
      rw [read_next e'] at h
      replace h := (read_next n _ _).symm.trans h
      replace h := (read_next n' _ _).symm.trans h
      exact leaf g h decide_eq_true_iff
    | bvar e' | fvar e' | mvar e' | sort e' | const e' | app e' | lam e' | pi e' | let_ e' | text e' | mdata e' | proj e' =>
      rw [read_next e'] at h; exact never h id
  | text e s =>
    rw [read_next e] at h
    cases hu with
    | text e' s' =>
      rw [read_next e'] at h
      replace h := (read_next s _ _).symm.trans h
      replace h := (read_next s' _ _).symm.trans h
      exact leaf g h decide_eq_true_iff
    | bvar e' | fvar e' | mvar e' | sort e' | const e' | app e' | lam e' | pi e' | let_ e' | small e' | big e' | mdata e' | proj e' =>
      rw [read_next e'] at h; exact never h id
  | mdata e _ _ =>
    rw [read_next e] at h
    cases hu with
    | mdata e' _ _ => rw [read_next e'] at h; cases h; exact .cant
    | bvar e' | fvar e' | mvar e' | sort e' | const e' | app e' | lam e' | pi e' | let_ e' | small e' | big e' | text e' | proj e' =>
      rw [read_next e'] at h; exact never h id
  | @proj _ _ i _ _ _ e n h1 =>
    rw [read_next e] at h
    cases hu with
    | @proj _ _ j _ _ _ e' n' h2 =>
      rw [read_next e'] at h
      by_cases c : i = j
      · subst c
        simp only [↓reduceIte] at h
        obtain ⟨s, m₁, h3, h4⟩ := next_some h
        obtain ⟨g₁, i⟩ := names_right same h3 g
        refine goes (kids := [(_, _)]) g₁ h4 ?_ (fun q S s => ?_) fun q => ⟨(i _ _ n n').mpr q.1, ?_⟩
        · simp only [List.forall_mem_cons]; exact ⟨⟨⟨_, h1⟩, _, h2⟩, by simp⟩
        · exact .proj e e' (fun v w hv hw => (i v w hv hw).mp q) (s _ (by simp))
        · simp only [List.forall_mem_cons, same_expr h1 h2]; exact ⟨q.2.2, by simp⟩
      · simp only [c, ↓reduceIte] at h; exact never h fun q => c q.2.1
    | bvar e' | fvar e' | mvar e' | sort e' | const e' | app e' | lam e' | pi e' | let_ e' | small e' | big e' | text e' | mdata e' =>
      rw [read_next e'] at h; exact never h id

/-- What the loop goes by: the pairs that it has looked at by the end, and each row of the one file with itself. -/
def Seen (one : Bool) (A : File I M) (seen : List (Nat × Nat)) (p : Nat × Nat) : Prop := p ∈ seen ∨ (one = true ∧ p.1 = p.2 ∧ ∃ t, IsExpr A p.1 t)

theorem loop_yes (same : one = true → A = B) {fuel : Nat} : ∀ {left seen : List (Nat × Nat)} {m m' : Memo},
    exprsLoop one A B steps fuel left seen m = some (some (some true, m')) → Right A B m → (∀ p ∈ left, HasExpr A B p) →
      ∃ all, (∀ p ∈ seen, p ∈ all) ∧ (∀ p ∈ left, Seen one A all p) ∧ ∀ p ∈ all, p ∈ seen ∨ Local A B (Seen one A all) p := by
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel ih =>
    intro left seen m m' h g there
    match left with
    | [] => exact ⟨seen, fun _ h => h, by simp, fun _ h => .inl h⟩
    | (a, b) :: left =>
      have rest : ∀ p ∈ left, HasExpr A B p := fun p hp => there p (List.mem_cons_of_mem _ hp)
      cases c : (one && a == b) || seen.contains (a, b) with
      | true =>
        simp only [exprsLoop, c, ↓reduceIte] at h
        obtain ⟨all, h1, h2, h3⟩ := ih h g rest
        refine ⟨all, h1, List.forall_mem_cons.mpr ⟨?_, h2⟩, h3⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at c
        exact c.elim (fun c => .inr ⟨c.1, c.2, (there (a, b) (by simp)).1⟩) fun c => .inl (h1 _ c)
      | false =>
        cases round same h c g (there (a, b) (by simp)) with
        | goes g₁ h' hs l _ =>
          obtain ⟨all, h1, h2, h3⟩ := ih h' g₁ fun p hp => (List.mem_append.mp hp).elim (hs p) (rest p)
          refine ⟨all, fun p hp => h1 p (List.mem_cons_of_mem _ hp),
            List.forall_mem_cons.mpr ⟨.inl (h1 _ (by simp)), fun p hp => h2 p (List.mem_append_right _ hp)⟩, fun p hp => ?_⟩
          rcases h3 p hp with h | h
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inr (l _ fun p hp => h2 p (List.mem_append_left _ hp))
            · exact .inl h
          · exact .inr h

theorem loop_no (same : one = true → A = B) {fuel : Nat} : ∀ {left seen : List (Nat × Nat)} {m m' : Memo},
    exprsLoop one A B steps fuel left seen m = some (some (some false, m')) → Right A B m → (∀ p ∈ left, HasExpr A B p) → ¬ ∀ p ∈ left, SameExpr A B p := by
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel ih =>
    intro left seen m m' h g there
    match left with
    | [] => cases h
    | (a, b) :: left =>
      have rest : ∀ p ∈ left, HasExpr A B p := fun p hp => there p (List.mem_cons_of_mem _ hp)
      intro all
      cases c : (one && a == b) || seen.contains (a, b) with
      | true =>
        simp only [exprsLoop, c, ↓reduceIte] at h
        exact ih h g rest fun p hp => all p (List.mem_cons_of_mem _ hp)
      | false =>
        cases round same h c g (there (a, b) (by simp)) with
        | no n => exact n (all _ (by simp))
        | goes g₁ h' hs _ n =>
          refine ih h' g₁ (fun p hp => (List.mem_append.mp hp).elim (hs p) (rest p)) fun p hp => ?_
          exact (List.mem_append.mp hp).elim (n (all _ (by simp)) p) fun hp => all p (List.mem_cons_of_mem _ hp)

/-- **Where it says yes, the two are the same terms,** but for the names and the infos of binders. -/
theorem yes_is_right (same : one = true → A = B) {a b : Nat} {t u : Expr I M} {m m' : Memo} (g : Right A B m) (h : exprs one A B steps a b m = some (some (some true, m')))
    (ht : IsExpr A a t) (hu : IsExpr B b u) : Eqv t u := by
  obtain ⟨all, -, h2, h3⟩ := loop_yes same h g (by simp only [List.forall_mem_cons]; exact ⟨⟨⟨_, ht⟩, _, hu⟩, by simp⟩)
  refine closed_is_right (S := Seen one A all) (fun p hp => ?_) ht (h2 (a, b) (by simp)) hu
  rcases hp with hp | ⟨o, e, v, hv⟩
  · exact (h3 p hp).resolve_left (by simp)
  · cases same o
    exact .same ⟨v, v, hv, e ▸ hv, .refl v⟩

/-- **And where it says no, they aren't.** -/
theorem no_is_right (same : one = true → A = B) {a b : Nat} {t u : Expr I M} {m m' : Memo} (g : Right A B m) (h : exprs one A B steps a b m = some (some (some false, m')))
    (ht : IsExpr A a t) (hu : IsExpr B b u) : ¬ Eqv t u := fun e =>
  loop_no same h g (by simp only [List.forall_mem_cons]; exact ⟨⟨⟨_, ht⟩, _, hu⟩, by simp⟩)
    (by simp only [List.forall_mem_cons]; exact ⟨(same_expr ht hu).mpr e, by simp⟩)

/-- (At the start nobody has found any names the same.) -/
theorem Right.none : Right A B [] := by simp [Right]

end

/-! ## It ends -/

/-- What's so of the rows of every file: what one refers to is there, and what's of its own table comes before it. `many`: more than any table has. -/
structure File.Fits (f : File I M) (many : Nat) : Prop where
  name : ∀ {i r}, f.name i = some r → match r with | .anonymous => True | .str p _ | .num p _ => p < i
  names : ∀ {i r}, f.name i = some r → i < many
  level : ∀ {i r}, f.level i = some r → match r with
    | .zero | .param _ | .mvar _ => True
    | .succ a => a < i
    | .max a b | .imax a b => a < i ∧ b < i
  levels : ∀ {i as}, f.levels i = some as → ∀ a ∈ as, a < many
  expr : ∀ {i r}, f.expr i = some r → match r with
    | .app a b | .lam _ _ a b | .pi _ _ a b => a < i ∧ b < i
    | .let_ _ a b c _ => a < i ∧ b < i ∧ c < i
    | .mdata _ a | .proj _ _ a => a < i
    | .sort l => l < many
    | _ => True

section
variable {one : Bool} {A B : File I M} {many : Nat}

theorem namesLoop_ends (fa : A.Fits many) : ∀ {fuel a b : Nat}, a < fuel → (namesLoop A B fuel a b).isSome
  | fuel + 1, a, b, h => by
    simp only [namesLoop]
    split
    · rfl
    · rename_i e _
      split
      · split
        · exact namesLoop_ends fa (by have := fa.name e; simp only at this; omega)
        · rfl
      · rfl
    · rename_i e _
      split
      · exact namesLoop_ends fa (by have := fa.name e; simp only at this; omega)
      · rfl
      · rfl
    · rfl
    · rfl

theorem names_ends (fa : A.Fits many) {steps : Nat} (h : many < steps) (a b : Nat) (m : Memo) : (names one A B steps a b m).isSome := by
  have : (namesLoop A B steps a b).isSome := by
    rcases Nat.lt_or_ge a many with l | l
    · exact namesLoop_ends fa (by omega)
    · obtain ⟨steps, rfl⟩ : ∃ n, steps = n + 1 := ⟨steps - 1, by omega⟩
      cases e : A.name a with
      | none => simp [namesLoop, e]
      | some => exact absurd (fa.names e) (Nat.not_lt.mpr l)
  simp only [names]
  split
  · rfl
  · split
    · rename_i e; rw [e] at this; cases this
    · rfl
    · rfl

theorem next_ends {x : Ask α} {f : α → Ask β} {m : Memo} (h : (x m).isSome) (n : ∀ a m', x m = some (some (a, m')) → (f a m').isSome) : (x.next f m).isSome := by
  simp only [Ask.next]
  split
  · rename_i e; rw [e] at h; cases h
  · rfl
  · exact n _ _ (by assumption)

/-- (Asked for a row, somebody gets it or nothing.) -/
theorem read_ends {x : Option α} {f : α → Ask β} {m : Memo} (n : ∀ a, x = some a → (f a m).isSome) : ((Ask.read x).next f m).isSome := by
  cases x with
  | none => rfl
  | some a => exact n a rfl

/-- What's left takes no more steps than this: a row's parts come before it, and there are two of them at most, or three. -/
def weight (k : Nat) (left : List (Nat × Nat)) : Nat := (left.map fun p => k ^ (p.1 + 1)).sum

theorem below {k a b : Nat} (h : a < b) (hk : 0 < k) : k ^ (a + 1) ≤ k ^ b := Nat.pow_le_pow_right hk h

theorem levelsLoop_ends (fa : A.Fits many) {steps : Nat} (hs : many < steps) : ∀ {fuel : Nat} {left : List (Nat × Nat)} {m : Memo}, weight 3 left < fuel →
    (levelsLoop one A B steps fuel left m).isSome := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; cases h
  | succ fuel ih =>
    intro left m h
    match left with
    | [] => rfl
    | (a, b) :: left =>
      simp only [weight, List.map_cons, List.sum_cons] at h
      have pos : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by decide)
      have e : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
      simp only [levelsLoop]
      split
      · exact ih (by simp only [weight]; omega)
      · refine read_ends fun x hx => read_ends fun y _ => ?_
        have fx := fa.level hx
        have on {kids : List (Nat × Nat)} (h : weight 3 kids ≤ 2 * 3 ^ a) : (levelsLoop one A B steps fuel (kids ++ left) m).isSome :=
          ih (by simp only [weight, List.map_append, List.sum_append] at h ⊢; omega)
        have named (n k : Nat) : ((names one A B steps n k).next fun same => if same then levelsLoop one A B steps fuel left else .is false) m |>.isSome :=
          next_ends (names_ends fa hs ..) fun s m' _ => by
            cases s with
            | true => exact ih (by simp only [weight]; omega)
            | false => rfl
        split
        · exact ih (by simp only [weight]; omega)
        · refine on (kids := [(_, _)]) ?_
          have := below fx (k := 3) (by decide)
          simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
        · refine on (kids := [(_, _), (_, _)]) ?_
          have := below fx.1 (k := 3) (by decide); have := below fx.2 (k := 3) (by decide)
          simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
        · refine on (kids := [(_, _), (_, _)]) ?_
          have := below fx.1 (k := 3) (by decide); have := below fx.2 (k := 3) (by decide)
          simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
        · exact named ..
        · exact named ..
        · rfl

theorem level_ends (fa : A.Fits many) {steps : Nat} (hs : many < steps) (hw : 3 ^ (many + 1) < steps) {a : Nat} (h : a < many) (b : Nat) (m : Memo) :
    (levelsLoop one A B steps steps [(a, b)] m).isSome := by
  refine levelsLoop_ends fa hs ?_
  have := Nat.pow_le_pow_right (n := 3) (by decide) (show a + 1 ≤ many + 1 by omega)
  simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

theorem levelsEach_ends (fa : A.Fits many) {steps : Nat} (hs : many < steps) (hw : 3 ^ (many + 1) < steps) : ∀ {l : List (Nat × Nat)} {m : Memo}, (∀ p ∈ l, p.1 < many) →
    (levelsEach one A B steps l m).isSome
  | [], _, _ => rfl
  | (a, b) :: l, m, h => next_ends (level_ends fa hs hw (h (a, b) (by simp)) b m) fun s m' _ => by
      cases s with
      | true => exact levelsEach_ends fa hs hw fun p hp => h p (List.mem_cons_of_mem _ hp)
      | false => rfl

theorem levelLists_ends (fa : A.Fits many) {steps : Nat} (hs : many < steps) (hw : 3 ^ (many + 1) < steps) (a b : Nat) (m : Memo) : (levelLists one A B steps a b m).isSome := by
  simp only [levelLists]
  split
  · rfl
  · refine read_ends fun as ha => read_ends fun bs _ => ?_
    split
    · exact levelsEach_ends fa hs hw fun p hp => fa.levels ha _ (List.of_mem_zip hp).1
    · rfl

theorem exprsLoop_ends (fa : A.Fits many) {steps : Nat} (hs : many < steps) (hw : 3 ^ (many + 1) < steps) : ∀ {fuel : Nat} {left seen : List (Nat × Nat)} {m : Memo},
    weight 4 left < fuel → (exprsLoop one A B steps fuel left seen m).isSome := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ fuel ih =>
    intro left seen m h
    match left with
    | [] => rfl
    | (a, b) :: left =>
      simp only [weight, List.map_cons, List.sum_cons] at h
      have pos : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by decide)
      have e : 4 ^ (a + 1) = 4 * 4 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
      have on {kids : List (Nat × Nat)} (q : Bool) (m : Memo) (h : weight 4 kids ≤ 3 * 4 ^ a) :
          ((if q = true then exprsLoop one A B steps fuel (kids ++ left) ((a, b) :: seen) else .is (some false)) m).isSome := by
        cases q with
        | true => exact ih (by simp only [weight, List.map_append, List.sum_append] at h ⊢; omega)
        | false => rfl
      have here (q : Bool) (m : Memo) : ((if q = true then exprsLoop one A B steps fuel left ((a, b) :: seen) else .is (some false)) m).isSome :=
        on (kids := []) q m (by simp [weight])
      have two {x y u v : Nat} (q : Bool) (m : Memo) (h : x < a ∧ y < a) :
          ((if q = true then exprsLoop one A B steps fuel ((x, u) :: (y, v) :: left) ((a, b) :: seen) else .is (some false)) m).isSome := by
        refine on (kids := [(x, u), (y, v)]) q m ?_
        have := below h.1 (k := 4) (by decide); have := below h.2 (k := 4) (by decide)
        simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
      simp only [exprsLoop]
      split
      · exact ih (by simp only [weight]; omega)
      · refine read_ends fun x hx => read_ends fun y _ => ?_
        have fx := fa.expr hx
        split
        · exact here ..
        · exact next_ends (names_ends fa hs ..) fun _ _ _ => here ..
        · exact next_ends (names_ends fa hs ..) fun _ _ _ => here ..
        · exact next_ends (level_ends fa hs hw fx ..) fun _ _ _ => here ..
        · refine next_ends (names_ends fa hs ..) fun s _ _ => ?_
          cases s with
          | true => exact next_ends (levelLists_ends fa hs hw ..) fun _ _ _ => here ..
          | false => rfl
        · exact two true m ⟨fx.2, fx.1⟩
        · exact two true m fx
        · exact two true m fx
        · refine on (kids := [(_, _), (_, _), (_, _)]) _ m ?_
          have := below fx.1 (k := 4) (by decide); have := below fx.2.1 (k := 4) (by decide); have := below fx.2.2 (k := 4) (by decide)
          simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
        · exact here ..
        · exact read_ends fun _ _ => read_ends fun _ _ => here ..
        · rfl
        · exact read_ends fun _ _ => read_ends fun _ _ => here ..
        · split
          · refine next_ends (names_ends fa hs ..) fun s m' _ => on (kids := [(_, _)]) s m' ?_
            have := below fx (k := 4) (by decide)
            simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
          · rfl
        · rfl
        · rfl

/-- **It comes to an end,** for any two rows of any two files: with so many steps, or more, it has an answer. -/
theorem it_ends (fa : A.Fits many) (a b : Nat) : ∃ n, ∀ steps ≥ n, ∀ m, (exprs one A B steps a b m).isSome := by
  refine ⟨many + 3 ^ (many + 1) + 4 ^ (a + 1) + 1, fun steps h m => ?_⟩
  have := Nat.one_le_pow (many + 1) 3 (by decide); have := Nat.one_le_pow (a + 1) 4 (by decide)
  exact exprsLoop_ends fa (by omega) (by omega) (by simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)

end

end SameByRows

#print axioms SameByRows.yes_is_right
#print axioms SameByRows.no_is_right
#print axioms SameByRows.it_ends
#print axioms SameByRows.outline_same
#print axioms SameByRows.levelsLoop_right
#print axioms SameByRows.names_right
#print axioms SameByRows.type_is_right
#print axioms SameByRows.constant_says
