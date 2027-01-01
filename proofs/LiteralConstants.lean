/-!
# A constant that a tactic of an import evaluates is read off its code, where that only builds it from literals (spec 015 FR129, spec 044 FR62)

`aesop (config := {…})` has the file's options compiled and evaluated (`Lean.Meta.evalExpr'`): code of the file's own, so that `slean check` had to take such a file out of the process that it shares with others. Most options are literals.
Then nothing runs: what the code builds is read off it, and the tactic gets that.

**What is to be shown:**

* `read_off_is_what_runs`: what's read off the code is what a run of it gives, all the way down, wherever each puts its objects; and `made_reads`: so is what's made of that for the caller. The caller can't tell the one from the other;
* `fits_has_its_type`: what's given is of the type for which the caller takes it, with all that's in it. The kernel has checked that the constant has this type, but not what the compiler made of it: by an axiom, a `sorry`, an unsafe cast or
  a `@[csimp]` a number can stand where the type has a text (`bug_the_kernel_s_word_alone`), and an import's code that takes it for one reads, or writes, wherever that number says. So such a value isn't given here, and the file runs in a
  process of its own, as it did.

So what goes by an import's code after that is what it's made for: a value that any file could give it, as far as it can tell. That's all that `CheckedBesideOthers.lean` asks of what runs in the shared process.

**Taken as given:**

* That an import's code names the type for which it takes the value, and names it rightly. `evalExpr α (inferType e) e` in an import would have the file say it. Two of one name can't be, but where the file begins with `module`: such a file is left
  out (`LeanEnv::literal`).
* That the layouts recorded with an import are those by which its code goes: `compileInductives` makes them, and the import's code was compiled with them. Constructors or cases that have other code (`@[implemented_by]`, which a computed field
  has too, `@[extern]`, `@[csimp]`) are asked for, and refused.
* That the values of a type are what its constructors make, for those that are given: none with a proof or a type among its fields, none of the runtime's own types but the numbers and texts here.
* That nobody but this constant's code writes into its objects before it's given: the interpreter's constants are shared by whoever reads them.
* That a boxed scalar of 8 bytes is a constructor's object without fields whose bytes are that number's (`lean_box_uint64`): `ctor` and `sset`, one behind the other, in both.
* The panics, the profile and the heartbeats: `Grounds` takes none of what can panic; with the profiler on nothing is read off; each constructor's object costs one heartbeat, as in the interpreter.

| here | in the code | as read |
|---|---|---|
| `Step`: the constants of the file's own, by their names, and what `const` gives | `ports/slean-ir-capi/src/literal.rs` `OwnConstants::constant` | `26d32171` |
| `Steps`, with whose objects it writes into (`may`) | `engines/slean-ir/src/ground.rs` `Grounds::build` | `79d0ca58` |
| the same: `num`, `raw`, `text`, `ctor`, `box`, `const` | `engines/slean-ir/src/ground.rs` `Grounds::expr` | `fc9b2204` |
| the same: `sset` | `engines/slean-ir/src/ground.rs` `Grounds::set` | `1f9b52fe` |
| the same: a constant's constants before itself | `engines/slean-ir/src/ground.rs` `Grounds::of` | `21021472` |
| `made_reads` | `ports/slean-ir-capi/src/literal.rs` `made` | `0462b8fb` |
| `fits_has_its_type`: who asks, and for which file | `ports/slean-ir-capi/src/literal.rs` `LeanEnv::literal` | `f2851bd4` |
| `Asks` | `ports/slean-ir-capi/src/literal.rs` `Fits::all` | `94ceef47` |
| `One` | `ports/slean-ir-capi/src/literal.rs` `Fits::one` | `1f05f8a3` |
| `isScalar` | `ports/slean-ir-capi/src/literal.rs` `Fits::scalar` | `2a2ae43b` |
| `Is`: what the values of a type are | `ports/slean-ir-capi/src/literal.rs` `Fits::is` | `6b6191cb` |
| the same: a constructor's fields, each with its place | `ports/slean-ir-capi/src/literal.rs` `Fits::fields` | `ddada5b5` |
| the same: their types | `ports/slean-ir-capi/src/literal.rs` `Fits::field_types` | `c6f58657` |
| that the caller says the type | `ports/slean-lean/src/meta/eval.rs` `eval_expr_core` | `8fa60303` |
| that it's the value of `evalConst` then, and else the interpreter's | `ports/slean-lean/src/env/environment.rs` `eval_const_as` | `23af88f4` |
-/

namespace LiteralConstants

/-! ## Objects, and what somebody reads who has one -/

/-- What a variable or a field of an object holds: a number by itself, or an object by its address. -/
inductive Word where
  | num (n : Nat)
  | at (a : Nat)

/-- A constructor's object has words, and bytes behind them. -/
inductive Object where
  | ctor (tag : Nat) (fields : List Word) (bytes : List Nat)
  | text (s : String)

abbrev Heap := Nat → Option Object

/-- A value with all that's in it, and without addresses: all that a program can tell of it. -/
inductive Tree where
  | num (n : Nat)
  | ctor (tag : Nat) (parts : List Tree) (bytes : List Nat)
  | text (s : String)

/-- Whoever goes through the words finds these values. -/
inductive Reads (h : Heap) : List Word → List Tree → Prop where
  | nil : Reads h [] []
  | num {n ws ts} : Reads h ws ts → Reads h (.num n :: ws) (.num n :: ts)
  | text {a s ws ts} : h a = some (.text s) → Reads h ws ts → Reads h (.at a :: ws) (.text s :: ts)
  | ctor {a tag fields bytes parts ws ts} : h a = some (.ctor tag fields bytes) → Reads h fields parts → Reads h ws ts →
      Reads h (.at a :: ws) (.ctor tag parts bytes :: ts)

theorem Reads.one_way {h : Heap} {ws : List Word} {ts us : List Tree} (r : Reads h ws ts) : Reads h ws us → ts = us := by
  induction r generalizing us with
  | nil => intro q; cases q; rfl
  | num _ ih => intro q; cases q with | num q => rw [ih q]
  | text e _ ih => intro q; cases q with
    | text e' q => rw [e] at e'; injection e' with e'; injection e' with e'; rw [e', ih q]
    | ctor e' _ _ => rw [e] at e'; injection e' with e'; injection e'
  | ctor e _ _ ih1 ih2 => intro q; cases q with
    | text e' _ => rw [e] at e'; injection e' with e'; injection e'
    | ctor e' q1 q2 =>
      rw [e] at e'; injection e' with e'; injection e' with e1 e2 e3
      subst e1 e2 e3; rw [ih1 q1, ih2 q2]

/-- What was there before stays as it is. -/
theorem Reads.later {h g : Heap} (le : ∀ a o, h a = some o → g a = some o) {ws ts} (r : Reads h ws ts) : Reads g ws ts := by
  induction r with
  | nil => exact .nil
  | num _ ih => exact .num ih
  | text e _ ih => exact .text (le _ _ e) ih
  | ctor e _ _ ih1 ih2 => exact .ctor (le _ _ e) ih1 ih2

/-! ## The code of such a constant -/

inductive Held where
  | word (w : Word)
  /-- A scalar, by its bits. -/
  | raw (n : Nat)

structure State where
  heap : Heap
  vars : Nat → Option Held

def upd {α : Type} (f : Nat → Option α) (x : Nat) (v : α) : Nat → Option α := fun y => if y = x then some v else f y

inductive Instr where
  /-- A small number, or a constructor without fields. -/
  | num (x n : Nat)
  | raw (x n : Nat)
  | text (x : Nat) (s : String)
  | ctor (x tag : Nat) (ys : List Nat) (bytes : Nat)
  /-- Of a scalar of at most 4 bytes. -/
  | box (x y : Nat)
  /-- The value of another constant. -/
  | const (x k : Nat)
  /-- Bytes of the object that `x` is, from the place `i` on. -/
  | sset (x i y : Nat)

def words (vars : Nat → Option Held) : List Nat → Option (List Word)
  | [] => some []
  | y :: ys => match vars y, words vars ys with
    | some (.word w), some ws => some (w :: ws)
    | _, _ => none

/-- What an instruction does. A new object may get any address that's free: which one is the allocator's, or for `Grounds` the next number. `write`: how bytes are written; `c`: the constants' values; `may`: into which objects somebody
writes. -/
inductive Step (write : List Nat → Nat → Nat → List Nat) (c : Nat → Option Word) (may : Nat → Prop) : State → Instr → State → Prop where
  | num {s x n} : Step write c may s (.num x n) ⟨s.heap, upd s.vars x (.word (.num n))⟩
  | raw {s x n} : Step write c may s (.raw x n) ⟨s.heap, upd s.vars x (.raw n)⟩
  | text {s x t a} : s.heap a = none → Step write c may s (.text x t) ⟨upd s.heap a (.text t), upd s.vars x (.word (.at a))⟩
  | ctor {s x tag ys n a ws} : s.heap a = none → words s.vars ys = some ws →
      Step write c may s (.ctor x tag ys n) ⟨upd s.heap a (.ctor tag ws (List.replicate n 0)), upd s.vars x (.word (.at a))⟩
  | box {s x y n} : s.vars y = some (.raw n) → Step write c may s (.box x y) ⟨s.heap, upd s.vars x (.word (.num n))⟩
  | const {s x k w} : c k = some w → Step write c may s (.const x k) ⟨s.heap, upd s.vars x (.word w)⟩
  | sset {s x i y n} (a tag ws bs) : s.vars x = some (.word (.at a)) → s.heap a = some (.ctor tag ws bs) → s.vars y = some (.raw n) → may a →
      Step write c may s (.sset x i y) ⟨upd s.heap a (.ctor tag ws (write bs i n)), s.vars⟩

inductive Steps (write : List Nat → Nat → Nat → List Nat) (c : Nat → Option Word) (may : Nat → Prop) : State → List Instr → State → Prop where
  | nil {s} : Steps write c may s [] s
  | cons {s i r is t} : Step write c may s i r → Steps write c may r is t → Steps write c may s (i :: is) t

theorem words_cons {vars : Nat → Option Held} {y ys ws} (e : words vars (y :: ys) = some ws) :
    ∃ w vs, vars y = some (.word w) ∧ words vars ys = some vs ∧ ws = w :: vs := by
  simp only [words] at e
  split at e
  · next w vs q1 q2 => cases e; exact ⟨w, vs, q1, q2, rfl⟩
  · cases e

/-! ## Two that go through it have the same value -/

section Same
variable {write : List Nat → Nat → Nat → List Nat} {h h' : Heap}

/-- A word of one and a word of the other: the same number, the value of the same constant, or two objects that `R` says this code made in one place. -/
inductive Alike (h h' : Heap) (R : Nat → Nat → Prop) : Word → Word → Prop where
  | num (n : Nat) : Alike h h' R (.num n) (.num n)
  | given {w w' t} : Reads h [w] [t] → Reads h' [w'] [t] → Alike h h' R w w'
  | own {a a'} : R a a' → Alike h h' R (.at a) (.at a')

inductive All2 {α β : Type} (r : α → β → Prop) : List α → List β → Prop where
  | nil : All2 r [] []
  | cons {a b as bs} : r a b → All2 r as bs → All2 r (a :: as) (b :: bs)

theorem All2.mono {α β : Type} {r q : α → β → Prop} (le : ∀ a b, r a b → q a b) {as bs} (h : All2 r as bs) : All2 q as bs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (le _ _ h) ih

theorem Alike.mono {R Q : Nat → Nat → Prop} (le : ∀ a b, R a b → Q a b) {w w'} : Alike h h' R w w' → Alike h h' Q w w'
  | .num n => .num n
  | .given r r' => .given r r'
  | .own r => .own (le _ _ r)

inductive AlikeO (h h' : Heap) (R : Nat → Nat → Prop) : Object → Object → Prop where
  | ctor {tag ws ws' bs} : All2 (Alike h h' R) ws ws' → AlikeO h h' R (.ctor tag ws bs) (.ctor tag ws' bs)
  | text (s : String) : AlikeO h h' R (.text s) (.text s)

theorem AlikeO.mono {R Q : Nat → Nat → Prop} (le : ∀ a b, R a b → Q a b) {o o'} : AlikeO h h' R o o' → AlikeO h h' Q o o'
  | .ctor r => .ctor (r.mono fun _ _ => Alike.mono le)
  | .text s => .text s

inductive AlikeH (h h' : Heap) (R : Nat → Nat → Prop) : Held → Held → Prop where
  | word {w w'} : Alike h h' R w w' → AlikeH h h' R (.word w) (.word w')
  | raw (n : Nat) : AlikeH h h' R (.raw n) (.raw n)

/-- As far as both have come. -/
structure Both (h h' : Heap) (R : Nat → Nat → Prop) (s s' : State) : Prop where
  stays : ∀ a o, h a = some o → s.heap a = some o
  stays' : ∀ a o, h' a = some o → s'.heap a = some o
  own : ∀ a a', R a a' → h a = none ∧ h' a' = none ∧ ∃ o o', s.heap a = some o ∧ s'.heap a' = some o' ∧ AlikeO h h' R o o'
  left : ∀ a b c, R a b → R a c → b = c
  right : ∀ a b c, R a c → R b c → a = b
  vars : ∀ x v, s.vars x = some v → ∃ v', s'.vars x = some v' ∧ AlikeH h h' R v v'

theorem Both.var {R s s'} (b : Both h h' R s s') {x v v'} (e : AlikeH h h' R v v') : Both h h' R ⟨s.heap, upd s.vars x v⟩ ⟨s'.heap, upd s'.vars x v'⟩ :=
  ⟨b.stays, b.stays', b.own, b.left, b.right, fun y u q => by
    by_cases e' : y = x
    · subst e'
      simp [upd] at q ⊢
      subst q; exact e
    · simpa [upd, e'] using b.vars y u (by simpa [upd, e'] using q)⟩

/-- Each makes a new object, of the same kind. -/
theorem Both.new {R s s'} (b : Both h h' R s s') {x a a' o o'} (f : s.heap a = none) (f' : s'.heap a' = none) (e : AlikeO h h' R o o') :
    ∃ Q, Both h h' Q ⟨upd s.heap a o, upd s.vars x (.word (.at a))⟩ ⟨upd s'.heap a' o', upd s'.vars x (.word (.at a'))⟩ := by
  let Q := fun c d => R c d ∨ (c = a ∧ d = a')
  have le : ∀ c d, R c d → Q c d := fun _ _ => .inl
  have na : ∀ d, ¬R a d := fun d r => by obtain ⟨_, _, _, _, e, _⟩ := b.own _ _ r; rw [f] at e; cases e
  have na' : ∀ c, ¬R c a' := fun c r => by obtain ⟨_, _, _, _, _, e, _⟩ := b.own _ _ r; rw [f'] at e; cases e
  have free : h a = none := by cases q : h a with | none => rfl | some o => rw [b.stays _ _ q] at f; cases f
  have free' : h' a' = none := by cases q : h' a' with | none => rfl | some o => rw [b.stays' _ _ q] at f'; cases f'
  have b1 : Both h h' Q ⟨upd s.heap a o, s.vars⟩ ⟨upd s'.heap a' o', s'.vars⟩ := {
    stays := fun c u q => by
      have : c ≠ a := fun e => by rw [e, free] at q; cases q
      simpa [upd, this] using b.stays c u q
    stays' := fun c u q => by
      have : c ≠ a' := fun e => by rw [e, free'] at q; cases q
      simpa [upd, this] using b.stays' c u q
    own := fun c d r => by
      rcases r with r | ⟨rfl, rfl⟩
      · obtain ⟨p, p', u, u', q, q', l⟩ := b.own c d r
        have n1 : c ≠ a := fun e => na d (e ▸ r)
        have n2 : d ≠ a' := fun e => na' c (e ▸ r)
        exact ⟨p, p', u, u', by simpa [upd, n1] using q, by simpa [upd, n2] using q', l.mono le⟩
      · exact ⟨free, free', o, o', by simp [upd], by simp [upd], e.mono le⟩
    left := fun c d e r q => by
      rcases r with r | ⟨rfl, rfl⟩ <;> rcases q with q | ⟨q1, q2⟩
      · exact b.left _ _ _ r q
      · exact absurd (q1 ▸ r) (na _)
      · exact absurd q (na _)
      · exact q2.symm
    right := fun c d e r q => by
      rcases r with r | ⟨rfl, rfl⟩ <;> rcases q with q | ⟨q1, q2⟩
      · exact b.right _ _ _ r q
      · exact absurd (q2 ▸ r) (na' _)
      · exact absurd q (na' _)
      · exact q1.symm
    vars := fun x v q => by
      obtain ⟨v', q', l⟩ := b.vars x v q
      exact ⟨v', q', match l with | .word l => .word (l.mono le) | .raw n => .raw n⟩ }
  exact ⟨Q, b1.var (.word (.own (.inr ⟨rfl, rfl⟩)))⟩

theorem Both.words {R s s'} (b : Both h h' R s s') : ∀ {ys ws ws'}, words s.vars ys = some ws → words s'.vars ys = some ws' → All2 (Alike h h' R) ws ws'
  | [], _, _, e, e' => by cases e; cases e'; exact .nil
  | y :: ys, ws, ws', e, e' => by
    obtain ⟨w, vs, q1, q2, rfl⟩ := words_cons e
    obtain ⟨w', vs', q1', q2', rfl⟩ := words_cons e'
    obtain ⟨v, q, l⟩ := b.vars _ _ q1
    rw [q1'] at q; cases q
    cases l with | word l => exact .cons l (b.words q2 q2')

/-- One step of both. The first, `Grounds`, writes only into objects that this code made (`Grounds::set`, `own`). -/
theorem Both.step {c c' : Nat → Option Word} {R s s' i r r'}
    (consts : ∀ k w w', c k = some w → c' k = some w' → ∃ t, Reads h [w] [t] ∧ Reads h' [w'] [t]) (b : Both h h' R s s')
    (p : Step write c (fun a => h a = none) s i r) (p' : Step write c' (fun _ => True) s' i r') : ∃ Q, Both h h' Q r r' := by
  cases p with
  | num => cases p' with | num => exact ⟨R, b.var (.word (.num _))⟩
  | raw => cases p' with | raw => exact ⟨R, b.var (.raw _)⟩
  | text f => cases p' with | text f' => exact b.new f f' (.text _)
  | ctor f e => cases p' with | ctor f' e' => exact b.new f f' (.ctor (b.words e e'))
  | box e => cases p' with
    | box e' =>
      obtain ⟨v, q, l⟩ := b.vars _ _ e
      rw [e'] at q; cases q; cases l
      exact ⟨R, b.var (.word (.num _))⟩
  | const e => cases p' with
    | const e' => obtain ⟨t, r, r'⟩ := consts _ _ _ e e'; exact ⟨R, b.var (.word (.given r r'))⟩
  | sset a tag ws bs e1 e2 e3 m => cases p' with
    | sset a' tag' ws' bs' e1' e2' e3' _ =>
      obtain ⟨v, q, l⟩ := b.vars _ _ e1
      rw [e1'] at q; cases q
      obtain ⟨v, q, l3⟩ := b.vars _ _ e3
      rw [e3'] at q; cases q; cases l3
      cases l with | word l => cases l with
        | given r _ => cases r with
          | text q _ => rw [m] at q; cases q
          | ctor q _ _ => rw [m] at q; cases q
        | own r =>
          obtain ⟨f, f', o, o', q, q', l⟩ := b.own _ _ r
          rw [e2] at q; cases q
          rw [e2'] at q'; cases q'
          cases l with | ctor l =>
          refine ⟨R, fun c u q => ?_, fun c u q => ?_, fun c d k => ?_, b.left, b.right, b.vars⟩
          · have : c ≠ a := fun e => by rw [e, f] at q; cases q
            simpa [upd, this] using b.stays c u q
          · have : c ≠ a' := fun e => by rw [e, f'] at q; cases q
            simpa [upd, this] using b.stays' c u q
          · by_cases hc : c = a
            · subst hc
              have := b.left _ _ _ k r
              subst this
              exact ⟨f, f', _, _, ite_eq_left rfl, ite_eq_left rfl, .ctor l⟩
            · have hd : d ≠ a' := fun e => hc (b.right _ _ _ (e ▸ k) r)
              simpa [upd, hc, hd] using b.own c d k

/-- Whoever reads words that are alike finds the same. -/
theorem Both.reads {R s s'} (b : Both h h' R s s') {ws ts} (r : Reads s.heap ws ts) : ∀ {ws'}, All2 (Alike h h' R) ws ws' → Reads s'.heap ws' ts := by
  -- a constant's value lies in both as it did
  have given : ∀ {w w' t u}, Reads h [w] [t] → Reads h' [w'] [t] → Reads s.heap [w] [u] → ∀ {vs us}, Reads s'.heap vs us → Reads s'.heap (w' :: vs) (u :: us) := by
    intro w w' t u r r' q vs us more
    have := (r.later b.stays).one_way q
    injection this with this; subst this
    cases r'.later b.stays' with
    | num _ => exact .num more
    | text e _ => exact .text e more
    | ctor e p _ => exact .ctor e p more
  induction r with
  | nil => intro _ l; cases l; exact .nil
  | num _ ih => intro _ l; cases l with
    | cons l ls => cases l with
      | num => exact .num (ih ls)
      | given r r' => exact given r r' (.num .nil) (ih ls)
  | text e _ ih => intro _ l; cases l with
    | cons l ls => cases l with
      | given r r' => exact given r r' (.text e .nil) (ih ls)
      | own k =>
        obtain ⟨_, _, _, _, q, q', l⟩ := b.own _ _ k
        rw [e] at q; cases q; cases l
        exact .text q' (ih ls)
  | ctor e p _ ih1 ih2 => intro _ l; cases l with
    | cons l ls => cases l with
      | given r r' => exact given r r' (.ctor e p .nil) (ih2 ls)
      | own k =>
        obtain ⟨_, _, _, _, q, q', l⟩ := b.own _ _ k
        rw [e] at q; cases q
        cases l with | ctor l => exact .ctor q' (ih1 l) (ih2 ls)

/-- **What's read off the code is what the interpreter gives,** wherever that puts its objects: where the constants that the code reads are the same for both, so is every variable at its end. -/
theorem read_off_is_what_runs {c c' : Nat → Option Word} (consts : ∀ k w w', c k = some w → c' k = some w' → ∃ t, Reads h [w] [t] ∧ Reads h' [w'] [t])
    {is : List Instr} {r r' : State} (p : Steps write c (fun a => h a = none) ⟨h, fun _ => none⟩ is r)
    (p' : Steps write c' (fun _ => True) ⟨h', fun _ => none⟩ is r') {x : Nat} {w : Word} {t : Tree} (e : r.vars x = some (.word w)) (q : Reads r.heap [w] [t]) :
    ∃ w', r'.vars x = some (.word w') ∧ Reads r'.heap [w'] [t] := by
  have all : ∀ {s s' R}, Both h h' R s s' → Steps write c (fun a => h a = none) s is r → Steps write c' (fun _ => True) s' is r' → ∃ Q, Both h h' Q r r' := by
    clear p p'
    intro s s' R b p p'
    induction p generalizing s' R with
    | nil => cases p'; exact ⟨R, b⟩
    | cons p _ ih => cases p' with
      | cons p' ps' => obtain ⟨Q, b⟩ := b.step consts p p'; exact ih e q b ps'
  obtain ⟨Q, b⟩ := all (R := fun _ _ => False) ⟨fun _ _ => id, fun _ _ => id, fun _ _ => False.elim, fun _ _ _ => False.elim, fun _ _ _ => False.elim, fun _ _ e => by cases e⟩ p p'
  obtain ⟨v', e', l⟩ := b.vars _ _ e
  cases l with | word l => exact ⟨_, e', b.reads q (.cons l .nil)⟩

end Same

def moved (to : Nat → Nat) : Word → Word
  | .num n => .num n
  | .at a => .at (to a)

/-- `made`: objects that are made anew, each of what its fields have become, are read as those that they were made of. -/
theorem made_reads {h g : Heap} {to : Nat → Nat} (ctor : ∀ a tag ws bs, h a = some (.ctor tag ws bs) → g (to a) = some (.ctor tag (ws.map (moved to)) bs))
    (text : ∀ a s, h a = some (.text s) → g (to a) = some (.text s)) {ws ts} (r : Reads h ws ts) : Reads g (ws.map (moved to)) ts := by
  induction r with
  | nil => exact .nil
  | num _ ih => exact .num ih
  | text e _ ih => exact .text (text _ _ e) ih
  | ctor e _ _ ih1 ih2 => exact .ctor (ctor _ _ _ _ e) ih1 ih2

/-! ## What has a type -/

section Types
variable {Ty : Type}

inductive Place where
  /-- The next of the object fields. -/
  | word
  | bytes (size at_ : Nat)

/-- What `Fits::is` says of a type: `made` with what each of its constructors has, its fields' types and places and how many bytes, or nothing where the code asks no more. -/
inductive Is (Ty : Type) where
  | number
  | text
  /-- Numbers of so many bytes. -/
  | scalar (size : Nat)
  | made (ctors : List (Option (List (Ty × Place) × Nat)))
  | other

variable (is : Ty → Is Ty)

/-- `Fits::scalar`: whether a number of so many bytes is one of the type. -/
def isScalar (t : Ty) (size n : Nat) : Prop :=
  match is t with
  | .scalar s => s = size
  | .made ctors => ∃ m, ctors[n]? = some (some ([], m))
  | _ => False

/-- The number that lies in these bytes, the lowest first. -/
def le : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * le bs

/-- **What a value of a type is, all the way down:** a number, a text, or what one of the constructors of its type makes of values of its fields' types, each of them where the layout has it. `Vals` is the same of an object's fields, those
that `Decl`ared ones have words for. -/
inductive Vals : List Tree → List Ty → Prop where
  | nil : Vals [] []
  | number {n t ts us} : is t = .number → Vals ts us → Vals (.num n :: ts) (t :: us)
  | text {s t ts us} : is t = .text → Vals ts us → Vals (.text s :: ts) (t :: us)
  | scalar {n size t ts us} : is t = .scalar size → size ≤ 4 → n < 256 ^ size → Vals ts us → Vals (.num n :: ts) (t :: us)
  | alone {n ctors m t ts us} : is t = .made ctors → ctors[n]? = some (some ([], m)) → m = 0 → Vals ts us → Vals (.num n :: ts) (t :: us)
  | made {tag parts bytes ctors fields t ts us} : is t = .made ctors → ctors[tag]? = some (some (fields, bytes.length)) → (parts ≠ [] ∨ bytes ≠ []) →
      Vals parts (fields.filterMap fun f => if f.2 matches .word then some f.1 else none) →
      (∀ f ∈ fields, ∀ size at_, f.2 = .bytes size at_ → at_ + size ≤ bytes.length ∧ isScalar is f.1 size (le ((bytes.drop at_).take size))) →
      Vals ts us → Vals (.ctor tag parts bytes :: ts) (t :: us)

/-- `Fits::one`: a word for one of a type, and what's left to ask. -/
inductive One (h : Heap) : Word → Ty → List (Word × Ty) → Prop where
  | number {n t} : is t = .number → One h (.num n) t []
  | text {a s t} : h a = some (.text s) → is t = .text → One h (.at a) t []
  | scalar {n size t} : is t = .scalar size → size ≤ 4 → n < 256 ^ size → One h (.num n) t []
  | alone {n ctors m t} : is t = .made ctors → ctors[n]? = some (some ([], m)) → m = 0 → One h (.num n) t []
  | made {a tag ws bytes ctors fields t} : h a = some (.ctor tag ws bytes) → is t = .made ctors → ctors[tag]? = some (some (fields, bytes.length)) → (ws ≠ [] ∨ bytes ≠ []) →
      ws.length = (fields.filterMap fun f => if f.2 matches .word then some f.1 else none).length →
      (∀ f ∈ fields, ∀ size at_, f.2 = .bytes size at_ → at_ + size ≤ bytes.length ∧ isScalar is f.1 size (le ((bytes.drop at_).take size))) →
      One h (.at a) t (ws.zip (fields.filterMap fun f => if f.2 matches .word then some f.1 else none))

/-- `Fits::all`: the list of what's still to be asked, and an object that was asked for a type already isn't asked again. -/
inductive Asks (h : Heap) : List (Word × Ty) → List (Nat × Ty) → Prop where
  | done {met} : Asks h [] met
  | again {a t todo met} : (a, t) ∈ met → Asks h todo met → Asks h ((.at a, t) :: todo) met
  | num {n t more todo met} : One is h (.num n) t more → Asks h (more ++ todo) met → Asks h ((.num n, t) :: todo) met
  | object {a t more todo met} : One is h (.at a) t more → Asks h (more ++ todo) ((a, t) :: met) → Asks h ((.at a, t) :: todo) met

/-- What was asked for: each has its form, and what's in it was asked for as well. -/
def Closed (h : Heap) (P : Word → Ty → Prop) : Prop := ∀ w t, P w t → ∃ more, One is h w t more ∧ ∀ p ∈ more, P p.1 p.2

variable {is}

/-- However it goes, and in whichever order, there's a set of answers in the end that needs no more, with all that was to be asked. -/
theorem Asks.closed {h : Heap} {todo met} (r : Asks is h todo met) : ∀ {M : Word → Ty → Prop}, (∀ a t, (a, t) ∈ met → M (.at a) t) →
    (∀ w t, M w t → ∃ more, One is h w t more ∧ ∀ p ∈ more, M p.1 p.2 ∨ p ∈ todo) → ∃ P : Word → Ty → Prop, Closed is h P ∧ (∀ w t, M w t → P w t) ∧ ∀ p ∈ todo, P p.1 p.2 := by
  induction r with
  | done => intro M _ c; exact ⟨M, fun w t m => by obtain ⟨more, o, q⟩ := c w t m; exact ⟨more, o, fun p k => (q p k).resolve_right (by simp)⟩, fun _ _ => id, by simp⟩
  | @again a t todo met i _ ih =>
    intro M m c
    obtain ⟨P, p1, p2, p3⟩ := ih (M := M) m fun w u k => by
      obtain ⟨more, o, q⟩ := c w u k
      refine ⟨more, o, fun p j => ?_⟩
      rcases q p j with q | q
      · exact .inl q
      · rcases List.mem_cons.mp q with rfl | q
        · exact .inl (m _ _ i)
        · exact .inr q
    exact ⟨P, p1, p2, fun p k => by rcases List.mem_cons.mp k with rfl | k; exact p2 _ _ (m _ _ i); exact p3 p k⟩
  | @num n t more todo met o _ ih =>
    intro M m c
    obtain ⟨P, p1, p2, p3⟩ := ih (M := fun w u => M w u ∨ (w = .num n ∧ u = t)) (fun a u k => .inl (m a u k)) fun w u k => by
      rcases k with k | ⟨rfl, rfl⟩
      · obtain ⟨more', o', q⟩ := c w u k
        refine ⟨more', o', fun p j => ?_⟩
        rcases q p j with q | q
        · exact .inl (.inl q)
        · rcases List.mem_cons.mp q with rfl | q
          · exact .inl (.inr ⟨rfl, rfl⟩)
          · exact .inr (List.mem_append_right _ q)
      · exact ⟨more, o, fun p j => .inr (List.mem_append_left _ j)⟩
    exact ⟨P, p1, fun w u k => p2 w u (.inl k), fun p k => by rcases List.mem_cons.mp k with rfl | k; exact p2 _ _ (.inr ⟨rfl, rfl⟩); exact p3 p (List.mem_append_right _ k)⟩
  | @object a t more todo met o _ ih =>
    intro M m c
    obtain ⟨P, p1, p2, p3⟩ := ih (M := fun w u => M w u ∨ (w = .at a ∧ u = t))
      (fun b u k => by rcases List.mem_cons.mp k with k | k; cases k; exact .inr ⟨rfl, rfl⟩; exact .inl (m b u k)) fun w u k => by
      rcases k with k | ⟨rfl, rfl⟩
      · obtain ⟨more', o', q⟩ := c w u k
        refine ⟨more', o', fun p j => ?_⟩
        rcases q p j with q | q
        · exact .inl (.inl q)
        · rcases List.mem_cons.mp q with rfl | q
          · exact .inl (.inr ⟨rfl, rfl⟩)
          · exact .inr (List.mem_append_right _ q)
      · exact ⟨more, o, fun p j => .inr (List.mem_append_left _ j)⟩
    exact ⟨P, p1, fun w u k => p2 w u (.inl k), fun p k => by rcases List.mem_cons.mp k with rfl | k; exact p2 _ _ (.inr ⟨rfl, rfl⟩); exact p3 p (List.mem_append_right _ k)⟩

/-- Where the answers need no more, whatever is read of a word that has one is a value of its type. -/
theorem Closed.vals {h : Heap} {P : Word → Ty → Prop} (c : Closed is h P) {ws ts} (r : Reads h ws ts) :
    ∀ {us : List Ty}, ws.length = us.length → (∀ p ∈ ws.zip us, P p.1 p.2) → Vals is ts us := by
  induction r with
  | nil => intro us l _; cases us with | nil => exact .nil | cons => cases l
  | num _ ih => intro us l q; cases us with
    | nil => cases l
    | cons u us =>
      have rest := ih (us := us) (by simpa using l) fun p k => q p (by simp [k])
      obtain ⟨more, o, _⟩ := c _ _ (q (_, u) (List.mem_cons_self ..))
      cases o with
      | number e => exact .number e rest
      | scalar e s b => exact .scalar e s b rest
      | alone e i z => exact .alone e i z rest
  | text e _ ih => intro us l q; cases us with
    | nil => cases l
    | cons u us =>
      have rest := ih (us := us) (by simpa using l) fun p k => q p (by simp [k])
      obtain ⟨more, o, _⟩ := c _ _ (q (_, u) (List.mem_cons_self ..))
      cases o with
      | text e' i => exact .text i rest
      | made e' => rw [e] at e'; cases e'
  | ctor e rp _ ih1 ih2 => intro us l q; cases us with
    | nil => cases l
    | cons u us =>
      have rest := ih2 (us := us) (by simpa using l) fun p k => q p (by simp [k])
      obtain ⟨more, o, k⟩ := c _ _ (q (_, u) (List.mem_cons_self ..))
      cases o with
      | text e' i => rw [e] at e'; cases e'
      | made e' i j n len b =>
        rw [e] at e'; cases e'
        exact .made i j (n.imp_left fun n z => n (by subst z; cases rp; rfl)) (ih1 len k) b rest

/-- **What's given has the type that it's taken for,** all the way down: where `Fits` has said yes to a constant's value, however many of its parts are one object, what a program finds of it is a value of that type. -/
theorem fits_has_its_type {h : Heap} {w : Word} {t : Ty} {v : Tree} (r : Asks is h [(w, t)] []) (q : Reads h [w] [v]) : Vals is [v] [t] := by
  obtain ⟨P, c, _, p⟩ := r.closed (M := fun _ _ => False) (by simp) (fun _ _ => False.elim)
  exact c.vals q rfl (by simpa using p)

end Types

/-! ## Controls -/

/-- **Control:** the kernel's word alone isn't enough. By an axiom that says so, a number stands where the type has a text, and the code gives it: nobody has a value of that type then. -/
theorem bug_the_kernel_s_word_alone : ¬Vals (fun _ : Unit => Is.text) [.num 5] [()] := fun v => by
  cases v with
  | number e _ => cases e
  | scalar e _ _ _ => cases e
  | alone e _ _ _ => cases e

/-- **Control:** where one constructor's fields weren't asked, an enumeration's place could have the number of a constructor that there isn't, and a `match` goes to a place behind its table. -/
theorem bug_an_enumeration_unasked : ¬isScalar (fun _ : Unit => .made [some ([], 0), some ([], 0)]) () 1 200 := fun ⟨_, e⟩ => by simp at e

/-- **Control:** if `Grounds` wrote into another constant's object, what this one gives would be a changed one, and so would the other's value: the interpreter's own constants stay as they are. -/
theorem bug_writes_into_another_s : ∃ s : State, Steps (fun _ _ n => [n]) (fun _ => some (.at 0)) (fun _ => True)
    ⟨upd (fun _ => none) 0 (.ctor 0 [] [0]), fun _ => none⟩ [.const 1 0, .raw 2 7, .sset 1 0 2] s ∧ s.heap 0 = some (.ctor 0 [] [7]) :=
  ⟨_, .cons (.const rfl) (.cons .raw (.cons (.sset 0 0 [] [0] rfl rfl rfl trivial) .nil)), rfl⟩

#print axioms read_off_is_what_runs
#print axioms made_reads
#print axioms fits_has_its_type
#print axioms bug_the_kernel_s_word_alone
#print axioms bug_an_enumeration_unasked
#print axioms bug_writes_into_another_s

end LiteralConstants
