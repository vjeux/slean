import Std.Data.HashMap
import Lcnf.Sym
import Lcnf.Prim

/-!
# What's known on one way through the code

`Known` keeps, for a term, what is known of it: that the old code has worked it out, which constructor made it, that it's another term. `Known.Ok` says that this is true for the terms that the roots stand for. All that the comparison
knows it takes from there, and everything that it puts there comes with a proof: so whatever it looks for, and in whatever order, what it
finds is right.
-/

namespace Lcnf

/-- The names that a `cases` on an `Int` becomes. -/
structure Ints where
  ofNat : Glob
  negSucc : Option Glob
  less : Option Glob
  abs : Option Glob

/-- What the comparison is told of the program: the constructors that its two codes name, and the functions whose code they put in. -/
structure Tables where
  /-- The names below this one are those that the two codes and the table of bodies have. -/
  names : Nat
  ctor : Std.HashMap Glob (Nat × Nat)
  body : Std.HashMap Glob (List Var × Code)
  /-- How many arguments a function takes. -/
  arity : Std.HashMap Glob Nat := {}
  /-- What a function is said to be implemented by (`@[implemented_by]`): that's what runs. -/
  impl : Std.HashMap Glob Glob := {}
  /-- The runtime's functions on numbers and strings. -/
  prim : Std.HashMap Glob Fn := {}
  arrays : Option Arrays := Option.none
  ints : Option Ints := Option.none
  /-- The functions that give what a constructor of one argument was given: which constructor, which argument they look at, and how many they have. -/
  parts : Std.HashMap Glob (Glob × Nat × Nat) := {}
  /-- `getObjTagNat`, and the constructors' numbers in their types. -/
  tag : Option Glob := Option.none
  tags : Std.HashMap Glob Nat := {}
  /-- The functions that compare numbers and strings, and the names of what they give. -/
  tests : Std.HashMap Glob Test := {}
  /-- The functions that check what the types say (`Checks`). -/
  checks : Std.HashMap Glob Nat := {}
  truth : Option Truth := Option.none
  /-- The functions that look whether one of these constructors made something (`OneOf`). -/
  kinds : Std.HashMap Glob (List Glob) := {}
  /-- Which function another one is a copy of. -/
  copy : Std.HashMap Glob Glob := {}
  zero : Option Glob
  succ : Option Glob
  /-- The functions whose code comes back to them, by this table: a hint, too. -/
  loops : Std.HashSet Glob := {}

/-- The program is as the tables say. -/
structure Tables.Fit (t : Tables) (P : Prog) : Prop where
  fair : Fair P
  nats : Nats P
  diff : P.zero ≠ P.succ
  ctor {c pk} : t.ctor[c]? = some pk → P.ctor c = some pk
  fn {f} : f < t.names → t.ctor[f]? = Option.none → P.ctor f = Option.none
  body {f ps b} : t.body[f]? = some (ps, b) → P.ctor f = Option.none ∧ P.body f = some (ps, b) ∧ P.arity f = ps.length
  arity {f n} : t.arity[f]? = some n → P.ctor f = Option.none ∧ P.arity f = n
  impl {f g} : t.impl[f]? = some g → P.ctor f = Option.none → ∀ n as, Eqv P (.const f n as) (.const g n as)
  zero {c} : t.zero = some c → P.zero = c
  succ {c} : t.succ = some c → P.succ = c
  arrays {N} : t.arrays = some N → N.Right P
  test {f t' N as a b v} : t.tests[f]? = some t' → t.truth = some N → (∀ i, i < 2 → Has P (as i)) → Gives P (as 0) (.lit a) → Gives P (as 1) (.lit b) →
    t'.run a b = some v → Eqv P (.const f 2 as) (N.term t'.dec v)
  tag {f c i as} : t.tag = some f → t.tags[c]? = some i → (∀ i, i < 2 → Has P (as i)) → Is P (as 1) c → Gives P (.const f 2 as) (.lit (.nat i))
  checks {f n} : t.checks[f]? = some n → Checks P f n
  kinds {f cs} : t.kinds[f]? = some cs → OneOf P f cs
  /-- (A word has 32 bits or 64: what's said has to be right for both.) -/
  prim : ∃ w, (w = 32 ∨ w = 64) ∧ ∀ f k, t.prim[f]? = some k → Runs P f (k.prim w)
  /-- `Nat.zero` and `Nat.succ`, where they're called, are the constructors. -/
  null {as} : Gives P (.const P.zero 0 as) (.lit (.nat 0))
  next {as n} : Gives P (as 0) (.lit (.nat n)) → Gives P (.const P.succ 1 as) (.lit (.nat (n + 1)))
  /-- And it gives something for numbers alone. -/
  prev {as v} : Gives P (.const P.succ 1 as) v → ∃ n, Gives P (as 0) (.lit (.nat n))
  /-- The runtime's functions on integers go by which constructor made one: `Int.decLt x 0`, `Int.natAbs x`. -/
  less {I f N c as} : t.ints = some I → I.less = some f → t.truth = some N → (∀ i, i < 2 → Has P (as i)) → Is P (as 0) c → c = I.ofNat ∨ I.negSucc = some c →
    Eqv P (as 1) (.const I.ofNat 1 fun _ => .lit (.nat 0)) → Eqv P (.const f 2 as) (N.term true (c != I.ofNat))
  abs {I f as} : t.ints = some I → I.abs = some f → Is P (as 0) I.ofNat → Eqv P (.const f 1 as) (.proj 0 (as 0))
  abs' {I f c as} : t.ints = some I → I.abs = some f → I.negSucc = some c → Is P (as 0) c → Eqv P (.const f 1 as) (.const P.succ 1 fun _ => .proj 0 (as 0))
  /-- `UInt8.toBitVec`, `Array.toList` and the like give what the constructor was given. -/
  part {f c i n as} : t.parts[f]? = some (c, i, n) → (∀ j, j < n → Has P (as j)) → Is P (as i) c → Eqv P (.const f n as) (.proj 0 (as i))

/-- What's known of a term. -/
structure Info where
  /-- It has a value: the old code has worked it out, or it takes no work. -/
  has : Bool := false
  /-- Which constructor made it. -/
  is : Option Glob := Option.none
  /-- Which ones didn't. -/
  isnt : List Glob := []
  /-- That one did: the old code has a `cases` on it. -/
  con : Bool := false
  /-- One of these did. -/
  among : Option (List Glob) := Option.none
  /-- With fewer arguments than so many, what it gives is a function. -/
  takes : Nat := 0
  /-- It is this term, and that's how far it has been worked out. (Where that has got further since, `Known.tip` follows.) -/
  cur : Option S := Option.none
  /-- It does all that these do. -/
  ge : List S := []
  /-- When it was worked out (`Index.now`): there's no more to it then. -/
  at_ : Nat := 0
  /-- And by which terms it might go on, once more is known of one of them: a hint, too. -/
  rests : List S := []

instance : Inhabited Info := ⟨{}⟩

structure Info.Holds (P : Prog) (θ : Nat → T) (t : T) (i : Info) : Prop where
  has : i.has = true → Has P t
  is : ∀ c, i.is = some c → Is P t c
  isnt : ∀ c, c ∈ i.isnt → ¬ Is P t c
  con : i.con = true → ∃ c, Is P t c
  among : ∀ cs, i.among = some cs → ∃ c, c ∈ cs ∧ Is P t c
  takes : Takes P i.takes t
  cur : ∀ s, i.cur = some s → Eqv P t (s.close θ)
  ge : ∀ s, s ∈ i.ge → Le P (s.close θ) t

structure Info.Below (m : Nat) (i : Info) : Prop where
  cur : ∀ s, i.cur = some s → s.bound ≤ m
  ge : ∀ s, s ∈ i.ge → s.bound ≤ m

theorem Info.Holds.empty {P θ t} : Info.Holds P θ t {} where
  has := nofun
  is := nofun
  isnt := nofun
  con := nofun
  among := nofun
  takes := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  cur := nofun
  ge := nofun

/-- Where to look for a term first. Nothing hangs on it: what is found there is looked up again. -/
structure Index where
  /-- What the old code has called, by the function. -/
  calls : Std.HashMap Glob (List S) := {}
  /-- And what it has applied that isn't known. -/
  apps : List S := []
  /-- Its local functions, by their variables. -/
  funs : Std.HashMap Var (List S) := {}
  /-- The jumps that it has made, by the join point. -/
  jumps : Std.HashMap S (List S) := {}
  /-- What couldn't be worked out to the end yet, by what it waits for: which constructor made that. -/
  stuck : Std.HashMap S (List S) := {}
  /-- All of that, the last one first, also what has come to an end since. -/
  all : List S := []
  /-- Another number each time that something's learned about a constructor. -/
  now : Nat := 0
  /-- When that was, the last time, for each term. -/
  since : Std.HashMap S Nat := {}

structure Known where
  /-- The roots below this one stand for something. -/
  next : Nat
  map : Std.HashMap S Info
  below : ∀ (s : S) (i : Info), map[s]? = some i → s.bound ≤ next ∧ i.Below next
  index : Index := {}

def Known.empty (next : Nat) : Known := ⟨next, {}, fun s i h => by simp at h, {}⟩

instance : Inhabited Known := ⟨.empty 0⟩

variable {P : Prog} {θ : Nat → T}

def Known.Ok (P : Prog) (θ : Nat → T) (Γ : Known) : Prop :=
  ∀ (s : S) (i : Info), Γ.map[s]? = some i → i.Holds P θ (s.close θ)

theorem Known.empty_ok {next} : (Known.empty next).Ok P θ := fun s i h => by unfold Known.empty at h; simp at h

def Known.info (Γ : Known) (s : S) : Info := Γ.map[s]?.getD {}

theorem Known.Ok.info {Γ : Known} (h : Γ.Ok P θ) (s : S) : (Γ.info s).Holds P θ (s.close θ) := by
  unfold Known.info
  cases e : Γ.map[s]? with
  | none => exact .empty
  | some i => exact h s i e

theorem Known.info_below (Γ : Known) (s : S) : (Γ.info s).Below Γ.next := by
  unfold Known.info
  cases e : Γ.map[s]? with
  | none => exact ⟨nofun, nofun⟩
  | some i => exact (Γ.below s i e).2

/-- `i` for what's known of `s`. -/
def Known.put (Γ : Known) (s : S) (i : Info) (hs : s.bound ≤ Γ.next) (hi : i.Below Γ.next) : Known :=
  ⟨Γ.next, Γ.map.insert s i, fun t j h => by
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · next e => cases h; exact ⟨eq_of_beq e ▸ hs, hi⟩
    · exact Γ.below t j h, Γ.index⟩

theorem Known.put_ok {Γ : Known} {s i hs hi} (h : Γ.Ok P θ) (k : i.Holds P θ (s.close θ)) : (Γ.put s i hs hi).Ok P θ := fun t j e => by
  unfold Known.put at e
  dsimp only at e
  rw [Std.HashMap.getElem?_insert] at e
  split at e
  · next b => cases e; exact eq_of_beq b ▸ k
  · exact h t j e

/-- The same for more roots. -/
def Known.more (Γ : Known) (n : Nat) : Known :=
  ⟨Γ.next + n, Γ.map, fun s i h =>
    have ⟨a, b⟩ := Γ.below s i h
    ⟨Nat.le_add_right_of_le a, ⟨fun t e => Nat.le_add_right_of_le (b.cur t e), fun t e => Nat.le_add_right_of_le (b.ge t e)⟩⟩, Γ.index⟩

/-- What's known stays true whatever is put for roots that nobody has named yet. -/
theorem Known.more_ok {Γ : Known} {n : Nat} {η : Nat → T} (h : Γ.Ok P θ) (same : ∀ r, r < Γ.next → θ r = η r) : (Γ.more n).Ok P η := fun s i e => by
  have ⟨a, b⟩ := Γ.below s i e
  have k := h s i e
  rw [← S.close_eq same s a]
  exact { k with
    cur := fun t ht => S.close_eq same t (b.cur t ht) ▸ k.cur t ht
    ge := fun t ht => S.close_eq same t (b.ge t ht) ▸ k.ge t ht }

/-! ### What's put there -/

section learn
variable (Γ : Known) (s : S)

/-- One more thing of `s`. (What names a root that isn't there yet is forgotten.) -/
def Known.learn (i : Info) (hi : i.Below Γ.next) : Known := if h : s.bound ≤ Γ.next then Γ.put s i h hi else Γ

def Known.learnHas : Known := Γ.learn s { Γ.info s with has := true } { Γ.info_below s with }
def Known.learnIs (c : Glob) : Known := Γ.learn s { Γ.info s with is := some c } { Γ.info_below s with }
def Known.learnIsnt (cs : List Glob) : Known := Γ.learn s { Γ.info s with isnt := cs ++ (Γ.info s).isnt } { Γ.info_below s with }
def Known.learnCon : Known := Γ.learn s { Γ.info s with con := true } { Γ.info_below s with }
def Known.learnAmong (cs : List Glob) : Known := Γ.learn s { Γ.info s with con := true, among := some cs } { Γ.info_below s with }
def Known.learnTakes (n : Nat) : Known := Γ.learn s { Γ.info s with takes := n } { Γ.info_below s with }
def Known.learnCur (b : S) : Known :=
  if h : b.bound ≤ Γ.next then Γ.learn s { Γ.info s with cur := some b, at_ := Γ.index.now } { Γ.info_below s with cur := fun _ e => Option.some.inj e ▸ h } else Γ

def Known.learnRests (us : List S) : Known := Γ.learn s { Γ.info s with rests := us } { Γ.info_below s with }

def Known.learnGe (a : S) : Known :=
  if h : a.bound ≤ Γ.next then
    Γ.learn s { Γ.info s with ge := a :: (Γ.info s).ge }
      { Γ.info_below s with ge := fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ h) ((Γ.info_below s).ge t) }
  else Γ

variable {Γ s}

theorem Known.learn_ok {i hi} (h : Γ.Ok P θ) (k : i.Holds P θ (s.close θ)) : (Γ.learn s i hi).Ok P θ := by
  unfold Known.learn; split
  · exact Known.put_ok h k
  · exact h

theorem Known.learn_next {i hi} : (Γ.learn s i hi).next = Γ.next := by unfold Known.learn; split <;> rfl

theorem Known.learnHas_ok (h : Γ.Ok P θ) (k : Has P (s.close θ)) : (Γ.learnHas s).Ok P θ :=
  Known.learn_ok h { h.info s with has := fun _ => k }
theorem Known.learnIs_ok {c} (h : Γ.Ok P θ) (k : Is P (s.close θ) c) : (Γ.learnIs s c).Ok P θ :=
  Known.learn_ok h { h.info s with is := fun _ e => Option.some.inj e ▸ k }
theorem Known.learnIsnt_ok {cs} (h : Γ.Ok P θ) (k : ∀ c, c ∈ cs → ¬ Is P (s.close θ) c) : (Γ.learnIsnt s cs).Ok P θ :=
  Known.learn_ok h { h.info s with isnt := fun c hc => (List.mem_append.mp hc).elim (k c) ((h.info s).isnt c) }
theorem Known.learnCon_ok (h : Γ.Ok P θ) (k : ∃ c, Is P (s.close θ) c) : (Γ.learnCon s).Ok P θ :=
  Known.learn_ok h { h.info s with con := fun _ => k }
theorem Known.learnAmong_ok {cs} (h : Γ.Ok P θ) (k : ∃ c, c ∈ cs ∧ Is P (s.close θ) c) : (Γ.learnAmong s cs).Ok P θ :=
  Known.learn_ok h { h.info s with con := fun _ => k.imp fun _ => And.right, among := fun _ e => Option.some.inj e ▸ k }
theorem Known.learnTakes_ok {n} (h : Γ.Ok P θ) (k : Takes P n (s.close θ)) : (Γ.learnTakes s n).Ok P θ :=
  Known.learn_ok h { h.info s with takes := k }
theorem Known.learnCur_ok {b} (h : Γ.Ok P θ) (k : Eqv P (s.close θ) (b.close θ)) : (Γ.learnCur s b).Ok P θ := by
  unfold Known.learnCur; split
  · exact Known.learn_ok h { h.info s with cur := fun _ e => Option.some.inj e ▸ k }
  · exact h

theorem Known.learnRests_ok {us} (h : Γ.Ok P θ) : (Γ.learnRests s us).Ok P θ := Known.learn_ok h { h.info s with }

theorem Known.learnGe_ok {a} (h : Γ.Ok P θ) (k : Le P (a.close θ) (s.close θ)) : (Γ.learnGe s a).Ok P θ := by
  unfold Known.learnGe; split
  · exact Known.learn_ok h { h.info s with ge := fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ k) ((h.info s).ge t) }
  · exact h

@[simp] theorem Known.learnGe_next {a} : (Γ.learnGe s a).next = Γ.next := by unfold Known.learnGe; split <;> first | exact Known.learn_next | rfl
@[simp] theorem Known.learnRests_next {us} : (Γ.learnRests s us).next = Γ.next := Known.learn_next
@[simp] theorem Known.learnHas_next : (Γ.learnHas s).next = Γ.next := Known.learn_next
@[simp] theorem Known.learnIs_next {c} : (Γ.learnIs s c).next = Γ.next := Known.learn_next
@[simp] theorem Known.learnIsnt_next {c} : (Γ.learnIsnt s c).next = Γ.next := Known.learn_next
@[simp] theorem Known.learnCon_next : (Γ.learnCon s).next = Γ.next := Known.learn_next
@[simp] theorem Known.learnAmong_next {cs} : (Γ.learnAmong s cs).next = Γ.next := Known.learn_next
@[simp] theorem Known.learnTakes_next {n} : (Γ.learnTakes s n).next = Γ.next := Known.learn_next
@[simp] theorem Known.learnCur_next {b} : (Γ.learnCur s b).next = Γ.next := by unfold Known.learnCur; split <;> first | exact Known.learn_next | rfl
end learn

/-! ### What's always true -/

variable (tb : Tables)

/-- `C` is true of whatever the roots stand for, wherever what's known is true. -/
def Always (Γ : Known) (C : Prog → (Nat → T) → Prop) : Prop := ∀ P, tb.Fit P → ∀ θ, Γ.Ok P θ → C P θ

abbrev Here (Γ : Known) (s : S) : Prop := Always tb Γ fun P θ => Has P (s.close θ)
abbrev Same' (Γ : Known) (a b : S) : Prop := Always tb Γ fun P θ => Eqv P (a.close θ) (b.close θ)
abbrev Does (Γ : Known) (a b : S) : Prop := Always tb Γ fun P θ => Le P (a.close θ) (b.close θ)
abbrev Made (Γ : Known) (s : S) (c : Glob) : Prop := Always tb Γ fun P θ => Is P (s.close θ) c

/-- `Δ` has more, but nothing that isn't true wherever `Γ` is. -/
def Grows (Γ Δ : Known) : Prop := Δ.next = Γ.next ∧ Always tb Γ fun P θ => Δ.Ok P θ

variable {tb}

theorem Grows.refl {Γ : Known} : Grows tb Γ Γ := ⟨rfl, fun _ _ _ h => h⟩
theorem Grows.trans {Γ Δ Ε : Known} (h : Grows tb Γ Δ) (k : Grows tb Δ Ε) : Grows tb Γ Ε :=
  ⟨k.1.trans h.1, fun P f θ o => k.2 P f θ (h.2 P f θ o)⟩
theorem Always.back {Γ Δ : Known} {C} (h : Grows tb Γ Δ) (k : Always tb Δ C) : Always tb Γ C := fun P f θ o => k P f θ (h.2 P f θ o)

theorem Grows.has {Γ : Known} {s} (h : Here tb Γ s) : Grows tb Γ (Γ.learnHas s) := ⟨by simp, fun P f θ o => Known.learnHas_ok o (h P f θ o)⟩
theorem Grows.con {Γ : Known} {s} (h : Always tb Γ fun P θ => ∃ c, Is P (s.close θ) c) : Grows tb Γ (Γ.learnCon s) :=
  ⟨by simp, fun P f θ o => Known.learnCon_ok o (h P f θ o)⟩
theorem Grows.is {Γ : Known} {s c} (h : Made tb Γ s c) : Grows tb Γ (Γ.learnIs s c) := ⟨by simp, fun P f θ o => Known.learnIs_ok o (h P f θ o)⟩
theorem Grows.cur {Γ : Known} {s b} (h : Same' tb Γ s b) : Grows tb Γ (Γ.learnCur s b) := ⟨by simp, fun P f θ o => Known.learnCur_ok o (h P f θ o)⟩

theorem Grows.ge {Γ : Known} {s a} (h : Does tb Γ a s) : Grows tb Γ (Γ.learnGe s a) := ⟨by simp, fun P f θ o => Known.learnGe_ok o (h P f θ o)⟩

theorem Grows.rests {Γ : Known} {s us} : Grows tb Γ (Γ.learnRests s us) := ⟨by simp, fun P f θ o => Known.learnRests_ok o⟩

/-- Whether nothing was learned that `t` might go on by, since it was worked out. -/
def Known.settled (Γ : Known) (t : S) : Bool :=
  let i := Γ.info t
  i.at_ = Γ.index.now || i.rests.all fun u => (Γ.index.since[u]?.getD 0) ≤ i.at_

/-- Another index: nothing else is known by it. -/
def Known.find (Γ : Known) (f : Index → Index) : Known := { Γ with index := f Γ.index }
theorem Grows.find {Γ : Known} {f} : Grows tb Γ (Γ.find f) := ⟨rfl, fun _ _ _ o => o⟩

end Lcnf
