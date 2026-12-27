import Lcnf.Checked
import Lcnf.Known

/-!
# There is a program for the tables

A yes to a step takes for granted that the program is as the step's tables say (`Tables.Fit`). If no program could be so, a yes would say
nothing. `Tables.good` goes through the tables, and for each that it accepts there is such a program (`Tables.fits`): it's made here, each function
that the tables describe with what they say of it.

It isn't said that the user's program is one of these, or that the tables of two steps speak of the same program.
-/

namespace Lcnf

/-! ### Names of its own

The program needs names that no table has: a function that looks at two numbers goes on with a call whose name says what the first one was. -/

def pr (a b : Nat) : Nat := 2 ^ a * (2 * b + 1)

theorem pr_inj : ∀ {a b c d}, pr a b = pr c d → a = c ∧ b = d
  | 0, b, 0, d, h => by simp only [pr, Nat.pow_zero, Nat.one_mul] at h; omega
  | 0, b, c + 1, d, h => by
    have : pr (c + 1) d = 2 * (2 ^ c * (2 * d + 1)) := by unfold pr; rw [Nat.pow_succ, Nat.mul_comm (2 ^ c) 2, Nat.mul_assoc]
    rw [this] at h; simp only [pr, Nat.pow_zero, Nat.one_mul] at h; omega
  | a + 1, b, 0, d, h => by
    have : pr (a + 1) b = 2 * (2 ^ a * (2 * b + 1)) := by unfold pr; rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    rw [this] at h; simp only [pr, Nat.pow_zero, Nat.one_mul] at h; omega
  | a + 1, b, c + 1, d, h => by
    have e {a b} : pr (a + 1) b = 2 * pr a b := by unfold pr; rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    rw [e, e] at h
    have := pr_inj (Nat.eq_of_mul_eq_mul_left (by omega) h)
    exact ⟨by rw [this.1], this.2⟩

theorem pr_pos {a b} : pr a b ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt (Nat.pow_pos (n := a) (Nat.zero_lt_two))) (Nat.succ_ne_zero _)

def encList : List Nat → Nat
  | [] => 0
  | x :: xs => pr x (encList xs)

theorem encList_inj : ∀ {xs ys}, encList xs = encList ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.symm pr_pos
  | _ :: _, [], h => absurd h pr_pos
  | _ :: _, _ :: _, h => by have ⟨e, r⟩ := pr_inj h; rw [e, encList_inj r]

def Lit.enc : Lit → Nat
  | .nat n => pr 0 n
  | .str s => pr 1 (encList (s.toList.map Char.toNat))
  | .num t n => pr (t + 2) n

theorem Lit.enc_inj : ∀ {a b : Lit}, a.enc = b.enc → a = b
  | .nat _, .nat _, h => by rw [(pr_inj h).2]
  | .nat _, .str _, h => absurd (pr_inj h).1 (by omega)
  | .nat _, .num .., h => absurd (pr_inj h).1 (by omega)
  | .str _, .nat _, h => absurd (pr_inj h).1 (by omega)
  | .str _, .str _, h => by
    rw [String.toList_inj.mp ((List.map_inj_right fun _ _ => Char.toNat_inj.mp).mp (encList_inj (pr_inj h).2))]
  | .str _, .num .., h => absurd (pr_inj h).1 (by omega)
  | .num .., .nat _, h => absurd (pr_inj h).1 (by omega)
  | .num .., .str _, h => absurd (pr_inj h).1 (by omega)
  | .num .., .num .., h => by rw [Nat.add_right_cancel (pr_inj h).1, (pr_inj h).2]

/-- The names of its own. -/
inductive Extra where
  | zero | succ
  /-- An array: an empty one, and one with one more thing at its end; and `go a l`, the array `a` with the elements of the list `l`. -/
  | nil | snoc | go
  /-- The function `f` that has seen the literal `a`. -/
  | mid (f : Glob) (a : Lit)
  /-- `Checking`. -/
  | one (n : Nat) | two (n : Nat)

def Extra.enc : Extra → Nat
  | zero => pr 0 0
  | succ => pr 0 1
  | nil => pr 0 2
  | snoc => pr 0 3
  | go => pr 0 4
  | mid f a => pr 1 (pr f a.enc)
  | one n => pr 2 n
  | two n => pr 3 n

theorem Extra.enc_inj {a b : Extra} (h : a.enc = b.enc) : a = b := by
  cases a <;> cases b <;> have ⟨e, r⟩ := pr_inj h
  all_goals first
    | rfl
    | (exact absurd e (by omega))
    | (exact absurd r (by omega))
    | (subst r; rfl)
    | (have ⟨e, r⟩ := pr_inj r; rw [e, Lit.enc_inj r])

/-! ### What each function is -/

inductive Role where
  | code
  | impl (g : Glob)
  | zero
  | prim (k : Fn)
  | test (t : Test)
  | tag
  | check (n : Nat)
  | kind (cs : List Glob)
  | less | abs
  | part (c : Glob) (i n : Nat)
  | toArray | mkEmpty | push
  | other
  deriving DecidableEq

/-- What the tables say that the function `g` does. -/
def Tables.role (tb : Tables) (g : Glob) : Role :=
  if (tb.body[g]?).isSome then .code
  else if let some h := tb.impl[g]? then .impl h
  else if tb.zero = some g then .zero
  else if tb.succ = some g then .prim (.nat .succ)
  else if let some k := tb.prim[g]? then .prim k
  else if let some t := tb.tests[g]? then .test t
  else if tb.tag = some g then .tag
  else if let some n := tb.checks[g]? then .check n
  else if let some cs := tb.kinds[g]? then .kind cs
  else if tb.ints.bind Ints.less = some g then .less
  else if tb.ints.bind Ints.abs = some g then .abs
  else if let some x := tb.parts[g]? then .part x.1 x.2.1 x.2.2
  else if tb.arrays.map Arrays.toArray = some g then .toArray
  else if tb.arrays.map Arrays.mkEmpty = some g then .mkEmpty
  else if tb.arrays.bind Arrays.push = some g then .push
  else .other

/-- How many arguments it takes. -/
def Tables.argc (tb : Tables) (g : Glob) : Nat := match tb.role g with
  | .code => match tb.body[g]? with | some f => f.1.length | Option.none => 0
  | .impl h => tb.arity[g]?.getD (tb.arity[h]?.getD 0)
  | .zero => 0
  | .prim k => (k.prim 64).arity
  | .test _ | .tag | .less | .toArray | .mkEmpty => 2
  | .check _ | .kind _ | .abs => 1
  | .part _ _ n => n
  | .push => 3
  | .other => tb.arity[g]?.getD 0

/-- More than every name in the tables. -/
def Tables.bound (tb : Tables) : Nat :=
  let m := tb.ctor.fold (fun m f _ => max m f) tb.names
  let m := tb.body.fold (fun m f _ => max m f) m
  let m := tb.arity.fold (fun m f _ => max m f) m
  let m := tb.impl.fold (fun m f g => max m (max f g)) m
  let m := tb.prim.fold (fun m f _ => max m f) m
  let m := tb.tests.fold (fun m f _ => max m f) m
  let m := tb.checks.fold (fun m f _ => max m f) m
  let m := tb.kinds.fold (fun m f _ => max m f) m
  let m := tb.parts.fold (fun m f _ => max m f) m
  m + 1

/-- Whether the function `g`, below `m`, is what `r` says. -/
def Tables.isRole (tb : Tables) (m : Nat) (r : Role) (g : Glob) : Bool := g < m && (tb.ctor[g]?).isNone && tb.role g = r

/-- Whether the tables don't contradict themselves: each function that they describe is described once, or alike. -/
def Tables.good (tb : Tables) : Bool :=
  let m := tb.bound
  tb.names ≤ m &&
  tb.ctor.toList.all (fun x => x.1 < m) &&
  tb.body.toList.all (fun x => x.1 < m && (tb.ctor[x.1]?).isNone) &&
  tb.arity.toList.all (fun x => x.1 < m && (tb.ctor[x.1]?).isNone && tb.argc x.1 = x.2) &&
  tb.impl.toList.all (fun x => (tb.ctor[x.1]?).isSome ||
    (tb.isRole m (.impl x.2) x.1 && x.2 < m && (tb.ctor[x.2]?).isNone && tb.argc x.1 = tb.argc x.2)) &&
  tb.zero.all (tb.isRole m .zero) &&
  tb.succ.all (tb.isRole m (.prim (.nat .succ))) &&
  tb.prim.toList.all (fun x => tb.isRole m (.prim x.2) x.1) &&
  (tb.truth.isNone || tb.tests.toList.all (fun x => tb.isRole m (.test x.2) x.1)) &&
  tb.tag.all (tb.isRole m .tag) &&
  tb.checks.toList.all (fun x => tb.isRole m (.check x.2) x.1 && 0 < x.2) &&
  tb.kinds.toList.all (fun x => tb.isRole m (.kind x.2) x.1) &&
  (tb.ints.all fun I => (tb.truth.isNone || I.less.all (tb.isRole m .less)) && I.abs.all (tb.isRole m .abs) && I.negSucc.all (· != I.ofNat)) &&
  tb.parts.toList.all (fun x => tb.isRole m (.part x.2.1 x.2.2.1 x.2.2.2) x.1 && x.2.2.1 < x.2.2.2) &&
  (tb.arrays.all fun N => tb.isRole m .toArray N.toArray && tb.isRole m .mkEmpty N.mkEmpty && N.push.all (tb.isRole m .push) &&
    tb.ctor[N.nil]? == some (1, 0) && N.cons.all fun c => tb.ctor[c]? == some (1, 2) && c != N.nil)

/-! ### The program -/

noncomputable section

/-- Which name of its own that is, if it's one. -/
def extra (m g : Nat) : Option Extra := open Classical in if h : ∃ e : Extra, g = m + e.enc then some h.choose else Option.none

theorem extra_enc {m} {e : Extra} : extra m (m + e.enc) = some e := by
  have h : ∃ e' : Extra, m + e.enc = m + e'.enc := ⟨e, rfl⟩
  unfold extra
  rw [dite_eq_left h]
  exact congrArg some (Extra.enc_inj (Nat.add_left_cancel h.choose_spec)).symm

variable (tb : Tables)

def Tables.own (e : Extra) : Glob := tb.bound + e.enc

/-- All of the program but what its functions without code do. -/
def Tables.frame_ : Prog where
  arity g := if g < tb.bound then tb.argc g else match extra tb.bound g with
    | some (.zero) => 0
    | some (.go) | some (.two _) => 2
    | _ => 1
  body g := if g < tb.bound then tb.body[g]? else Option.none
  ctor g := if g < tb.bound then tb.ctor[g]? else match extra tb.bound g with
    | some .nil => some (0, 0)
    | some .snoc => some (0, 2)
    | _ => Option.none
  zero := tb.zero.getD (tb.own .zero)
  succ := tb.succ.getD (tb.own .succ)
  ext _ _ := .done

/-- What comes of a literal; anything else gives nothing. -/
def onLit (v : T) (k : Lit → T) : T := match v with
  | .lit a => k a
  | _ => .none

def out : Option Lit → T
  | some r => .lit r
  | Option.none => .none

def both (a b : T) : Nat → T
  | 0 => a
  | _ => b

/-- What a comparison gives for two literals. -/
def tested (N : Option Truth) (t : Test) (a b : Lit) : T := match N, t.run a b with
  | some N, some v => N.term t.dec v
  | _, _ => .none

/-- What it does with a second literal. -/
def second (r : Role) (a b : Lit) : T := match r with
  | .prim k => out ((k.prim 64).run [a, b])
  | .test t => tested tb.truth t a b
  | _ => .none

def nilA : T := .const (tb.own .nil) 0 fun _ => .none
def snocA (a x : T) : T := .const (tb.own .snoc) 2 (both a x)

/-- What a look whether something is a function gives. -/
def looked (n : Nat) (v : T) : T := if v.isFn tb.frame_ then if n = 0 then v else .const (tb.own (.two n)) 1 fun _ => v else .none

def Tables.does (g : Glob) (as : Nat → T) : Frame := match tb.role g with
  | .code | .other => .done
  | .impl h => .next (.const h (tb.argc h) as)
  | .zero => .next (.lit (.nat 0))
  | .prim k => .ask (as 0) fun v => onLit v fun a =>
      if (k.prim 64).uses = [0] then out ((k.prim 64).run [a]) else .const (tb.own (.mid g a)) 1 fun _ => as 1
  | .test _ => .ask (as 0) fun v => onLit v fun a => .const (tb.own (.mid g a)) 1 fun _ => as 1
  | .tag => .ask (as 1) fun v => match (con tb.frame_ v).bind (tb.tags[·]?) with | some i => .lit (.nat i) | Option.none => .none
  | .check n => .next (.const (tb.own (.one (n - 1))) 1 as)
  | .kind cs => .ask (as 0) fun v => if (con tb.frame_ v).any cs.contains then v else .none
  | .less => .ask (as 0) fun v => match con tb.frame_ v, tb.ints, tb.truth with
    | some c, some I, some N => N.term true (c != I.ofNat)
    | _, _, _ => .none
  | .abs => .ask (as 0) fun v => match con tb.frame_ v, tb.ints with
    | some c, some I => if c = I.ofNat then .proj 0 v else .const tb.frame_.succ 1 fun _ => .proj 0 v
    | _, _ => .none
  | .part _ i _ => .ask (as i) fun v => .proj 0 v
  | .toArray => .next (.const (tb.own .go) 2 (both (nilA tb) (as 1)))
  | .mkEmpty => .next (nilA tb)
  | .push => .next (snocA tb (as 1) (as 2))

def Tables.doesOwn (e : Extra) (as : Nat → T) : Frame := match e with
  | .zero => .next (.lit (.nat 0))
  | .succ => .ask (as 0) fun v => onLit v fun a => out ((Fn.prim 64 (.nat .succ)).run [a])
  | .nil | .snoc => .done
  | .go => .ask (as 1) fun v => match con tb.frame_ v, tb.arrays with
    | some c, some N => if c = N.nil then as 0 else .const (tb.own .go) 2 (both (snocA tb (as 0) (.proj 0 v)) (.proj 1 v))
    | _, _ => .none
  | .mid f a => .ask (as 0) fun v => onLit v fun b => second tb (tb.role f) a b
  | .one n => .ask (as 0) (looked tb n)
  | .two 0 => .done
  | .two (n + 1) => .next (.const (tb.own (.one n)) 1 fun _ => .app (as 0) 1 fun _ => as 1)

/-- The program that the tables describe. -/
def Tables.prog : Prog := { tb.frame_ with
  ext := fun g as => if g < tb.bound then tb.does g as else match extra tb.bound g with
    | some e => tb.doesOwn e as
    | Option.none => .done }

/-! ### What it does -/

/-- What comes after a frame. -/
def After (P : Prog) (f : Frame) (v : T) : Prop := match f with
  | .done => False
  | .next u => Gives P u v
  | .ask s k => ∃ u, Gives P s u ∧ Gives P (k u) v

theorem call_iff {P : Prog} {f as v} (hc : P.ctor f = Option.none) (hb : P.body f = Option.none) :
    Gives P (.const f (P.arity f) as) v ↔ (∀ i, i < P.arity f → Has P (as i)) ∧ After P (P.ext f (cut (P.arity f) as)) v := by
  refine gives_iff.trans (and_congr Iff.rfl ?_)
  rw [frame_fn hc, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, hb]
  show (match (P.ext f (cut (P.arity f) as)).on with | .done => _ | .next u => _ | .ask s k => _) ↔ _
  cases P.ext f (cut (P.arity f) as) with
  | done => exact ⟨not_none, False.elim⟩
  | next => exact Iff.rfl
  | ask => exact Iff.rfl

variable {tb}

theorem below_ctor {g} (h : g < tb.bound) : tb.prog.ctor g = tb.ctor[g]? := ite_eq_left h
theorem below_body {g} (h : g < tb.bound) : tb.prog.body g = tb.body[g]? := ite_eq_left h
theorem below_arity {g} (h : g < tb.bound) : tb.prog.arity g = tb.argc g := ite_eq_left h
theorem below_ext {g as} (h : g < tb.bound) : tb.prog.ext g as = tb.does g as := ite_eq_left h

theorem own_ge {e} : ¬ tb.own e < tb.bound := Nat.not_lt.mpr (Nat.le_add_right ..)
theorem own_ctor {e} : tb.prog.ctor (tb.own e) = match e with | .nil => some (0, 0) | .snoc => some (0, 2) | _ => Option.none := by
  refine (ite_eq_right own_ge).trans ?_
  rw [show extra tb.bound (tb.own e) = some e from extra_enc]; cases e <;> rfl
theorem own_body {e} : tb.prog.body (tb.own e) = Option.none := ite_eq_right own_ge
theorem own_arity {e} : tb.prog.arity (tb.own e) = match e with | .zero => 0 | .go | .two _ => 2 | _ => 1 := by
  refine (ite_eq_right own_ge).trans ?_
  rw [show extra tb.bound (tb.own e) = some e from extra_enc]; cases e <;> rfl
theorem own_ext {e as} : tb.prog.ext (tb.own e) as = tb.doesOwn e as := by
  refine (ite_eq_right own_ge).trans ?_
  rw [show extra tb.bound (tb.own e) = some e from extra_enc]

theorem onLit_gives {P : Prog} {v k w} : Gives P (onLit v k) w ↔ ∃ a, v = .lit a ∧ Gives P (k a) w := by
  cases v with
  | lit a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
  | _ => exact ⟨fun h => absurd h not_none, fun ⟨_, e, _⟩ => nomatch e⟩

theorem out_gives {P : Prog} {o w} : Gives P (out o) w ↔ ∃ r, o = some r ∧ w = .lit r := by
  cases o with
  | none => exact ⟨fun h => absurd h not_none, fun ⟨_, e, _⟩ => nomatch e⟩
  | some r => exact ⟨fun h => ⟨r, rfl, h.one lit_self⟩, fun ⟨_, e, h⟩ => by cases e; exact h ▸ lit_self⟩

/-- A function of the tables that's what `r` says. -/
structure Plays (tb : Tables) (g : Glob) (r : Role) : Prop where
  below : g < tb.bound
  ctor : tb.prog.ctor g = Option.none
  role : tb.role g = r

theorem plays {g r} (h : tb.isRole tb.bound r g = true) : Plays tb g r := by
  simp only [Tables.isRole, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1, (below_ctor h.1.1).trans h.1.2, h.2⟩

theorem Plays.body {g r} (h : Plays tb g r) (n : r ≠ .code) : tb.prog.body g = Option.none := by
  rw [below_body h.below]
  cases e : tb.body[g]? with
  | none => rfl
  | some => exact absurd (h.role.symm.trans (by unfold Tables.role; rw [e]; rfl)) n

theorem cut_at {n i : Nat} {as : Nat → T} (h : i < n) : cut n as i = as i := ite_eq_left h

/-- A call that looks at one of its arguments first. -/
theorem call_ask {P : Prog} {f n j k as u} (c : P.ctor f = Option.none) (b : P.body f = Option.none) (t : P.arity f = n) (hj : j < n)
    (d : P.ext f (cut n as) = .ask (cut n as j) k) (there : ∀ i, i < n → Has P (as i)) (hu : Gives P (as j) u) : Eqv P (.const f n as) (k u) :=
  .of_gives fun v => by
    have := call_iff (as := as) (v := v) c b
    rw [t, d] at this
    refine this.trans ⟨fun ⟨_, u', hu', hv⟩ => ?_, fun hv => ⟨there, u, ?_, hv⟩⟩
    · rw [cut_at hj] at hu'; exact hu.one hu' ▸ hv
    · rw [cut_at hj]; exact hu

/-- One that goes on with something. -/
theorem call_next {P : Prog} {f n s as} (c : P.ctor f = Option.none) (b : P.body f = Option.none) (t : P.arity f = n)
    (d : P.ext f (cut n as) = .next s) (there : ∀ i, i < n → Has P (as i)) : Eqv P (.const f n as) s := .of_gives fun v => by
  have := call_iff (as := as) (v := v) c b
  rw [t, d] at this
  exact this.trans ⟨And.right, fun hv => ⟨there, hv⟩⟩

theorem Plays.ext {g r as} (h : Plays tb g r) : tb.prog.ext g as = tb.does g as := below_ext h.below
theorem Plays.arity {g r} (h : Plays tb g r) : tb.prog.arity g = tb.argc g := below_arity h.below

/-- What it does with a second literal. -/
theorem mid_gives {g a as w} : Gives tb.prog (.const (tb.own (.mid g a)) 1 as) w ↔
    ∃ b, Gives tb.prog (as 0) (.lit b) ∧ Gives tb.prog (second tb (tb.role g) a b) w := by
  have := call_iff (P := tb.prog) (f := tb.own (.mid g a)) (as := as) (v := w) own_ctor own_body
  rw [show tb.prog.arity (tb.own (.mid g a)) = 1 from own_arity, own_ext] at this
  refine this.trans ?_
  show _ ∧ (∃ u, Gives tb.prog (cut 1 as 0) u ∧ Gives tb.prog (onLit u _) w) ↔ _
  rw [cut_at Nat.zero_lt_one]
  constructor
  · rintro ⟨_, u, hu, hw⟩
    obtain ⟨b, rfl, hw⟩ := onLit_gives.mp hw
    exact ⟨b, hu, hw⟩
  · rintro ⟨b, hu, hw⟩
    exact ⟨fun i hi => by rw [Nat.lt_one_iff.mp hi]; exact ⟨_, hu⟩, _, hu, onLit_gives.mpr ⟨b, rfl, hw⟩⟩

theorem Fn.shape (k : Fn) : ((k.prim 64).uses = [0] ∧ 0 < (k.prim 64).arity) ∨ ((k.prim 64).uses = [0, 1] ∧ (k.prim 64).arity = 2) := by
  cases k with
  | nat f => cases f <;> first | exact .inl ⟨rfl, Nat.zero_lt_one⟩ | exact .inr ⟨rfl, rfl⟩
  | num t f => cases f <;> first | exact .inl ⟨rfl, Nat.zero_lt_one⟩ | exact .inl ⟨rfl, Nat.zero_lt_two⟩ | exact .inr ⟨rfl, rfl⟩
  | text f => cases f <;> first | exact .inl ⟨rfl, Nat.zero_lt_one⟩ | exact .inr ⟨rfl, rfl⟩
  | _ => first | exact .inl ⟨rfl, Nat.zero_lt_one⟩ | exact .inr ⟨rfl, rfl⟩

theorem allLit_one {P : Prog} {as ls} : AllLit P as [0] ls ↔ ∃ a, ls = [a] ∧ Gives P (as 0) (.lit a) := by
  constructor
  · intro h
    cases h with
    | @cons _ _ a _ h r => cases r; exact ⟨a, rfl, h⟩
  · rintro ⟨a, rfl, h⟩; exact .cons h .nil

theorem allLit_two {P : Prog} {as ls} : AllLit P as [0, 1] ls ↔ ∃ a b, ls = [a, b] ∧ Gives P (as 0) (.lit a) ∧ Gives P (as 1) (.lit b) := by
  constructor
  · intro h
    cases h with
    | @cons _ _ a _ h r => cases r with
      | @cons _ _ b _ k r => cases r; exact ⟨a, b, rfl, h, k⟩
  · rintro ⟨a, b, rfl, h, k⟩; exact .cons h (.cons k .nil)

/-- What a function on literals does with the first one. -/
def oneLit (g : Glob) (k : Fn) (as : Nat → T) (a : Lit) : T :=
  if (k.prim 64).uses = [0] then out ((k.prim 64).run [a]) else .const (tb.own (.mid g a)) 1 fun _ => as 1

/-- **The runtime's functions on numbers and strings.** -/
theorem Plays.runs {g k} (h : Plays tb g (.prim k)) : Runs tb.prog g (k.prim 64) := fun as v => by
  have t : tb.prog.arity g = (k.prim 64).arity := by rw [h.arity]; unfold Tables.argc; rw [h.role]
  have := call_iff (as := as) (v := v) h.ctor (h.body (by simp))
  rw [t, show tb.prog.ext g (cut (k.prim 64).arity as) = .ask (cut (k.prim 64).arity as 0) fun v => onLit v (oneLit (tb := tb) g k (cut (k.prim 64).arity as)) from by
    rw [h.ext]; unfold Tables.does; rw [h.role]; rfl] at this
  refine this.trans (and_congr_right fun there => ?_)
  show (∃ u, Gives tb.prog (cut (k.prim 64).arity as 0) u ∧ Gives tb.prog (onLit u _) v) ↔ _
  rcases k.shape with ⟨us, pos⟩ | ⟨us, two⟩
  · rw [cut_at pos]
    have e {a} : oneLit (tb := tb) g k (cut (k.prim 64).arity as) a = out ((k.prim 64).run [a]) := ite_eq_left us
    constructor
    · rintro ⟨u, hu, hv⟩
      obtain ⟨a, rfl, hv⟩ := onLit_gives.mp hv
      replace hv : Gives tb.prog (oneLit (tb := tb) g k (cut (k.prim 64).arity as) a) v := hv
      rw [e] at hv
      obtain ⟨r, e, hr⟩ := out_gives.mp hv
      exact ⟨[a], us ▸ allLit_one.mpr ⟨a, rfl, hu⟩, r, e, hr⟩
    · rintro ⟨ls, hl, r, e', hr⟩
      rw [us] at hl
      obtain ⟨a, rfl, hu⟩ := allLit_one.mp hl
      exact ⟨_, hu, onLit_gives.mpr ⟨a, rfl, by rw [e]; exact out_gives.mpr ⟨r, e', hr⟩⟩⟩
  · have e {a} : oneLit (tb := tb) g k (cut (k.prim 64).arity as) a = .const (tb.own (.mid g a)) 1 fun _ => as 1 := by
      refine (ite_eq_right (by rw [us]; decide)).trans ?_
      rw [cut_at (by rw [two]; decide)]
    rw [cut_at (by rw [two]; decide)]
    constructor
    · rintro ⟨u, hu, hv⟩
      obtain ⟨a, rfl, hv⟩ := onLit_gives.mp hv
      replace hv : Gives tb.prog (oneLit (tb := tb) g k (cut (k.prim 64).arity as) a) v := hv
      rw [e] at hv
      obtain ⟨b, hb, hv⟩ := mid_gives.mp hv
      rw [h.role] at hv
      obtain ⟨r, e, hr⟩ := out_gives.mp hv
      exact ⟨[a, b], us ▸ allLit_two.mpr ⟨a, b, rfl, hu, hb⟩, r, e, hr⟩
    · rintro ⟨ls, hl, r, e', hr⟩
      rw [us] at hl
      obtain ⟨a, b, rfl, hu, hb⟩ := allLit_two.mp hl
      refine ⟨_, hu, onLit_gives.mpr ⟨a, rfl, ?_⟩⟩
      rw [e]
      exact mid_gives.mpr ⟨b, hb, by rw [h.role]; exact out_gives.mpr ⟨r, e', hr⟩⟩

/-! ### It sees no more of what it's given than the runtime's functions do -/

section
variable {R V : T → T → Prop} (p : Parts R) (hV : ∀ v w, V v w → R v w ∧ Head tb.prog R v w)
include p

theorem out_rel {o} : R (out o) (out o) := by cases o with | none => exact p.none | some r => exact p.lit r
theorem bool_rel {N : Truth} {b} : R (N.bool b) (N.bool b) := p.const fun _ h => absurd h (Nat.not_lt_zero _)
theorem term_rel {N : Truth} {d b} : R (N.term d b) (N.term d b) := by
  unfold Truth.term
  split
  · refine p.const fun i _ => ?_
    split
    · exact bool_rel p
    · exact p.erased
  · exact bool_rel p
omit p in
theorem both_rel {a b c d} (h : R a c) (k : R b d) (i : Nat) : R (both a b i) (both c d i) := by cases i with | zero => exact h | succ => exact k

include hV
theorem onLit_rel {v w} {k l : Lit → T} (h : V v w) (e : ∀ a, R (k a) (l a)) : R (onLit v k) (onLit w l) := by
  cases (hV v w h).2 with
  | lit a => exact e a
  | erased | ctor | jp => exact p.none
  | fn hv hw => cases v <;> cases w <;> first | exact p.none | exact hv.elim | exact hw.elim

omit p in
theorem con_rel {v w} (h : V v w) : con tb.frame_ v = con tb.frame_ w := con_head (P := tb.prog) (hV v w h).2

omit p in
theorem isFn_rel {v w} (h : V v w) : v.isFn tb.frame_ = w.isFn tb.frame_ := by
  cases (hV v w h).2 with
  | lit | erased | ctor | jp => rfl
  | fn hv hw => exact (isFn_iff (P := tb.prog).mpr hv).trans (isFn_iff (P := tb.prog).mpr hw).symm

theorem does_rel {g} {as bs : Nat → T} (e : ∀ i, R (as i) (bs i)) : Steps R V (tb.does g as) (tb.does g bs) := by
  unfold Tables.does
  cases tb.role g with
  | code | other => exact .done
  | impl h => exact .next (p.const fun i _ => e i)
  | zero => exact .next (p.lit _)
  | prim k =>
    refine .ask (e 0) fun v w h => onLit_rel p hV h fun a => ?_
    split
    · exact out_rel p
    · exact p.const fun _ _ => e 1
  | test t => exact .ask (e 0) fun v w h => onLit_rel p hV h fun a => p.const fun _ _ => e 1
  | tag =>
    refine .ask (e 1) fun v w h => ?_
    rw [con_rel hV h]; split
    · exact p.lit _
    · exact p.none
  | check n => exact .next (p.const fun i _ => e i)
  | kind cs =>
    refine .ask (e 0) fun v w h => ?_
    rw [con_rel hV h]; split
    · exact (hV v w h).1
    · exact p.none
  | less =>
    refine .ask (e 0) fun v w h => ?_
    rw [con_rel hV h]; split
    · exact term_rel p
    · exact p.none
  | abs =>
    refine .ask (e 0) fun v w h => ?_
    rw [con_rel hV h]; split
    · split
      · exact p.proj (hV v w h).1
      · exact p.const fun _ _ => p.proj (hV v w h).1
    · exact p.none
  | part c i n => exact .ask (e i) fun v w h => p.proj (hV v w h).1
  | toArray => exact .next (p.const fun i _ => both_rel (p.const fun _ h => absurd h (Nat.not_lt_zero _)) (e 1) i)
  | mkEmpty => exact .next (p.const fun _ h => absurd h (Nat.not_lt_zero _))
  | push => exact .next (p.const fun i _ => both_rel (e 1) (e 2) i)

theorem doesOwn_rel {x} {as bs : Nat → T} (e : ∀ i, R (as i) (bs i)) : Steps R V (tb.doesOwn x as) (tb.doesOwn x bs) := by
  match x with
  | .zero => exact .next (p.lit _)
  | .succ => exact .ask (e 0) fun v w h => onLit_rel p hV h fun a => out_rel p
  | .nil | .snoc | .two 0 => exact .done
  | .go =>
    refine .ask (e 1) fun v w h => ?_
    rw [con_rel hV h]
    have r := (hV v w h).1
    split
    · split
      · exact e 0
      · exact p.const fun i _ => both_rel (p.const fun i _ => both_rel (e 0) (p.proj r) i) (p.proj r) i
    · exact p.none
  | .mid f a =>
    refine .ask (e 0) fun v w h => onLit_rel p hV h fun b => ?_
    unfold second
    split
    · exact out_rel p
    · unfold tested; split
      · exact term_rel p
      · exact p.none
    · exact p.none
  | .one n =>
    refine .ask (e 0) fun v w h => ?_
    unfold looked
    rw [isFn_rel hV h]
    have r := (hV v w h).1
    split
    · split
      · exact r
      · exact p.const fun _ _ => r
    · exact p.none
  | .two (n + 1) => exact .next (p.const fun _ _ => p.app (e 0) fun _ _ => e 1)
end

theorem prog_fair : Fair tb.prog := fun R V p hV g as bs e => by
  show Steps R V (if g < tb.bound then _ else _) (if g < tb.bound then _ else _)
  split
  · exact does_rel p hV e
  · split
    · exact doesOwn_rel p hV e
    · exact .done

/-! ### It is as the tables say -/

theorem Plays.is_ext {g r as} (h : Plays tb g r) : tb.prog.ext g as = tb.does g as := h.ext

theorem Plays.testing {g t N a b v as} (h : Plays tb g (.test t)) (hN : tb.truth = some N) (there : ∀ i, i < 2 → Has tb.prog (as i))
    (h0 : Gives tb.prog (as 0) (.lit a)) (h1 : Gives tb.prog (as 1) (.lit b)) (hr : t.run a b = some v) :
    Eqv tb.prog (.const g 2 as) (N.term t.dec v) := by
  have k := call_ask (k := fun v => onLit v fun a => .const (tb.own (.mid g a)) 1 fun _ => cut 2 as 1) h.ctor (h.body (by simp))
    (by rw [h.arity]; unfold Tables.argc; rw [h.role]) Nat.zero_lt_two (by rw [h.ext]; unfold Tables.does; rw [h.role]) there h0
  refine k.trans (.of_gives fun w => ?_)
  show Gives tb.prog (.const (tb.own (.mid g a)) 1 fun _ => cut 2 as 1) w ↔ _
  rw [cut_at Nat.one_lt_two]
  refine mid_gives.trans ⟨fun ⟨b', hb, hw⟩ => ?_, fun hw => ⟨b, h1, ?_⟩⟩
  · cases hb.one h1
    rw [h.role] at hw; unfold second tested at hw; dsimp only at hw; rw [hN, hr] at hw; exact hw
  · rw [h.role]; unfold second tested; dsimp only; rw [hN, hr]; exact hw

theorem is_con {P : Prog} {t c} (h : Is P t c) : ∃ v, Gives P t v ∧ con P v = some c := h

theorem Plays.tagged {g c i as} (h : Plays tb g .tag) (hi : tb.tags[c]? = some i) (there : ∀ i, i < 2 → Has tb.prog (as i))
    (hc : Is tb.prog (as 1) c) : Gives tb.prog (.const g 2 as) (.lit (.nat i)) := by
  obtain ⟨v, hv, e⟩ := hc
  have k := call_ask (k := fun v => match (con tb.frame_ v).bind (tb.tags[·]?) with | some i => .lit (.nat i) | Option.none => .none) h.ctor (h.body (by simp))
    (by rw [h.arity]; unfold Tables.argc; rw [h.role]) Nat.one_lt_two (by rw [h.ext]; unfold Tables.does; rw [h.role]) there hv
  refine Le.lit ?_
  rw [show con tb.frame_ v = some c from e] at k
  simp only [Option.bind_some, hi] at k
  exact k.2

theorem Plays.sorts {g cs} (h : Plays tb g (.kind cs)) : Sorting tb.prog g cs where
  ctor := h.ctor
  arity := by rw [h.arity]; unfold Tables.argc; rw [h.role]
  body := h.body (by simp)
  ext as := by rw [h.ext]; unfold Tables.does; rw [h.role]; rfl

theorem checking : Checking tb.prog (fun n => tb.own (.one n)) (fun n => tb.own (.two n)) where
  ctor1 _ := own_ctor
  ctor2 _ := own_ctor
  arity1 _ := own_arity
  arity2 _ := own_arity
  body1 _ := own_body
  body2 _ := own_body
  ext1 _ _ := own_ext
  ext2 _ _ := own_ext

theorem Plays.checks {g n} (h : Plays tb g (.check n)) (pos : 0 < n) : Checks tb.prog g n := by
  have c := checking.checks (prog_fair (tb := tb)) (n - 1)
  rw [Nat.sub_add_cancel pos] at c
  -- a call of it is one of its own
  have e {as} (hs : Has tb.prog (as 0)) : Eqv tb.prog (.const g 1 as) (.const (tb.own (.one (n - 1))) 1 as) :=
    (call_next (s := .const (tb.own (.one (n - 1))) 1 (cut 1 as)) h.ctor (h.body (by simp)) (by rw [h.arity]; unfold Tables.argc; rw [h.role])
      (by rw [h.ext]; unfold Tables.does; rw [h.role]) fun i hi => Nat.lt_one_iff.mp hi ▸ hs).trans
      (.const prog_fair fun i hi => by rw [cut_at hi]; exact .refl _)
  have e' {as} : Eqv tb.prog (.const g 1 as) (.const (tb.own (.one (n - 1))) 1 as) := by
    by_cases hs : Has tb.prog (as 0)
    · exact e hs
    · exact ⟨.none fun _ hv => hs (call_has ⟨_, hv⟩ 0 Nat.zero_lt_one), .none fun _ hv => hs (call_has ⟨_, hv⟩ 0 Nat.zero_lt_one)⟩
  exact {
    le := e'.1.trans c.le
    takes := c.takes.le prog_fair e'.1
    same := fun t => e'.trans (c.same t)
    one := fun h1 hs => c.one h1 (e'.has.mp hs)
    app := fun hk hs => (Eqv.app prog_fair e').trans (c.app hk ((Eqv.app prog_fair e').has.mp hs)) }

theorem Plays.lesser {g I N c as} (h : Plays tb g .less) (hI : tb.ints = some I) (hN : tb.truth = some N) (there : ∀ i, i < 2 → Has tb.prog (as i))
    (hc : Is tb.prog (as 0) c) : Eqv tb.prog (.const g 2 as) (N.term true (c != I.ofNat)) := by
  obtain ⟨v, hv, e⟩ := hc
  have k := call_ask (k := fun v => match con tb.frame_ v, tb.ints, tb.truth with
    | some c, some I, some N => N.term true (c != I.ofNat) | _, _, _ => .none) h.ctor (h.body (by simp))
    (by rw [h.arity]; unfold Tables.argc; rw [h.role]) Nat.zero_lt_two (by rw [h.ext]; unfold Tables.does; rw [h.role]) there hv
  rw [show con tb.frame_ v = some c from e, hI, hN] at k
  exact k

theorem Plays.absolute {g I c as} (h : Plays tb g .abs) (hI : tb.ints = some I) (hc : Is tb.prog (as 0) c) :
    Eqv tb.prog (.const g 1 as) (if c = I.ofNat then .proj 0 (as 0) else .const tb.prog.succ 1 fun _ => .proj 0 (as 0)) := by
  obtain ⟨v, hv, e⟩ := hc
  have k := call_ask (k := fun v => match con tb.frame_ v, tb.ints with
    | some c, some I => if c = I.ofNat then .proj 0 v else .const tb.frame_.succ 1 fun _ => .proj 0 v | _, _ => .none) h.ctor (h.body (by simp))
    (by rw [h.arity]; unfold Tables.argc; rw [h.role]) Nat.zero_lt_one (by rw [h.ext]; unfold Tables.does; rw [h.role])
    (fun i hi => Nat.lt_one_iff.mp hi ▸ ⟨v, hv⟩) hv
  rw [show con tb.frame_ v = some c from e, hI] at k
  refine k.trans ?_
  dsimp only
  split
  · exact .proj prog_fair hv.eqv.symm
  · exact .const prog_fair fun _ _ => .proj prog_fair hv.eqv.symm

theorem Plays.parting {g c i n as} (h : Plays tb g (.part c i n)) (l : i < n) (there : ∀ j, j < n → Has tb.prog (as j)) :
    Eqv tb.prog (.const g n as) (.proj 0 (as i)) := by
  obtain ⟨v, hv⟩ := there i l
  have k := call_ask (k := fun v => .proj 0 v) h.ctor (h.body (by simp)) (by rw [h.arity]; unfold Tables.argc; rw [h.role]) l
    (by rw [h.ext]; unfold Tables.does; rw [h.role]) there hv
  exact k.trans (.proj prog_fair hv.eqv.symm)

/-! ### Its arrays -/

/-- The array `t` with these things behind it. -/
def snocs (tb : Tables) (t : T) : List T → T
  | [] => t
  | x :: xs => snocs tb (snocA tb t x) xs

theorem nilA_has : Has tb.prog (nilA tb) := ⟨_, ctor_self own_ctor rfl fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem snocA_has {a x} (ha : Has tb.prog a) (hx : Has tb.prog x) : Has tb.prog (snocA tb a x) := ⟨_, ctor_self own_ctor rfl fun i hi => by
  match i, hi with
  | 0, _ => exact ha
  | 1, _ => exact hx⟩
theorem snocA_eqv {a b x y} (ha : Eqv tb.prog a b) (hx : Eqv tb.prog x y) : Eqv tb.prog (snocA tb a x) (snocA tb b y) := .const prog_fair fun i hi => by
  match i, hi with
  | 0, _ => exact ha
  | 1, _ => exact hx
theorem snocs_more {t : T} : ∀ {xs : List T} {x}, snocs tb t (xs ++ [x]) = snocA tb (snocs tb t xs) x
  | [], _ => rfl
  | y :: xs, _ => snocs_more (t := snocA tb t y) (xs := xs)

/-- What the tables say of arrays, once they're good. -/
structure ArraysGood (tb : Tables) (N : Arrays) : Prop where
  is : tb.arrays = some N
  toArray : Plays tb N.toArray .toArray
  mkEmpty : Plays tb N.mkEmpty .mkEmpty
  push : ∀ f, N.push = some f → Plays tb f .push
  nil : tb.prog.ctor N.nil = some (1, 0)
  cons : ∀ c, N.cons = some c → tb.prog.ctor c = some (1, 2) ∧ c ≠ N.nil

theorem ArraysGood.pushed {N} (g : ArraysGood tb N) {xs t} (h : Pushed tb.prog N xs t) :
    Eqv tb.prog t (snocs tb (nilA tb) xs) ∧ Has tb.prog (snocs tb (nilA tb) xs) := by
  induction h with
  | empty there =>
    exact ⟨call_next g.mkEmpty.ctor (g.mkEmpty.body (by simp)) (by rw [g.mkEmpty.arity]; unfold Tables.argc; rw [g.mkEmpty.role])
      (by rw [g.mkEmpty.ext]; unfold Tables.does; rw [g.mkEmpty.role]; rfl) there, nilA_has⟩
  | @push f as xs hf there _ ih =>
    have p := g.push f hf
    rw [snocs_more]
    refine ⟨(call_next p.ctor (p.body (by simp)) (by rw [p.arity]; unfold Tables.argc; rw [p.role]) (by rw [p.ext]; unfold Tables.does; rw [p.role]) there).trans ?_,
      snocA_has ih.2 (there 2 (by omega))⟩
    rw [cut_at (by omega), cut_at (by omega)]
    exact snocA_eqv ih.1 (.refl _)

theorem go_eqv {a l v} (ha : Has tb.prog a) (hl : Gives tb.prog l v) : Eqv tb.prog (.const (tb.own .go) 2 (both a l))
    (match con tb.frame_ v, tb.arrays with
      | some c, some N => if c = N.nil then a else .const (tb.own .go) 2 (both (snocA tb a (.proj 0 v)) (.proj 1 v))
      | _, _ => .none) :=
  call_ask (P := tb.prog) (f := tb.own .go) (n := 2) (j := 1) (as := both a l) (k := fun v => match con tb.frame_ v, tb.arrays with
      | some c, some N => if c = N.nil then a else .const (tb.own .go) 2 (both (snocA tb a (.proj 0 v)) (.proj 1 v))
      | _, _ => .none) own_ctor own_body own_arity Nat.one_lt_two own_ext
    (fun i hi => by match i, hi with | 0, _ => exact ha | 1, _ => exact ⟨v, hl⟩) hl

theorem ArraysGood.goes {N} (g : ArraysGood tb N) {xs l} (h : ListOf tb.prog N xs l) : ∀ {a}, Has tb.prog a → Has tb.prog l →
    Eqv tb.prog (.const (tb.own .go) 2 (both a l)) (snocs tb a xs) := by
  induction h with
  | @nil n as t e =>
    intro a ha hl
    obtain ⟨v, hv⟩ := hl
    have full := ctor_full g.nil (e.has.mp ⟨v, hv⟩)
    have self : Gives tb.prog (.const N.nil n as) (.const N.nil n as) := ctor_self g.nil full (call_has (e.has.mp ⟨v, hv⟩))
    have i : Is tb.prog t N.nil := e.2.is ⟨_, self, by show (tb.prog.ctor N.nil).map _ = _; rw [g.nil]; rfl⟩
    obtain ⟨w, hw, c⟩ := i
    have k := go_eqv ha hw
    rw [show con tb.frame_ w = some N.nil from c, g.is] at k
    dsimp only at k; rw [ite_eq_left rfl] at k
    exact k
  | @cons c as xs t hc e _ ih =>
    intro a ha hl
    obtain ⟨cc, ne⟩ := g.cons c hc
    have there := call_has (e.has.mp hl)
    have self : Gives tb.prog (.const c 3 as) (.const c 3 as) := ctor_self cc rfl there
    have i : Is tb.prog t c := e.2.is ⟨_, self, by show (tb.prog.ctor c).map _ = _; rw [cc]; rfl⟩
    obtain ⟨w, hw, k⟩ := i
    have we : Eqv tb.prog w (.const c 3 as) := hw.eqv.symm.trans e
    have p0 : Eqv tb.prog (.proj 0 w) (as 1) := (Eqv.proj prog_fair we).trans (proj_ctor cc rfl there Nat.zero_lt_two)
    have p1 : Eqv tb.prog (.proj 1 w) (as 2) := (Eqv.proj prog_fair we).trans (proj_ctor cc rfl there Nat.one_lt_two)
    have r := go_eqv ha hw
    rw [show con tb.frame_ w = some c from k, g.is] at r
    dsimp only at r; rw [ite_eq_right ne] at r
    refine r.trans (Eqv.trans (.const prog_fair fun i hi => ?_) (ih (snocA_has ha (there 1 (by omega))) (there 2 (by omega))))
    match i, hi with
    | 0, _ => exact snocA_eqv (.refl _) p0
    | 1, _ => exact p1

theorem ArraysGood.right {N} (g : ArraysGood tb N) : N.Right tb.prog where
  has h := (g.pushed h).1.has.mpr (g.pushed h).2
  same there l h := by
    refine Eqv.trans ?_ (g.pushed h).1.symm
    refine (call_next g.toArray.ctor (g.toArray.body (by simp)) (by rw [g.toArray.arity]; unfold Tables.argc; rw [g.toArray.role])
      (by rw [g.toArray.ext]; unfold Tables.does; rw [g.toArray.role]) there).trans ?_
    rw [cut_at Nat.one_lt_two]
    exact g.goes l nilA_has (there 1 Nat.one_lt_two)

/-! ### All of it -/

theorem all_map {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {m : Std.HashMap α β} {p : α × β → Bool}
    (h : m.toList.all p = true) {k v} (e : m[k]? = some v) : p (k, v) = true :=
  List.all_eq_true.mp h _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e)

theorem has_zero (h : tb.zero.all (tb.isRole tb.bound .zero) = true) : Gives tb.prog (.const tb.prog.zero 0 as) (.lit (.nat 0)) ∧
    tb.prog.ctor tb.prog.zero = Option.none := by
  cases e : tb.zero with
  | none =>
    have z : tb.prog.zero = tb.own .zero := by show tb.zero.getD _ = _; rw [e]; rfl
    rw [z]
    exact ⟨Le.lit (call_next own_ctor own_body own_arity own_ext fun _ h => absurd h (Nat.not_lt_zero _)).2, own_ctor⟩
  | some c =>
    have z : tb.prog.zero = c := by show tb.zero.getD _ = _; rw [e]; rfl
    rw [e] at h
    have p := plays (h : tb.isRole tb.bound .zero c = true)
    rw [z]
    exact ⟨Le.lit (call_next p.ctor (p.body (by simp)) (by rw [p.arity]; unfold Tables.argc; rw [p.role])
      (by rw [p.ext]; unfold Tables.does; rw [p.role]) fun _ h => absurd h (Nat.not_lt_zero _)).2, p.ctor⟩

theorem has_succ (h : tb.succ.all (tb.isRole tb.bound (.prim (.nat .succ))) = true) :
    Runs tb.prog tb.prog.succ ((Fn.nat .succ).prim 64) ∧ tb.prog.ctor tb.prog.succ = Option.none := by
  cases e : tb.succ with
  | none =>
    have z : tb.prog.succ = tb.own .succ := by show tb.succ.getD _ = _; rw [e]; rfl
    rw [z]
    refine ⟨fun as v => ?_, own_ctor⟩
    have := call_iff (P := tb.prog) (f := tb.own .succ) (as := as) (v := v) own_ctor own_body
    rw [show tb.prog.arity (tb.own .succ) = 1 from own_arity, own_ext] at this
    refine this.trans (and_congr_right fun _ => ?_)
    show (∃ u, Gives tb.prog (cut 1 as 0) u ∧ Gives tb.prog (onLit u _) v) ↔ _
    rw [cut_at Nat.zero_lt_one]
    constructor
    · rintro ⟨u, hu, hv⟩
      obtain ⟨a, rfl, hv⟩ := onLit_gives.mp hv
      obtain ⟨r, e, hr⟩ := out_gives.mp hv
      exact ⟨[a], allLit_one.mpr ⟨a, rfl, hu⟩, r, e, hr⟩
    · rintro ⟨ls, hl, r, e, hr⟩
      obtain ⟨a, rfl, hu⟩ := allLit_one.mp hl
      exact ⟨_, hu, onLit_gives.mpr ⟨a, rfl, out_gives.mpr ⟨r, e, hr⟩⟩⟩
  | some c =>
    have z : tb.prog.succ = c := by show tb.succ.getD _ = _; rw [e]; rfl
    rw [e] at h
    have p := plays (h : tb.isRole tb.bound (.prim (.nat .succ)) c = true)
    rw [z]
    exact ⟨p.runs, p.ctor⟩

theorem succ_gives {f as v} (r : Runs tb.prog f ((Fn.nat .succ).prim 64)) : Gives tb.prog (.const f 1 as) v ↔
    ∃ n, Gives tb.prog (as 0) (.lit (.nat n)) ∧ v = .lit (.nat (n + 1)) := by
  refine (r as v).trans ⟨fun ⟨_, ls, hl, r, hr, e⟩ => ?_, fun ⟨n, h, e⟩ => ⟨fun i hi => ?_, _, .cons h .nil, _, rfl, e⟩⟩
  · obtain ⟨a, rfl, h⟩ := allLit_one.mp hl
    cases a with
    | nat n => cases hr; exact ⟨n, h, e⟩
    | _ => cases hr
  · rw [show i = 0 from Nat.lt_one_iff.mp hi]; exact ⟨_, h⟩

/-- **For tables that are good there is a program that is as they say.** -/
theorem Tables.fits (h : tb.good = true) : tb.Fit tb.prog := by
  unfold Tables.good at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨names, ctor⟩, body⟩, arity⟩, impl⟩, zero⟩, succ⟩, prim⟩, tests⟩, tag⟩, checks⟩, kinds⟩, ints⟩, parts⟩, arrays⟩ := h
  have hz := fun as => has_zero (as := as) zero
  have hs := has_succ succ
  have ctorB {c pk} (e : tb.ctor[c]? = some pk) : c < tb.bound := by simpa using all_map ctor e
  have bodyB {f x} (e : tb.body[f]? = some x) : f < tb.bound ∧ tb.ctor[f]? = Option.none := by simpa using all_map body e
  exact {
    fair := prog_fair
    nats := ⟨(hz fun _ => .none).2, hs.2⟩
    diff := fun e => by
      -- `zero` gives a number, and `succ` without an argument gives itself
      have a := (hz fun _ => .none).1
      have : Gives tb.prog (.const tb.prog.succ 0 fun _ => .none) (.const tb.prog.succ 0 fun _ => .none) := few hs.2 (by
        cases es : tb.succ with
        | none => rw [show tb.prog.succ = tb.own .succ by show tb.succ.getD _ = _; rw [es]; rfl, show tb.prog.arity (tb.own .succ) = 1 from own_arity]; decide
        | some c =>
          rw [es] at succ
          have p := plays (succ : tb.isRole tb.bound (.prim (.nat .succ)) c = true)
          rw [show tb.prog.succ = c by show tb.succ.getD _ = _; rw [es]; rfl, p.arity]; unfold Tables.argc; rw [p.role]; exact Nat.zero_lt_one)
        fun _ h => absurd h (Nat.not_lt_zero _)
      rw [e] at a
      exact nomatch a.one this
    ctor := fun e => (below_ctor (ctorB e)).trans e
    fn := fun l e => (below_ctor (Nat.lt_of_lt_of_le l names)).trans e
    body := fun {f ps b} e => by
      obtain ⟨l, c⟩ := bodyB e
      refine ⟨(below_ctor l).trans c, (below_body l).trans e, ?_⟩
      rw [below_arity l]; unfold Tables.argc
      rw [show tb.role f = .code by unfold Tables.role; rw [e]; rfl, e]
    arity := fun {f n} e => by
      have := all_map arity e
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
      exact ⟨(below_ctor this.1.1).trans this.1.2, (below_arity this.1.1).trans this.2⟩
    impl := fun {f g} e c n as => by
      have := all_map impl e
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
      rcases this with s | ⟨⟨⟨p, l⟩, cg⟩, t⟩
      · obtain ⟨pk, e'⟩ := Option.isSome_iff_exists.mp s
        exact absurd (((below_ctor (ctorB e')).trans e').symm.trans c) nofun
      have p := plays p
      have cg' : tb.prog.ctor g = Option.none := (below_ctor l).trans cg
      have ag : tb.prog.arity g = tb.prog.arity f := by rw [below_arity l, p.arity, t]
      -- with all their arguments they're the same
      have full {as} (there : ∀ i, i < tb.prog.arity f → Has tb.prog (as i)) :
          Eqv tb.prog (.const f (tb.prog.arity f) as) (.const g (tb.prog.arity f) as) :=
        (call_next (s := .const g (tb.prog.arity f) (cut (tb.prog.arity f) as)) p.ctor (p.body (by simp)) rfl (by
          rw [p.ext, show tb.prog.arity f = tb.argc g by rw [p.arity, t]]; unfold Tables.does; rw [p.role]) there).trans
          (.const prog_fair fun i hi => by rw [cut_at hi]; exact .refl _)
      rcases Nat.lt_trichotomy n (tb.prog.arity f) with l' | e' | l'
      · -- with fewer both are functions, which do the same with the others
        have one {f g : Glob} (cf : tb.prog.ctor f = Option.none) (cg : tb.prog.ctor g = Option.none) (a : tb.prog.arity g = tb.prog.arity f)
            (l : n < tb.prog.arity f) (full : ∀ {as}, (∀ i, i < tb.prog.arity f → Has tb.prog (as i)) →
              Le tb.prog (.const f (tb.prog.arity f) as) (.const g (tb.prog.arity f) as)) : Le tb.prog (.const f n as) (.const g n as) := by
          by_cases there : ∀ i, i < n → Has tb.prog (as i)
          · have wf : Wants tb.prog (tb.prog.arity f - n) (.const f n as) := .const cf (by omega) (by omega) there
            have wg : Wants tb.prog (tb.prog.arity f - n) (.const g n as) := .const cg (by omega) (by omega) there
            refine fn_le prog_fair (wf.takes (Nat.le_refl _)) wg fun bs hb => ?_
            refine (const_app cf (by omega)).1.trans (Le.trans ?_ (const_app cg (by omega)).2)
            rw [show n + (tb.prog.arity f - n) = tb.prog.arity f by omega]
            refine full fun i hi => ?_
            by_cases k : i < n
            · rw [more_lt k]; exact there i k
            · rw [show i = n + (i - n) by omega, more_at]; exact hb _ (by omega)
          · exact .none fun _ hv => there (call_has ⟨_, hv⟩)
        exact ⟨one p.ctor cg' ag l' fun h => (full h).1, one cg' p.ctor ag.symm (by omega) fun h => by rw [ag] at h ⊢; exact (full h).2⟩
      · subst e'
        by_cases there : ∀ i, i < tb.prog.arity f → Has tb.prog (as i)
        · exact full there
        · exact ⟨.none fun _ hv => there (call_has ⟨_, hv⟩), .none fun _ hv => there (call_has ⟨_, hv⟩)⟩
      · -- with more they go on with what these give
        by_cases there : ∀ i, i < n → Has tb.prog (as i)
        · have e1 : more (tb.prog.arity f) as (fun i => as (tb.prog.arity f + i)) = as := more_self
          have two {h : Glob} (ch : tb.prog.ctor h = Option.none) : Eqv tb.prog (.const h n as)
              (.app (.const h (tb.prog.arity f) as) (n - tb.prog.arity f) fun i => as (tb.prog.arity f + i)) := by
            have := (const_app (P := tb.prog) (n := tb.prog.arity f) (m := n - tb.prog.arity f) (as := as) (bs := fun i => as (tb.prog.arity f + i)) ch (by omega)).symm
            rwa [e1, show tb.prog.arity f + (n - tb.prog.arity f) = n by omega] at this
          exact (two p.ctor).trans ((Eqv.app prog_fair (full fun i hi => there i (Nat.lt_trans hi l'))).trans (two cg').symm)
        · exact ⟨.none fun _ hv => there (call_has ⟨_, hv⟩), .none fun _ hv => there (call_has ⟨_, hv⟩)⟩
    zero := fun e => by show tb.zero.getD _ = _; rw [e]; rfl
    succ := fun e => by show tb.succ.getD _ = _; rw [e]; rfl
    arrays := fun {N} e => by
      rw [e] at arrays
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at arrays
      obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, k⟩ := arrays
      refine ArraysGood.right { is := e, toArray := plays a, mkEmpty := plays b, nil := (below_ctor (ctorB d)).trans d
                                push := fun f hf => plays (by rw [hf] at c; exact c)
                                cons := fun c hc => ?_ }
      rw [hc] at k
      simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at k
      exact ⟨(below_ctor (ctorB k.1)).trans k.1, k.2⟩
    test := fun {f t' N as a b v} e hN there h0 h1 hr => by
      rw [hN] at tests
      exact (plays (all_map (p := fun x => tb.isRole tb.bound (.test x.2) x.1) (by simpa using tests) e)).testing hN there h0 h1 hr
    tag := fun e hi there hc => (plays (by rw [e] at tag; exact tag)).tagged hi there hc
    checks := fun e => by
      have := all_map checks e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact (plays this.1).checks this.2
    kinds := fun e => (plays (all_map kinds e)).sorts.oneOf
    prim := ⟨64, .inr rfl, fun f k e => (plays (all_map prim e)).runs⟩
    null := (hz _).1
    next := fun h => (succ_gives hs.1).mpr ⟨_, h, rfl⟩
    prev := fun h => ((succ_gives hs.1).mp h).imp fun _ h => h.1
    less := fun {I f N c as} hI hl hN there hc _ _ => by
      rw [hI] at ints
      simp only [Option.all_some, Bool.and_eq_true, hN, Option.isNone_some, Bool.false_or, hl] at ints
      exact (plays ints.1.1).lesser hI hN there hc
    abs := fun {I f as} hI hl hc => by
      rw [hI] at ints
      simp only [Option.all_some, Bool.and_eq_true, hl] at ints
      have := (plays ints.1.2).absolute hI hc
      rwa [ite_eq_left rfl] at this
    abs' := fun {I f c as} hI hl hn hc => by
      rw [hI] at ints
      simp only [Option.all_some, Bool.and_eq_true, hl, hn, bne_iff_ne] at ints
      have := (plays ints.1.2).absolute hI hc
      rwa [ite_eq_right ints.2] at this
    part := fun e there _ => by
      have := all_map parts e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact (plays this.1).parting this.2 there }

end

#print axioms Tables.fits

end Lcnf
