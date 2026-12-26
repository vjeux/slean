import Lcnf.Rules

/-!
# What the runtime's functions do with numbers and strings

`simp` works out what `Nat.add 2 3` gives, and that `Nat.add x 0` is `x`. `Fn.prim` says for each such function what it gives for literals. That the
runtime's functions do so is taken for granted (`Tables.Fit`); the rest (`law`) is proved from it.
-/

namespace Lcnf

/-- The kinds of numbers of a fixed width. -/
def U8 : Glob := 1
def U16 : Glob := 2
def U32 : Glob := 3
def U64 : Glob := 4
def USz : Glob := 5

/-- How many bits they have, where a word of the machine has `w`. -/
def bits (w : Nat) (t : Glob) : Nat := if t = U8 then 8 else if t = U16 then 16 else if t = U32 then 32 else if t = U64 then 64 else w

inductive NatFn where
  | succ | add | sub | mul | div | mod | land | lor | xor | shiftLeft | shiftRight | pow | nextPowerOfTwo | reprFast
  deriving DecidableEq, Repr

inductive NumFn where
  | add | sub | mul | div | mod | land | lor | xor | shiftLeft | shiftRight | complement | neg
  | ofNat | ofNatLT | ofNatClamp | toNat
  /-- To another kind. -/
  | to (t : Glob)
  deriving DecidableEq, Repr

inductive TextFn where
  | push | append | length | utf8ByteSize | hash
  deriving DecidableEq, Repr

/-- The functions that are known here. -/
inductive Fn where
  | nat (f : NatFn)
  | num (t : Glob) (f : NumFn)
  | text (f : TextFn)
  | charOfNat | charSize | mixHash
  deriving DecidableEq, Repr

/-- What a function gives for literals. -/
structure Prim where
  arity : Nat
  /-- The arguments that it looks at. -/
  uses : List Nat
  run : List Lit → Option Lit

def ofNat1 (f : Nat → Lit) : Prim := ⟨1, [0], fun | [.nat a] => some (f a) | _ => none⟩
def ofNat2 (f : Nat → Nat → Lit) : Prim := ⟨2, [0, 1], fun | [.nat a, .nat b] => some (f a b) | _ => none⟩

/-- A number with `b` bits of the kind `t`, if that's what it is. -/
def seen (b : Nat) (t : Glob) : Lit → Option Nat
  | .num t' a => if t' = t ∧ a < 2 ^ b then some a else none
  | _ => none

def ofNum1 (b : Nat) (t : Glob) (f : Nat → Lit) : Prim := ⟨1, [0], fun | [a] => (seen b t a).map f | _ => none⟩
def ofNum2 (b : Nat) (t : Glob) (f : Nat → Nat → Nat) : Prim :=
  ⟨2, [0, 1], fun | [x, y] => (seen b t x).bind fun x => (seen b t y).map fun y => .num t (f x y % 2 ^ b) | _ => none⟩

def NatFn.prim : NatFn → Prim
  | succ => ofNat1 fun a => .nat (a + 1)
  | add => ofNat2 fun a b => .nat (a + b)
  | sub => ofNat2 fun a b => .nat (a - b)
  | mul => ofNat2 fun a b => .nat (a * b)
  | div => ofNat2 fun a b => .nat (a / b)
  | mod => ofNat2 fun a b => .nat (a % b)
  | land => ofNat2 fun a b => .nat (a &&& b)
  | lor => ofNat2 fun a b => .nat (a ||| b)
  | xor => ofNat2 fun a b => .nat (a ^^^ b)
  | shiftLeft => ofNat2 fun a b => .nat (a <<< b)
  | shiftRight => ofNat2 fun a b => .nat (a >>> b)
  | pow => ofNat2 fun a b => .nat (a ^ b)
  | nextPowerOfTwo => ofNat1 fun a => .nat a.nextPowerOfTwo
  | reprFast => ofNat1 fun a => .str (toString a)

/-- `b`: how many bits the kind `t` has. -/
def NumFn.prim (w b : Nat) (t : Glob) : NumFn → Prim
  | add => ofNum2 b t fun x y => x + y
  | sub => ofNum2 b t fun x y => x + (2 ^ b - y)
  | mul => ofNum2 b t fun x y => x * y
  | div => ofNum2 b t fun x y => x / y
  | mod => ofNum2 b t fun x y => x % y
  | land => ofNum2 b t fun x y => x &&& y
  | lor => ofNum2 b t fun x y => x ||| y
  | xor => ofNum2 b t fun x y => x ^^^ y
  | shiftLeft => ofNum2 b t fun x y => x <<< (y % b)
  | shiftRight => ofNum2 b t fun x y => x >>> (y % b)
  | complement => ofNum1 b t fun x => .num t (2 ^ b - 1 - x)
  | neg => ofNum1 b t fun x => .num t ((2 ^ b - x) % 2 ^ b)
  | ofNat => ofNat1 fun x => .num t (x % 2 ^ b)
  | ofNatLT => ⟨2, [0], fun | [.nat x] => if x < 2 ^ b then some (.num t x) else none | _ => none⟩
  | ofNatClamp => ofNat1 fun x => .num t (min x (2 ^ b - 1))
  | toNat => ofNum1 b t .nat
  | to u => ofNum1 b t fun x => .num u (x % 2 ^ bits w u)

def TextFn.prim : TextFn → Prim
  | push => ⟨2, [0, 1], fun | [.str s, a] => (seen 32 U32 a).map fun a => .str (s.push (Char.ofNat a)) | _ => none⟩
  | append => ⟨2, [0, 1], fun | [.str s, .str t] => some (.str (s ++ t)) | _ => none⟩
  | length => ⟨1, [0], fun | [.str s] => some (.nat s.length) | _ => none⟩
  | utf8ByteSize => ⟨1, [0], fun | [.str s] => some (.nat s.utf8ByteSize) | _ => none⟩
  | hash => ⟨1, [0], fun | [.str s] => some (.num U64 s.hash.toNat) | _ => none⟩

/-- What the function does, where the machine's words have `w` bits. -/
def Fn.prim (w : Nat) : Fn → Prim
  | nat f => f.prim
  | num t f => f.prim w (bits w t) t
  | text f => f.prim
  | charOfNat => ofNat1 fun a => .num U32 (Char.ofNat a).toNat
  | charSize => ofNum1 32 U32 fun a => .nat (Char.ofNat a).utf8Size
  | mixHash => ⟨2, [0, 1], fun
    | [x, y] => (seen 64 U64 x).bind fun x => (seen 64 U64 y).map fun y => .num U64 (_root_.mixHash x.toUInt64 y.toUInt64).toNat
    | _ => none⟩

/-- These terms give these literals. -/
inductive AllLit (P : Prog) (as : Nat → T) : List Nat → List Lit → Prop where
  | nil : AllLit P as [] []
  | cons {i is l ls} (h : Gives P (as i) (.lit l)) (r : AllLit P as is ls) : AllLit P as (i :: is) (l :: ls)

/-- The function `f` does what `p` says: it gives something for literals alone, and that. -/
def Runs (P : Prog) (f : Glob) (p : Prim) : Prop := ∀ as v, Gives P (.const f p.arity as) v ↔
  (∀ i, i < p.arity → Has P (as i)) ∧ ∃ ls, AllLit P as p.uses ls ∧ ∃ r, p.run ls = some r ∧ v = .lit r

/-! ### Laws -/

/-- What an operation with two arguments gives, if one doesn't know both: one of them, or always the same. -/
inductive Out where
  | fst | snd
  | lit (l : Lit)

def Out.of (a b : Lit) : Out → Lit
  | fst => a
  | snd => b
  | lit l => l

/-- What's known of the two: literals, and whether they're one term. -/
def NatFn.law (a b : Option Nat) (same : Bool) : NatFn → Option Out
  | add => if b = some 0 then some .fst else if a = some 0 then some .snd else none
  | sub => if b = some 0 then some .fst else if a = some 0 ∨ same then some (.lit (.nat 0)) else none
  | mul => if b = some 1 then some .fst else if a = some 1 then some .snd else if a = some 0 ∨ b = some 0 then some (.lit (.nat 0)) else none
  | div => if b = some 1 then some .fst else if a = some 0 then some (.lit (.nat 0)) else none
  | mod => if b = some 0 then some .fst else if a = some 0 ∨ b = some 1 then some (.lit (.nat 0)) else none
  | land => if a = some 0 ∨ b = some 0 then some (.lit (.nat 0)) else if same then some .fst else none
  | lor => if b = some 0 ∨ same then some .fst else if a = some 0 then some .snd else none
  | xor => if same then some (.lit (.nat 0)) else if b = some 0 then some .fst else if a = some 0 then some .snd else none
  | shiftLeft | shiftRight => if b = some 0 then some .fst else if a = some 0 then some (.lit (.nat 0)) else none
  | pow => if b = some 1 then some .fst else if b = some 0 ∨ a = some 1 then some (.lit (.nat 1)) else none
  | _ => none

def NumFn.law (t : Glob) (a b : Option Nat) (same : Bool) : NumFn → Option Out
  | add => if b = some 0 then some .fst else if a = some 0 then some .snd else none
  | sub => if b = some 0 then some .fst else if same then some (.lit (.num t 0)) else none
  | mul => if a = some 0 ∨ b = some 0 then some (.lit (.num t 0)) else if b = some 1 then some .fst else if a = some 1 then some .snd else none
  | div => if a = some 0 then some (.lit (.num t 0)) else if b = some 1 then some .fst else none
  | mod => if b = some 0 then some .fst else if a = some 0 ∨ b = some 1 then some (.lit (.num t 0)) else none
  | land => if a = some 0 ∨ b = some 0 then some (.lit (.num t 0)) else if same then some .fst else none
  | lor => if b = some 0 ∨ same then some .fst else if a = some 0 then some .snd else none
  | xor => if same then some (.lit (.num t 0)) else if b = some 0 then some .fst else if a = some 0 then some .snd else none
  | shiftLeft | shiftRight => if b = some 0 then some .fst else if a = some 0 then some (.lit (.num t 0)) else none
  | _ => none

theorem ofNat2_run {f x y r} (k : (ofNat2 f).run [x, y] = some r) : ∃ m n, x = .nat m ∧ y = .nat n ∧ r = f m n := by
  unfold ofNat2 at k
  dsimp only at k
  split at k
  · next e => cases e; cases k; exact ⟨_, _, rfl, rfl, rfl⟩
  · cases k

theorem seen_some {b t x n} (h : seen b t x = some n) : x = .num t n ∧ n < 2 ^ b := by
  unfold seen at h
  split at h
  · split at h
    · next e => cases h; exact ⟨by rw [e.1], e.2⟩
    · cases h
  · cases h

theorem ofNum2_run {b t f x y r} (k : (ofNum2 b t f).run [x, y] = some r) :
    ∃ m n, x = .num t m ∧ y = .num t n ∧ m < 2 ^ b ∧ n < 2 ^ b ∧ r = .num t (f m n % 2 ^ b) := by
  unfold ofNum2 at k
  dsimp only at k
  cases hx : seen b t x with
  | none => rw [hx] at k; cases k
  | some m => cases hy : seen b t y with
    | none => rw [hx, hy] at k; cases k
    | some n =>
      rw [hx, hy] at k; cases k
      exact ⟨m, n, (seen_some hx).1, (seen_some hy).1, (seen_some hx).2, (seen_some hy).2, rfl⟩

theorem NatFn.law_right {f : NatFn} {a b : Option Nat} {same o x y r} (h : f.law a b same = some o) (hx : ∀ n, a = some n → x = .nat n)
    (hy : ∀ n, b = some n → y = .nat n) (hs : same = true → x = y) (k : f.prim.run [x, y] = some r) :
    f.prim.arity = 2 ∧ f.prim.uses = [0, 1] ∧ r = o.of x y := by
  cases f with
  | succ | nextPowerOfTwo | reprFast => cases h
  | _ =>
    refine ⟨rfl, rfl, ?_⟩
    obtain ⟨m, n, rfl, rfl, rfl⟩ := ofNat2_run k
    have hx : ∀ i, a = some i → m = i := fun i e => by have := hx i e; simpa using this
    have hy : ∀ i, b = some i → n = i := fun i e => by have := hy i e; simpa using this
    have hs : same = true → m = n := fun e => by have := hs e; simpa using this
    unfold law at h
    dsimp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         simp only [Out.of, Lit.nat.injEq]
         first
           | (next e => have := hy _ e; subst this; simp)
           | (next e => have := hx _ e; subst this; simp)
           | (next e => rcases e with e | e <;> first
               | (have := hx _ e; subst this; simp)
               | (have := hy _ e; subst this; simp [Nat.mod_one])
               | (have := hs e; subst this; simp))
           | (next e => have := hs e; subst this; simp))

theorem NumFn.law_right {w b t} {f : NumFn} {a c : Option Nat} {same o x y r} (pos : 0 < b) (h : f.law t a c same = some o) (hx : ∀ n, a = some n → x = .num t n)
    (hy : ∀ n, c = some n → y = .num t n) (hs : same = true → x = y) (k : (f.prim w b t).run [x, y] = some r) :
    (f.prim w b t).arity = 2 ∧ (f.prim w b t).uses = [0, 1] ∧ r = o.of x y := by
  have one : 1 < 2 ^ b := Nat.one_lt_two_pow (Nat.ne_of_gt pos)
  cases f with
  | complement | neg | ofNat | ofNatLT | ofNatClamp | toNat | to => cases h
  | _ =>
    refine ⟨rfl, rfl, ?_⟩
    obtain ⟨m, n, rfl, rfl, lm, ln, rfl⟩ := ofNum2_run k
    have hx : ∀ i, a = some i → m = i := fun i e => by have := hx i e; simpa using this
    have hy : ∀ i, c = some i → n = i := fun i e => by have := hy i e; simpa using this
    have hs : same = true → m = n := fun e => by have := hs e; simpa using this
    unfold law at h
    dsimp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         simp only [Out.of, Lit.num.injEq, true_and]
         first
           | (next e => have := hy _ e; subst this; simp [Nat.mod_eq_of_lt lm])
           | (next e => have := hx _ e; subst this; simp [Nat.mod_eq_of_lt ln])
           | (next e => rcases e with e | e <;> first
               | (have := hx _ e; subst this; simp)
               | (have := hy _ e; subst this; simp [Nat.mod_one, Nat.mod_eq_of_lt lm])
               | (have := hs e; subst this; simp [Nat.mod_eq_of_lt lm]))
           | (next e => have := hs e; subst this; simp [Nat.mod_eq_of_lt lm])
           | (next e => have := hs e; subst this; rw [Nat.add_sub_cancel' (Nat.le_of_lt lm)]; exact Nat.mod_self _))

def Lit.nat? : Lit → Option Nat
  | .nat n => some n
  | _ => none
def Lit.num? (t : Glob) : Lit → Option Nat
  | .num t' n => if t' = t then some n else none
  | _ => none

theorem nat?_some {l : Lit} {n} (h : l.nat? = some n) : l = .nat n := by cases l <;> cases h; rfl
theorem num?_some {l : Lit} {t n} (h : l.num? t = some n) : l = .num t n := by
  cases l with
  | num t' m => unfold Lit.num? at h; dsimp only at h; split at h <;> cases h; next e => rw [e]
  | _ => cases h

/-- What the function gives where one doesn't know both arguments. -/
def Fn.law (a b : Option Lit) (same : Bool) : Fn → Option Out
  | nat f => f.law (a.bind Lit.nat?) (b.bind Lit.nat?) same
  | num t f => f.law t (a.bind (Lit.num? t)) (b.bind (Lit.num? t)) same
  | text .append => if a = some (.str "") then some .snd else if b = some (.str "") then some .fst else none
  | _ => none

theorem bits_pos {w t} (h : 0 < w) : 0 < bits w t := by
  unfold bits
  iterate 4 (split; · decide)
  exact h

theorem Fn.law_shape {w} {f : Fn} {a b same o} (h : f.law a b same = some o) : (f.prim w).arity = 2 ∧ (f.prim w).uses = [0, 1] := by
  cases f with
  | nat f => cases f <;> first | (cases h; done) | exact ⟨rfl, rfl⟩
  | num t f => cases f <;> first | (cases h; done) | exact ⟨rfl, rfl⟩
  | text f => cases f <;> first | (cases h; done) | exact ⟨rfl, rfl⟩
  | _ => cases h

theorem Fn.law_right {w} {f : Fn} {a b : Option Lit} {same o x y r} (pos : 0 < w) (h : f.law a b same = some o) (hx : ∀ l, a = some l → x = l)
    (hy : ∀ l, b = some l → y = l) (hs : same = true → x = y) (k : (f.prim w).run [x, y] = some r) : r = o.of x y := by
  cases f with
  | nat f =>
    refine (NatFn.law_right h (fun n e => ?_) (fun n e => ?_) hs k).2.2
    · obtain ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.mp e; rw [hx l h1, nat?_some h2]
    · obtain ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.mp e; rw [hy l h1, nat?_some h2]
  | num t f =>
    refine (NumFn.law_right (bits_pos pos) h (fun n e => ?_) (fun n e => ?_) hs k).2.2
    · obtain ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.mp e; rw [hx l h1, num?_some h2]
    · obtain ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.mp e; rw [hy l h1, num?_some h2]
  | text f =>
    cases f with
    | append =>
      unfold prim TextFn.prim at k
      dsimp only at k
      unfold law at h
      dsimp only at h
      split at k
      · next e =>
        cases e; cases k
        split at h
        · next e => cases h; have := hx _ e; cases this; simp [Out.of]
        · split at h
          · next e => cases h; have := hy _ e; cases this; simp [Out.of]
          · cases h
      · cases k
    | _ => cases h
  | _ => cases h

/-- The term that it is. -/
def Out.term (as : Nat → T) : Out → T
  | fst => as 0
  | snd => as 1
  | lit l => .lit l

/-- **A call that has a value is one of its arguments, or always the same,** by the law. -/
theorem Runs.law {P : Prog} {f w as} {k : Fn} {a b : Option Lit} {same o} (hr : Runs P f (k.prim w)) (pos : 0 < w) (h : k.law a b same = some o)
    (ha : ∀ l, a = some l → Gives P (as 0) (.lit l)) (hb : ∀ l, b = some l → Gives P (as 1) (.lit l)) (hs : same = true → as 0 = as 1)
    (there : Has P (.const f 2 as)) : Eqv P (.const f 2 as) (o.term as) := by
  obtain ⟨v, hv⟩ := there
  have ⟨ar, us⟩ := Fn.law_shape (w := w) h
  have := hr as v
  rw [ar, us] at this
  obtain ⟨_, ls, lits, r, hrun, rfl⟩ := this.mp hv
  cases lits with
  | @cons _ _ x _ hx lits => cases lits with
    | @cons _ _ y _ hy lits =>
      cases lits
      have e := Fn.law_right pos h (fun l e => by have := hx.one (ha l e); simpa using this) (fun l e => by have := hy.one (hb l e); simpa using this)
        (fun e => by have := hx.one (hs e ▸ hy); simpa using this) hrun
      subst e
      cases o with
      | fst => exact hv.same hx
      | snd => exact hv.same hy
      | lit => exact hv.eqv

/-! ### A product with a power of two, and a quotient by one -/

/-- What `n` is a power of two of. -/
def power (n : Nat) : Option Nat := if n = 2 ^ n.log2 then some n.log2 else none

theorem power_some {n k} (h : power n = some k) : n = 2 ^ k := by
  unfold power at h; split at h
  · next e => cases h; exact e
  · cases h

/-- The shift that a product with `l` is, or a quotient by it, and how far. -/
def Fn.shift (l : Lit) : Fn → Option (Fn × Lit)
  | nat .mul => (l.nat?.bind power).map fun k => (nat .shiftLeft, .nat k)
  | nat .div => (l.nat?.bind power).map fun k => (nat .shiftRight, .nat k)
  | num t .mul => ((l.num? t).bind power).map fun k => (num t .shiftLeft, .num t k)
  | num t .div => ((l.num? t).bind power).map fun k => (num t .shiftRight, .num t k)
  | _ => none

theorem ofNat2_of {f : Nat → Nat → Lit} {m n} : (ofNat2 f).run [.nat m, .nat n] = some (f m n) := rfl
theorem ofNum2_of {b t f m n} (hm : m < 2 ^ b) (hn : n < 2 ^ b) : (ofNum2 b t f).run [.num t m, .num t n] = some (.num t (f m n % 2 ^ b)) := by
  unfold ofNum2 seen; dsimp only
  rw [ite_eq_left (show t = t ∧ m < 2 ^ b from ⟨rfl, hm⟩), ite_eq_left (show t = t ∧ n < 2 ^ b from ⟨rfl, hn⟩)]; rfl

theorem Fn.shift_shape {w} {f f' : Fn} {l l'} (h : f.shift l = some (f', l')) : (f.prim w).arity = 2 ∧ (f.prim w).uses = [0, 1] ∧
    (f'.prim w).arity = 2 ∧ (f'.prim w).uses = [0, 1] := by
  cases f with
  | nat f => cases f <;> first
    | (cases h; done)
    | (obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; exact ⟨rfl, rfl, rfl, rfl⟩)
  | num t f => cases f <;> first
    | (cases h; done)
    | (obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; exact ⟨rfl, rfl, rfl, rfl⟩)
  | _ => cases h

theorem Fn.shift_right {w} {f f' : Fn} {l l' x r} (h : f.shift l = some (f', l')) (k : (f.prim w).run [x, l] = some r) : (f'.prim w).run [x, l'] = some r := by
  cases f with
  | nat f =>
    cases f <;> first
      | (cases h; done)
      | (obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.mp h
         obtain ⟨n, hn, hp⟩ := Option.bind_eq_some_iff.mp hj
         cases e
         have := nat?_some hn; subst this
         have := power_some hp; subst this
         obtain ⟨m, n, rfl, e, rfl⟩ := ofNat2_run k
         cases e
         refine ofNat2_of.trans ?_
         simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow])
  | num t f =>
    cases f <;> first
      | (cases h; done)
      | (obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.mp h
         obtain ⟨n, hn, hp⟩ := Option.bind_eq_some_iff.mp hj
         cases e
         have := num?_some hn; subst this
         have := power_some hp; subst this
         obtain ⟨m, n, rfl, e, hm, hn, rfl⟩ := ofNum2_run k
         cases e
         have hj : j < bits w t := (Nat.pow_lt_pow_iff_right (by omega)).mp hn
         refine (ofNum2_of hm (Nat.lt_trans Nat.lt_two_pow_self hn)).trans ?_
         simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hj])
  | _ => cases h

/-- **A product with a power of two that has a value is that shift,** and a quotient by one. -/
theorem Runs.shift {P : Prog} {f f' w as l l'} {k k' : Fn} (hr : Runs P f (k.prim w)) (hr' : Runs P f' (k'.prim w)) (h : k.shift l = some (k', l'))
    (hb : Gives P (as 1) (.lit l)) {bs : Nat → T} (h0 : bs 0 = as 0) (h1 : bs 1 = .lit l') (there : Has P (.const f 2 as)) :
    Eqv P (.const f 2 as) (.const f' 2 bs) := by
  obtain ⟨v, hv⟩ := there
  have ⟨ar, us, ar', us'⟩ := Fn.shift_shape (w := w) h
  have a := hr as v
  rw [ar, us] at a
  obtain ⟨_, ls, lits, r, hrun, rfl⟩ := a.mp hv
  cases lits with
  | @cons _ _ x _ hx lits => cases lits with
    | @cons _ _ y _ hy lits =>
      cases lits
      have := hy.one hb
      cases this
      have b := hr' bs (.lit r)
      rw [ar', us'] at b
      refine hv.same (b.mpr ⟨fun i hi => ?_, [x, l'], ?_, r, Fn.shift_right h hrun, rfl⟩)
      · match i, hi with
        | 0, _ => rw [h0]; exact ⟨_, hx⟩
        | 1, _ => rw [h1]; exact ⟨_, lit_self⟩
      · exact .cons (h0 ▸ hx) (.cons (by rw [h1]; exact lit_self) .nil)

/-- And so is one that has it in the first place. -/
def Fn.turns : Fn → Bool
  | nat .mul | num _ .mul => true
  | _ => false

theorem Fn.turns_shape {w} {f : Fn} (h : f.turns = true) : (f.prim w).arity = 2 ∧ (f.prim w).uses = [0, 1] := by
  cases f with
  | nat f => cases f <;> first | (cases h; done) | exact ⟨rfl, rfl⟩
  | num t f => cases f <;> first | (cases h; done) | exact ⟨rfl, rfl⟩
  | _ => cases h

theorem Fn.turns_right {w} {f : Fn} {x y r} (h : f.turns = true) (k : (f.prim w).run [x, y] = some r) : (f.prim w).run [y, x] = some r := by
  cases f with
  | nat f =>
    cases f <;> first
      | (cases h; done)
      | (obtain ⟨m, n, rfl, rfl, rfl⟩ := ofNat2_run k; exact ofNat2_of.trans (by rw [Nat.mul_comm]))
  | num t f =>
    cases f <;> first
      | (cases h; done)
      | (obtain ⟨m, n, rfl, rfl, hm, hn, rfl⟩ := ofNum2_run k; exact (ofNum2_of hn hm).trans (by rw [Nat.mul_comm]))
  | _ => cases h

/-- The two factors may change places. -/
theorem Runs.turn {P : Prog} {f w as} {k : Fn} (hr : Runs P f (k.prim w)) (h : k.turns = true) {bs : Nat → T} (h0 : bs 0 = as 1) (h1 : bs 1 = as 0)
    (there : Has P (.const f 2 as)) : Eqv P (.const f 2 as) (.const f 2 bs) := by
  obtain ⟨v, hv⟩ := there
  have ⟨ar, us⟩ := Fn.turns_shape (w := w) h
  have a := hr as v
  rw [ar, us] at a
  obtain ⟨_, ls, lits, r, hrun, rfl⟩ := a.mp hv
  cases lits with
  | @cons _ _ x _ hx lits => cases lits with
    | @cons _ _ y _ hy lits =>
      cases lits
      have b := hr bs (.lit r)
      rw [ar, us] at b
      refine hv.same (b.mpr ⟨fun i hi => ?_, [y, x], ?_, r, Fn.turns_right h hrun, rfl⟩)
      · match i, hi with
        | 0, _ => rw [h0]; exact ⟨_, hy⟩
        | 1, _ => rw [h1]; exact ⟨_, hx⟩
      · exact .cons (h0 ▸ hy) (.cons (h1 ▸ hx) .nil)

/-! ### The number after one, and the one before -/

theorem Runs.sub {P : Prog} {f w as n} (hr : Runs P f ((Fn.nat .sub).prim w)) (there : ∀ i, i < 2 → Has P (as i)) (h0 : Gives P (as 0) (.lit (.nat (n + 1))))
    (h1 : Gives P (as 1) (.lit (.nat 1))) : Gives P (.const f 2 as) (.lit (.nat n)) :=
  (hr as _).mpr ⟨there, _, .cons h0 (.cons h1 .nil), _, rfl, rfl⟩

/-- `Nat.add x 1` gives something for numbers alone, and that's the next one. -/
theorem Runs.add {P : Prog} {f w as v} (hr : Runs P f ((Fn.nat .add).prim w)) (h1 : Gives P (as 1) (.lit (.nat 1))) :
    Gives P (.const f 2 as) v ↔ ∃ n, Gives P (as 0) (.lit (.nat n)) ∧ v = .lit (.nat (n + 1)) := by
  refine (hr as v).trans ⟨fun ⟨_, ls, lits, r, hrun, e⟩ => ?_, fun ⟨n, h, e⟩ => ⟨fun i hi => ?_, _, .cons h (.cons h1 .nil), _, rfl, e⟩⟩
  · cases lits with
    | @cons _ _ x _ hx lits => cases lits with
      | @cons _ _ y _ hy lits =>
        cases lits
        cases hy.one h1
        obtain ⟨m, n, rfl, e', rfl⟩ := ofNat2_run hrun
        cases e'
        exact ⟨m, hx, e⟩
  · match i, hi with
    | 0, _ => exact ⟨_, h⟩
    | 1, _ => exact ⟨_, h1⟩

/-! ### Comparisons -/

inductive Cmp where
  | eq | lt | le
  deriving DecidableEq, Repr

def Cmp.on (a b : Nat) : Cmp → Bool
  | eq => a == b
  | lt => a < b
  | le => a ≤ b

/-- What's compared. -/
inductive Kind where
  | nat
  | num (t : Glob)
  | text
  deriving DecidableEq, Repr

/-- A function that compares two literals. -/
structure Test where
  kind : Kind
  cmp : Cmp
  /-- Whether it gives a `Decidable`, not a `Bool`. -/
  dec : Bool
  deriving DecidableEq, Repr

def Test.run (t : Test) : Lit → Lit → Option Bool
  | .nat a, .nat b => if t.kind = .nat then some (t.cmp.on a b) else none
  -- (a word of 32 bits doesn't have a larger one)
  | .num k a, .num k' b => if t.kind = .num k ∧ k' = k ∧ (k = USz → a < 2 ^ 32 ∧ b < 2 ^ 32) then some (t.cmp.on a b) else none
  | .str a, .str b => if t.kind = .text ∧ t.cmp = .eq then some (a == b) else none
  | _, _ => none

/-- `true` and `false`, and what a `Decidable` is made of, where there are any. -/
structure Truth where
  no : Glob
  yes : Glob
  intro : Option Glob

def Truth.bool (N : Truth) (b : Bool) : T := .const (if b then N.yes else N.no) 0 fun _ => .none
/-- What a comparison gives. -/
def Truth.term (N : Truth) (dec b : Bool) : T := match dec, N.intro with
  | true, some c => .const c 3 fun | 1 => N.bool b | _ => .erased
  | _, _ => N.bool b

/-! ### Arrays that are written out -/

/-- The names that `#[a, b]` is made with, those that there are. -/
structure Arrays where
  toArray : Glob
  mkEmpty : Glob
  push : Option Glob
  nil : Glob
  cons : Option Glob

/-- `t` is the list of these. -/
inductive ListOf (P : Prog) (N : Arrays) : List T → T → Prop where
  | nil {n as t} (h : Eqv P t (.const N.nil n as)) : ListOf P N [] t
  | cons {c as xs t} (hc : N.cons = some c) (h : Eqv P t (.const c 3 as)) (r : ListOf P N xs (as 2)) : ListOf P N (as 1 :: xs) t

/-- `t` makes an array of these: an empty one, and one after the other is put there. -/
inductive Pushed (P : Prog) (N : Arrays) : List T → T → Prop where
  | empty {as} (h : ∀ i, i < 2 → Has P (as i)) : Pushed P N [] (.const N.mkEmpty 2 as)
  | push {f as xs} (hf : N.push = some f) (h : ∀ i, i < 3 → Has P (as i)) (r : Pushed P N xs (as 1)) : Pushed P N (xs ++ [as 2]) (.const f 3 as)

/-- What's taken for granted of arrays: these can be made, and `List.toArray` gives the same. -/
structure Arrays.Right (P : Prog) (N : Arrays) : Prop where
  has {xs t} : Pushed P N xs t → Has P t
  same {xs as t} : (∀ i, i < 2 → Has P (as i)) → ListOf P N xs (as 1) → Pushed P N xs t → Eqv P (.const N.toArray 2 as) t

end Lcnf
