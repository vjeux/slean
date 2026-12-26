-- by-definition: stock Lean's answer isn't asked
/-!
A function with `@[specialize]` gets a copy for what a call gives it, and another call with the same takes the same copy. A copy is found by
a key that doesn't say all: which of the function's parameters were given, an alternative of a `match` beside the default one, and the
types of what a call has from outside. So slean's compiler gave a call a copy made for another one: a program exchanged two functions, or
counted a number for a constructor.
-/

/-! Which parameters: `loop` is copied once for its last function alone and once for the one before. -/
def Rd (α : Type) : Type := (Nat → Nat) → α
instance : Monad Rd where
  pure a := fun _ => a
  bind x f := fun r => f (x r) r
def ask : Rd (Nat → Nat) := fun r => r
def loop [Monad m] (env : m (Nat → Nat)) : Nat → (Nat → Nat) → m Nat
  | 0, k => do let r ← env; return k 1 * 10 + r 1
  | n+1, k => loop env n (k ∘ k)
def both (k r : Nat → Nat) : Nat × Rd Nat := (loop ask 0 k r, loop ask 0 (· + 5))
def given : Nat := loop ask 0 (· + 3) (· + 5)
def givenDeep : Nat := loop ask 2 (· * 3) (· + 1)

/-! An alternative or the default one: `cases x (T.c v)` is either of them. -/
inductive T (n : Nat) where
  | a | b | c
def Val (b : Bool) : Type := match b with | true => Nat | false => T 42
@[specialize, noinline] def apply {α : Type} (f : T 42 → α) (x : T 42) : α := f x
@[noinline] def byDefault (b : Bool) (hb : b = false) (g : Nat → Val b) : Val b :=
  let third : T 42 := T.c
  let v : Val b := hb ▸ third
  apply (fun x => match x with | T.a => g 1 | T.b => g 2 | _ => v) T.c
@[noinline] def byName (b : Bool) (hb : b = true) (g : Nat → Val b) : Val b :=
  let n : Nat := 42
  let v : Val b := hb ▸ n
  apply (fun x => match x with | T.a => g 1 | T.b => g 2 | T.c => v) T.c
def named : Nat := byName true rfl (fun n => n)

/-! The types of what's from outside: `v` is a byte by a hypothesis in one, a number in the other. -/
@[noinline] def far (n : Nat) : Nat := n + 2 ^ 70
@[specialize, noinline] def applied (f : Nat → Nat) (x : Nat) : Nat := f x
@[noinline] def odd (h : (Nat → Nat) = (Nat → UInt8)) (h2 : UInt8 = Nat) : Nat :=
  let one : Nat := 1
  let f : Nat → UInt8 := h ▸ far
  let v : UInt8 := f one
  applied (fun _ => h2 ▸ v) 1
@[noinline] def usual (_ : Unit) : Nat :=
  let one : Nat := 1
  let v : Nat := far one
  applied (fun _ => v) 1

/-! The type of a `match` in what's given, which the key doesn't say: a byte by a hypothesis, or a number. -/
@[noinline] def run (f : Nat → Nat) (x : Nat) : Nat := f x
@[specialize, noinline] def ran (f : Nat → Nat) (x : Nat) : Nat := run f x
@[noinline] def oddMatch (h : Nat = UInt8) (h' : (Nat → UInt8) = (Nat → Nat)) : Nat :=
  ran (h' ▸ (fun x => match x with | 0 => h ▸ far 1 | _+1 => h ▸ far 2 : Nat → UInt8)) 1
@[noinline] def usualMatch (_ : Unit) : Nat :=
  ran (fun x => match x with | 0 => far 1 | _+1 => far 2) 1

/-! The default alternative with a value that takes a `match`: `cases x (T.c (cases s 7 …))` is either of them, too. -/
@[noinline] def seed (_ : Unit) : Nat := 9
def step (y : Nat) : Nat := match y with | 0 => 7 | n+1 => n
def ValOf (b : Bool) : Type := match b with | true => Nat | false => T (step (seed ()))
@[noinline] def byDefaultOf (b : Bool) (hb : b = false) (g : Nat → ValOf b) (k : Nat) : Nat × ValOf b :=
  let s := seed ()
  let step' : Nat → Nat := fun y => match y with | 0 => 7 | n+1 => n
  let third : T (step' s) := T.c
  let v : ValOf b := hb ▸ (third : T (step (seed ())))
  (step' k, apply (fun x => match x with | T.a => g 1 | T.b => g 2 | _ => v) T.c)
@[noinline] def byNameOf (b : Bool) (hb : b = true) (g : Nat → ValOf b) : ValOf b :=
  let s := seed ()
  apply (fun x => match x with | T.a => g 1 | T.b => g 2 | T.c => (hb ▸ (match s with | 0 => 7 | n+1 => n : Nat) : ValOf b)) T.c
def namedOf : Nat := byNameOf true rfl (fun n => n)

/-! The same with a character, whose number a copy's code can write down as `UInt32`. The other alternative can't be a value. -/
inductive TC (c : Char) where
  | a | c
def ValC (b : Bool) : Type := match b with | true => Char | false => TC 'q'
@[specialize, noinline] def applyC {α : Type} (f : (x : TC 'q') → x ≠ TC.a → α) (x : TC 'q') (h : x ≠ TC.a) : α := f x h
@[noinline] def byDefaultC (b : Bool) (hb : b = false) : ValC b :=
  let third : TC 'q' := TC.c
  let v : ValC b := hb ▸ third
  applyC (fun x hx => match x, hx with
    | TC.a, hx => (False.elim (hx rfl) : TC 'q' = ValC b) ▸ (TC.a : TC 'q')
    | _, _ => v) TC.c (by intro h; cases h)
@[noinline] def byNameC (b : Bool) (hb : b = true) : ValC b :=
  let n : Char := 'q'
  let v : ValC b := hb ▸ n
  applyC (fun x hx => match x, hx with
    | TC.a, hx => (False.elim (hx rfl) : TC 'q' = ValC b) ▸ (TC.a : TC 'q')
    | TC.c, _ => v) TC.c (by intro h; cases h)
def namedC : Char := byNameC true rfl

/-! A name that the key has for a `match`: a function `cases` of one's own. -/
@[noinline] def cases (n k : Nat) : Nat := n * 100 + k
@[specialize, noinline] def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)
@[noinline] def byCall (n : Nat) : Nat := twice (fun x => cases x 3) n
@[noinline] def byMatch (n : Nat) : Nat := twice (fun x => match x with | 0 => 3 | k+1 => k) n

/-! Two calls that say the same take one copy. -/
@[specialize, noinline] def shared (f : Nat → Nat) (xs : List Nat) : List Nat := xs.map f
def first (xs : List Nat) : List Nat := shared (fun x => x * 7 + 1) xs
def second (xs : List Nat) : List Nat := shared (fun y => y * 7 + 1) (xs ++ xs)

theorem given_eq : given = 46 := by decide
theorem givenDeep_eq : givenDeep = 812 := by decide
theorem named_eq : named = 42 := rfl
theorem usual_eq : usual () = 2 ^ 70 + 1 := rfl
theorem usualMatch_eq : usualMatch () = 2 ^ 70 + 2 := rfl
theorem namedOf_eq : namedOf = 8 := rfl
theorem namedC_eq : namedC = 'q' := rfl

def main : IO Unit := do
  IO.println s!"{given} {givenDeep} {(both (· + 1) (· + 2)).1} {(both (· + 1) (· + 2)).2 (· + 7)}"
  IO.println s!"{named} {match byDefault false rfl (fun _ => T.a) with | T.a => "a" | T.b => "b" | T.c => "c"}"
  IO.println s!"{usual ()} {byCall 2} {byMatch 9} {byMatch 1} {first [1, 2]} {second [3]}"
  IO.println s!"{usualMatch ()} {namedOf} {namedC.toNat}"
#eval main
