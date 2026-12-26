/-!
# The compiler's code between its passes (LCNF), and what it does

`Code` is what Lean's compiler has between `toLCNF` and `toImpure`: `let`s, local functions, join points, `cases`. A program is worked out as
the machine does it: a `let`'s value is there before what comes after it, and so are the arguments of a call and the fields of a
constructor.
-/

namespace Lcnf

/-- A variable, by its number in its function. -/
abbrev Var := Nat
/-- A function, a constructor or a type, by its number. -/
abbrev Glob := Nat

inductive Lit where
  | nat (n : Nat)
  | str (s : String)
  /-- A number of a fixed width, or a character. -/
  | num (type : Glob) (n : Nat)
  deriving DecidableEq, Repr, Hashable

inductive Arg where
  | var (x : Var)
  | erased
  deriving DecidableEq, Repr, Hashable

inductive Val where
  | lit (l : Lit)
  /-- A type, a proof, or what else no program has. -/
  | erased
  /-- The field `i` (the parameters of the constructor aren't counted). -/
  | proj (i : Nat) (x : Var)
  /-- A call, a constructor's too. -/
  | const (f : Glob) (as : List Arg)
  | app (x : Var) (as : List Arg)
  deriving DecidableEq, Repr, Hashable

inductive Code where
  | let_ (x : Var) (v : Val) (k : Code)
  /-- A local function, or (`jp`) a join point. -/
  | func (jp : Bool) (x : Var) (ps : List Var) (b k : Code)
  | jmp (j : Var) (as : List Arg)
  /-- `alts` is one of the last three. -/
  | cases (type : Glob) (x : Var) (alts : Code)
  | ret (x : Var)
  | unreach
  /-- The alternative for the constructor `c`, whose fields are `ys`, and the others. -/
  | alt (c : Glob) (ys : List Var) (b rest : Code)
  | rest (b : Code)
  | none
  deriving DecidableEq, Repr, Hashable

def Val.uses : Val → Var → Prop
  | .lit _ | .erased => fun _ => False
  | .proj _ x => (· = x)
  | .const _ as => fun y => .var y ∈ as
  | .app x as => fun y => y = x ∨ .var y ∈ as

/-- Whether the code needs what `y` stands for. -/
def Code.uses : Code → Var → Prop
  | .let_ x v k => fun y => v.uses y ∨ (y ≠ x ∧ k.uses y)
  | .func _ x ps b k => fun y => (y ∉ ps ∧ b.uses y) ∨ (y ≠ x ∧ k.uses y)
  | .jmp j as => fun y => y = j ∨ .var y ∈ as
  | .cases _ x alts => fun y => y = x ∨ alts.uses y
  | .ret x => (· = x)
  | .alt _ ys b more => fun y => (y ∉ ys ∧ b.uses y) ∨ more.uses y
  | .rest b => b.uses
  | .unreach | .none => fun _ => False

/-- A look at a variable `x`, whether it's as its type says: -/
inductive Look where
  /-- a function of so many arguments at least; -/
  | fn (n : Nat) (x : Var)
  /-- made by `c`, the one constructor of its type; -/
  | made (type c : Glob) (x : Var)
  /-- made by one of the constructors of its type, by a function that looks at that; -/
  | kind (f : Glob) (x : Var)
  /-- and then `y` stands for its field `i`, to be looked at in its turn. -/
  | part (y : Var) (i : Nat) (x : Var)
  /-- Or at the constant `c`, which has no arguments: that it's there. (It was worked out when the program began.) -/
  | there (y : Var) (c : Glob)
  /-- Or at what a call gives that is an instance of a class: that it gives one. -/
  | inst (y : Var) (v : Val)

def Look.code (check : Nat → Glob) (k : Code) : Look → Code
  | .fn n x => .let_ x (.const (check n) [.var x]) k
  | .made t c x => .cases t x (.alt c [] k .none)
  | .kind f x => .let_ x (.const f [.var x]) k
  | .part y i x => .let_ y (.proj i x) k
  | .there y c => .let_ y (.const c []) k
  | .inst y v => .let_ y v k

/-- The code `k` after the looks at each of these variables. -/
def Code.guard (check : Nat → Glob) (looks : Var → List Look) (xs : List Var) (k : Code) : Code :=
  (xs.flatMap looks).foldr (fun l k => l.code check k) k

/-- The code, with these looks where a variable gets its value. (Taken for granted is that none of them
fails. In code that never runs that can be false: a type may hold there by a hypothesis alone.) -/
def Code.typed (check : Nat → Glob) (looks : Var → List Look) : Code → Code
  | .let_ x v k => .let_ x v ((k.typed check looks).guard check looks [x])
  | .func jp x ps b k => .func jp x ps ((b.typed check looks).guard check looks ps) (k.typed check looks)
  | .cases t x alts => .cases t x (alts.typed check looks)
  | .alt c ys b r => .alt c ys ((b.typed check looks).guard check looks ys) (r.typed check looks)
  | .rest b => .rest (b.typed check looks)
  | c => c

/-- A term without free variables: a value, or what gives one. Arguments are given as how many there are and which one is where. -/
inductive T where
  | lit (l : Lit)
  | erased
  /-- It never gives a value. -/
  | none
  | proj (i : Nat) (t : T)
  | const (f : Glob) (n : Nat) (as : Nat → T)
  | app (t : T) (n : Nat) (as : Nat → T)
  /-- A jump to a join point without parameters. -/
  | enter (t : T)
  /-- A local function, with what its code's variables stand for. -/
  | clo (σ : Var → T) (ps : List Var) (b : Code)
  /-- What the code gives. -/
  | run (σ : Var → T) (c : Code)

/-- What a term does next. -/
inductive Frame where
  /-- It's a value. -/
  | done
  | next (t : T)
  /-- It needs the value of `s`, and goes on with it. -/
  | ask (s : T) (k : T → T)

/-- A program: what its functions are, and what doesn't differ between two versions of it. -/
structure Prog where
  /-- How many arguments a function takes, and its code where it has some. -/
  arity : Glob → Nat
  body : Glob → Option (List Var × Code)
  /-- How many parameters a constructor has, and how many fields. What the parameters are nobody sees. -/
  ctor : Glob → Option (Nat × Nat)
  zero : Glob
  succ : Glob
  /-- What a function without code does with its arguments: the runtime's, C's, or one that nobody looks into. It can go on with a call of any
  name, so with one that says how far it has come. -/
  ext : Glob → (Nat → T) → Frame

def set (σ : Var → T) (x : Var) (t : T) : Var → T := fun y => if y = x then t else σ y

/-- `σ`, with the first of `xs` standing for `as 0`, and so on. -/
def bind (σ : Var → T) : List Var → (Nat → T) → Var → T
  | [], _ => σ
  | x :: xs, as => bind (set σ x (as 0)) xs fun i => as (i + 1)

def arg (σ : Var → T) : Arg → T
  | .var x => σ x
  | .erased => .erased

def args (σ : Var → T) : List Arg → Nat → T
  | [], _ => .none
  | a :: _, 0 => arg σ a
  | _ :: as, i + 1 => args σ as i

def val (σ : Var → T) : Val → T
  | .lit l => .lit l
  | .erased => .erased
  | .proj i x => .proj i (σ x)
  | .const f as => .const f as.length (args σ as)
  | .app x as => .app (σ x) as.length (args σ as)

/-- These arguments after those. -/
def more (m : Nat) (as bs : Nat → T) : Nat → T := fun i => if i < m then as i else bs (i - m)

/-- The first `n` of these. -/
def cut (n : Nat) (as : Nat → T) : Nat → T := fun i => if i < n then as i else .none

def nowhere : Var → T := fun _ => .none

variable (P : Prog)

/-- The value `v` given these arguments. -/
def apply (v : T) (n : Nat) (as : Nat → T) : T := if n = 0 then v else match v with
  | .clo σ (p :: ps) b =>
    if n < (p :: ps).length then .clo (bind σ ((p :: ps).take n) as) ((p :: ps).drop n) b
    else if n = (p :: ps).length then .run (bind σ (p :: ps) as) b
    else .app (.run (bind σ (p :: ps) as) b) (n - (p :: ps).length) fun i => as ((p :: ps).length + i)
  | .const f m bs => match P.ctor f with
    | some _ => .none
    | Option.none => .const f (m + n) (more m bs as)
  | .erased => .erased
  | _ => .none

def into (v : T) : T := match v with
  | .clo σ [] b => .run σ b
  | _ => .none

/-- The field `i` of the value `v`. -/
def field (i : Nat) (v : T) : T := match v with
  | .const c _ as => match P.ctor c with
    | some (p, k) => if i < k then as (p + i) else .none
    | Option.none => .none
  | .lit (.nat (n + 1)) => if i = 0 then .lit (.nat n) else .none
  | .erased => .erased
  | _ => .none

/-- What the alternative for the constructor `c` gives, the fields being those of `s`. -/
def pick (σ : Var → T) (s : T) (c : Glob) : Code → T
  | .alt d ys b rest => if c = d then .run (bind σ ys fun i => .proj i s) b else pick σ s c rest
  | .rest b => .run σ b
  | _ => .none

/-- The constructor of a value. A number is one, too. -/
def con (v : T) : Option Glob := match v with
  | .const c _ _ => (P.ctor c).map fun _ => c
  | .lit (.nat 0) => some P.zero
  | .lit (.nat (_ + 1)) => some P.succ
  | _ => Option.none

/-- What a `cases` on `s`, whose value is `v`, gives. -/
def choose (σ : Var → T) (s : T) (alts : Code) (v : T) : T := match con P v with
  | some c => pick σ s c alts
  | Option.none => .none

/-- (What a function without code gives is made of constructors and numbers, or is a function: never the call itself.) -/
def Frame.on : Frame → Frame
  | .done => .next .none
  | f => f

def step (σ : Var → T) : Code → Frame
  | .let_ x v k => .ask (val σ v) fun u => .run (set σ x u) k
  | .func _ x ps b k => .next (.run (set σ x (.clo σ ps b)) k)
  | .jmp j [] => .next (.enter (σ j))
  | .jmp j (a :: as) => .next (.app (σ j) (as.length + 1) (args σ (a :: as)))
  | .cases _ x alts => .ask (σ x) (choose P σ (σ x) alts)
  | .ret x => .next (σ x)
  | _ => .next .none

def frame : T → Frame
  | .lit _ | .erased | .clo .. => .done
  | .none => .next .none
  | .proj i t => .ask t (field P i)
  | .app t n as => .ask t fun v => apply P v n as
  | .enter t => .ask t into
  | .run σ c => step P σ c
  | .const f n as => match P.ctor f with
    | some (p, k) => if n = p + k then .done else .next .none
    | Option.none =>
      if n < P.arity f then .done
      else if n = P.arity f then match P.body f with
        | some (ps, b) => .next (.run (bind nowhere ps (cut n as)) b)
        | Option.none => (P.ext f (cut n as)).on
      else .next (.app (.const f (P.arity f) as) (n - P.arity f) fun i => as (P.arity f + i))

/-- What has to have a value before anything else is done. -/
def T.needs : T → Nat × (Nat → T)
  | .const _ n as | .app _ n as => (n, as)
  | _ => (0, fun _ => .none)

/-- The value of a term, if it's there after so many steps, one below the other. -/
def ev : Nat → T → Option T
  | 0, _ => Option.none
  | n + 1, t =>
    if (List.range t.needs.1).all fun i => (ev n (t.needs.2 i)).isSome then
      match frame P t with
      | .done => some t
      | .next t => ev n t
      | .ask s k => match ev n s with
        | some v => ev n (k v)
        | Option.none => Option.none
    else Option.none

/-- The term `t` has the value `v`. -/
def Gives (t v : T) : Prop := ∃ n, ev P n t = some v

def Has (t : T) : Prop := ∃ v, Gives P t v

/-- What the term needs is there. -/
def Ready (t : T) : Prop := ∀ i, i < t.needs.1 → Has P (t.needs.2 i)

/-! ### Its first properties -/

variable {P}

theorem ev_succ {n t v} : ev P (n + 1) t = some v ↔ (∀ i, i < t.needs.1 → ∃ u, ev P n (t.needs.2 i) = some u) ∧
    match frame P t with
    | .done => v = t
    | .next u => ev P n u = some v
    | .ask s k => ∃ u, ev P n s = some u ∧ ev P n (k u) = some v := by
  conv => lhs; unfold ev
  have all : ((List.range t.needs.1).all fun i => (ev P n (t.needs.2 i)).isSome) = true ↔
      ∀ i, i < t.needs.1 → ∃ u, ev P n (t.needs.2 i) = some u := by
    rw [List.all_eq_true]
    exact ⟨fun h i hi => Option.isSome_iff_exists.mp (h i (List.mem_range.mpr hi)),
      fun h i hi => Option.isSome_iff_exists.mpr (h i (List.mem_range.mp hi))⟩
  split
  · next h =>
    have h := all.mp h
    cases hf : frame P t with
    | done => exact ⟨fun e => ⟨h, (Option.some.inj e).symm⟩, fun e => congrArg some e.2.symm⟩
    | next u => exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩
    | ask s k =>
      show (match ev P n s with | some v => ev P n (k v) | Option.none => Option.none) = some v ↔
        _ ∧ ∃ u, ev P n s = some u ∧ ev P n (k u) = some v
      cases ev P n s with
      | none => exact ⟨fun e => (nomatch e), fun ⟨_, u, hu, _⟩ => (nomatch hu)⟩
      | some u => exact ⟨fun e => ⟨h, u, rfl, e⟩, fun ⟨_, u', hu, e⟩ => by cases hu; exact e⟩
  · next h => exact ⟨fun e => (nomatch e), fun e => absurd (all.mpr e.1) h⟩

theorem ev_more : ∀ {n t v}, ev P n t = some v → ev P (n + 1) t = some v
  | 0, _, _, h => by cases h
  | n + 1, t, v, h => by
    have ⟨r, h⟩ := ev_succ.mp h
    refine ev_succ.mpr ⟨fun i hi => (r i hi).imp fun _ => ev_more, ?_⟩
    cases hf : frame P t with
    | done => rw [hf] at h; exact h
    | next u => rw [hf] at h; exact ev_more h
    | ask s k =>
      rw [hf] at h
      obtain ⟨u, hs, hu⟩ := h
      exact ⟨u, ev_more hs, ev_more hu⟩

theorem ev_le {n m t v} (h : ev P n t = some v) (l : n ≤ m) : ev P m t = some v := by
  induction l with
  | refl => exact h
  | step _ ih => exact ev_more ih

theorem Gives.one {t v w} (h : Gives P t v) (k : Gives P t w) : v = w := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, k⟩ := k
  exact Option.some.inj ((ev_le h (Nat.le_max_left n m)).symm.trans (ev_le k (Nat.le_max_right n m)))

/-- So many steps are enough for all of these. -/
theorem enough {as : Nat → T} : ∀ {m : Nat}, (∀ i, i < m → Has P (as i)) → ∃ n, ∀ i, i < m → ∃ u, ev P n (as i) = some u
  | 0, _ => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, h => by
    obtain ⟨n, hn⟩ := enough fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨u, k, hk⟩ := h m (Nat.lt_succ_self m)
    refine ⟨max n k, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact (hn i hi).imp fun _ h => ev_le h (Nat.le_max_left n k)
    · exact ⟨u, ev_le hk (Nat.le_max_right n k)⟩

/-- What a term gives, by its next step. -/
theorem gives_iff {t v} : Gives P t v ↔ Ready P t ∧ match frame P t with
    | .done => v = t
    | .next u => Gives P u v
    | .ask s k => ∃ u, Gives P s u ∧ Gives P (k u) v := by
  constructor
  · rintro ⟨n, h⟩
    cases n with
    | zero => cases h
    | succ n =>
      have ⟨r, h⟩ := ev_succ.mp h
      refine ⟨fun i hi => (r i hi).imp fun _ h => ⟨n, h⟩, ?_⟩
      cases hf : frame P t with
      | done => rw [hf] at h; exact h
      | next u => rw [hf] at h; exact ⟨n, h⟩
      | ask s k =>
        rw [hf] at h
        obtain ⟨u, hs, hu⟩ := h
        exact ⟨u, ⟨n, hs⟩, ⟨n, hu⟩⟩
  · rintro ⟨r, h⟩
    obtain ⟨m, hm⟩ := enough r
    cases hf : frame P t with
    | done => rw [hf] at h; exact ⟨m + 1, ev_succ.mpr ⟨hm, by rw [hf]; exact h⟩⟩
    | next u =>
      rw [hf] at h
      obtain ⟨n, h⟩ := h
      refine ⟨max m n + 1, ev_succ.mpr ⟨fun i hi => (hm i hi).imp fun _ h => ev_le h (Nat.le_max_left m n), ?_⟩⟩
      rw [hf]; exact ev_le h (Nat.le_max_right m n)
    | ask s k =>
      rw [hf] at h
      obtain ⟨u, ⟨n, hs⟩, ⟨n', hu⟩⟩ := h
      refine ⟨max m (max n n') + 1, ev_succ.mpr ⟨fun i hi => (hm i hi).imp fun _ h => ev_le h (Nat.le_max_left _ _), ?_⟩⟩
      rw [hf]
      exact ⟨u, ev_le hs (Nat.le_trans (Nat.le_max_left n n') (Nat.le_max_right _ _)),
        ev_le hu (Nat.le_trans (Nat.le_max_right n n') (Nat.le_max_right _ _))⟩

theorem ev_done : ∀ {n t v}, ev P n t = some v → frame P v = .done ∧ Ready P v
  | 0, _, _, h => by cases h
  | n + 1, t, v, h => by
    have ⟨r, h⟩ := ev_succ.mp h
    cases hf : frame P t with
    | done => rw [hf] at h; cases h; exact ⟨hf, fun i hi => (r i hi).imp fun _ h => ⟨n, h⟩⟩
    | next u => rw [hf] at h; exact ev_done h
    | ask s k => rw [hf] at h; obtain ⟨u, _, hu⟩ := h; exact ev_done hu

theorem Gives.done {t v} (h : Gives P t v) : frame P v = .done := have ⟨_, h⟩ := h; (ev_done h).1

/-- A value gives itself. -/
theorem Gives.self {t v} (h : Gives P t v) : Gives P v v :=
  have ⟨_, h⟩ := h
  have ⟨d, r⟩ := ev_done h
  gives_iff.mpr ⟨r, by rw [d]⟩

theorem not_none {v} : ¬ Gives P .none v := by
  rintro ⟨n, h⟩
  induction n with
  | zero => cases h
  | succ n ih => exact ih (ev_succ.mp h).2

end Lcnf
