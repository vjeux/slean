/-!
# What the rules' machine says is so (`engines/slean-kernel/src/rules/run.rs`)

The kernel asks whether a closed `Bool` is `true`. The machine runs it as a program: a heap of objects, a stack of the functions' variables, and what waits for a value. Proved here is
that where it ends with `true` the question's term equals `Bool.true` for the kernel (`answers`), whatever program it runs, if each place of that program does what's said of it
(`Program.Right`: the maker's half).

**The one idea:** every object stands for one term, the one that it was made of, from when it's made for as long as the machine lives. What becomes of it (a call that waits becomes its
value) says more of the same term. A word stands for the terms that equal its number, its closed term or its object's; only the hole stands for any.

**What's left open here** decides nothing but how long it takes: when the heap is copied, which calls are kept, what the marks `CLOSED` and `SEEN` say, how many steps it gets.

| here | in the code | as read |
|---|---|---|
| `Obj`, `Mode`, `Step`, `Applies` | `engines/slean-kernel/src/rules/run.rs` `Machine::go` | `505f683c` |
| `Step.get`: `Ins.closure`, `Ins.con`, `Ins.later` | `engines/slean-kernel/src/rules/run.rs` `Machine::make` | `260f049e` |
| `Follow`, `IsValue` | `engines/slean-kernel/src/rules/run.rs` `Machine::value_of` | `269b97ec` |
| `Step.became` | `engines/slean-kernel/src/rules/run.rs` `Machine::has_become` | `d3c399f6` |
| `Step.meet`, `Names` | `engines/slean-kernel/src/rules/run.rs` `Machine::closed_term` | `0e5a3707` |
| `Copied`, `Goes` | `engines/slean-kernel/src/rules/run.rs` `Machine::copy` | `a4261760` |
| `IsNumber` | `engines/slean-kernel/src/rules/run.rs` `Machine::number` | `4107744c` |
| `Step.op_num`, `Step.op_bit` | `engines/slean-kernel/src/rules/run.rs` `Machine::op` | `ec5da699` |
| `Keeps` | `engines/slean-kernel/src/rules/run.rs` `Machine::asks` | `b4b90785` |
| `State.enter` | `engines/slean-kernel/src/rules/run.rs` `Machine::enter` | `b97e106d` |
| `Applies` | `engines/slean-kernel/src/rules/run.rs` `Machine::apply` | `68157f79` |
| `Step.force`, `Step.force_term` | `engines/slean-kernel/src/rules/run.rs` `Machine::force` | `47434599` |
| `Step.same`, `OneValue` | `engines/slean-kernel/src/rules/same.rs` `Machine::same` | `7a0bdee3` |
| `Step.see_con`, `Step.see_number`, `Step.see_closure` | `engines/slean-kernel/src/rules/run.rs` `Machine::see` | `01be8c02` |
| `Step.got_text` | `engines/slean-kernel/src/rules/run.rs` `Machine::text_of` | `adfb8812` |
-/
namespace Rules

/-- Two lists of one length, whose elements stand in `R` one by one. -/
inductive All {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : All R [] []
  | cons {a b as bs} : R a b → All R as bs → All R (a :: as) (b :: bs)

namespace All
variable {α β : Type} {R : α → β → Prop}

theorem length {as : List α} {bs : List β} (h : All R as bs) : as.length = bs.length := by
  induction h <;> simp_all

theorem get {as : List α} {bs : List β} (h : All R as bs) {i : Nat} {a : α} (e : as[i]? = some a) : ∃ b, bs[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at e
  | cons r _ ih =>
    cases i with
    | zero => simp at e; subst e; exact ⟨_, rfl, r⟩
    | succ i => simpa using ih (by simpa using e)

theorem append {as as' : List α} {bs bs' : List β} (h : All R as bs) (h' : All R as' bs') : All R (as ++ as') (bs ++ bs') := by
  induction h with
  | nil => exact h'
  | cons r _ ih => exact .cons r ih

theorem split {as as' : List α} {bs : List β} (h : All R (as ++ as') bs) : ∃ b b', bs = b ++ b' ∧ All R as b ∧ All R as' b' := by
  induction as generalizing bs with
  | nil => exact ⟨[], bs, rfl, .nil, h⟩
  | cons a as ih =>
    cases h with
    | cons r h => obtain ⟨b, b', rfl, x, y⟩ := ih h; exact ⟨_ :: b, b', rfl, .cons r x, y⟩

theorem set {as : List α} {bs : List β} (h : All R as bs) {i : Nat} {a : α} {b : β} (r : R a b) : All R (as.set i a) (bs.set i b) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons r' h' ih =>
    cases i with
    | zero => exact .cons r h'
    | succ i => exact .cons r' ih

/-- One by one, with what's known of the elements of the first list. -/
theorem mono {Q : α → β → Prop} {as : List α} {bs : List β} (h : All R as bs) (f : ∀ a ∈ as, ∀ b, R a b → Q a b) : All Q as bs := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (f _ (List.mem_cons_self ..) _ r) (ih fun a h => f a (List.mem_cons_of_mem _ h))
end All

/-! ## The kernel's side -/

/-- Closed terms `T` up to the kernel's equality, and the machine's functions `F` (`Whose`). `ok`: the terms of which the equality says something (those that have a type). -/
structure Kernel (T F : Type) where
  ok : T → Prop
  eqv : T → T → Prop
  refl : ∀ a, eqv a a
  symm : ∀ {a b}, eqv a b → eqv b a
  trans : ∀ {a b c}, eqv a b → eqv b c → eqv a c
  ok_eqv : ∀ {a b}, eqv a b → ok a → ok b
  app : T → T → T
  ok_fn : ∀ {f a}, ok (app f a) → ok f
  ok_arg : ∀ {f a}, ok (app f a) → ok a
  app_eqv : ∀ {f g a}, ok (app f a) → eqv f g → eqv (app f a) (app g a)
  num : Nat → T
  bool : Bool → T
  /-- The closed term with this number (`Machine::terms`). -/
  term : Nat → T
  /-- `isCon c fs t`: `t` is the constructor `c`, by its name's number, at some levels and parameters, with the fields `fs`. -/
  isCon : Nat → List T → T → Prop
  ok_con : ∀ {c fs t}, isCon c fs t → ok t → ∀ f ∈ fs, ok f
  /-- How many arguments a function takes, how many it has at least (what its term names), and what it is with so many. -/
  params : F → Nat
  least : F → Nat
  fn : F → List T → T
  fn_app : ∀ {f as a}, least f ≤ as.length → as.length < params f → app (fn f as) a = fn f (as ++ [a])
  fn_eqv : ∀ {f as bs}, ok (fn f as) → All eqv as bs → eqv (fn f as) (fn f bs)
  /-- Two good terms are of one type; whether a constructor's field is a proof, whatever the others are. -/
  one : T → T → Prop
  proof : Nat → Nat → Prop
  one_eqv : ∀ {a b a' b'}, one a b → eqv a a' → eqv b b' → one a' b'
  /-- Of one constructor in two terms of one type each two fields are of one type if those before them are equal, -/
  one_con : ∀ {c fs gs t u}, one t u → isCon c fs t → isCon c gs u → fs.length = gs.length → ∀ {k f g}, fs[k]? = some f → gs[k]? = some g →
    (∀ j, j < k → ∀ {f g}, fs[j]? = some f → gs[j]? = some g → eqv f g) → one f g ∧ (proof c k → eqv f g)
  /-- and the two terms are equal if their fields are. -/
  con_eqv : ∀ {c fs gs t u}, one t u → isCon c fs t → isCon c gs u → All eqv fs gs → eqv t u

variable {T F O : Type}

def Kernel.apps (K : Kernel T F) (f : T) (as : List T) : T := as.foldl K.app f

/-- A word, as the machine takes its 64 bits apart (`rules/mod.rs`). -/
inductive Word where
  | num (n : Nat)
  /-- The closed term `k`, which is the constructor `c` and nothing else (`CON`). -/
  | con0 (k c : Nat)
  /-- The closed type or proof `k` (`IDLE`). -/
  | idle (k : Nat)
  | hole
  | ref (a : Nat)
  deriving DecidableEq, Repr

/-- An object (`Kind`). `begun`: it's being computed (`BEGUN`). -/
inductive Obj (F : Type) where
  | con (c : Nat) (fields : List Word)
  | closure (f : F) (args : List Word)
  | later (f : F) (args : List Word) (begun : Bool)
  | was (x : Word)
  | number (n : Nat)
  | term (k : Nat) (begun : Bool)
  deriving DecidableEq, Repr

/-- The words in it. -/
def Obj.words : Obj F → List Word
  | .con _ fs => fs
  | .closure _ as | .later _ as _ => as
  | .was x => [x]
  | .number _ | .term .. => []

/-- Whether it's being computed. -/
def Obj.isBegun : Obj F → Bool
  | .later _ _ b | .term _ b => b
  | _ => false

abbrev Heap (F : Type) := Nat → Option (Obj F)

/-- The term that each object stands for. -/
abbrev Terms (T : Type) := Nat → T

/-- What a word stands for. -/
def Kernel.is (K : Kernel T F) (v : Terms T) : Word → T → Prop
  | .num n, t => K.eqv t (K.num n)
  | .con0 k i, t => K.eqv t (K.term k) ∧ K.isCon i [] (K.term k)
  | .idle k, t => K.eqv t (K.term k)
  | .hole, _ => True
  | .ref a, t => K.eqv t (v a)

/-- What an object says of its term. -/
def Kernel.says (K : Kernel T F) (v : Terms T) : Obj F → T → Prop
  | .con i fields, t => ∃ fs u, All (K.is v) fields fs ∧ K.isCon i fs u ∧ K.eqv t u
  | .closure f args, t => (K.least f ≤ args.length ∧ args.length < K.params f) ∧ ∃ ts, All (K.is v) args ts ∧ K.eqv t (K.fn f ts) ∧ ∀ a ∈ ts, K.ok a
  | .later f args _, t => args.length = K.params f ∧ ∃ ts, All (K.is v) args ts ∧ K.eqv t (K.fn f ts) ∧ (∀ a ∈ ts, K.ok a) ∧ K.ok t
  | .was x, t => K.is v x t
  | .number n, t => K.eqv t (K.num n)
  | .term k _, t => K.eqv t (K.term k) ∧ K.ok t

/-! ## The program -/

/-- An instruction (`Ins`), its lists of variables written out (`Xs`), and a function instead of its number (each has one). -/
inductive Ins (F O : Type) where
  | word (x : Nat) (w : Word)
  | closed (x k : Nat)
  | con (x c : Nat) (xs : List Nat)
  | closure (x : Nat) (f : F) (xs : List Nat)
  | later (x : Nat) (f : F) (xs : List Nat)
  | call (x : Nat) (f : F) (xs : List Nat)
  | apply (x y : Nat) (xs : List Nat)
  | op (x : Nat) (o : O) (y z : Nat)
  /-- The field `i` of a value of the type `s`. -/
  | proj (x y s i : Nat)
  /-- By the constructor: where its way begins and how many fields it has, if it's among these. -/
  | case (x : Nat) (ways : List (Nat × Nat × Nat)) (fields : Nat)
  | nat (x at0 before : Nat)
  /-- Where two are one object it goes on, else at `other`. -/
  | twin (x y other : Nat)
  /-- Where two of one type have one value it goes on, else the kernel has to answer. -/
  | same (x y : Nat)
  | ret (x : Nat)
  | goes (f : F) (xs : List Nat)
  | gives (y : Nat) (xs : List Nat)
  | leave
  deriving DecidableEq, Repr

/-- What a closed term is at its first look (`Look`). A field is a word, or the number of a closed term. -/
inductive Look (F : Type) where
  | con (c : Nat) (fields : List (Word ⊕ Nat))
  | number (n : Nat)
  | closure (f : F)
  | is (f : F)
  deriving DecidableEq, Repr

/-- The program as it is when the machine ends. It's only added to, and a run looks at nothing that isn't made yet: so it's the same run with this one from the beginning
(`Step.grows`). -/
structure Program (F O : Type) where
  code : Nat → Option (Ins F O)
  /-- Where a function's code begins, and how many variables it has: its parameters are the first of them. -/
  start : F → Option Nat
  vars : F → Nat
  look : Nat → Option (Look F)
  /-- How many arguments a function takes. -/
  params : F → Nat
  /-- The type of a constructor; and which of its fields are proofs. -/
  type : Nat → Nat
  proofs : Nat → Nat → Bool
  /-- What an operation gives for two numbers (`Machine::op`); `none`: the kernel has to answer. -/
  op : O → Nat → Nat → Option (Nat ⊕ Bool)
  /-- The words for `Bool.false` and `Bool.true`. -/
  bools : Bool → Word

/-- These variables' terms, or words: `xs` of `vs`. -/
def At {α : Type} (vs : List α) (xs : List Nat) (as : List α) : Prop := xs.map (vs[·]?) = as.map some

/-- `vs` with `as` in the places from `k` on. -/
def putAll {α : Type} (vs : List α) (k : Nat) : List α → List α
  | [] => vs
  | a :: as => putAll (vs.set k a) (k + 1) as

/-- What the instruction puts into the variable `x` stands for `a`, where the variables stand for `σ`. -/
inductive Sets (K : Kernel T F) (P : Program F O) (σ : List T) : Ins F O → Nat → T → Prop where
  | word {x w a} (h : ∀ v, K.is v w a) : Sets K P σ (.word x w) x a
  | closed {x k a} (h : K.eqv a (K.term k)) (ok : K.ok a) : Sets K P σ (.closed x k) x a
  | con {x c xs as u a} (args : At σ xs as) (con : K.isCon c as u) (h : K.eqv a u) : Sets K P σ (.con x c xs) x a
  | closure {x f xs as a} (few : K.least f ≤ xs.length ∧ xs.length < K.params f) (args : At σ xs as) (h : K.eqv a (K.fn f as)) (goods : ∀ a ∈ as, K.ok a) : Sets K P σ (.closure x f xs) x a
  | later {x f xs as a} (all : xs.length = K.params f) (args : At σ xs as) (h : K.eqv a (K.fn f as)) (goods : ∀ a ∈ as, K.ok a) (ok : K.ok a) : Sets K P σ (.later x f xs) x a
  | call {x f xs as a} (all : xs.length = K.params f) (args : At σ xs as) (h : K.eqv a (K.fn f as)) (goods : ∀ a ∈ as, K.ok a) (ok : K.ok a) : Sets K P σ (.call x f xs) x a
  | apply {x y xs g as a} (fn : σ[y]? = some g) (args : At σ xs as) (h : K.eqv a (K.apps g as)) (ok : K.ok a) : Sets K P σ (.apply x y xs) x a
  /-- For numbers it's what the operation gives. -/
  | op {x o y z b c a} (hb : σ[y]? = some b) (hc : σ[z]? = some c)
      (num : ∀ m n r, K.eqv b (K.num m) → K.eqv c (K.num n) → P.op o m n = some (.inl r) → K.eqv a (K.num r))
      (bit : ∀ m n r, K.eqv b (K.num m) → K.eqv c (K.num n) → P.op o m n = some (.inr r) → K.eqv a (K.bool r)) : Sets K P σ (.op x o y z) x a
  /-- For a constructor of the type `s` it's the field. -/
  | proj {x y s i b a} (hb : σ[y]? = some b) (h : ∀ c fs u f, P.type c = s → K.isCon c fs u → K.eqv b u → fs[i]? = some f → K.eqv a f) : Sets K P σ (.proj x y s i) x a

/-- From this place on the code gives `t`, where the variables stand for `σ`. What a way is taken by is known in it. -/
inductive Gives (K : Kernel T F) (P : Program F O) : Nat → List T → T → Prop where
  | next {pc i x a σ t} (c : P.code pc = some i) (s : Sets K P σ i x a) (rest : Gives K P (pc + 1) (σ.set x a) t) : Gives K P pc σ t
  | case {pc x ways fields σ t} (c : P.code pc = some (.case x ways fields)) {a} (ha : σ[x]? = some a)
      (way : ∀ d to n, ways.lookup d = some (to, n) → ∀ u fs, K.isCon d fs u → fs.length = n → K.eqv a u → Gives K P to (putAll σ fields fs) t) : Gives K P pc σ t
  | nat {pc x to before σ t} (c : P.code pc = some (.nat x to before)) {a} (ha : σ[x]? = some a) (at0 : K.eqv a (K.num 0) → Gives K P to σ t)
      (at1 : ∀ n, K.eqv a (K.num (n + 1)) → Gives K P (pc + 1) (σ.set before (K.num n)) t) : Gives K P pc σ t
  | twin {pc x y other σ t} (c : P.code pc = some (.twin x y other)) {a b} (ha : σ[x]? = some a) (hb : σ[y]? = some b) (one : K.eqv a b → Gives K P (pc + 1) σ t)
      (two : Gives K P other σ t) : Gives K P pc σ t
  | same {pc x y σ t} (c : P.code pc = some (.same x y)) {a b} (ha : σ[x]? = some a) (hb : σ[y]? = some b) (of : K.one a b) (one : K.eqv a b → Gives K P (pc + 1) σ t) : Gives K P pc σ t
  | ret {pc x σ t} (c : P.code pc = some (.ret x)) {a} (ha : σ[x]? = some a) (e : K.eqv t a) : Gives K P pc σ t
  | goes {pc f xs σ t} (c : P.code pc = some (.goes f xs)) (all : xs.length = K.params f) {as} (args : At σ xs as) (e : K.eqv t (K.fn f as)) (goods : ∀ a ∈ as, K.ok a) : Gives K P pc σ t
  | gives {pc y xs σ t} (c : P.code pc = some (.gives y xs)) {g as} (fn : σ[y]? = some g) (args : At σ xs as) (e : K.eqv t (K.apps g as)) : Gives K P pc σ t
  | leave {pc σ t} (c : P.code pc = some .leave) : Gives K P pc σ t

/-- What's asked of the maker: each function's code gives what the function is, whatever is in the variables that nobody has set; and a closed term is what the first look says. -/
structure Program.Right (P : Program F O) (K : Kernel T F) : Prop where
  params : ∀ f, P.params f = K.params f
  vars : ∀ f, P.params f ≤ P.vars f
  start : ∀ {f pc}, P.start f = some pc → ∀ ts us, ts.length = K.params f → us.length = P.vars f - K.params f → (∀ t ∈ ts, K.ok t) → K.ok (K.fn f ts) → Gives K P pc (ts ++ us) (K.fn f ts)
  look_con : ∀ {k c fields}, P.look k = some (.con c fields) → K.ok (K.term k) → ∃ fs u, K.isCon c fs u ∧ K.eqv (K.term k) u ∧
    All (fun x t => match x with | .inl w => (∀ a, w ≠ .ref a) ∧ ∀ v, K.is v w t | .inr k => K.eqv t (K.term k)) fields fs
  look_number : ∀ {k n}, P.look k = some (.number n) → K.ok (K.term k) → K.eqv (K.term k) (K.num n)
  look_closure : ∀ {k f}, P.look k = some (.closure f) → (K.least f ≤ 0 ∧ 0 < K.params f) ∧ K.eqv (K.term k) (K.fn f [])
  look_is : ∀ {k f}, P.look k = some (.is f) → K.ok (K.term k) → K.params f = 0 ∧ K.eqv (K.term k) (K.fn f [])
  /-- (A hole, where the constructor isn't known, says nothing.) -/
  bools : ∀ b v, K.is v (P.bools b) (K.bool b)
  bools_small : ∀ b a, P.bools b ≠ .ref a
  proofs : ∀ {c k}, P.proofs c k = true → K.proof c k
  /-- An instruction holds no object. -/
  words : ∀ {pc x w}, P.code pc = some (.word x w) → ∀ a, w ≠ .ref a

/-! ## The run -/

/-- What waits for a value (`Waits`), the innermost first. -/
inductive Wait (F : Type) where
  | call (pc base x : Nat)
  | again (pc base : Nat)
  | later (w : Word)
  | term (k : Nat)
  | kept (f : F) (xs : List Nat) (base : Nat)
  | more (low : Nat)

/-- What the machine holds. `kept`: what calls gave (`Calls`), by the function and the arguments' words. `looked`: a closed term's word. -/
structure State (F : Type) where
  heap : Heap F
  kept : F → List Word → Word → Prop
  looked : Nat → Option Word
  stack : List Word
  waits : List (Wait F)

/-- The next instruction, and where the function's variables begin; or a value that whoever waits gets. -/
inductive Mode where
  | code (pc base : Nat)
  | gives (w : Word)

/-- The heap with `o` at `a`. -/
def put (h : Heap F) (a : Nat) (o : Obj F) : Heap F := fun b => if b = a then some o else h b

/-- `f` with `x` for `a`. -/
def upd {α : Type} (f : Nat → α) (a : Nat) (x : α) : Nat → α := fun b => if b = a then x else f b

/-- `Vec::resize`. -/
def resize {α : Type} (s : List α) (n : Nat) (a : α) : List α := s.take n ++ List.replicate (n - s.length) a

/-- `enter`: the arguments of `f` are the last on the stack, and its instructions, from `pc` on, are next. -/
def State.enter (S : State F) (P : Program F O) (f : F) (pc : Nat) : State F × Mode :=
  ({ S with stack := resize S.stack (S.stack.length - P.params f + P.vars f) .hole }, .code pc (S.stack.length - P.params f))

/-- `y` is `w`, or what waited there. (`value_of` goes on until there's a value; that's more than has to be known here.) -/
inductive Follow (h : Heap F) : Word → Word → Prop where
  | here {w} : Follow h w w
  | was {a x y} (e : h a = some (.was x)) (more : Follow h x y) : Follow h (.ref a) y

/-- A word that has its value: no object that waits, or that another word stands for. -/
def IsValue (h : Heap F) : Word → Prop
  | .ref a => ∃ o, h a = some o ∧ (∀ x, o ≠ .was x) ∧ (∀ f as b, o ≠ .later f as b) ∧ ∀ k b, o ≠ .term k b
  | _ => True

/-- `number`: the word for `n`, a new object where it's long. -/
inductive Number (h : Heap F) (n : Nat) : Word → Heap F → Prop where
  | small : Number h n (.num n) h
  | long {a} (free : h a = none) : Number h n (.ref a) (put h a (.number n))

/-- `natural`: the word is the number `n`. -/
inductive IsNumber (h : Heap F) (n : Nat) : Word → Prop where
  | small : IsNumber h n (.num n)
  | long {a} (e : h a = some (.number n)) : IsNumber h n (.ref a)

/-- The word is the constructor `i` with these fields. -/
inductive IsCon (h : Heap F) : Word → Nat → List Word → Prop where
  | small {k i} : IsCon h (.con0 k i) i []
  | object {a i fields} (e : h a = some (.con i fields)) : IsCon h (.ref a) i fields

/-- Two words, or the fields of two objects of the constructor `c` from the `k`-th on. -/
inductive Two where
  | words (a b : Word)
  | fields (c k : Nat) (as bs : List Word)

/-- `same`: two of one type have one value, part by part. A field that's a proof is passed over. -/
inductive OneValue (P : Program F O) (h : Heap F) : Two → Prop where
  | word {w} (n : w ≠ .hole) : OneValue P h (.words w w)
  | follow {a b a' b'} (na : Follow h a a') (nb : Follow h b b') (is : OneValue P h (.words a' b')) : OneValue P h (.words a b)
  | number {a b n} (ia : IsNumber h n a) (ib : IsNumber h n b) : OneValue P h (.words a b)
  | con {a b c as bs} (ea : h a = some (.con c as)) (eb : h b = some (.con c bs)) (all : OneValue P h (.fields c 0 as bs)) : OneValue P h (.words (.ref a) (.ref b))
  | nil {c k} : OneValue P h (.fields c k [] [])
  | proof {c k a b as bs} (is : P.proofs c k = true) (more : OneValue P h (.fields c (k + 1) as bs)) : OneValue P h (.fields c k (a :: as) (b :: bs))
  | cons {c k a b as bs} (is : OneValue P h (.words a b)) (more : OneValue P h (.fields c (k + 1) as bs)) : OneValue P h (.fields c k (a :: as) (b :: bs))

/-- The table afterwards: calls that it had, and perhaps the one of `f` with `as`, each word as it's by now, none a hole (`asks`), which gave `w`. (Another call can lose its place.) -/
def Keeps (h : Heap F) (c c' : F → List Word → Word → Prop) (f : F) (as : List Word) (w : Word) : Prop :=
  ∀ g bs y, c' g bs y → c g bs y ∨ (g = f ∧ y = w ∧ All (Follow h) as bs ∧ .hole ∉ bs)

/-- `apply`: a word gets as arguments what's on the stack from `low` on. -/
inductive Applies (P : Program F O) (S : State F) : Word → Nat → State F × Mode → Prop where
  | few {b g its low args a} (there : S.heap b = some (.closure g its)) (stack : S.stack = low ++ args) (few : its.length + args.length < P.params g)
      (free : S.heap a = none) :
      Applies P S (.ref b) low.length ({ S with heap := put S.heap a (.closure g (its ++ args)), stack := low }, .gives (.ref a))
  | all {b g its low args pc} (there : S.heap b = some (.closure g its)) (stack : S.stack = low ++ args) (all : its.length + args.length = P.params g)
      (start : P.start g = some pc) :
      Applies P S (.ref b) low.length (State.enter { S with stack := low ++ (its ++ args) } P g pc)
  | more {b g its low some_ others pc} (there : S.heap b = some (.closure g its)) (stack : S.stack = low ++ (some_ ++ others)) (all : its.length + some_.length = P.params g)
      (start : P.start g = some pc) :
      Applies P S (.ref b) low.length
        (State.enter { S with stack := low ++ others ++ (its ++ some_), waits := .more low.length :: S.waits } P g pc)

/-- What `copy` makes of a word: `r` says where an object goes that isn't followed. -/
inductive Goes (h : Heap F) (r : Nat → Option Nat) : Word → Word → Prop where
  | small {w} (s : ∀ a, w ≠ .ref a) : Goes h r w w
  | was {a x y} (e : h a = some (.was x)) (more : Goes h r x y) : Goes h r (.ref a) y
  | object {a b o} (e : h a = some o) (n : ∀ x, o ≠ .was x) (m : r a = some b) : Goes h r (.ref a) (.ref b)

/-- And of an object. -/
inductive ObjGoes (h : Heap F) (r : Nat → Option Nat) : Obj F → Obj F → Prop where
  | con {i ws ws'} (g : All (Goes h r) ws ws') : ObjGoes h r (.con i ws) (.con i ws')
  | closure {f ws ws'} (g : All (Goes h r) ws ws') : ObjGoes h r (.closure f ws) (.closure f ws')
  | later {f ws ws' b} (g : All (Goes h r) ws ws') : ObjGoes h r (.later f ws b) (.later f ws' b)
  | number {n} : ObjGoes h r (.number n) (.number n)
  | term {k b} : ObjGoes h r (.term k b) (.term k b)

inductive WaitGoes (h : Heap F) (r : Nat → Option Nat) : Wait F → Wait F → Prop where
  | later {w w'} (g : Goes h r w w') : WaitGoes h r (.later w) (.later w')
  | other {w} (n : ∀ x, w ≠ .later x) : WaitGoes h r w w

/-- `copy`: `S'` has of `S` what somebody can still ask for. -/
structure Copied (S S' : State F) (r : Nat → Option Nat) : Prop where
  one : ∀ {a a' b}, r a = some b → r a' = some b → a = a'
  heap : ∀ {b o'}, S'.heap b = some o' → ∃ a o, r a = some b ∧ S.heap a = some o ∧ ObjGoes S.heap r o o'
  all : ∀ {a b}, r a = some b → S'.heap b ≠ none
  stack : All (Goes S.heap r) S.stack S'.stack
  looked : ∀ {k w'}, S'.looked k = some w' → ∃ w, S.looked k = some w ∧ Goes S.heap r w w'
  waits : All (WaitGoes S.heap r) S.waits S'.waits
  kept : ∀ {f as' w'}, S'.kept f as' w' → .hole ∉ as' ∧ ∃ as w, S.kept f as w ∧ All (Goes S.heap r) as as' ∧ Goes S.heap r w w'

/-- Who names the closed term `k`: the instruction at hand, or the constructor that a closed term is which is there and waits to be looked at. -/
def Names (P : Program F O) (S : State F) (pc k : Nat) : Prop :=
  (∃ x, P.code pc = some (.closed x k)) ∨ ∃ b j i fields, S.heap b = some (.term j false) ∧ P.look j = some (.con i fields) ∧ .inr k ∈ fields

/-- A step. Each arm of `go` is one or two of these: where an instruction looks at a variable, what waits there has its value (`Follow`), or gets it at once (`see…`) and it's the
instruction's turn again, or is computed first (`force…`). -/
inductive Step (P : Program F O) : State F × Mode → State F × Mode → Prop where
  | word {S pc base x w} (c : P.code pc = some (.word x w)) : Step P (S, .code pc base) ({ S with stack := S.stack.set (base + x) w }, .code (pc + 1) base)
  | closed {S pc base x k w} (c : P.code pc = some (.closed x k)) (e : S.looked k = some w) :
      Step P (S, .code pc base) ({ S with stack := S.stack.set (base + x) w }, .code (pc + 1) base)
  | con {S pc base x i xs as a} (c : P.code pc = some (.con x i xs)) (args : At (S.stack.drop base) xs as) (free : S.heap a = none) :
      Step P (S, .code pc base) ({ S with heap := put S.heap a (.con i as), stack := S.stack.set (base + x) (.ref a) }, .code (pc + 1) base)
  | closure {S pc base x f xs as a} (c : P.code pc = some (.closure x f xs)) (args : At (S.stack.drop base) xs as) (free : S.heap a = none) :
      Step P (S, .code pc base) ({ S with heap := put S.heap a (.closure f as), stack := S.stack.set (base + x) (.ref a) }, .code (pc + 1) base)
  | later {S pc base x f xs as a c'} (c : P.code pc = some (.later x f xs)) (args : At (S.stack.drop base) xs as) (free : S.heap a = none)
      (keeps : Keeps S.heap S.kept c' f as (.ref a)) :
      Step P (S, .code pc base) ({ S with heap := put S.heap a (.later f as false), kept := c', stack := S.stack.set (base + x) (.ref a) }, .code (pc + 1) base)
  | later_kept {S pc base x f xs as bs w} (c : P.code pc = some (.later x f xs)) (args : At (S.stack.drop base) xs as) (now : All (Follow S.heap) as bs) (e : S.kept f bs w) :
      Step P (S, .code pc base) ({ S with stack := S.stack.set (base + x) w }, .code (pc + 1) base)
  | call_kept {S pc base x f xs as bs w} (c : P.code pc = some (.call x f xs)) (args : At (S.stack.drop base) xs as) (now : All (Follow S.heap) as bs) (e : S.kept f bs w) :
      Step P (S, .code pc base) ({ S with stack := S.stack.set (base + x) w }, .code (pc + 1) base)
  | call {S pc base x f xs as to} (c : P.code pc = some (.call x f xs)) (args : At (S.stack.drop base) xs as) (start : P.start f = some to) :
      Step P (S, .code pc base) (State.enter { S with stack := S.stack ++ as, waits := .call (pc + 1) base x :: S.waits } P f to)
  /-- (A call that's asked for with words that stand for one term each is kept when it has its value.) -/
  | call_keep {S pc base x f xs as to} (c : P.code pc = some (.call x f xs)) (args : At (S.stack.drop base) xs as) (start : P.start f = some to) :
      Step P (S, .code pc base) (State.enter { S with stack := S.stack ++ as, waits := .kept f xs base :: .call (pc + 1) base x :: S.waits } P f to)
  | apply {S pc base x y xs as w w' next} (c : P.code pc = some (.apply x y xs)) (args : At (S.stack.drop base) xs as) (e : (S.stack.drop base)[y]? = some w)
      (now : Follow S.heap w w') (a : Applies P { S with stack := S.stack ++ as, waits := .call (pc + 1) base x :: S.waits } w' S.stack.length next) :
      Step P (S, .code pc base) next
  | op_num {S pc base x o y z a b a' b' m n r w h'} (c : P.code pc = some (.op x o y z)) (ey : (S.stack.drop base)[y]? = some a) (ez : (S.stack.drop base)[z]? = some b)
      (na : Follow S.heap a a') (nb : Follow S.heap b b') (ia : IsNumber S.heap m a') (ib : IsNumber S.heap n b') (is : P.op o m n = some (.inl r)) (number : Number S.heap r w h') :
      Step P (S, .code pc base) ({ S with heap := h', stack := S.stack.set (base + x) w }, .code (pc + 1) base)
  | op_bit {S pc base x o y z a b a' b' m n r} (c : P.code pc = some (.op x o y z)) (ey : (S.stack.drop base)[y]? = some a) (ez : (S.stack.drop base)[z]? = some b)
      (na : Follow S.heap a a') (nb : Follow S.heap b b') (ia : IsNumber S.heap m a') (ib : IsNumber S.heap n b') (is : P.op o m n = some (.inr r)) :
      Step P (S, .code pc base) ({ S with stack := S.stack.set (base + x) (P.bools r) }, .code (pc + 1) base)
  | proj {S pc base x y i w b j fields f} (c : P.code pc = some (.proj x y (P.type j) i)) (e : (S.stack.drop base)[y]? = some w) (now : Follow S.heap w (.ref b))
      (con : S.heap b = some (.con j fields)) (field : fields[i]? = some f) :
      Step P (S, .code pc base) ({ S with stack := S.stack.set (base + x) f }, .code (pc + 1) base)
  | case {S pc base x ways to n fields w w' i its} (c : P.code pc = some (.case x ways fields)) (e : (S.stack.drop base)[x]? = some w) (now : Follow S.heap w w')
      (con : IsCon S.heap w' i its) (way : ways.lookup i = some (to, n)) (all : its.length = n) :
      Step P (S, .code pc base) ({ S with stack := putAll S.stack (base + fields) its }, .code to base)
  | nat_zero {S pc base x to before w w'} (c : P.code pc = some (.nat x to before)) (e : (S.stack.drop base)[x]? = some w) (now : Follow S.heap w w') (n : IsNumber S.heap 0 w') :
      Step P (S, .code pc base) (S, .code to base)
  | nat_succ {S pc base x to before w w' m p h'} (c : P.code pc = some (.nat x to before)) (e : (S.stack.drop base)[x]? = some w) (now : Follow S.heap w w')
      (n : IsNumber S.heap (m + 1) w') (number : Number S.heap m p h') :
      Step P (S, .code pc base) ({ S with heap := h', stack := S.stack.set (base + before) p }, .code (pc + 1) base)
  | twin_one {S pc base x y other a b w} (c : P.code pc = some (.twin x y other)) (ex : (S.stack.drop base)[x]? = some a) (ey : (S.stack.drop base)[y]? = some b)
      (na : Follow S.heap a w) (nb : Follow S.heap b w) (n : w ≠ .hole) : Step P (S, .code pc base) (S, .code (pc + 1) base)
  /-- (Going there is right whatever the two are.) -/
  | twin_two {S pc base x y other} (c : P.code pc = some (.twin x y other)) : Step P (S, .code pc base) (S, .code other base)
  | same {S pc base x y a b} (c : P.code pc = some (.same x y)) (ex : (S.stack.drop base)[x]? = some a) (ey : (S.stack.drop base)[y]? = some b) (is : OneValue P S.heap (.words a b)) :
      Step P (S, .code pc base) (S, .code (pc + 1) base)
  | ret {S pc base x w w'} (c : P.code pc = some (.ret x)) (e : (S.stack.drop base)[x]? = some w) (now : Follow S.heap w w') (value : IsValue S.heap w') :
      Step P (S, .code pc base) ({ S with stack := S.stack.take base }, .gives w')
  | goes {S pc base f xs as to} (c : P.code pc = some (.goes f xs)) (args : At (S.stack.drop base) xs as) (start : P.start f = some to) :
      Step P (S, .code pc base) (State.enter { S with stack := S.stack.take base ++ as } P f to)
  | gives {S pc base y xs as w w' next} (c : P.code pc = some (.gives y xs)) (args : At (S.stack.drop base) xs as) (e : (S.stack.drop base)[y]? = some w)
      (now : Follow S.heap w w') (a : Applies P { S with stack := S.stack.take base ++ as } w' base next) : Step P (S, .code pc base) next
  -- A closed term (`closed_term`, `see`): the one that the instruction names, or a field of the constructor that's looked at.
  | meet {S pc base k a} (named : Names P S pc k) (e : S.looked k = none) (free : S.heap a = none) :
      Step P (S, .code pc base) ({ S with heap := put S.heap a (.term k false), looked := upd S.looked k (some (.ref a)) }, .code pc base)
  | see_con {S pc base k a b i fields its} (e : S.heap a = some (.term k false)) (l : P.look k = some (.con i fields))
      (words : All (fun x w => match x with | .inl y => w = y | .inr j => S.looked j = some w) fields its) (free : S.heap b = none) :
      Step P (S, .code pc base)
        ({ S with heap := put (put S.heap b (.con i its)) a (.was (.ref b)), looked := upd S.looked k (some (.ref b)) }, .code pc base)
  | see_number {S pc base k a n w h'} (e : S.heap a = some (.term k false)) (l : P.look k = some (.number n)) (number : Number S.heap n w h') :
      Step P (S, .code pc base) ({ S with heap := put h' a (.was w), looked := upd S.looked k (some w) }, .code pc base)
  | see_closure {S pc base k a b f} (e : S.heap a = some (.term k false)) (l : P.look k = some (.closure f)) (free : S.heap b = none) :
      Step P (S, .code pc base)
        ({ S with heap := put (put S.heap b (.closure f [])) a (.was (.ref b)), looked := upd S.looked k (some (.ref b)) }, .code pc base)
  -- What waits is computed (`force`): which object, decides nothing where the instruction comes again after it.
  | force {S pc base a f as to} (e : S.heap a = some (.later f as false)) (start : P.start f = some to) :
      Step P (S, .code pc base)
        (State.enter { S with heap := put S.heap a (.later f as true), stack := S.stack ++ as, waits := .later (.ref a) :: .again pc base :: S.waits } P f to)
  | force_term {S pc base a k f to} (e : S.heap a = some (.term k false)) (l : P.look k = some (.is f)) (start : P.start f = some to) :
      Step P (S, .code pc base)
        (State.enter { S with heap := put S.heap a (.term k true), waits := .term k :: .later (.ref a) :: .again pc base :: S.waits } P f to)
  | ret_force {S pc base x a f as to} (c : P.code pc = some (.ret x)) (ex : (S.stack.drop base)[x]? = some (.ref a))
      (e : S.heap a = some (.later f as false)) (start : P.start f = some to) :
      Step P (S, .code pc base)
        (State.enter { S with heap := put S.heap a (.later f as true), stack := S.stack.take base ++ as, waits := .later (.ref a) :: S.waits } P f to)
  | ret_force_term {S pc base x a k f to} (c : P.code pc = some (.ret x)) (ex : (S.stack.drop base)[x]? = some (.ref a))
      (e : S.heap a = some (.term k false)) (l : P.look k = some (.is f)) (start : P.start f = some to) :
      Step P (S, .code pc base)
        (State.enter { S with heap := put S.heap a (.term k true), stack := S.stack.take base, waits := .term k :: .later (.ref a) :: S.waits } P f to)
  -- Whoever waits gets the value.
  | got_later {S w a o c' rest} (q : S.waits = .later (.ref a) :: rest) (e : S.heap a = some o)
      (keeps : (∀ g bs y, c' g bs y → S.kept g bs y) ∨ ∃ f as b, o = .later f as b ∧ Keeps S.heap S.kept c' f as w) :
      Step P (S, .gives w) ({ S with heap := put S.heap a (.was w), kept := c', waits := rest }, .gives w)
  | got_term {S w k rest} (q : S.waits = .term k :: rest) : Step P (S, .gives w) ({ S with looked := upd S.looked k (some w), waits := rest }, .gives w)
  /-- A text's constructor may be copied into an object of its own first (`text_of`). -/
  | got_text {S w k rest a b i its} (q : S.waits = .term k :: rest) (e : w = .ref b) (con : S.heap b = some (.con i its)) (free : S.heap a = none) :
      Step P (S, .gives w) ({ S with heap := put S.heap a (.con i its), looked := upd S.looked k (some (.ref a)), waits := rest }, .gives (.ref a))
  | got_kept {S w f xs base rest as c'} (q : S.waits = .kept f xs base :: rest) (args : At (S.stack.drop base) xs as) (keeps : Keeps S.heap S.kept c' f as w) :
      Step P (S, .gives w) ({ S with kept := c', waits := rest }, .gives w)
  | got_call {S w pc base x rest} (q : S.waits = .call pc base x :: rest) :
      Step P (S, .gives w) ({ S with stack := S.stack.set (base + x) w, waits := rest }, .code pc base)
  | got_again {S w pc base rest} (q : S.waits = .again pc base :: rest) : Step P (S, .gives w) ({ S with waits := rest }, .code pc base)
  | got_more {S w low rest next} (q : S.waits = .more low :: rest) (a : Applies P { S with waits := rest } w low next) : Step P (S, .gives w) next
  /-- `enter` copies the heap where it has got too large, before the function's first instruction. -/
  | copy {S S' pc base r} (c : Copied S S' r) : Step P (S, .code pc base) (S', .code pc base)

/-! ## What's right of a state -/

/-- A word is of a heap if it's no object that isn't there. -/
def Word.in_ (h : Heap F) : Word → Prop
  | .ref a => h a ≠ none
  | _ => True

/-- The heap and the tables are right: every object says right things of its term, every call gave what it is, and a closed term's word stands for it. -/
structure Good (K : Kernel T F) (S : State F) (v : Terms T) : Prop where
  there : ∀ a o, S.heap a = some o → ∀ w ∈ o.words, w.in_ S.heap
  right : ∀ a o, S.heap a = some o → K.says v o (v a)
  kept : ∀ f as w, S.kept f as w → (∀ x ∈ w :: as, x.in_ S.heap) ∧ .hole ∉ as ∧ ∀ ts, All (K.is v) as ts → K.is v w (K.fn f ts)
  looked : ∀ k w, S.looked k = some w → w.in_ S.heap ∧ K.is v w (K.term k)

/-- A stretch of the stack, from `base` on, stands for `σ`. -/
def Env (K : Kernel T F) (v : Terms T) (stack : List Word) (base : Nat) (σ : List T) : Prop := All (K.is v) (stack.drop base) σ

/-- What waits is right: where the stack is `stack` and the value that comes stands for `t`, all that's done with it gives `u`, what the question's term is. -/
inductive Waits (K : Kernel T F) (P : Program F O) (h : Heap F) (v : Terms T) (u : T) : List Word → List (Wait F) → T → Prop where
  | done {t} (e : K.eqv u t) : Waits K P h v u [] [] t
  | call {stack pc base x rest σ t s} (c : Gives K P pc (σ.set x t) s) (good : K.ok s) (b : base ≤ stack.length) (env : Env K v stack base σ)
      (r : Waits K P h v u (stack.take base) rest s) : Waits K P h v u stack (.call pc base x :: rest) t
  | again {stack pc base rest σ t s} (c : Gives K P pc σ s) (good : K.ok s) (b : base ≤ stack.length) (env : Env K v stack base σ)
      (r : Waits K P h v u (stack.take base) rest s) : Waits K P h v u stack (.again pc base :: rest) t
  | later {stack a rest t} (there : h a ≠ none) (e : K.eqv t (v a)) (r : Waits K P h v u stack rest t) : Waits K P h v u stack (.later (.ref a) :: rest) t
  | term {stack k rest t} (e : K.eqv t (K.term k)) (r : Waits K P h v u stack rest t) : Waits K P h v u stack (.term k :: rest) t
  | kept {stack f xs base rest σ t} (b : base ≤ stack.length) (env : Env K v stack base σ) (e : ∀ as, At σ xs as → K.eqv t (K.fn f as)) (good : K.ok t)
      (r : Waits K P h v u stack rest t) : Waits K P h v u stack (.kept f xs base :: rest) t
  | more {stack args rest ts t s} (all : All (K.is v) args ts) (e : K.eqv s (K.apps t ts)) (good : K.ok s) (r : Waits K P h v u stack rest s) :
      Waits K P h v u (stack ++ args) (.more stack.length :: rest) t

/-- The object that waits for this value. -/
def Wait.object : Wait F → Option Nat
  | .later (.ref a) => some a
  | _ => none

/-- Each object whose value is being computed says so, and waits once. -/
def Begun (S : State F) : Prop := (S.waits.filterMap Wait.object).Nodup ∧ ∀ a ∈ S.waits.filterMap Wait.object, ∃ o, S.heap a = some o ∧ o.isBegun = true

/-- The whole of it is right: it's on the way to what the question `u` is. -/
structure Right (K : Kernel T F) (P : Program F O) (u : T) (S : State F) (m : Mode) (v : Terms T) : Prop where
  good : Good K S v
  stack : ∀ w ∈ S.stack, w.in_ S.heap
  /-- What waited has a value, never something that waits itself. -/
  values : ∀ a x, S.heap a = some (.was x) → IsValue S.heap x
  begun : Begun S
  mode : match m with
    | .code pc base => base ≤ S.stack.length ∧ ∃ σ s, Gives K P pc σ s ∧ K.ok s ∧ Env K v S.stack base σ ∧ Waits K P S.heap v u (S.stack.take base) S.waits s
    | .gives w => IsValue S.heap w ∧ ∃ t, K.is v w t ∧ Waits K P S.heap v u S.stack S.waits t

/-! ## Words and terms -/

variable {K : Kernel T F} {P : Program F O}

theorem is_eqv {v : Terms T} {w : Word} {t u : T} (e : K.eqv t u) (h : K.is v w u) : K.is v w t := by
  cases w with
  | num n => exact K.trans e h
  | con0 k i => exact ⟨K.trans e h.1, h.2⟩
  | idle k => exact K.trans e h
  | hole => trivial
  | ref a => exact K.trans e h

theorem all_eqv {as bs : List T} (e : All K.eqv bs as) {v : Terms T} {ws : List Word} (h : All (K.is v) ws as) : All (K.is v) ws bs := by
  induction h generalizing bs with
  | nil => cases e; exact .nil
  | cons r _ ih => cases e with | cons e es => exact .cons (is_eqv e r) (ih es)

theorem all_refl : ∀ as : List T, All K.eqv as as
  | [] => .nil
  | a :: as => .cons (K.refl a) (all_refl as)

theorem ok_apps {f : T} : ∀ {as : List T}, K.ok (K.apps f as) → K.ok f ∧ ∀ a ∈ as, K.ok a
  | [], h => ⟨h, fun _ m => by simp at m⟩
  | a :: as, h => by
    obtain ⟨h1, h2⟩ := ok_apps (f := K.app f a) (as := as) h
    exact ⟨K.ok_fn h1, fun b m => by rcases List.mem_cons.1 m with rfl | m; exact K.ok_arg h1; exact h2 b m⟩

theorem apps_eqv {f g : T} (e : K.eqv f g) : ∀ as : List T, K.ok (K.apps f as) → K.eqv (K.apps f as) (K.apps g as)
  | [], _ => e
  | a :: as, k => apps_eqv (K.app_eqv (ok_apps (f := K.app f a) (as := as) k).1 e) as k

theorem apps_append (f : T) (as bs : List T) : K.apps f (as ++ bs) = K.apps (K.apps f as) bs := by
  simp [Kernel.apps]

/-- Arguments, one after the other. -/
theorem fn_apps {f : F} : ∀ {bs as : List T}, K.least f ≤ as.length → as.length + bs.length ≤ K.params f → K.apps (K.fn f as) bs = K.fn f (as ++ bs)
  | [], as, _, _ => by simp [Kernel.apps]
  | b :: bs, as, l, h => by
    have h' : as.length < K.params f := by simp at h; omega
    have := fn_apps (f := f) (bs := bs) (as := as ++ [b]) (by simp; omega) (by simp at h ⊢; omega)
    rw [List.append_assoc] at this
    show K.apps (K.app (K.fn f as) b) bs = _
    rw [K.fn_app l h']; exact this

theorem all_symm_ {as bs : List T} (h : All K.eqv as bs) : All K.eqv bs as := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (K.symm r) ih

/-- Words that are no holes, and stand for some terms, stand for no others. -/
theorem one_term {v : Terms T} : {ws : List Word} → .hole ∉ ws → {ts us : List T} → All (K.is v) ws ts → All (K.is v) ws us → All K.eqv us ts
  | [], _, _, _, .nil, .nil => .nil
  | w :: ws, nh, _, _, .cons r rs, .cons q qs => by
    refine .cons ?_ (one_term (fun h => nh (List.mem_cons_of_mem _ h)) rs qs)
    cases w with
    | num n => exact K.trans q (K.symm r)
    | con0 k i => exact K.trans q.1 (K.symm r.1)
    | idle k => exact K.trans q (K.symm r)
    | ref a => exact K.trans q (K.symm r)
    | hole => exact absurd (List.mem_cons_self ..) nh

/-- One word's. -/
theorem one {v : Terms T} {w : Word} (nh : w ≠ .hole) {t u : T} (r : K.is v w t) (q : K.is v w u) : K.eqv u t := by
  have := one_term (K := K) (v := v) (ws := [w]) (by simpa using Ne.symm nh) (.cons r .nil) (.cons q .nil)
  cases this with | cons e _ => exact e

/-- `v'` says of the objects that there are what `v` says. -/
def Same_ (h : Heap F) (v v' : Terms T) : Prop := ∀ a, h a ≠ none → v a = v' a

theorem is_same {h : Heap F} {v v' : Terms T} (k : Same_ h v v') {w : Word} (hw : w.in_ h) {t : T} (is : K.is v w t) : K.is v' w t := by
  cases w with
  | ref a => simpa [Kernel.is, k a hw] using is
  | _ => exact is

theorem all_same {h : Heap F} {v v' : Terms T} (k : Same_ h v v') {ws : List Word} (hw : ∀ w ∈ ws, w.in_ h) {ts : List T} (all : All (K.is v) ws ts) : All (K.is v') ws ts :=
  all.mono fun w m _ r => is_same k (hw w m) r

theorem says_same {h : Heap F} {v v' : Terms T} (k : Same_ h v v') {o : Obj F} (ho : ∀ w ∈ o.words, w.in_ h) {t : T} (s : K.says v o t) : K.says v' o t := by
  cases o with
  | con i fs => obtain ⟨ts, u, all, r⟩ := s; exact ⟨ts, u, all_same k ho all, r⟩
  | closure f as => obtain ⟨n, ts, all, r⟩ := s; exact ⟨n, ts, all_same k ho all, r⟩
  | later f as b => obtain ⟨n, ts, all, r⟩ := s; exact ⟨n, ts, all_same k ho all, r⟩
  | was x => exact is_same k (ho x (List.mem_cons_self ..)) s
  | number n => exact s
  | term k b => exact s

theorem in_put {h : Heap F} {a : Nat} {o : Obj F} {w : Word} (hw : w.in_ h) : w.in_ (put h a o) := by
  cases w with
  | ref b => simp only [Word.in_, put]; split <;> simp_all [Word.in_]
  | _ => trivial

theorem in_new {h : Heap F} {a : Nat} {o : Obj F} : (Word.ref a).in_ (put h a o) := by simp [Word.in_, put]

theorem same_new {h : Heap F} {v : Terms T} {a : Nat} (free : h a = none) (t : T) : Same_ h v (upd v a t) := by
  intro b hb
  have : b ≠ a := by rintro rfl; exact hb free
  simp [upd, this]

theorem Same_.symm {h : Heap F} {v v' : Terms T} (k : Same_ h v v') : Same_ h v' v := fun a ha => (k a ha).symm

/-! ## Variables -/

theorem at_get {α : Type} {vs : List α} : {xs : List Nat} → {as : List α} → At vs xs as → ∀ {i x : Nat}, xs[i]? = some x → ∃ a, as[i]? = some a ∧ vs[x]? = some a
  | [], as, h, i, x, e => by simp at e
  | y :: xs, [], h, i, x, e => by simp [At] at h
  | y :: xs, a :: as, h, i, x, e => by
    simp [At] at h
    cases i with
    | zero => simp at e; subst e; exact ⟨a, rfl, h.1⟩
    | succ i => simpa using at_get (as := as) h.2 (by simpa using e)

/-- Where the variables' words stand for `σ`, some of them stand for the same ones of `σ`. -/
theorem at_all {v : Terms T} {ws : List Word} {σ : List T} (env : All (K.is v) ws σ) : {xs : List Nat} → {as : List Word} → At ws xs as →
    ∃ ts, At σ xs ts ∧ All (K.is v) as ts
  | [], [], _ => ⟨[], rfl, .nil⟩
  | [], _ :: _, h => by simp [At] at h
  | _ :: _, [], h => by simp [At] at h
  | x :: xs, a :: as, h => by
    simp only [At, List.map_cons, List.cons.injEq] at h
    obtain ⟨t, e, r⟩ := env.get h.1
    obtain ⟨ts, e', rs⟩ := at_all env (xs := xs) (as := as) h.2
    exact ⟨t :: ts, by simp [At, e, show xs.map (σ[·]?) = ts.map some from e'], .cons r rs⟩

theorem at_length {α : Type} {vs : List α} {xs : List Nat} {as : List α} (h : At vs xs as) : as.length = xs.length := by
  have := congrArg List.length h
  simpa using this.symm

/-- Of a list with two readings the terms are the same. -/
theorem at_one {α : Type} {vs : List α} {xs : List Nat} {as bs : List α} (h : At vs xs as) (h' : At vs xs bs) : as = bs := by
  have : as.map some = bs.map some := h.symm.trans h'
  simpa [List.map_inj_right] using this

theorem at_mem {α : Type} {vs : List α} : {xs : List Nat} → {as : List α} → At vs xs as → ∀ a ∈ as, a ∈ vs
  | [], [], _, a, m => by simp at m
  | [], _ :: _, h, _, _ => by simp [At] at h
  | _ :: _, [], h, _, _ => by simp [At] at h
  | x :: xs, b :: as, h, a, m => by
    simp only [At, List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact List.mem_of_getElem? h.1
    · exact at_mem (as := as) h.2 a m

theorem drop_set {α : Type} (l : List α) (b x : Nat) (a : α) : (l.set (b + x) a).drop b = (l.drop b).set x a := by
  rw [List.drop_set]; simp [show ¬ b + x < b by omega]

theorem take_set {α : Type} (l : List α) (b x : Nat) (a : α) : (l.set (b + x) a).take b = l.take b := by
  rw [List.take_set]
  exact List.set_eq_of_length_le (by simp; omega)

theorem drop_putAll {α : Type} : ∀ (as : List α) (l : List α) (b k : Nat), (putAll l (b + k) as).drop b = putAll (l.drop b) k as
  | [], _, _, _ => rfl
  | a :: as, l, b, k => by simp only [putAll]; rw [Nat.add_assoc, drop_putAll as, drop_set]

theorem take_putAll {α : Type} : ∀ (as : List α) (l : List α) (b k : Nat), (putAll l (b + k) as).take b = l.take b
  | [], _, _, _ => rfl
  | a :: as, l, b, k => by simp only [putAll]; rw [Nat.add_assoc, take_putAll as, take_set]

theorem length_putAll {α : Type} : ∀ (as : List α) (l : List α) (k : Nat), (putAll l k as).length = l.length
  | [], _, _ => rfl
  | a :: as, l, k => by simp only [putAll]; rw [length_putAll as]; simp

theorem mem_putAll {α : Type} : ∀ (as : List α) (l : List α) (k : Nat) (x : α), x ∈ putAll l k as → x ∈ as ∨ x ∈ l
  | [], _, _, _, m => .inr m
  | a :: as, l, k, x, m => by
    rcases mem_putAll as (l.set k a) (k + 1) x m with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_or_eq_of_mem_set h with h | h
      · exact .inr h
      · subst h; exact .inl (List.mem_cons_self ..)

theorem all_putAll {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All R as bs) : ∀ {l : List α} {m : List β} {k : Nat}, All R l m → All R (putAll l k as) (putAll m k bs) := by
  induction h with
  | nil => intro l m k h; exact h
  | cons r _ ih => intro l m k h; exact ih (h.set r)

/-! ## The heap -/

theorem Follow.is {S : State F} {v : Terms T} (g : Good K S v) {w y : Word} (f : Follow S.heap w y) {t : T} (r : K.is v w t) : K.is v y t := by
  induction f generalizing t with
  | here => exact r
  | was e _ ih => exact ih (is_eqv r (g.right _ _ e))

/-- And back, if it's no hole: so a call's arguments may be followed before they're kept. -/
theorem Follow.back {S : State F} {v : Terms T} (g : Good K S v) {w y : Word} (f : Follow S.heap w y) (nh : y ≠ .hole) {t : T} (r : K.is v y t) : K.is v w t := by
  cases f with
  | here => exact r
  | was e f => exact one nh (f.is g (g.right _ _ e)) r

theorem Follow.in_ {S : State F} {v : Terms T} (g : Good K S v) {w y : Word} (f : Follow S.heap w y) (h : w.in_ S.heap) : y.in_ S.heap := by
  induction f with
  | here => exact h
  | was e _ ih => exact ih (g.there _ _ e _ (List.mem_cons_self ..))

theorem follows_is {S : State F} {v : Terms T} (g : Good K S v) {as bs : List Word} (f : All (Follow S.heap) as bs) {ts : List T} (r : All (K.is v) as ts) :
    All (K.is v) bs ts := by
  induction f generalizing ts with
  | nil => cases r; exact .nil
  | cons f _ ih => cases r with | cons r rs => exact .cons (f.is g r) (ih rs)

theorem follows_back {S : State F} {v : Terms T} (g : Good K S v) {as bs : List Word} (f : All (Follow S.heap) as bs) (nh : .hole ∉ bs) {ts : List T}
    (r : All (K.is v) bs ts) : All (K.is v) as ts := by
  induction f generalizing ts with
  | nil => cases r; exact .nil
  | cons f _ ih =>
    cases r with
    | cons r rs => exact .cons (f.back g (fun h => nh (h ▸ List.mem_cons_self ..)) r) (ih (fun h => nh (List.mem_cons_of_mem _ h)) rs)

theorem follows_in {S : State F} {v : Terms T} (g : Good K S v) {as bs : List Word} (f : All (Follow S.heap) as bs) (h : ∀ a ∈ as, a.in_ S.heap) :
    ∀ b ∈ bs, b.in_ S.heap := by
  induction f with
  | nil => intro b m; simp at m
  | cons f _ ih =>
    intro b m
    rcases List.mem_cons.1 m with rfl | m
    · exact f.in_ g (h _ (List.mem_cons_self ..))
    · exact ih (fun a m => h a (List.mem_cons_of_mem _ m)) b m

theorem IsNumber.is {S : State F} {v : Terms T} (g : Good K S v) {n : Nat} {w : Word} (i : IsNumber S.heap n w) {t : T} (r : K.is v w t) : K.eqv t (K.num n) := by
  cases i with
  | small => exact r
  | long e => exact K.trans r (g.right _ _ e)

theorem IsCon.is {S : State F} {v : Terms T} (g : Good K S v) {w : Word} {i : Nat} {fields : List Word} (c : IsCon S.heap w i fields) {t : T} (r : K.is v w t) :
    ∃ fs u, All (K.is v) fields fs ∧ K.isCon i fs u ∧ K.eqv t u := by
  cases c with
  | small => exact ⟨[], _, .nil, r.2, r.1⟩
  | object e => obtain ⟨fs, u, all, c, e'⟩ := g.right _ _ e; exact ⟨fs, u, all, c, K.trans r e'⟩

theorem IsCon.in_ {S : State F} {v : Terms T} (g : Good K S v) {w : Word} {i : Nat} {fields : List Word} (c : IsCon S.heap w i fields) : ∀ x ∈ fields, x.in_ S.heap := by
  cases c with
  | small => intro x m; simp at m
  | object e => exact g.there _ _ e

/-- A new object that says right things of the term `t`. -/
theorem Good.new {S : State F} {v : Terms T} (g : Good K S v) {a : Nat} (free : S.heap a = none) {o : Obj F} (ho : ∀ w ∈ o.words, w.in_ S.heap) {t : T} (s : K.says v o t) :
    Good K { S with heap := put S.heap a o } (upd v a t) := by
  have k := same_new (v := v) free t
  refine ⟨fun b o' e w hw => ?_, fun b o' e => ?_, fun f as w e => ?_, fun k' w e => ?_⟩
  · simp only [put] at e
    split at e
    · cases e; exact in_put (ho w hw)
    · exact in_put (g.there b o' e w hw)
  · simp only [put] at e
    split at e
    · rename_i hb
      cases e; subst hb
      simpa [upd] using says_same k ho s
    · rename_i hb
      simpa [upd, hb] using says_same k (g.there b o' e) (g.right b o' e)
  · obtain ⟨i, nh, is⟩ := g.kept f as w e
    refine ⟨fun x hx => in_put (i x hx), nh, fun ts all => ?_⟩
    exact is_same k (i _ (List.mem_cons_self ..)) (is ts (all_same k.symm (fun x hx => by
      have := i x (List.mem_cons_of_mem _ hx); exact this) all))
  · obtain ⟨i, r⟩ := g.looked k' w e
    exact ⟨in_put i, is_same k i r⟩

/-- An object says something else of its term, which is right, too. -/
theorem Good.become {S : State F} {v : Terms T} (g : Good K S v) {a : Nat} {o : Obj F} (ho : ∀ w ∈ o.words, w.in_ S.heap) (s : K.says v o (v a)) :
    Good K { S with heap := put S.heap a o } v := by
  refine ⟨fun b o' e w hw => ?_, fun b o' e => ?_, fun f as w e => ?_, fun k' w e => ?_⟩
  · simp only [put] at e
    split at e
    · cases e; exact in_put (ho w hw)
    · exact in_put (g.there b o' e w hw)
  · simp only [put] at e
    split at e
    · rename_i hb
      cases e; exact hb ▸ s
    · exact g.right b o' e
  · obtain ⟨i, r⟩ := g.kept f as w e
    exact ⟨fun x hx => in_put (i x hx), r⟩
  · obtain ⟨i, r⟩ := g.looked k' w e
    exact ⟨in_put i, r⟩

/-- What a call gave for words that stand for some terms is right for whoever asks with these words again. -/
theorem Good.keep {S : State F} {v : Terms T} (g : Good K S v) {c' : F → List Word → Word → Prop} {f : F} {as : List Word} {w : Word} (k : Keeps S.heap S.kept c' f as w)
    (ia : ∀ a ∈ as, a.in_ S.heap) (iw : w.in_ S.heap) {ts : List T} (all : All (K.is v) as ts) (good : K.ok (K.fn f ts)) (r : K.is v w (K.fn f ts)) :
    Good K { S with kept := c' } v := by
  refine ⟨g.there, g.right, fun f' bs y e => ?_, g.looked⟩
  rcases k f' bs y e with e | ⟨rfl, rfl, fo, nh⟩
  · exact g.kept f' bs y e
  · refine ⟨fun x hx => ?_, nh, fun us al => is_eqv (K.symm (K.fn_eqv good (all_symm_ (one_term nh (follows_is g fo all) al)))) r⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact iw
    · exact follows_in g fo ia x hx

/-- With other variables, and with others that wait, the heap is as right as before. -/
theorem Good.of {S S' : State F} {v : Terms T} (g : Good K S v) (h : S'.heap = S.heap) (k : S'.kept = S.kept) (l : S'.looked = S.looked) : Good K S' v := by
  obtain ⟨a, b, c, d⟩ := g
  constructor
  · rw [h]; exact a
  · rw [h]; exact b
  · rw [k, h]; exact c
  · rw [l, h]; exact d

theorem Good.look {S : State F} {v : Terms T} (g : Good K S v) {k : Nat} {w : Word} (i : w.in_ S.heap) (r : K.is v w (K.term k)) :
    Good K { S with looked := upd S.looked k (some w) } v := by
  refine ⟨g.there, g.right, g.kept, fun k' y e => ?_⟩
  simp only [upd] at e
  split at e
  · rename_i h; cases e; subst h; exact ⟨i, r⟩
  · exact g.looked k' y e

/-- A word for the number `n`: whichever it is, it stands for it, and the heap has only got more. -/
theorem Good.number {S : State F} {v : Terms T} (g : Good K S v) {n : Nat} {w : Word} {h' : Heap F} (m : Number S.heap n w h') :
    ∃ v', Good K { S with heap := h' } v' ∧ Same_ S.heap v v' ∧ (∀ a, S.heap a ≠ none → h' a ≠ none) ∧ w.in_ h' ∧ ∀ t, K.eqv t (K.num n) → K.is v' w t := by
  cases m with
  | small => exact ⟨v, g.of rfl rfl rfl, fun _ _ => rfl, fun _ h => h, trivial, fun t e => e⟩
  | @long a free =>
    refine ⟨upd v a (K.num n), g.new free (o := .number n) (by simp [Obj.words]) (K.refl _), same_new free _, fun b h => ?_, in_new, fun t e => ?_⟩
    · exact in_put (w := .ref b) h
    · simpa [Kernel.is, upd] using e

/-! ## What waits -/

/-- What waits stays right when the heap gets more. -/
theorem Waits.same {h h' : Heap F} {v v' : Terms T} (k : Same_ h v v') (m : ∀ a, h a ≠ none → h' a ≠ none) {u : T} {stack : List Word} {ws : List (Wait F)} {t : T}
    (i : ∀ w ∈ stack, w.in_ h) (r : Waits K P h v u stack ws t) : Waits K P h' v' u stack ws t := by
  induction r with
  | done e => exact .done e
  | call c gd b env _ ih =>
    exact .call c gd b (all_same k (fun w hw => i w (List.mem_of_mem_drop hw)) env) (ih fun w hw => i w (List.mem_of_mem_take hw))
  | again c gd b env _ ih =>
    exact .again c gd b (all_same k (fun w hw => i w (List.mem_of_mem_drop hw)) env) (ih fun w hw => i w (List.mem_of_mem_take hw))
  | later there e _ ih => exact .later (m _ there) (k _ there ▸ e) (ih i)
  | term e _ ih => exact .term e (ih i)
  | kept b env e gd _ ih => exact .kept b (all_same k (fun w hw => i w (List.mem_of_mem_drop hw)) env) e gd (ih i)
  | more all e gd _ ih =>
    exact .more (all_same k (fun w hw => i w (List.mem_append_right _ hw)) all) e gd (ih fun w hw => i w (List.mem_append_left _ hw))

theorem IsValue.in_ {h : Heap F} {w : Word} (x : IsValue h w) : w.in_ h := by
  cases w with
  | ref a => obtain ⟨o, e, _⟩ := x; simp [Word.in_, e]
  | _ => trivial

/-- The heap has got more, or an object that waited has something else to say. -/
theorem IsValue.put {h : Heap F} {w : Word} (x : IsValue h w) {a : Nat} {o : Obj F} (n : ∀ o', h a = some o' → (∃ y, o' = .was y) ∨ (∃ f as b, o' = .later f as b) ∨ ∃ k b, o' = .term k b) :
    IsValue (put h a o) w := by
  cases w with
  | ref b =>
    obtain ⟨o', e, n1, n2, n3⟩ := x
    have : b ≠ a := by
      rintro rfl
      rcases n o' e with ⟨y, h⟩ | ⟨f, as, c, h⟩ | ⟨k, c, h⟩
      · exact n1 _ h
      · exact n2 _ _ _ h
      · exact n3 _ _ h
    exact ⟨o', by simp [Rules.put, this, e], n1, n2, n3⟩
  | _ => trivial

theorem free_waits {h : Heap F} {a : Nat} (free : h a = none) : ∀ o', h a = some o' → (∃ y, o' = .was y) ∨ (∃ f as b, o' = .later f as b) ∨ ∃ k b, o' = .term k b := by
  intro o' e; rw [free] at e; cases e

/-- The values stay values where `o` comes to a place that has none, and `o` itself has one if it's something that waited. -/
theorem values_put {h : Heap F} (vs : ∀ a x, h a = some (.was x) → IsValue h x) {a : Nat} {o : Obj F}
    (n : ∀ o', h a = some o' → (∃ y, o' = .was y) ∨ (∃ f as b, o' = .later f as b) ∨ ∃ k b, o' = .term k b) (ho : ∀ x, o = .was x → IsValue (put h a o) x) :
    ∀ b x, put h a o b = some (.was x) → IsValue (put h a o) x := by
  intro b x e
  simp only [put] at e
  split at e
  · cases e; exact ho x rfl
  · exact (vs b x e).put n

/-- The same objects are begun where `o` comes to a place that's not among them. -/
theorem Begun.put {S : State F} (b : Begun S) {a : Nat} {o : Obj F} (n : ∀ o', S.heap a = some o' → o'.isBegun = false) {S' : State F} (h : S'.heap = put S.heap a o)
    (w : S'.waits.filterMap Wait.object = S.waits.filterMap Wait.object) : Begun S' := by
  refine ⟨w ▸ b.1, fun c m => ?_⟩
  obtain ⟨o', e, y⟩ := b.2 c (w ▸ m)
  have : c ≠ a := by rintro rfl; have := n o' e; simp [this] at y
  exact ⟨o', by simp [h, Rules.put, this, e], y⟩

theorem Begun.of {S S' : State F} (b : Begun S) (h : S'.heap = S.heap) (w : S'.waits.filterMap Wait.object = S.waits.filterMap Wait.object) : Begun S' := by
  refine ⟨w ▸ b.1, fun c m => ?_⟩
  obtain ⟨o', e, y⟩ := b.2 c (w ▸ m)
  exact ⟨o', h ▸ e, y⟩

theorem not_begun {S : State F} (b : Begun S) {a : Nat} (n : ∀ o', S.heap a = some o' → o'.isBegun = false) : a ∉ S.waits.filterMap Wait.object := by
  intro m
  obtain ⟨o, e, y⟩ := b.2 a m
  simp [n o e] at y

/-- Whatever gives a term gives each one that equals it. -/
theorem Gives.to {pc : Nat} {σ : List T} {t t' : T} (e : K.eqv t' t) (h : Gives K P pc σ t) : Gives K P pc σ t' := by
  induction h with
  | next c s _ ih => exact .next c s (ih e)
  | case c ha _ ih => exact .case c ha fun d to n w u fs con l eq => ih d to n w u fs con l eq e
  | nat c ha _ _ ih0 ih1 => exact .nat c ha (fun h => ih0 h e) fun n h => ih1 n h e
  | twin c ha hb _ _ ih1 ih2 => exact .twin c ha hb (fun h => ih1 h e) (ih2 e)
  | same c ha hb of _ ih => exact .same c ha hb of fun h => ih h e
  | ret c ha e' => exact .ret c ha (K.trans e e')
  | goes c all args e' gs => exact .goes c all args (K.trans e e') gs
  | gives c fn args e' => exact .gives c fn args (K.trans e e')
  | leave c => exact .leave c

/-! ## A function begins -/

/-- `Vec::resize` to more. -/
theorem resize_more {α : Type} (s : List α) (k : Nat) (a : α) : resize s (s.length + k) a = s ++ List.replicate k a := by
  simp [resize, List.take_of_length_le]

theorem holes {v : Terms T} (t : T) : ∀ k : Nat, All (K.is v) (List.replicate k .hole) (List.replicate k t)
  | 0 => .nil
  | k + 1 => .cons trivial (holes t k)

/-- The arguments of `f` are the last on the stack: its code gives what whoever waits wants. -/
theorem enter_right (R : P.Right K) {u : T} {S : State F} {v : Terms T} (g : Good K S v) (is : ∀ w ∈ S.stack, w.in_ S.heap) (vs : ∀ a x, S.heap a = some (.was x) → IsValue S.heap x)
    (b : Begun S) {f : F} {pc : Nat} (st : P.start f = some pc) {low args : List Word} (hs : S.stack = low ++ args) (all : args.length = P.params f) {ts : List T}
    (is' : All (K.is v) args ts) (goods : ∀ t ∈ ts, K.ok t) {s : T} (good : K.ok s) (e : K.eqv s (K.fn f ts)) (r : Waits K P S.heap v u low S.waits s) :
    Right K P u (S.enter P f pc).1 (S.enter P f pc).2 v := by
  have hg := R.start st
  have le := R.vars f
  have hl : S.stack.length - P.params f = low.length := by rw [hs, List.length_append, all]; omega
  have hn : S.stack.length - P.params f + P.vars f = S.stack.length + (P.vars f - P.params f) := by rw [hs, List.length_append, all]; omega
  have hst : (S.enter P f pc).1.stack = low ++ (args ++ List.replicate (P.vars f - P.params f) .hole) := by
    show resize S.stack _ _ = _
    rw [hn, resize_more, hs, List.append_assoc]
  have hm : (S.enter P f pc).2 = .code pc low.length := by show Mode.code pc _ = _; rw [hl]
  refine ⟨g.of rfl rfl rfl, ?_, vs, b.of rfl rfl, ?_⟩
  · intro w m
    rw [hst] at m
    rcases List.mem_append.1 m with m | m
    · exact is w (hs ▸ List.mem_append_left _ m)
    · rcases List.mem_append.1 m with m | m
      · exact is w (hs ▸ List.mem_append_right _ m)
      · rw [List.eq_of_mem_replicate m]; trivial
  · rw [hm]
    show low.length ≤ (S.enter P f pc).1.stack.length ∧ _
    rw [hst]
    refine ⟨by simp, ts ++ List.replicate (P.vars f - P.params f) (K.num 0), s, (hg ts _ (by rw [← is'.length, all, R.params]) (by simp [R.params]) goods (K.ok_eqv e good)).to e, good, ?_, ?_⟩
    · simp only [Env, List.drop_left]; exact is'.append (holes _ _)
    · rw [List.take_left]; exact r

/-- An object that's no call and no closed term that waits. -/
def Obj.isValue : Obj F → Bool
  | .was _ | .later .. | .term .. => false
  | _ => true

theorem value_new {h : Heap F} {a : Nat} {o : Obj F} (is : o.isValue = true) : IsValue (put h a o) (.ref a) := by
  refine ⟨o, by simp [Rules.put], ?_, ?_, ?_⟩
  · intro x h; subst h; cases is
  · intro f as b h; subst h; cases is
  · intro k b h; subst h; cases is

/-! ## A value gets arguments -/

/-- What the machine holds besides its mode, right. -/
structure Holds (K : Kernel T F) (S : State F) (v : Terms T) : Prop where
  good : Good K S v
  stack : ∀ w ∈ S.stack, w.in_ S.heap
  values : ∀ a x, S.heap a = some (.was x) → IsValue S.heap x
  begun : Begun S

theorem apply_right (R : P.Right K) {u : T} {S : State F} {v : Terms T} (H : Holds K S v) {w : Word} {n : Nat} {next : State F × Mode} (a : Applies P S w n next)
    {low args : List Word} (hs : S.stack = low ++ args) (hn : n = low.length) {t s : T} {ts : List T} (it : K.is v w t) (is' : All (K.is v) args ts)
    (e : K.eqv s (K.apps t ts)) (good : K.ok s) (r : Waits K P S.heap v u low S.waits s) : ∃ v', Right K P u next.1 next.2 v' := by
  obtain ⟨g, is, vs, b⟩ := H
  have okA : K.ok (K.apps t ts) := K.ok_eqv e good
  have okT := (ok_apps okA).2
  cases a with
  | @few c f its low' args' a there stack less free =>
    obtain ⟨rfl, rfl⟩ : low = low' ∧ args = args' := List.append_inj (hs.symm.trans stack) hn.symm
    obtain ⟨n1, fs, all, e1, okF⟩ := g.right _ _ there
    have iw : ∀ w ∈ its ++ args, w.in_ S.heap := fun w m => by
      rcases List.mem_append.1 m with m | m
      · exact g.there _ _ there w m
      · exact is w (hs ▸ List.mem_append_right _ m)
    have len : fs.length + ts.length < K.params f := by rw [← all.length, ← is'.length, ← R.params]; exact less
    have says : K.says v (.closure f (its ++ args)) s := by
      refine ⟨⟨by rw [List.length_append]; omega, by rw [List.length_append, ← R.params]; exact less⟩, fs ++ ts, all.append is', ?_, fun a m => (List.mem_append.1 m).elim (okF a) (okT a)⟩
      rw [← fn_apps (by rw [← all.length]; exact n1.1) (by omega)]
      exact K.trans e (apps_eqv (K.trans it e1) ts okA)
    refine ⟨upd v a s, (g.new free (o := .closure f (its ++ args)) iw says).of rfl rfl rfl, ?_, ?_, ?_, ?_⟩
    · intro w m; exact in_put (is w (hs ▸ List.mem_append_left _ m))
    · exact values_put vs (free_waits free) (fun x h => by cases h)
    · exact b.put (o := .closure f (its ++ args)) (fun o' h => by rw [free] at h; cases h) rfl rfl
    · refine ⟨value_new rfl, s, by simp [Kernel.is, upd, K.refl], ?_⟩
      exact r.same (same_new free s) (fun _ h => in_put (w := .ref _) h) (fun w m => is w (hs ▸ List.mem_append_left _ m))
  | @all c f its low' args' pc there stack all start =>
    obtain ⟨rfl, rfl⟩ : low = low' ∧ args = args' := List.append_inj (hs.symm.trans stack) hn.symm
    obtain ⟨n1, fs, all', e1, okF⟩ := g.right _ _ there
    refine ⟨v, enter_right R (S := { S with stack := low ++ (its ++ args) }) (low := low) (args := its ++ args) (ts := fs ++ ts) (g.of rfl rfl rfl) ?_ vs (b.of rfl rfl) start rfl ?_
      (all'.append is') (fun a m => (List.mem_append.1 m).elim (okF a) (okT a)) good ?_ r⟩
    · intro w m
      rcases List.mem_append.1 m with m | m
      · exact is w (hs ▸ List.mem_append_left _ m)
      · rcases List.mem_append.1 m with m | m
        · exact g.there _ _ there w m
        · exact is w (hs ▸ List.mem_append_right _ m)
    · rw [List.length_append]; exact all
    · rw [← fn_apps (by rw [← all'.length]; exact n1.1) (by rw [← all'.length, ← is'.length, all, R.params]; exact Nat.le_refl _)]
      exact K.trans e (apps_eqv (K.trans it e1) ts okA)
  | @more c f its low' some_ others pc there stack all start =>
    obtain ⟨rfl, rfl⟩ : low = low' ∧ args = some_ ++ others := List.append_inj (hs.symm.trans stack) hn.symm
    obtain ⟨n1, fs, all', e1, okF⟩ := g.right _ _ there
    obtain ⟨t1, t2, rfl, r1, r2⟩ := is'.split
    have il : ∀ w ∈ low, w.in_ S.heap := fun w m => is w (hs ▸ List.mem_append_left _ m)
    have ok1 : K.ok (K.apps t t1) := by rw [apps_append] at okA; exact (ok_apps okA).1
    refine ⟨v, enter_right R (S := { S with stack := low ++ others ++ (its ++ some_), waits := .more low.length :: S.waits }) (low := low ++ others) (args := its ++ some_)
      (ts := fs ++ t1) (s := K.apps t t1) (g.of rfl rfl rfl) ?_ vs (b.of rfl rfl) start rfl ?_ (all'.append r1)
      (fun a m => (List.mem_append.1 m).elim (okF a) fun m => okT a (List.mem_append_left _ m)) ok1 ?_ ?_⟩
    · intro w m
      simp only [List.mem_append] at m
      rcases m with (m | m) | m | m
      · exact il w m
      · exact is w (hs ▸ List.mem_append_right _ (List.mem_append_right _ m))
      · exact g.there _ _ there w m
      · exact is w (hs ▸ List.mem_append_right _ (List.mem_append_left _ m))
    · rw [List.length_append]; exact all
    · rw [← fn_apps (by rw [← all'.length]; exact n1.1) (by rw [← all'.length, ← r1.length, all, R.params]; exact Nat.le_refl _)]
      exact apps_eqv (K.trans it e1) t1 ok1
    · exact .more r2 (by rw [← apps_append]; exact e) good r

/-! ## The steps -/

/-- Whether the instruction sets a variable, and the next one follows. -/
def Ins.sets : Ins F O → Bool
  | .word .. | .closed .. | .con .. | .closure .. | .later .. | .call .. | .apply .. | .op .. | .proj .. => true
  | _ => false

theorem Gives.sets {pc : Nat} {σ : List T} {t : T} (h : Gives K P pc σ t) {i : Ins F O} (c : P.code pc = some i) (is : i.sets = true) :
    ∃ x a, Sets K P σ i x a ∧ Gives K P (pc + 1) (σ.set x a) t := by
  cases h with
  | next c' s rest => rw [c] at c'; cases c'; exact ⟨_, _, s, rest⟩
  | case c' => rw [c] at c'; cases c'; cases is
  | nat c' => rw [c] at c'; cases c'; cases is
  | twin c' => rw [c] at c'; cases c'; cases is
  | same c' => rw [c] at c'; cases c'; cases is
  | ret c' => rw [c] at c'; cases c'; cases is
  | goes c' => rw [c] at c'; cases c'; cases is
  | gives c' => rw [c] at c'; cases c'; cases is
  | leave c' => rw [c] at c'; cases c'; cases is

/-- The machine at an instruction: what its variables stand for, and what the code from here on gives. -/
structure Here (K : Kernel T F) (P : Program F O) (u : T) (S : State F) (v : Terms T) (base : Nat) (σ : List T) (s : T) : Prop where
  holds : Holds K S v
  le : base ≤ S.stack.length
  env : Env K v S.stack base σ
  good : K.ok s
  waits : Waits K P S.heap v u (S.stack.take base) S.waits s

theorem Right.here {u : T} {S : State F} {pc base : Nat} {v : Terms T} (H : Right K P u S (.code pc base) v) : ∃ σ s, Gives K P pc σ s ∧ Here K P u S v base σ s := by
  obtain ⟨g, is, vs, b, le, σ, s, c, gd, env, r⟩ := H
  exact ⟨σ, s, c, ⟨g, is, vs, b⟩, le, env, gd, r⟩

theorem Here.right {u : T} {S : State F} {pc base : Nat} {v : Terms T} {σ : List T} {s : T} (H : Here K P u S v base σ s) (c : Gives K P pc σ s) :
    Right K P u S (.code pc base) v :=
  ⟨H.holds.good, H.holds.stack, H.holds.values, H.holds.begun, H.le, σ, s, c, H.good, H.env, H.waits⟩

/-- The heap has got more, and what there was says the same. -/
structure More (S S' : State F) (v v' : Terms T) : Prop where
  same : Same_ S.heap v v'
  more : ∀ a, S.heap a ≠ none → S'.heap a ≠ none

theorem More.refl (S : State F) (v : Terms T) : More S S v v := ⟨fun _ _ => rfl, fun _ h => h⟩

theorem More.in_ {S S' : State F} {v v' : Terms T} (m : More S S' v v') {w : Word} (h : w.in_ S.heap) : w.in_ S'.heap := by
  cases w with
  | ref a => exact m.more a h
  | _ => trivial

/-- The variable `x` gets a word that stands for `t`. -/
theorem Here.set {u : T} {S S' : State F} {v v' : Terms T} {base x : Nat} {σ : List T} {s : T} (H : Here K P u S v base σ s) (m : More S S' v v') (g : Good K S' v')
    (vs : ∀ a x, S'.heap a = some (.was x) → IsValue S'.heap x) (b : Begun S') {w : Word} (hs : S'.stack = S.stack.set (base + x) w) (hw : S'.waits = S.waits)
    (iw : w.in_ S'.heap) {t : T} (is : K.is v' w t) : Here K P u S' v' base (σ.set x t) s := by
  refine ⟨⟨g, fun y h => ?_, vs, b⟩, ?_, ?_, H.good, ?_⟩
  · rw [hs] at h
    rcases List.mem_or_eq_of_mem_set h with h | h
    · exact m.in_ (H.holds.stack y h)
    · exact h ▸ iw
  · rw [hs, List.length_set]; exact H.le
  · simp only [Env, hs, drop_set]
    exact (all_same m.same (fun w h => H.holds.stack w (List.mem_of_mem_drop h)) H.env).set is
  · rw [hs, take_set, hw]
    exact H.waits.same m.same m.more fun w h => H.holds.stack w (List.mem_of_mem_take h)

/-- And with a new object there. -/
theorem Here.new {u : T} {S : State F} {v : Terms T} {base x : Nat} {σ : List T} {s : T} (H : Here K P u S v base σ s) {a : Nat} (free : S.heap a = none) {o : Obj F}
    (ho : ∀ w ∈ o.words, w.in_ S.heap) (no : ∀ x, o ≠ .was x) {t : T} (says : K.says v o t) :
    Here K P u { S with heap := put S.heap a o, stack := S.stack.set (base + x) (.ref a) } (upd v a t) base (σ.set x t) s :=
  H.set (S' := { S with heap := put S.heap a o, stack := S.stack.set (base + x) (.ref a) }) (w := .ref a)
    ⟨same_new free t, fun b h => in_put (h := S.heap) (w := .ref b) h⟩ ((H.holds.good.new free ho says).of rfl rfl rfl)
    (values_put H.holds.values (free_waits free) fun x h => absurd h (no x)) (H.holds.begun.put (o := o) (fun o' h => by rw [free] at h; cases h) rfl rfl) rfl rfl in_new
    (by simpa [Kernel.is, upd] using K.refl t)

/-- With a word that there is. -/
theorem Here.store {u : T} {S : State F} {v : Terms T} {base x : Nat} {σ : List T} {s : T} (H : Here K P u S v base σ s) {w : Word} (iw : w.in_ S.heap) {t : T}
    (is : K.is v w t) : Here K P u { S with stack := S.stack.set (base + x) w } v base (σ.set x t) s :=
  H.set (S' := { S with stack := S.stack.set (base + x) w }) (w := w) ⟨fun _ _ => rfl, fun _ h => h⟩ (H.holds.good.of rfl rfl rfl) H.holds.values (H.holds.begun.of rfl rfl) rfl rfl iw is

/-- The arguments of an instruction: words that are there, and stand for the variables' terms. -/
theorem Here.args {u : T} {S : State F} {v : Terms T} {base : Nat} {σ : List T} {s : T} (H : Here K P u S v base σ s) {xs : List Nat} {as : List Word}
    (h : At (S.stack.drop base) xs as) : (∀ a ∈ as, a.in_ S.heap) ∧ ∃ ts, At σ xs ts ∧ All (K.is v) as ts := by
  refine ⟨fun a m => H.holds.stack a (List.mem_of_mem_drop (at_mem h a m)), at_all H.env h⟩

theorem Here.arg {u : T} {S : State F} {v : Terms T} {base : Nat} {σ : List T} {s : T} (H : Here K P u S v base σ s) {x : Nat} {w w' : Word}
    (h : (S.stack.drop base)[x]? = some w) (f : Follow S.heap w w') : w'.in_ S.heap ∧ ∃ t, σ[x]? = some t ∧ K.is v w' t := by
  obtain ⟨t, e, is⟩ := H.env.get h
  exact ⟨f.in_ H.holds.good (H.holds.stack w (List.mem_of_mem_drop (List.mem_of_getElem? h))), t, e, f.is H.holds.good is⟩

/-- What the variables' stretch and what waits below it are, for whoever comes back to this function. -/
theorem Here.call {u : T} {S : State F} {v : Terms T} {base x pc : Nat} {σ : List T} {s t : T} (H : Here K P u S v base σ s) (c : Gives K P pc (σ.set x t) s) :
    Waits K P S.heap v u S.stack (.call pc base x :: S.waits) t := .call c H.good H.le H.env H.waits

theorem step_word (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base x : Nat} {w : Word} (c : P.code pc = some (.word x w)) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u { S with stack := S.stack.set (base + x) w } (.code (pc + 1) base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨y, t, sets, rest⟩ := does.sets c rfl
  cases sets with
  | word h =>
    refine ⟨v, (H.store ?_ (h v)).right rest⟩
    cases w with
    | ref a => exact absurd rfl (R.words c a)
    | _ => trivial

theorem step_closed {u : T} {S : State F} {v : Terms T} {pc base x k : Nat} {w : Word} (c : P.code pc = some (.closed x k)) (l : S.looked k = some w)
    (H : Right K P u S (.code pc base) v) : ∃ v', Right K P u { S with stack := S.stack.set (base + x) w } (.code (pc + 1) base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨y, t, sets, rest⟩ := does.sets c rfl
  cases sets with
  | closed h =>
    obtain ⟨iw, is⟩ := H.holds.good.looked k w l
    exact ⟨v, (H.store iw (is_eqv h is)).right rest⟩

theorem step_con {u : T} {S : State F} {v : Terms T} {pc base x i a : Nat} {xs : List Nat} {as : List Word} (c : P.code pc = some (.con x i xs))
    (args : At (S.stack.drop base) xs as) (free : S.heap a = none) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u { S with heap := put S.heap a (.con i as), stack := S.stack.set (base + x) (.ref a) } (.code (pc + 1) base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨y, t, sets, rest⟩ := does.sets c rfl
  cases sets with
  | con args' con e =>
    obtain ⟨ia, ts, at_, is⟩ := H.args args
    obtain rfl := at_one args' at_
    exact ⟨_, (H.new free (o := .con i as) ia (fun x h => by cases h) (t := t) ⟨_, _, is, con, e⟩).right rest⟩

theorem step_closure {u : T} {S : State F} {v : Terms T} {pc base x a : Nat} {f : F} {xs : List Nat} {as : List Word} (c : P.code pc = some (.closure x f xs))
    (args : At (S.stack.drop base) xs as) (free : S.heap a = none) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u { S with heap := put S.heap a (.closure f as), stack := S.stack.set (base + x) (.ref a) } (.code (pc + 1) base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨y, t, sets, rest⟩ := does.sets c rfl
  cases sets with
  | closure few args' e gs =>
    obtain ⟨ia, ts, at_, is⟩ := H.args args
    obtain rfl := at_one args' at_
    exact ⟨_, (H.new free (o := .closure f as) ia (fun x h => by cases h) (t := t) ⟨by rw [at_length args]; exact few, _, is, e, gs⟩).right rest⟩

/-- Where the heap has only got more, a word stands for the same as before. -/
theorem Follow.more {h h' : Heap F} (m : ∀ a o, h a = some o → h' a = some o) {w y : Word} (f : Follow h w y) : Follow h' w y := by
  induction f with
  | here => exact .here
  | was e _ ih => exact .was (m _ _ e) ih

theorem put_more {h : Heap F} {a : Nat} (free : h a = none) (o : Obj F) : ∀ b o', h b = some o' → put h a o b = some o' := by
  intro b o' e
  have : b ≠ a := by rintro rfl; rw [free] at e; cases e
  simp [Rules.put, this, e]

theorem Keeps.more {h h' : Heap F} (m : ∀ a o, h a = some o → h' a = some o) {c c' : F → List Word → Word → Prop} {f : F} {as : List Word} {w : Word} (k : Keeps h c c' f as w) :
    Keeps h' c c' f as w := by
  intro g bs y e
  rcases k g bs y e with e | ⟨r1, r2, fo, nh⟩
  · exact .inl e
  · exact .inr ⟨r1, r2, fo.mono fun _ _ _ f => f.more m, nh⟩

theorem step_later {u : T} {S : State F} {v : Terms T} {pc base x a : Nat} {f : F} {xs : List Nat} {as : List Word} {c' : F → List Word → Word → Prop}
    (c : P.code pc = some (.later x f xs)) (args : At (S.stack.drop base) xs as) (free : S.heap a = none) (keeps : Keeps S.heap S.kept c' f as (.ref a))
    (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u { S with heap := put S.heap a (.later f as false), kept := c', stack := S.stack.set (base + x) (.ref a) } (.code (pc + 1) base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨y, t, sets, rest⟩ := does.sets c rfl
  cases sets with
  | later all args' e gs gd =>
    obtain ⟨ia, ts, at_, is⟩ := H.args args
    obtain rfl := at_one args' at_
    have N := H.new (x := x) free (o := .later f as false) ia (fun x h => by cases h) (t := t) ⟨by rw [at_length args]; exact all, _, is, e, gs, gd⟩
    have k := same_new (v := v) free t
    have G := N.holds.good.keep (f := f) (as := as) (w := .ref a) (keeps.more (put_more free _)) (fun b m => in_put (ia b m)) in_new (all_same k ia is) (K.ok_eqv e gd)
      (by simpa [Kernel.is, upd] using K.symm e)
    exact ⟨_, (Here.mk ⟨G.of rfl rfl rfl, N.holds.stack, N.holds.values, N.holds.begun.of rfl rfl⟩ N.le N.env N.good N.waits).right rest⟩

theorem step_kept {u : T} {S : State F} {v : Terms T} {pc base x : Nat} {f : F} {xs : List Nat} {as bs : List Word} {w : Word}
    (c : P.code pc = some (.later x f xs) ∨ P.code pc = some (.call x f xs)) (args : At (S.stack.drop base) xs as) (now : All (Follow S.heap) as bs) (k : S.kept f bs w)
    (H : Right K P u S (.code pc base) v) : ∃ v', Right K P u { S with stack := S.stack.set (base + x) w } (.code (pc + 1) base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  have : ∃ t as, At σ xs as ∧ K.eqv t (K.fn f as) ∧ Gives K P (pc + 1) (σ.set x t) s := by
    rcases c with c | c
    · obtain ⟨y, t, sets, rest⟩ := does.sets c rfl
      cases sets with | later _ a e _ _ => exact ⟨t, _, a, e, rest⟩
    · obtain ⟨y, t, sets, rest⟩ := does.sets c rfl
      cases sets with | call _ a e _ _ => exact ⟨t, _, a, e, rest⟩
  obtain ⟨t, _, args', e, rest⟩ := this
  obtain ⟨ia, ts, at_, is⟩ := H.args args
  obtain rfl := at_one args' at_
  obtain ⟨i, nh, gave⟩ := H.holds.good.kept f bs w k
  exact ⟨v, (H.store (i w (List.mem_cons_self ..)) (is_eqv e (gave _ (follows_is H.holds.good now is)))).right rest⟩

theorem step_call (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base x to : Nat} {f : F} {xs : List Nat} {as : List Word} (c : P.code pc = some (.call x f xs))
    (args : At (S.stack.drop base) xs as) (start : P.start f = some to) (keep : Bool) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u (State.enter { S with stack := S.stack ++ as, waits := (if keep then [.kept f xs base] else []) ++ .call (pc + 1) base x :: S.waits } P f to).1
      (State.enter { S with stack := S.stack ++ as, waits := (if keep then [.kept f xs base] else []) ++ .call (pc + 1) base x :: S.waits } P f to).2 v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨y, t, sets, rest⟩ := does.sets c rfl
  cases sets with
  | call all args' e gs gd =>
    obtain ⟨ia, ts, at_, is⟩ := H.args args
    obtain rfl := at_one args' at_
    have W := H.call rest
    refine ⟨v, enter_right R (S := { S with stack := S.stack ++ as, waits := (if keep then [.kept f xs base] else []) ++ .call (pc + 1) base x :: S.waits })
      (low := S.stack) (args := as) (ts := _) (H.holds.good.of rfl rfl rfl) ?_ H.holds.values (H.holds.begun.of rfl ?_) start rfl ?_ is gs gd e ?_⟩
    · intro w m
      rcases List.mem_append.1 m with m | m
      · exact H.holds.stack w m
      · exact ia w m
    · cases keep <;> rfl
    · rw [at_length args, all, R.params]
    · cases keep
      · exact W
      · exact .kept H.le H.env (fun as m => at_one args' m ▸ e) gd W

theorem step_apply (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base x y : Nat} {xs : List Nat} {as : List Word} {w w' : Word} {next : State F × Mode}
    (c : P.code pc = some (.apply x y xs)) (args : At (S.stack.drop base) xs as) (ey : (S.stack.drop base)[y]? = some w) (now : Follow S.heap w w')
    (a : Applies P { S with stack := S.stack ++ as, waits := .call (pc + 1) base x :: S.waits } w' S.stack.length next) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u next.1 next.2 v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨z, t, sets, rest⟩ := does.sets c rfl
  cases sets with
  | apply fn args' e gd =>
    obtain ⟨ia, ts, at_, is⟩ := H.args args
    obtain rfl := at_one args' at_
    obtain ⟨_, g, eg, ig⟩ := H.arg ey now
    obtain rfl := Option.some.inj (fn.symm.trans eg)
    refine apply_right R (S := { S with stack := S.stack ++ as, waits := .call (pc + 1) base x :: S.waits }) (low := S.stack) (args := as)
      ⟨H.holds.good.of rfl rfl rfl, ?_, H.holds.values, H.holds.begun.of rfl rfl⟩ a rfl rfl ig is e gd
      (H.call rest)
    intro w m
    rcases List.mem_append.1 m with m | m
    · exact H.holds.stack w m
    · exact ia w m

/-- The heap got a number, perhaps. -/
theorem Here.number {u : T} {S : State F} {v : Terms T} {base : Nat} {σ : List T} {s : T} (H : Here K P u S v base σ s) {n : Nat} {w : Word} {h' : Heap F}
    (m : Number S.heap n w h') : ∃ v', Here K P u { S with heap := h' } v' base σ s ∧ w.in_ h' ∧ ∀ t, K.eqv t (K.num n) → K.is v' w t := by
  obtain ⟨v', g, k, more, iw, is⟩ := H.holds.good.number m
  have M : More S { S with heap := h' } v v' := ⟨k, more⟩
  refine ⟨v', ⟨⟨g, fun y h => M.in_ (H.holds.stack y h), ?_, ?_⟩, H.le, all_same k (fun w h => H.holds.stack w (List.mem_of_mem_drop h)) H.env, H.good,
    H.waits.same k more fun w h => H.holds.stack w (List.mem_of_mem_take h)⟩, iw, is⟩
  · cases m with
    | small => exact H.holds.values
    | long free => exact values_put H.holds.values (free_waits free) fun x h => by cases h
  · cases m with
    | small => exact H.holds.begun
    | @long a free => exact H.holds.begun.put (o := .number n) (fun o' h => by rw [free] at h; cases h) rfl rfl

theorem step_op_num {u : T} {S : State F} {v : Terms T} {pc base x y z m n r : Nat} {o : O} {a b a' b' w : Word} {h' : Heap F}
    (c : P.code pc = some (.op x o y z)) (ey : (S.stack.drop base)[y]? = some a) (ez : (S.stack.drop base)[z]? = some b) (na : Follow S.heap a a')
    (nb : Follow S.heap b b') (ia : IsNumber S.heap m a') (ib : IsNumber S.heap n b') (op : P.op o m n = some (.inl r)) (number : Number S.heap r w h')
    (H : Right K P u S (.code pc base) v) : ∃ v', Right K P u { S with heap := h', stack := S.stack.set (base + x) w } (.code (pc + 1) base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨_, t, sets, rest⟩ := does.sets c rfl
  cases sets with
  | op hb hc num =>
    obtain ⟨_, ta, ea, ra⟩ := H.arg ey na
    obtain ⟨_, tb, eb, rb⟩ := H.arg ez nb
    obtain rfl := Option.some.inj (hb.symm.trans ea)
    obtain rfl := Option.some.inj (hc.symm.trans eb)
    have g := H.holds.good
    obtain ⟨v', N, iw, is⟩ := H.number number
    exact ⟨v', (N.store (x := x) iw (is _ (num m n r (ia.is g ra) (ib.is g rb) op))).right rest⟩

theorem step_op_bit (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base x y z m n : Nat} {r : Bool} {o : O} {a b a' b' : Word}
    (c : P.code pc = some (.op x o y z)) (ey : (S.stack.drop base)[y]? = some a) (ez : (S.stack.drop base)[z]? = some b) (na : Follow S.heap a a')
    (nb : Follow S.heap b b') (ia : IsNumber S.heap m a') (ib : IsNumber S.heap n b') (op : P.op o m n = some (.inr r))
    (H : Right K P u S (.code pc base) v) : ∃ v', Right K P u { S with stack := S.stack.set (base + x) (P.bools r) } (.code (pc + 1) base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨_, t, sets, rest⟩ := does.sets c rfl
  cases sets with
  | op hb hc _ bit =>
    obtain ⟨_, ta, ea, ra⟩ := H.arg ey na
    obtain ⟨_, tb, eb, rb⟩ := H.arg ez nb
    obtain rfl := Option.some.inj (hb.symm.trans ea)
    obtain rfl := Option.some.inj (hc.symm.trans eb)
    have g := H.holds.good
    refine ⟨v, (H.store ?_ (is_eqv (bit m n r (ia.is g ra) (ib.is g rb) op) (R.bools r v))).right rest⟩
    cases hb : P.bools r with
    | ref a => exact absurd hb (R.bools_small r a)
    | _ => trivial

theorem step_proj {u : T} {S : State F} {v : Terms T} {pc base x y i b j : Nat} {w f : Word} {fields : List Word} (c : P.code pc = some (.proj x y (P.type j) i))
    (ey : (S.stack.drop base)[y]? = some w) (now : Follow S.heap w (.ref b)) (con : S.heap b = some (.con j fields)) (field : fields[i]? = some f)
    (H : Right K P u S (.code pc base) v) : ∃ v', Right K P u { S with stack := S.stack.set (base + x) f } (.code (pc + 1) base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨_, t, sets, rest⟩ := does.sets c rfl
  cases sets with
  | proj hb h =>
    obtain ⟨_, ty, ey', ry⟩ := H.arg ey now
    obtain rfl := Option.some.inj (hb.symm.trans ey')
    obtain ⟨fs, u', all, con', eq⟩ := (IsCon.object con).is H.holds.good ry
    obtain ⟨tf, ef, rf⟩ := all.get field
    exact ⟨v, (H.store ((IsCon.object con).in_ H.holds.good f (List.mem_of_getElem? field)) (is_eqv (h j fs u' tf rfl con' eq ef) rf)).right rest⟩

theorem step_case {u : T} {S : State F} {v : Terms T} {pc base x to n fields i : Nat} {ways : List (Nat × Nat × Nat)} {w w' : Word} {its : List Word}
    (c : P.code pc = some (.case x ways fields)) (ex : (S.stack.drop base)[x]? = some w) (now : Follow S.heap w w') (con : IsCon S.heap w' i its)
    (way : ways.lookup i = some (to, n)) (all : its.length = n) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u { S with stack := putAll S.stack (base + fields) its } (.code to base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨_, tx, ex', rx⟩ := H.arg ex now
  obtain ⟨fs, u', al, con', eq⟩ := con.is H.holds.good rx
  cases does with
  | next c' sets => rw [c] at c'; cases c'; cases sets
  | case c' ha way' =>
    rw [c] at c'; cases c'
    obtain rfl := Option.some.inj (ha.symm.trans ex')
    refine ⟨v, H.holds.good.of rfl rfl rfl, ?_, H.holds.values, H.holds.begun.of rfl rfl, ?_, putAll σ fields fs, s,
      way' i to n way u' fs con' (by rw [← al.length, all]) eq, H.good, ?_, ?_⟩
    · intro y h
      rcases mem_putAll _ _ _ _ h with h | h
      · exact con.in_ H.holds.good y h
      · exact H.holds.stack y h
    · rw [length_putAll]; exact H.le
    · simp only [Env, drop_putAll]; exact all_putAll al H.env
    · rw [take_putAll]; exact H.waits
  | nat c' => rw [c] at c'; cases c'
  | twin c' => rw [c] at c'; cases c'
  | same c' => rw [c] at c'; cases c'
  | ret c' => rw [c] at c'; cases c'
  | goes c' => rw [c] at c'; cases c'
  | gives c' => rw [c] at c'; cases c'
  | leave c' => rw [c] at c'; cases c'

theorem step_nat {u : T} {S : State F} {v : Terms T} {pc base x to before m : Nat} {w w' p : Word} {h' : Heap F} (c : P.code pc = some (.nat x to before))
    (ex : (S.stack.drop base)[x]? = some w) (now : Follow S.heap w w') (H : Right K P u S (.code pc base) v) :
    (IsNumber S.heap 0 w' → ∃ v', Right K P u S (.code to base) v') ∧
    (IsNumber S.heap (m + 1) w' → Number S.heap m p h' → ∃ v', Right K P u { S with heap := h', stack := S.stack.set (base + before) p } (.code (pc + 1) base) v') := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨_, tx, ex', rx⟩ := H.arg ex now
  cases does with
  | next c' sets => rw [c] at c'; cases c'; cases sets
  | nat c' ha at0 at1 =>
    rw [c] at c'; cases c'
    obtain rfl := Option.some.inj (ha.symm.trans ex')
    refine ⟨fun n => ⟨v, H.right (at0 (n.is H.holds.good rx))⟩, fun n number => ?_⟩
    obtain ⟨v', N, iw, is⟩ := H.number number
    exact ⟨v', (N.store (x := before) iw (is _ (K.refl _))).right (at1 m (n.is H.holds.good rx))⟩
  | case c' => rw [c] at c'; cases c'
  | twin c' => rw [c] at c'; cases c'
  | same c' => rw [c] at c'; cases c'
  | ret c' => rw [c] at c'; cases c'
  | goes c' => rw [c] at c'; cases c'
  | gives c' => rw [c] at c'; cases c'
  | leave c' => rw [c] at c'; cases c'

theorem step_twin {u : T} {S : State F} {v : Terms T} {pc base x y other : Nat} (c : P.code pc = some (.twin x y other)) (H : Right K P u S (.code pc base) v) :
    (∀ {a b w : Word}, (S.stack.drop base)[x]? = some a → (S.stack.drop base)[y]? = some b → Follow S.heap a w → Follow S.heap b w → w ≠ .hole →
      ∃ v', Right K P u S (.code (pc + 1) base) v') ∧ ∃ v', Right K P u S (.code other base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  cases does with
  | next c' sets => rw [c] at c'; cases c'; cases sets
  | twin c' ha hb one_ two =>
    rw [c] at c'; cases c'
    refine ⟨fun ex ey na nb nh => ?_, v, H.right two⟩
    obtain ⟨_, ta, ea, ra⟩ := H.arg ex na
    obtain ⟨_, tb, eb, rb⟩ := H.arg ey nb
    obtain rfl := Option.some.inj (ha.symm.trans ea)
    obtain rfl := Option.some.inj (hb.symm.trans eb)
    exact ⟨v, H.right (one_ (K.symm (one nh ra rb)))⟩
  | same c' => rw [c] at c'; cases c'
  | case c' => rw [c] at c'; cases c'
  | nat c' => rw [c] at c'; cases c'
  | ret c' => rw [c] at c'; cases c'
  | goes c' => rw [c] at c'; cases c'
  | gives c' => rw [c] at c'; cases c'
  | leave c' => rw [c] at c'; cases c'

/-- Two of one type that have one value are equal. -/
theorem OneValue.eqv (R : P.Right K) {S : State F} {v : Terms T} (G : Good K S v) {two : Two} (h : OneValue P S.heap two) : match two with
    | .words a b => ∀ {t u : T}, K.is v a t → K.is v b u → K.one t u → K.eqv t u
    | .fields c k as bs => as.length = bs.length ∧ ∀ {fs gs : List T}, All (K.is v) as fs → All (K.is v) bs gs →
        (∀ {j f g}, fs[j]? = some f → gs[j]? = some g → (∀ i, i < j → ∀ {f g}, fs[i]? = some f → gs[i]? = some g → K.eqv f g) → K.one f g ∧ (K.proof c (k + j) → K.eqv f g)) → All K.eqv fs gs := by
  -- the next two fields are equal: then so are the others
  have next : ∀ {c k : Nat} {f g : T} {fs gs : List T}, K.eqv f g →
      (∀ {j f' g'}, (f :: fs)[j]? = some f' → (g :: gs)[j]? = some g' → (∀ i, i < j → ∀ {f' g'}, (f :: fs)[i]? = some f' → (g :: gs)[i]? = some g' → K.eqv f' g') →
        K.one f' g' ∧ (K.proof c (k + j) → K.eqv f' g')) →
      ∀ {j f' g'}, fs[j]? = some f' → gs[j]? = some g' → (∀ i, i < j → ∀ {f' g'}, fs[i]? = some f' → gs[i]? = some g' → K.eqv f' g') → K.one f' g' ∧ (K.proof c (k + 1 + j) → K.eqv f' g') := by
    intro c k f g fs gs e law j f' g' hf hg before
    have := law (j := j + 1) (by simpa using hf) (by simpa using hg) fun i hi f1 g1 h1 h2 => by
      cases i with
      | zero => simp at h1 h2; exact h1 ▸ h2 ▸ e
      | succ i => exact before i (Nat.lt_of_succ_lt_succ hi) (by simpa using h1) (by simpa using h2)
    rwa [show k + (j + 1) = k + 1 + j by omega] at this
  induction h with
  | word n => intro t u r q _; exact K.symm (one n r q)
  | follow na nb _ ih => intro t u r q o; exact ih (na.is G r) (nb.is G q) o
  | number ia ib => intro t u r q _; exact K.trans (ia.is G r) (K.symm (ib.is G q))
  | con ea eb _ ih =>
    intro t u r q o
    obtain ⟨fs, t', af, cf, et⟩ := G.right _ _ ea
    obtain ⟨gs, u', ag, cg, eu⟩ := G.right _ _ eb
    have et := K.trans r et
    have eu := K.trans q eu
    have o := K.one_eqv o et eu
    have len : fs.length = gs.length := by rw [← af.length, ← ag.length]; exact ih.1
    have all := ih.2 af ag fun hf hg before => by rw [Nat.zero_add]; exact K.one_con o cf cg len hf hg before
    exact K.trans et (K.trans (K.con_eqv o cf cg all) (K.symm eu))
  | nil => exact ⟨rfl, fun af ag _ => by cases af; cases ag; exact .nil⟩
  | proof is _ ih =>
    refine ⟨by simp [ih.1], fun af ag law => ?_⟩
    cases af with | cons _ af =>
    cases ag with | cons _ ag =>
    have e := (law (j := 0) rfl rfl fun i hi => absurd hi (Nat.not_lt_zero i)).2 (R.proofs is)
    exact .cons e (ih.2 af ag (next e law))
  | cons _ _ ih1 ih2 =>
    refine ⟨by simp [ih2.1], fun af ag law => ?_⟩
    cases af with | cons rf af =>
    cases ag with | cons rg ag =>
    have e := ih1 rf rg (law (j := 0) rfl rfl fun i hi => absurd hi (Nat.not_lt_zero i)).1
    exact .cons e (ih2.2 af ag (next e law))

theorem step_same (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base x y : Nat} {a b : Word} (c : P.code pc = some (.same x y)) (ex : (S.stack.drop base)[x]? = some a)
    (ey : (S.stack.drop base)[y]? = some b) (is : OneValue P S.heap (.words a b)) (H : Right K P u S (.code pc base) v) : ∃ v', Right K P u S (.code (pc + 1) base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  cases does with
  | next c' sets => rw [c] at c'; cases c'; cases sets
  | same c' ha hb of one_ =>
    rw [c] at c'; cases c'
    obtain ⟨_, ta, ea, ra⟩ := H.arg ex .here
    obtain ⟨_, tb, eb, rb⟩ := H.arg ey .here
    obtain rfl := Option.some.inj (ha.symm.trans ea)
    obtain rfl := Option.some.inj (hb.symm.trans eb)
    exact ⟨v, H.right (one_ (is.eqv R H.holds.good ra rb of))⟩
  | twin c' => rw [c] at c'; cases c'
  | case c' => rw [c] at c'; cases c'
  | nat c' => rw [c] at c'; cases c'
  | ret c' => rw [c] at c'; cases c'
  | goes c' => rw [c] at c'; cases c'
  | gives c' => rw [c] at c'; cases c'
  | leave c' => rw [c] at c'; cases c'

/-! ## A function's end -/

theorem Gives.end {pc : Nat} {σ : List T} {t : T} (h : Gives K P pc σ t) : (∀ {x}, P.code pc = some (.ret x) → ∃ a, σ[x]? = some a ∧ K.eqv t a) ∧
    (∀ {f xs}, P.code pc = some (.goes f xs) → xs.length = K.params f ∧ ∃ as, At σ xs as ∧ K.eqv t (K.fn f as) ∧ ∀ a ∈ as, K.ok a) ∧
    ∀ {y xs}, P.code pc = some (.gives y xs) → ∃ g as, σ[y]? = some g ∧ At σ xs as ∧ K.eqv t (K.apps g as) := by
  cases h with
  | next c' s => refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> (rw [c] at c'; cases c'; cases s)
  | case c' => refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> (rw [c] at c'; cases c')
  | nat c' => refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> (rw [c] at c'; cases c')
  | twin c' => refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> (rw [c] at c'; cases c')
  | same c' => refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> (rw [c] at c'; cases c')
  | leave c' => refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> (rw [c] at c'; cases c')
  | ret c' ha e => refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> (rw [c] at c'; cases c'); exact ⟨_, ha, e⟩
  | goes c' all args e gs => refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> (rw [c] at c'; cases c'); exact ⟨all, _, args, e, gs⟩
  | gives c' fn args e => refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> (rw [c] at c'; cases c'); exact ⟨_, _, fn, args, e⟩

theorem step_ret {u : T} {S : State F} {v : Terms T} {pc base x : Nat} {w w' : Word} (c : P.code pc = some (.ret x)) (ex : (S.stack.drop base)[x]? = some w)
    (now : Follow S.heap w w') (value : IsValue S.heap w') (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u { S with stack := S.stack.take base } (.gives w') v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨_, tx, ex', rx⟩ := H.arg ex now
  obtain ⟨_, ha, e⟩ := does.end.1 c
  obtain rfl := Option.some.inj (ha.symm.trans ex')
  exact ⟨v, H.holds.good.of rfl rfl rfl, fun y h => H.holds.stack y (List.mem_of_mem_take h), H.holds.values, H.holds.begun.of rfl rfl, value, s, is_eqv e rx, H.waits⟩

theorem step_goes (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base to : Nat} {f : F} {xs : List Nat} {as : List Word} (c : P.code pc = some (.goes f xs))
    (args : At (S.stack.drop base) xs as) (start : P.start f = some to) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u (State.enter { S with stack := S.stack.take base ++ as } P f to).1 (State.enter { S with stack := S.stack.take base ++ as } P f to).2 v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨ia, ts, at_, is⟩ := H.args args
  obtain ⟨all, _, args', e, gs⟩ := does.end.2.1 c
  obtain rfl := at_one args' at_
  refine ⟨v, enter_right R (S := { S with stack := S.stack.take base ++ as }) (low := S.stack.take base) (args := as) (ts := _) (H.holds.good.of rfl rfl rfl) ?_
    H.holds.values (H.holds.begun.of rfl rfl) start rfl (by rw [at_length args, all, R.params]) is gs H.good e H.waits⟩
  intro w m
  rcases List.mem_append.1 m with m | m
  · exact H.holds.stack w (List.mem_of_mem_take m)
  · exact ia w m

theorem step_gives (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base y : Nat} {xs : List Nat} {as : List Word} {w w' : Word} {next : State F × Mode}
    (c : P.code pc = some (.gives y xs)) (args : At (S.stack.drop base) xs as) (ey : (S.stack.drop base)[y]? = some w) (now : Follow S.heap w w')
    (a : Applies P { S with stack := S.stack.take base ++ as } w' base next) (H : Right K P u S (.code pc base) v) : ∃ v', Right K P u next.1 next.2 v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨ia, ts, at_, is⟩ := H.args args
  obtain ⟨_, g, eg, ig⟩ := H.arg ey now
  obtain ⟨_, _, fn, args', e⟩ := does.end.2.2 c
  obtain rfl := at_one args' at_
  obtain rfl := Option.some.inj (fn.symm.trans eg)
  refine apply_right R (S := { S with stack := S.stack.take base ++ as }) (low := S.stack.take base) (args := as)
    ⟨H.holds.good.of rfl rfl rfl, ?_, H.holds.values, H.holds.begun.of rfl rfl⟩ a rfl (by rw [List.length_take]; have := H.le; omega) ig is e H.good H.waits
  intro w m
  rcases List.mem_append.1 m with m | m
  · exact H.holds.stack w (List.mem_of_mem_take m)
  · exact ia w m

/-! ## Closed terms -/

theorem step_meet {u : T} {S : State F} {v : Terms T} {pc base k a : Nat} (R : P.Right K) (named : Names P S pc k) (free : S.heap a = none) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u { S with heap := put S.heap a (.term k false), looked := upd S.looked k (some (.ref a)) } (.code pc base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  -- (the instruction's variable stands for a good term, and so do a good constructor's fields)
  have good : K.ok (K.term k) := by
    rcases named with ⟨x, c⟩ | ⟨b, j, i, fields, there, look, m⟩
    · obtain ⟨_, _, sets, _⟩ := does.sets c rfl
      cases sets with | closed h ok => exact K.ok_eqv h ok
    · obtain ⟨e, ok⟩ : K.eqv (v b) (K.term j) ∧ K.ok (v b) := H.holds.good.right _ _ there
      obtain ⟨fs, t, con, eq, all⟩ := R.look_con look (K.ok_eqv e ok)
      have goods := K.ok_con con (K.ok_eqv eq (K.ok_eqv e ok))
      obtain ⟨n, _, hn⟩ := List.mem_iff_getElem.1 m
      obtain ⟨a, ha, e'⟩ := all.get (i := n) (by rw [List.getElem?_eq_some_iff]; exact ⟨_, hn⟩)
      exact K.ok_eqv e' (goods a (List.mem_of_getElem? ha))
  have g := H.holds.good.new free (o := .term k false) (t := K.term k) (by simp [Obj.words]) ⟨K.refl _, good⟩
  have k' := same_new (v := v) free (K.term k)
  refine ⟨_, (g.look (k := k) (w := .ref a) in_new (by simpa [Kernel.is, upd] using K.refl _)).of rfl rfl rfl, fun y h => in_put (H.holds.stack y h),
    values_put H.holds.values (free_waits free) (fun x h => by cases h), H.holds.begun.put (o := .term k false) (fun o' h => by rw [free] at h; cases h) rfl rfl, H.le, σ, s, does, H.good,
    all_same k' (fun w h => H.holds.stack w (List.mem_of_mem_drop h)) H.env,
    H.waits.same k' (fun b h => in_put (h := S.heap) (w := .ref b) h) fun w h => H.holds.stack w (List.mem_of_mem_take h)⟩

/-- An object that waited has its value: whatever the machine is at stays right. -/
theorem Here.become {u : T} {S : State F} {v : Terms T} {base : Nat} {σ : List T} {s : T} (H : Here K P u S v base σ s) {a : Nat} {o : Obj F} {w : Word}
    (e : S.heap a = some o) (waited : (∃ y, o = .was y) ∨ (∃ f as b, o = .later f as b) ∨ ∃ k b, o = .term k b) (nb : o.isBegun = false) (iw : IsValue S.heap w)
    (is : K.is v w (v a)) : Here K P u { S with heap := put S.heap a (.was w) } v base σ s := by
  have n : ∀ o', S.heap a = some o' → (∃ y, o' = .was y) ∨ (∃ f as b, o' = .later f as b) ∨ ∃ k b, o' = .term k b := fun o' h => by rw [e] at h; cases h; exact waited
  refine ⟨⟨H.holds.good.become (o := .was w) (fun y h => by simp [Obj.words] at h; exact h ▸ iw.in_) is, fun y h => in_put (H.holds.stack y h),
    values_put H.holds.values n (fun x h => by injection h with h; exact h ▸ iw.put n), H.holds.begun.put (o := .was w) (fun o' h => by rw [e] at h; cases h; exact nb) rfl rfl⟩, H.le, H.env, H.good,
    H.waits.same (fun _ _ => rfl) (fun b h => in_put (h := S.heap) (w := .ref b) h) fun w h => H.holds.stack w (List.mem_of_mem_take h)⟩

theorem Here.look {u : T} {S : State F} {v : Terms T} {base : Nat} {σ : List T} {s : T} (H : Here K P u S v base σ s) {k : Nat} {w : Word} (iw : w.in_ S.heap)
    (is : K.is v w (K.term k)) : Here K P u { S with looked := upd S.looked k (some w) } v base σ s :=
  ⟨⟨H.holds.good.look iw is, H.holds.stack, H.holds.values, H.holds.begun.of rfl rfl⟩, H.le, H.env, H.good, H.waits⟩

/-- A new object that's a value, for something that waited. -/
theorem Here.see {u : T} {S : State F} {v : Terms T} {base : Nat} {σ : List T} {s : T} (H : Here K P u S v base σ s) {k a b : Nat} {o : Obj F}
    (e : S.heap a = some (.term k false)) (free : S.heap b = none) (io : ∀ w ∈ o.words, w.in_ S.heap) (value : o.isValue = true) (says : K.says v o (K.term k)) :
    ∃ v', Here K P u { S with heap := put (put S.heap b o) a (.was (.ref b)), looked := upd S.looked k (some (.ref b)) } v' base σ s := by
  have ab : a ≠ b := by rintro rfl; rw [e] at free; cases free
  have k' := same_new (v := v) free (K.term k)
  have N : Here K P u { S with heap := put S.heap b o } (upd v b (K.term k)) base σ s :=
    ⟨⟨H.holds.good.new free io says, fun y h => in_put (H.holds.stack y h), values_put (o := o) H.holds.values (free_waits free) (fun x h => by subst h; cases value),
      H.holds.begun.put (o := o) (fun o' h => by rw [free] at h; cases h) rfl rfl⟩, H.le, all_same k' (fun w h => H.holds.stack w (List.mem_of_mem_drop h)) H.env, H.good,
      H.waits.same k' (fun c h => in_put (h := S.heap) (w := .ref c) h) fun w h => H.holds.stack w (List.mem_of_mem_take h)⟩
  have ea : (put S.heap b o) a = some (.term k false) := by simp [Rules.put, ab, e]
  have ia : K.eqv (v a) (K.term k) := (H.holds.good.right _ _ e).1
  have ib : K.is (upd v b (K.term k)) (.ref b) (K.term k) := by simpa [Kernel.is, upd] using K.refl _
  have M := N.become ea (.inr (.inr ⟨_, _, rfl⟩)) rfl (value_new value) (is_eqv (by simpa [upd, ab] using ia) ib)
  exact ⟨_, M.look (k := k) (w := .ref b) (in_put in_new) ib⟩

theorem step_see_con (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base k a b c : Nat} {fields : List (Word ⊕ Nat)} {its : List Word}
    (e : S.heap a = some (.term k false)) (l : P.look k = some (.con c fields))
    (words : All (fun x w => match x with | .inl y => w = y | .inr j => S.looked j = some w) fields its) (free : S.heap b = none) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u { S with heap := put (put S.heap b (.con c its)) a (.was (.ref b)), looked := upd S.looked k (some (.ref b)) } (.code pc base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  have at_ : K.eqv (v a) (K.term k) ∧ K.ok (v a) := H.holds.good.right _ _ e
  obtain ⟨fs, t, con, eq, all⟩ := R.look_con l (K.ok_eqv at_.1 at_.2)
  have g := H.holds.good
  have h : (∀ w ∈ its, w.in_ S.heap) ∧ All (K.is v) its fs := by
    clear con l eq
    induction words generalizing fs with
    | nil => cases all; exact ⟨fun w m => by simp at m, .nil⟩
    | @cons x w _ _ h _ ih =>
      cases all with
      | @cons _ t _ _ r rs =>
        obtain ⟨i1, i2⟩ := ih _ rs
        have : w.in_ S.heap ∧ K.is v w t := by
          cases x with
          | inl y =>
            simp only at h r; subst h
            refine ⟨?_, r.2 v⟩
            cases w with
            | ref n => exact absurd rfl (r.1 n)
            | _ => trivial
          | inr j => obtain ⟨i, r'⟩ := g.looked j w h; exact ⟨i, is_eqv r r'⟩
        refine ⟨fun y m => ?_, .cons this.2 i2⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact this.1
        · exact i1 y m
  obtain ⟨v', N⟩ := H.see e free (o := .con c its) h.1 rfl ⟨fs, t, h.2, con, eq⟩
  exact ⟨v', N.right does⟩

theorem step_see_number (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base k a n : Nat} {w : Word} {h' : Heap F} (e : S.heap a = some (.term k false))
    (l : P.look k = some (.number n)) (number : Number S.heap n w h') (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u { S with heap := put h' a (.was w), looked := upd S.looked k (some w) } (.code pc base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  have at_ : K.eqv (v a) (K.term k) ∧ K.ok (v a) := H.holds.good.right _ _ e
  have eq := R.look_number l (K.ok_eqv at_.1 at_.2)
  cases number with
  | small =>
    have := H.become (w := .num n) e (.inr (.inr ⟨_, _, rfl⟩)) rfl trivial (K.trans at_.1 eq)
    exact ⟨v, (this.look (k := k) (w := .num n) trivial eq).right does⟩
  | long free =>
    obtain ⟨v', N⟩ := H.see e free (o := .number n) (by simp [Obj.words]) rfl eq
    exact ⟨v', N.right does⟩

theorem step_see_closure (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base k a b : Nat} {f : F} (e : S.heap a = some (.term k false))
    (l : P.look k = some (.closure f)) (free : S.heap b = none) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u { S with heap := put (put S.heap b (.closure f [])) a (.was (.ref b)), looked := upd S.looked k (some (.ref b)) } (.code pc base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨n, eq⟩ := R.look_closure l
  obtain ⟨v', N⟩ := H.see e free (o := .closure f []) (by simp [Obj.words]) rfl ⟨n, [], .nil, eq, fun a m => by simp at m⟩
  exact ⟨v', N.right does⟩

/-! ## What waits is computed -/

/-- The object `a` is being computed: whoever waits first gets its value for it. -/
theorem Begun.force {S S' : State F} (b : Begun S) {a : Nat} {o o' : Obj F} (e : S.heap a = some o) (nb : o.isBegun = false) (b' : o'.isBegun = true)
    (h : S'.heap = Rules.put S.heap a o') (w : S'.waits.filterMap Wait.object = a :: S.waits.filterMap Wait.object) : Begun S' := by
  have no := not_begun b (a := a) fun o'' h => by rw [e] at h; cases h; exact nb
  refine ⟨w ▸ List.nodup_cons.2 ⟨no, b.1⟩, fun c m => ?_⟩
  rw [w] at m
  rcases List.mem_cons.1 m with rfl | m'
  · exact ⟨o', by simp [h, Rules.put], b'⟩
  · obtain ⟨o'', e'', y⟩ := b.2 c m'
    have : c ≠ a := by rintro rfl; exact no m'
    exact ⟨o'', by simp [h, Rules.put, this, e''], y⟩

/-- The heap with the mark that `a` is being computed: nothing else is new. -/
theorem Holds.mark {S : State F} {v : Terms T} (H : Holds K S v) {a : Nat} {o o' : Obj F} (e : S.heap a = some o) (io : ∀ w ∈ o'.words, w.in_ S.heap)
    (says : K.says v o' (v a)) (waited : (∃ f as b, o = .later f as b) ∨ ∃ k b, o = .term k b) (nw : ∀ x, o' ≠ .was x) :
    Good K { S with heap := put S.heap a o' } v ∧ (∀ w : Word, w.in_ S.heap → w.in_ (put S.heap a o')) ∧
      ∀ c x, put S.heap a o' c = some (.was x) → IsValue (put S.heap a o') x :=
  ⟨H.good.become io says, fun w h => in_put h, values_put H.values (fun o'' h => by rw [e] at h; cases h; exact .inr waited) fun x h => absurd h (nw x)⟩

theorem Waits.mark {h : Heap F} {v : Terms T} {a : Nat} {o : Obj F} {u : T} {stack : List Word} {ws : List (Wait F)} {t : T} (i : ∀ w ∈ stack, w.in_ h)
    (r : Waits K P h v u stack ws t) : Waits K P (put h a o) v u stack ws t :=
  r.same (fun _ _ => rfl) (fun b h' => in_put (h := h) (w := .ref b) h') i

theorem step_force (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base a to : Nat} {f : F} {as : List Word} (e : S.heap a = some (.later f as false))
    (start : P.start f = some to) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u (State.enter { S with heap := put S.heap a (.later f as true), stack := S.stack ++ as, waits := .later (.ref a) :: .again pc base :: S.waits } P f to).1
      (State.enter { S with heap := put S.heap a (.later f as true), stack := S.stack ++ as, waits := .later (.ref a) :: .again pc base :: S.waits } P f to).2 v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  have r := H.holds.good.right _ _ e
  have ia := H.holds.good.there _ _ e
  obtain ⟨g, more, vs⟩ := H.holds.mark (o' := .later f as true) e ia r (.inl ⟨_, _, _, rfl⟩) (fun x h => by cases h)
  obtain ⟨all, ts, is, eq, gs, gd⟩ := r
  refine ⟨v, enter_right R (S := { S with heap := put S.heap a (.later f as true), stack := S.stack ++ as, waits := .later (.ref a) :: .again pc base :: S.waits })
    (low := S.stack) (args := as) (ts := ts) (g.of rfl rfl rfl) ?_ vs (H.holds.begun.force e rfl (o' := .later f as true) rfl rfl rfl) start rfl
    (by rw [all, R.params]) is gs gd eq ?_⟩
  · intro w m
    rcases List.mem_append.1 m with m | m
    · exact more w (H.holds.stack w m)
    · exact more w (ia w m)
  · have W : Waits K P S.heap v u S.stack (.later (.ref a) :: .again pc base :: S.waits) (v a) :=
      .later (by rw [e]; simp) (K.refl _) (.again does H.good H.le H.env H.waits)
    exact W.mark H.holds.stack

theorem step_force_term (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base a k to : Nat} {f : F} (e : S.heap a = some (.term k false))
    (l : P.look k = some (.is f)) (start : P.start f = some to) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u (State.enter { S with heap := put S.heap a (.term k true), waits := .term k :: .later (.ref a) :: .again pc base :: S.waits } P f to).1
      (State.enter { S with heap := put S.heap a (.term k true), waits := .term k :: .later (.ref a) :: .again pc base :: S.waits } P f to).2 v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  have r : K.eqv (v a) (K.term k) ∧ K.ok (v a) := H.holds.good.right _ _ e
  have gk := K.ok_eqv r.1 r.2
  obtain ⟨g, more, vs⟩ := H.holds.mark (o' := .term k true) e (by simp [Obj.words]) r (.inr ⟨_, _, rfl⟩) (fun x h => by cases h)
  obtain ⟨none, eq⟩ := R.look_is l gk
  refine ⟨v, enter_right R (S := { S with heap := put S.heap a (.term k true), waits := .term k :: .later (.ref a) :: .again pc base :: S.waits })
    (low := S.stack) (args := []) (ts := []) (g.of rfl rfl rfl) (fun w m => more w (H.holds.stack w m)) vs
    (H.holds.begun.force e rfl (o' := .term k true) rfl rfl rfl) start (by simp) (by rw [R.params, none]; rfl) .nil (fun a m => by simp at m) gk eq ?_⟩
  have W : Waits K P S.heap v u S.stack (.term k :: .later (.ref a) :: .again pc base :: S.waits) (K.term k) :=
    .term (K.refl _) (.later (by rw [e]; simp) (K.symm r.1) (.again does H.good H.le H.env H.waits))
  exact W.mark H.holds.stack

theorem step_ret_force (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base x a to : Nat} {f : F} {as : List Word} (c : P.code pc = some (.ret x))
    (ex : (S.stack.drop base)[x]? = some (.ref a)) (e : S.heap a = some (.later f as false)) (start : P.start f = some to) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u (State.enter { S with heap := put S.heap a (.later f as true), stack := S.stack.take base ++ as, waits := .later (.ref a) :: S.waits } P f to).1
      (State.enter { S with heap := put S.heap a (.later f as true), stack := S.stack.take base ++ as, waits := .later (.ref a) :: S.waits } P f to).2 v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨_, tx, ex', rx⟩ := H.arg ex .here
  obtain ⟨_, ha, e1⟩ := does.end.1 c
  obtain rfl := Option.some.inj (ha.symm.trans ex')
  have r := H.holds.good.right _ _ e
  have ia := H.holds.good.there _ _ e
  obtain ⟨g, more, vs⟩ := H.holds.mark (o' := .later f as true) e ia r (.inl ⟨_, _, _, rfl⟩) (fun x h => by cases h)
  obtain ⟨all, ts, is, eq, gs, gd⟩ := r
  have il : ∀ w ∈ S.stack.take base, w.in_ S.heap := fun w m => H.holds.stack w (List.mem_of_mem_take m)
  refine ⟨v, enter_right R (S := { S with heap := put S.heap a (.later f as true), stack := S.stack.take base ++ as, waits := .later (.ref a) :: S.waits })
    (low := S.stack.take base) (args := as) (ts := ts) (g.of rfl rfl rfl) ?_ vs (H.holds.begun.force e rfl (o' := .later f as true) rfl rfl rfl) start rfl
    (by rw [all, R.params]) is gs H.good (K.trans e1 (K.trans rx eq)) ?_⟩
  · intro w m
    rcases List.mem_append.1 m with m | m
    · exact more w (il w m)
    · exact more w (ia w m)
  · have W : Waits K P S.heap v u (S.stack.take base) (.later (.ref a) :: S.waits) s :=
      .later (by rw [e]; simp) (K.trans e1 rx) H.waits
    exact W.mark il

theorem step_ret_force_term (R : P.Right K) {u : T} {S : State F} {v : Terms T} {pc base x a k to : Nat} {f : F} (c : P.code pc = some (.ret x))
    (ex : (S.stack.drop base)[x]? = some (.ref a)) (e : S.heap a = some (.term k false)) (l : P.look k = some (.is f)) (start : P.start f = some to)
    (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u (State.enter { S with heap := put S.heap a (.term k true), stack := S.stack.take base, waits := .term k :: .later (.ref a) :: S.waits } P f to).1
      (State.enter { S with heap := put S.heap a (.term k true), stack := S.stack.take base, waits := .term k :: .later (.ref a) :: S.waits } P f to).2 v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  obtain ⟨_, tx, ex', rx⟩ := H.arg ex .here
  obtain ⟨_, ha, e1⟩ := does.end.1 c
  obtain rfl := Option.some.inj (ha.symm.trans ex')
  have r : K.eqv (v a) (K.term k) ∧ K.ok (v a) := H.holds.good.right _ _ e
  have gk := K.ok_eqv r.1 r.2
  obtain ⟨g, more, vs⟩ := H.holds.mark (o' := .term k true) e (by simp [Obj.words]) r (.inr ⟨_, _, rfl⟩) (fun x h => by cases h)
  obtain ⟨none, eq⟩ := R.look_is l gk
  have il : ∀ w ∈ S.stack.take base, w.in_ S.heap := fun w m => H.holds.stack w (List.mem_of_mem_take m)
  have es : K.eqv s (v a) := K.trans e1 rx
  refine ⟨v, enter_right R (S := { S with heap := put S.heap a (.term k true), stack := S.stack.take base, waits := .term k :: .later (.ref a) :: S.waits })
    (low := S.stack.take base) (args := []) (ts := []) (g.of rfl rfl rfl) (fun w m => more w (il w m)) vs
    (H.holds.begun.force e rfl (o' := .term k true) rfl rfl rfl) start (by simp) (by rw [R.params, none]; rfl) .nil (fun a m => by simp at m) H.good (K.trans es (K.trans r.1 eq)) ?_⟩
  have W : Waits K P S.heap v u (S.stack.take base) (.term k :: .later (.ref a) :: S.waits) s :=
    .term (K.trans es r.1) (.later (by rw [e]; simp) es H.waits)
  exact W.mark il

/-! ## Whoever waits gets the value -/

theorem Right.gives {u : T} {S : State F} {w : Word} {v : Terms T} (H : Right K P u S (.gives w) v) :
    Holds K S v ∧ IsValue S.heap w ∧ ∃ t, K.is v w t ∧ Waits K P S.heap v u S.stack S.waits t := by
  obtain ⟨g, is, vs, b, iw, t, r, W⟩ := H
  exact ⟨⟨g, is, vs, b⟩, iw, t, r, W⟩

theorem Good.table {S : State F} {v : Terms T} (g : Good K S v) {c' : F → List Word → Word → Prop} (h : ∀ g bs y, c' g bs y → S.kept g bs y) : Good K { S with kept := c' } v :=
  ⟨g.there, g.right, fun f bs y e => g.kept f bs y (h f bs y e), g.looked⟩

theorem step_got_later {u : T} {S : State F} {v : Terms T} {w : Word} {a : Nat} {o : Obj F} {c' : F → List Word → Word → Prop} {rest : List (Wait F)}
    (q : S.waits = .later (.ref a) :: rest) (e : S.heap a = some o)
    (keeps : (∀ g bs y, c' g bs y → S.kept g bs y) ∨ ∃ f as b, o = .later f as b ∧ Keeps S.heap S.kept c' f as w) (H : Right K P u S (.gives w) v) :
    ∃ v', Right K P u { S with heap := put S.heap a (.was w), kept := c', waits := rest } (.gives w) v' := by
  obtain ⟨⟨g, is, vs, b⟩, iw, t, r, W⟩ := H.gives
  generalize hs : S.stack = st at W
  rw [q] at W
  cases W with
  | later there eq W =>
    subst hs
    obtain ⟨nd, bg⟩ := b
    rw [q] at nd bg
    have fm : (Wait.later (.ref a) :: rest).filterMap Wait.object = a :: rest.filterMap Wait.object := rfl
    rw [fm] at nd bg
    obtain ⟨no, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨o', e', bo⟩ := bg a (List.mem_cons_self ..)
    obtain rfl : o = o' := by rw [e] at e'; cases e'; rfl
    have waited : ∀ o', S.heap a = some o' → (∃ y, o' = .was y) ∨ (∃ f as b, o' = .later f as b) ∨ ∃ k b, o' = .term k b := by
      intro o' h; rw [e] at h; cases h
      cases o with
      | later f as b => exact .inr (.inl ⟨_, _, _, rfl⟩)
      | term k b => exact .inr (.inr ⟨_, _, rfl⟩)
      | _ => cases bo
    have ra : K.is v w (v a) := is_eqv (K.symm eq) r
    have g' : Good K { S with kept := c' } v := by
      rcases keeps with h | ⟨f, as, b, rfl, k⟩
      · exact g.table h
      · obtain ⟨_, ts, all, e2, _, gd⟩ := g.right _ _ e
        exact g.keep k (g.there _ _ e) iw.in_ all (K.ok_eqv e2 gd) (is_eqv (K.symm e2) ra)
    have G := g'.become (a := a) (o := .was w) (fun y h => by simp [Obj.words] at h; exact h ▸ iw.in_) ra
    refine ⟨v, G.of rfl rfl rfl, fun y h => in_put (is y h), values_put vs waited (fun x h => by injection h with h; exact h ▸ iw.put waited), ⟨nd, fun c m => ?_⟩,
      iw.put waited, t, r, W.mark is⟩
    obtain ⟨o', e', y⟩ := bg c (List.mem_cons_of_mem _ m)
    have : c ≠ a := by rintro rfl; exact no m
    exact ⟨o', by simp [Rules.put, this, e'], y⟩

theorem step_got_term {u : T} {S : State F} {v : Terms T} {w : Word} {k : Nat} {rest : List (Wait F)} (q : S.waits = .term k :: rest) (H : Right K P u S (.gives w) v) :
    ∃ v', Right K P u { S with looked := upd S.looked k (some w), waits := rest } (.gives w) v' := by
  obtain ⟨⟨g, is, vs, b⟩, iw, t, r, W⟩ := H.gives
  generalize hs : S.stack = st at W
  rw [q] at W
  cases W with
  | term eq W =>
    subst hs
    exact ⟨v, (g.look (k := k) iw.in_ (is_eqv (K.symm eq) r)).of rfl rfl rfl, is, vs, b.of rfl (by rw [q]; rfl), iw, t, r, W⟩

theorem step_got_text {u : T} {S : State F} {v : Terms T} {k a b i : Nat} {its : List Word} {rest : List (Wait F)} (q : S.waits = .term k :: rest) (con : S.heap b = some (.con i its))
    (free : S.heap a = none) (H : Right K P u S (.gives (.ref b)) v) :
    ∃ v', Right K P u { S with heap := put S.heap a (.con i its), looked := upd S.looked k (some (.ref a)), waits := rest } (.gives (.ref a)) v' := by
  obtain ⟨⟨g, is, vs, bg⟩, _, t, r, W⟩ := H.gives
  generalize hs : S.stack = st at W
  rw [q] at W
  cases W with
  | term eq W =>
    subst hs
    have ho : ∀ w ∈ (Obj.con i its : Obj F).words, w.in_ S.heap := g.there b _ con
    have sm := same_new (v := v) free (v b)
    have g' := g.new free ho (g.right b _ con)
    have it : upd v a (v b) a = v b := by simp [upd]
    refine ⟨upd v a (v b), (g'.look (k := k) (w := .ref a) in_new ?_).of rfl rfl rfl, fun w h => in_put (is w h),
      values_put vs (free_waits free) (fun x h => by cases h), bg.put (o := .con i its) (fun o' h => by rw [free] at h; cases h) rfl (by rw [q]; rfl), ?_, t, ?_,
      W.same sm (fun c h => in_put (h := S.heap) (w := .ref c) h) is⟩
    · show K.eqv (K.term k) (upd v a (v b) a)
      rw [it]; exact K.trans (K.symm eq) r
    · refine ⟨.con i its, by simp [put], fun x h => ?_, fun f as b h => ?_, fun k b h => ?_⟩ <;> cases h
    · show K.eqv t (upd v a (v b) a)
      rw [it]; exact r

theorem step_got_kept {u : T} {S : State F} {v : Terms T} {w : Word} {f : F} {xs : List Nat} {base : Nat} {rest : List (Wait F)} {as : List Word}
    {c' : F → List Word → Word → Prop} (q : S.waits = .kept f xs base :: rest) (args : At (S.stack.drop base) xs as) (keeps : Keeps S.heap S.kept c' f as w)
    (H : Right K P u S (.gives w) v) : ∃ v', Right K P u { S with kept := c', waits := rest } (.gives w) v' := by
  obtain ⟨⟨g, is, vs, b⟩, iw, t, r, W⟩ := H.gives
  generalize hs : S.stack = st at W
  rw [q] at W
  cases W with
  | kept le env eq gd W =>
    subst hs
    obtain ⟨ts, at_, all⟩ := at_all env args
    have ia : ∀ a ∈ as, a.in_ S.heap := fun a m => is a (List.mem_of_mem_drop (at_mem args a m))
    exact ⟨v, (g.keep keeps ia iw.in_ all (K.ok_eqv (eq ts at_) gd) (is_eqv (K.symm (eq ts at_)) r)).of rfl rfl rfl, is, vs, b.of rfl (by rw [q]; rfl), iw, t, r, W⟩

theorem step_got_call {u : T} {S : State F} {v : Terms T} {w : Word} {pc base x : Nat} {rest : List (Wait F)} (q : S.waits = .call pc base x :: rest)
    (H : Right K P u S (.gives w) v) : ∃ v', Right K P u { S with stack := S.stack.set (base + x) w, waits := rest } (.code pc base) v' := by
  obtain ⟨⟨g, is, vs, b⟩, iw, t, r, W⟩ := H.gives
  generalize hs : S.stack = st at W
  rw [q] at W
  cases W with
  | @call _ _ _ _ _ σ _ s does gd le env W =>
    subst hs
    refine ⟨v, g.of rfl rfl rfl, fun y h => ?_, vs, b.of rfl (by rw [q]; rfl), by rw [List.length_set]; exact le, σ.set x t, s, does, gd, ?_, ?_⟩
    · rcases List.mem_or_eq_of_mem_set h with h | h
      · exact is y h
      · exact h ▸ iw.in_
    · simp only [Env, drop_set]; exact env.set r
    · rw [take_set]; exact W

theorem step_got_again {u : T} {S : State F} {v : Terms T} {w : Word} {pc base : Nat} {rest : List (Wait F)} (q : S.waits = .again pc base :: rest)
    (H : Right K P u S (.gives w) v) : ∃ v', Right K P u { S with waits := rest } (.code pc base) v' := by
  obtain ⟨⟨g, is, vs, b⟩, iw, t, r, W⟩ := H.gives
  generalize hs : S.stack = st at W
  rw [q] at W
  cases W with
  | @again _ _ _ _ σ _ s does gd le env W =>
    subst hs
    exact ⟨v, g.of rfl rfl rfl, is, vs, b.of rfl (by rw [q]; rfl), le, σ, s, does, gd, env, W⟩

theorem step_got_more (R : P.Right K) {u : T} {S : State F} {v : Terms T} {w : Word} {low : Nat} {rest : List (Wait F)} {next : State F × Mode}
    (q : S.waits = .more low :: rest) (a : Applies P { S with waits := rest } w low next) (H : Right K P u S (.gives w) v) : ∃ v', Right K P u next.1 next.2 v' := by
  obtain ⟨⟨g, is, vs, b⟩, iw, t, r, W⟩ := H.gives
  generalize hs : S.stack = st at W
  rw [q] at W
  cases W with
  | @more stack args _ ts _ s all eq gd W =>
    exact apply_right R (S := { S with waits := rest }) (low := stack) (args := args) ⟨g.of rfl rfl rfl, is, vs, b.of rfl (by rw [q]; rfl)⟩ a hs rfl r all eq gd W

/-! ## The heap is copied -/

theorem Goes.is {S : State F} {r : Nat → Option Nat} {v v' : Terms T} (g : Good K S v) (N : ∀ {a b}, r a = some b → v' b = v a) {w w' : Word}
    (f : Goes S.heap r w w') {t : T} (is : K.is v w t) : K.is v' w' t := by
  induction f generalizing t with
  | @small w s =>
    cases w with
    | ref a => exact absurd rfl (s a)
    | _ => exact is
  | was e _ ih => exact ih (is_eqv is (g.right _ _ e))
  | object _ _ m => simpa [Kernel.is, N m] using is

/-- And back, where it's no hole. -/
theorem Goes.back {S : State F} {r : Nat → Option Nat} {v v' : Terms T} (g : Good K S v) (N : ∀ {a b}, r a = some b → v' b = v a) {w w' : Word}
    (f : Goes S.heap r w w') (nh : w' ≠ .hole) {t : T} (is : K.is v' w' t) : K.is v w t := by
  cases f with
  | small s =>
    cases w with
    | ref a => exact absurd rfl (s a)
    | _ => exact is
  | was e f => exact one nh (f.is (v' := v') g N (g.right _ _ e)) is
  | object _ _ m => simpa [Kernel.is, N m] using is

theorem goes_is {S : State F} {r : Nat → Option Nat} {v v' : Terms T} (g : Good K S v) (N : ∀ {a b}, r a = some b → v' b = v a) {ws ws' : List Word}
    (f : All (Goes S.heap r) ws ws') {ts : List T} (is : All (K.is v) ws ts) : All (K.is v') ws' ts := by
  induction f generalizing ts with
  | nil => cases is; exact .nil
  | cons f _ ih => cases is with | cons i is => exact .cons (f.is g N i) (ih is)

theorem goes_back {S : State F} {r : Nat → Option Nat} {v v' : Terms T} (g : Good K S v) (N : ∀ {a b}, r a = some b → v' b = v a) {ws ws' : List Word}
    (f : All (Goes S.heap r) ws ws') (nh : .hole ∉ ws') {ts : List T} (is : All (K.is v') ws' ts) : All (K.is v) ws ts := by
  induction f generalizing ts with
  | nil => cases is; exact .nil
  | cons f _ ih =>
    cases is with
    | cons i is => exact .cons (f.back g N (fun h => nh (h ▸ List.mem_cons_self ..)) i) (ih (fun h => nh (List.mem_cons_of_mem _ h)) is)

theorem goes_in {S S' : State F} {r : Nat → Option Nat} (C : Copied S S' r) {w w' : Word} (f : Goes S.heap r w w') : w'.in_ S'.heap := by
  induction f with
  | @small w s =>
    cases w with
    | ref a => exact absurd rfl (s a)
    | _ => trivial
  | was _ _ ih => exact ih
  | object _ _ m => exact C.all m

theorem goes_all_in {S S' : State F} {r : Nat → Option Nat} (C : Copied S S' r) {ws ws' : List Word} (f : All (Goes S.heap r) ws ws') : ∀ w ∈ ws', w.in_ S'.heap := by
  induction f with
  | nil => intro w m; simp at m
  | cons f _ ih =>
    intro w m
    rcases List.mem_cons.1 m with rfl | m
    · exact goes_in C f
    · exact ih w m

theorem all_drop {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All R as bs) : ∀ n, All R (as.drop n) (bs.drop n) := by
  induction h with
  | nil => intro n; simpa using All.nil
  | cons r h ih =>
    intro n
    cases n with
    | zero => exact .cons r h
    | succ n => exact ih n

theorem all_take {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All R as bs) : ∀ n, All R (as.take n) (bs.take n) := by
  induction h with
  | nil => intro n; simpa using All.nil
  | cons r h ih =>
    intro n
    cases n with
    | zero => exact .nil
    | succ n => exact .cons r (ih n)

/-- What waits stays right in the new heap. -/
theorem Waits.copied {S S' : State F} {r : Nat → Option Nat} {v v' : Terms T} (g : Good K S v) (C : Copied S S' r) (N : ∀ {a b}, r a = some b → v' b = v a) {u : T}
    {stack stack' : List Word} {ws ws' : List (Wait F)} {t : T} (fs : All (Goes S.heap r) stack stack') (fw : All (WaitGoes S.heap r) ws ws')
    (ob : ∀ a ∈ ws.filterMap Wait.object, ∃ o, S.heap a = some o ∧ o.isBegun = true)
    (W : Waits K P S.heap v u stack ws t) : Waits K P S'.heap v' u stack' ws' t := by
  induction W generalizing stack' ws' with
  | done e => cases fs; cases fw; exact .done e
  | @call stack pc base x rest σ t s c gd b env _ ih =>
    cases fw with
    | cons f fw =>
      cases f with
      | other n =>
        exact .call c gd (by rw [← fs.length]; exact b) (goes_is g N (all_drop fs base) env) (ih (all_take fs base) fw (by simpa [Wait.object] using ob))
  | @again stack pc base rest σ t s c gd b env _ ih =>
    cases fw with
    | cons f fw =>
      cases f with
      | other n =>
        exact .again c gd (by rw [← fs.length]; exact b) (goes_is g N (all_drop fs base) env) (ih (all_take fs base) fw (by simpa [Wait.object] using ob))
  | @later stack a rest t there e _ ih =>
    cases fw with
    | cons f fw =>
      cases f with
      | other n => exact absurd rfl (n _)
      | later f =>
        obtain ⟨o, eo, bo⟩ := ob a (by simp [Wait.object])
        cases f with
        | small s => exact absurd rfl (s a)
        | was e' _ => rw [e'] at eo; cases eo; cases bo
        | object _ _ m =>
          refine .later (C.all m) (by rw [N m]; exact e) (ih fs fw fun b h => ob b ?_)
          simp only [Wait.object, List.filterMap_cons] at h ⊢
          exact List.mem_cons_of_mem _ h
  | term e _ ih =>
    cases fw with
    | cons f fw => cases f with | other n => exact .term e (ih fs fw (by simpa [Wait.object] using ob))
  | @kept stack f xs base rest σ t b env e gd _ ih =>
    cases fw with
    | cons f fw =>
      cases f with
      | other n => exact .kept (by rw [← fs.length]; exact b) (goes_is g N (all_drop fs base) env) e gd (ih fs fw (by simpa [Wait.object] using ob))
  | @more stack args rest ts t s all e gd _ ih =>
    cases fw with
    | cons f fw =>
      cases f with
      | other n =>
        obtain ⟨s1, s2, rfl, f1, f2⟩ := fs.split
        rw [f1.length]
        exact .more (goes_is g N f2 all) e gd (ih f1 fw (by simpa [Wait.object] using ob))

/-- The objects that wait are the same ones, each in its new place. -/
theorem waits_go {h : Heap F} {r : Nat → Option Nat} {ws ws' : List (Wait F)} (f : All (WaitGoes h r) ws ws')
    (ob : ∀ a ∈ ws.filterMap Wait.object, ∃ o, h a = some o ∧ o.isBegun = true) :
    All (fun a b => r a = some b) (ws.filterMap Wait.object) (ws'.filterMap Wait.object) := by
  induction f with
  | nil => exact .nil
  | @cons w w' ws ws' f _ ih =>
    cases f with
    | other n =>
      have : w.object = none := by
        cases w with
        | later x => exact absurd rfl (n x)
        | _ => rfl
      simpa [List.filterMap_cons, this] using ih (by simpa [List.filterMap_cons, this] using ob)
    | @later x y f =>
      cases x with
      | ref a =>
        have ob' : ∀ b ∈ a :: ws.filterMap Wait.object, ∃ o, h b = some o ∧ o.isBegun = true := ob
        obtain ⟨o, eo, bo⟩ := ob' a (List.mem_cons_self ..)
        cases f with
        | small s => exact absurd rfl (s a)
        | was e' _ => rw [e'] at eo; cases eo; cases bo
        | object _ _ m => exact .cons m (ih fun b m => ob' b (List.mem_cons_of_mem _ m))
      | _ => cases f; exact ih ob

theorem nodup_go {r : Nat → Option Nat} (one : ∀ {a a' b}, r a = some b → r a' = some b → a = a') {as bs : List Nat} (f : All (fun a b => r a = some b) as bs)
    (n : as.Nodup) : bs.Nodup := by
  induction f with
  | nil => exact .nil
  | @cons a b as bs e f ih =>
    obtain ⟨no, n⟩ := List.nodup_cons.1 n
    refine List.nodup_cons.2 ⟨fun m => ?_, ih n⟩
    have : ∀ {as bs}, All (fun a b => r a = some b) as bs → b ∈ bs → a ∈ as := by
      intro as bs f m
      induction f with
      | nil => simp at m
      | cons e' _ ih =>
        rcases List.mem_cons.1 m with rfl | m
        · exact one e e' ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih m)
    exact no (this f m)

theorem step_copy {u : T} {S S' : State F} {v : Terms T} {pc base : Nat} {r : Nat → Option Nat} (C : Copied S S' r) (H : Right K P u S (.code pc base) v) :
    ∃ v', Right K P u S' (.code pc base) v' := by
  obtain ⟨σ, s, does, H⟩ := H.here
  have g := H.holds.good
  classical
  -- what the new heap's objects stand for: what the old ones did that they come from
  let v' : Terms T := fun b => if h : ∃ a, r a = some b then v h.choose else K.num 0
  have N : ∀ {a b}, r a = some b → v' b = v a := by
    intro a b e
    have h : ∃ a, r a = some b := ⟨a, e⟩
    show (if h : ∃ a, r a = some b then v h.choose else K.num 0) = v a
    rw [dite_eq_left h, C.one h.choose_spec e]
  have G : Good K S' v' := by
    refine ⟨fun b o' e w hw => ?_, fun b o' e => ?_, fun f as' w' e => ?_, fun k w' e => ?_⟩
    · obtain ⟨a, o, _, _, f⟩ := C.heap e
      cases f with
      | con f => exact goes_all_in C f w hw
      | closure f => exact goes_all_in C f w hw
      | later f => exact goes_all_in C f w hw
      | number => simp [Obj.words] at hw
      | term => simp [Obj.words] at hw
    · obtain ⟨a, o, m, eo, f⟩ := C.heap e
      have R := g.right a o eo
      rw [N m]
      cases f with
      | con f => obtain ⟨ts, t, all, x⟩ := R; exact ⟨ts, t, goes_is g N f all, x⟩
      | closure f => obtain ⟨n, ts, all, x⟩ := R; exact ⟨by rw [← f.length]; exact n, ts, goes_is g N f all, x⟩
      | later f => obtain ⟨n, ts, all, x⟩ := R; exact ⟨by rw [← f.length]; exact n, ts, goes_is g N f all, x⟩
      | number => exact R
      | term => exact R
    · obtain ⟨nh, as, w, k, fa, fw⟩ := C.kept e
      obtain ⟨_, _, is⟩ := g.kept f as w k
      refine ⟨fun x hx => ?_, nh, fun ts all => fw.is g N (is ts (goes_back g N fa nh all))⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact goes_in C fw
      · exact goes_all_in C fa x hx
    · obtain ⟨w, l, f⟩ := C.looked e
      exact ⟨goes_in C f, f.is g N (g.looked k w l).2⟩
  have B : Begun S' := by
    have f := waits_go C.waits H.holds.begun.2
    refine ⟨nodup_go C.one f H.holds.begun.1, fun b m => ?_⟩
    have : ∀ {as bs}, All (fun a b => r a = some b) as bs → b ∈ bs → ∃ a ∈ as, r a = some b := by
      intro as bs f m
      induction f with
      | nil => simp at m
      | cons e' _ ih =>
        rcases List.mem_cons.1 m with rfl | m
        · exact ⟨_, List.mem_cons_self .., e'⟩
        · obtain ⟨a, m, e⟩ := ih m; exact ⟨a, List.mem_cons_of_mem _ m, e⟩
    obtain ⟨a, ma, ea⟩ := this f m
    obtain ⟨o, eo, bo⟩ := H.holds.begun.2 a ma
    obtain ⟨o', eo'⟩ := Option.ne_none_iff_exists'.1 (C.all ea)
    obtain ⟨a', o'', ea', eo'', f⟩ := C.heap eo'
    obtain rfl := C.one ea ea'
    rw [eo] at eo''; cases eo''
    refine ⟨o', eo', ?_⟩
    cases f with
    | later f => exact bo
    | term => exact bo
    | _ => cases bo
  refine ⟨v', G, goes_all_in C C.stack, fun a x e => ?_, B, ?_, σ, s, does, H.good, goes_is g N (all_drop C.stack base) H.env, ?_⟩
  · obtain ⟨_, _, _, _, f⟩ := C.heap e
    cases f
  · rw [← C.stack.length]; exact H.le
  · exact H.waits.copied g C N (all_take C.stack base) C.waits H.holds.begun.2

/-! ## The whole run -/

theorem Step.right (R : P.Right K) {u : T} {x y : State F × Mode} (h : Step P x y) : ∀ {v : Terms T}, Right K P u x.1 x.2 v → ∃ v', Right K P u y.1 y.2 v' := by
  intro v H
  cases h with
  | word c => exact step_word R c H
  | closed c l => exact step_closed c l H
  | con c args free => exact step_con c args free H
  | closure c args free => exact step_closure c args free H
  | later c args free keeps => exact step_later c args free keeps H
  | later_kept c args now e => exact step_kept (.inl c) args now e H
  | call_kept c args now e => exact step_kept (.inr c) args now e H
  | call c args start => exact step_call R c args start false H
  | call_keep c args start => exact step_call R c args start true H
  | apply c args e now a => exact step_apply R c args e now a H
  | op_num c ey ez na nb ia ib op number => exact step_op_num c ey ez na nb ia ib op number H
  | op_bit c ey ez na nb ia ib op => exact step_op_bit R c ey ez na nb ia ib op H
  | proj c e now con field => exact step_proj c e now con field H
  | case c e now con way all => exact step_case c e now con way all H
  | nat_zero c e now n => exact (step_nat (m := 0) (p := .hole) (h' := fun _ => none) c e now H).1 n
  | nat_succ c e now n number => exact (step_nat c e now H).2 n number
  | twin_one c ex ey na nb n => exact (step_twin c H).1 ex ey na nb n
  | twin_two c => exact (step_twin c H).2
  | same c ex ey is => exact step_same R c ex ey is H
  | ret c e now value => exact step_ret c e now value H
  | goes c args start => exact step_goes R c args start H
  | gives c args e now a => exact step_gives R c args e now a H
  | meet named _ free => exact step_meet R named free H
  | see_con e l words free => exact step_see_con R e l words free H
  | see_number e l number => exact step_see_number R e l number H
  | see_closure e l free => exact step_see_closure R e l free H
  | force e start => exact step_force R e start H
  | force_term e l start => exact step_force_term R e l start H
  | ret_force c ex e start => exact step_ret_force R c ex e start H
  | ret_force_term c ex e l start => exact step_ret_force_term R c ex e l start H
  | got_later q e keeps => exact step_got_later q e keeps H
  | got_term q => exact step_got_term q H
  | got_text q e con free => subst e; exact step_got_text q con free H
  | got_kept q args keeps => exact step_got_kept q args keeps H
  | got_call q => exact step_got_call q H
  | got_again q => exact step_got_again q H
  | got_more q a => exact step_got_more R q a H
  | copy c => exact step_copy c H

/-- Some steps, one after the other. -/
inductive Steps (P : Program F O) : State F × Mode → State F × Mode → Prop where
  | none {x} : Steps P x x
  | more {x y z} (h : Step P x y) (more : Steps P y z) : Steps P x z

/-- The machine as it begins, with nothing but the function of the question (`Machine::new`). -/
def begins (P : Program F O) (f : F) (pc : Nat) : State F × Mode :=
  State.enter { heap := fun _ => none, kept := fun _ _ _ => False, looked := fun _ => none, stack := [], waits := [] } P f pc

/-- **What the machine says is so.** Its question is what the function `f` without arguments gives. If the run comes to the word for `b` and nobody waits any more, that term equals
`b` for the kernel. -/
theorem answers (R : P.Right K) {f : F} {pc : Nat} (start : P.start f = some pc) (none : P.params f = 0) {S : State F} {b : Bool}
    (run : Steps P (begins P f pc) (S, .gives (P.bools b))) (nobody : S.waits = []) (known : P.bools b ≠ .hole)
    (good : K.ok (K.fn f [])) : K.eqv (K.fn f []) (K.bool b) := by
  have G : Good K { heap := fun _ => .none, kept := fun _ _ _ => False, looked := fun _ => .none, stack := [], waits := [] } fun _ => K.num 0 := by
    constructor
    · intro a o e; cases e
    · intro a o e; cases e
    · intro f as w e; cases e
    · intro k w e; cases e
  have H : Right K P (K.fn f []) (begins P f pc).1 (begins P f pc).2 fun _ => K.num 0 :=
    enter_right R (low := []) (args := []) (ts := []) G (fun w m => by simp at m) (fun a x e => by cases e) ⟨.nil, fun a m => by simp at m⟩ start rfl none.symm .nil
      (fun a m => by simp at m) good (K.refl _) (.done (K.refl _))
  have all : ∀ {x y : State F × Mode}, Steps P x y → ∀ {v : Terms T}, Right K P (K.fn f []) x.1 x.2 v → ∃ v', Right K P (K.fn f []) y.1 y.2 v' := by
    intro x y h
    induction h with
    | none => exact fun H => ⟨_, H⟩
    | more h _ ih => exact fun H => let ⟨_, H⟩ := h.right R H; ih H
  obtain ⟨v, H⟩ := all run H
  obtain ⟨_, _, t, is, W⟩ := H.gives
  generalize S.stack = st at W
  rw [nobody] at W
  cases W with
  | done e => exact K.trans e (one known (R.bools b v) is)

#print axioms answers

end Rules
