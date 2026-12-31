import KernelDecide.Run
/-!
# The kernel's terms and its equality

What the machine's words stand for: closed terms, up to an equality that has the kernel's own steps (`Theory`). A step is one that the kernel may take
on any closed term, well-typed or not: nothing here knows of types.

The kernel looks at closed terms alone: under a binder it puts a constant of its own in for the variable. So do the steps here (`Eqv.red`). Under a binder a loose variable would be one that
`inst` doesn't renumber, or one that a wrong import left in a definition's value, and the binder would catch it: with such a step `true` equals `false`
(`theorem true_isn't_false`, `Small.lean`).
-/
namespace Rules

/-- Lean's terms. Names, levels, lists of levels and texts go by their numbers. -/
inductive Tm where
  | bvar (i : Nat)
  | sort (l : Nat)
  | const (c ls : Nat)
  | num (n : Nat)
  | str (s : Nat)
  | app (f a : Tm)
  | lam (t b : Tm)
  | pi (t b : Tm)
  | letE (t v b : Tm)
  | proj (s i : Nat) (x : Tm)
  | data (m : Nat) (x : Tm)
  deriving DecidableEq, Inhabited, Repr

namespace Tm

def apps (f : Tm) (as : List Tm) : Tm := as.foldl app f

/-- Every loose variable is below `d`. -/
def Below (d : Nat) : Tm → Prop
  | bvar i => i < d
  | sort _ | const .. | num _ | str _ => True
  | app f a => f.Below d ∧ a.Below d
  | lam t b | pi t b => t.Below d ∧ b.Below (d + 1)
  | letE t v b => t.Below d ∧ v.Below d ∧ b.Below (d + 1)
  | proj _ _ x | data _ x => x.Below d

abbrev Closed (t : Tm) : Prop := t.Below 0

/-- The loose variables from `d` on are these terms. (Where they're all closed: what's put in isn't lifted, and a variable that stays isn't renumbered.) -/
def inst (ρ : Nat → Tm) (d : Nat) : Tm → Tm
  | bvar i => if i < d then bvar i else ρ (i - d)
  | sort l => sort l
  | const c ls => const c ls
  | num n => num n
  | str s => str s
  | app f a => app (f.inst ρ d) (a.inst ρ d)
  | lam t b => lam (t.inst ρ d) (b.inst ρ (d + 1))
  | pi t b => pi (t.inst ρ d) (b.inst ρ (d + 1))
  | letE t v b => letE (t.inst ρ d) (v.inst ρ d) (b.inst ρ (d + 1))
  | proj s i x => proj s i (x.inst ρ d)
  | data m x => data m (x.inst ρ d)

/-- One more variable, the innermost. -/
def cons (a : Tm) (ρ : Nat → Tm) : Nat → Tm
  | 0 => a
  | i + 1 => ρ i

theorem below_mono {t : Tm} : ∀ {d e : Nat}, d ≤ e → t.Below d → t.Below e := by
  induction t with
  | bvar i => intro d e l h; exact Nat.lt_of_lt_of_le h l
  | app f a ihf iha => intro d e l h; exact ⟨ihf l h.1, iha l h.2⟩
  | lam t b iht ihb => intro d e l h; exact ⟨iht l h.1, ihb (by omega) h.2⟩
  | pi t b iht ihb => intro d e l h; exact ⟨iht l h.1, ihb (by omega) h.2⟩
  | letE t v b iht ihv ihb => intro d e l h; exact ⟨iht l h.1, ihv l h.2.1, ihb (by omega) h.2.2⟩
  | proj s i x ih => intro d e l h; exact ih l h
  | data m x ih => intro d e l h; exact ih l h
  | _ => intro _ _ _ _; trivial

theorem inst_below {ρ : Nat → Tm} {t : Tm} : ∀ {d : Nat}, t.Below d → t.inst ρ d = t := by
  induction t with
  | bvar i => intro d h; simp only [Below] at h; simp [inst, h]
  | app f a ihf iha => intro d h; simp only [inst, ihf h.1, iha h.2]
  | lam t b iht ihb => intro d h; simp only [inst, iht h.1, ihb h.2]
  | pi t b iht ihb => intro d h; simp only [inst, iht h.1, ihb h.2]
  | letE t v b iht ihv ihb => intro d h; simp only [inst, iht h.1, ihv h.2.1, ihb h.2.2]
  | proj s i x ih => intro d h; simp only [inst, ih h]
  | data m x ih => intro d h; simp only [inst, ih h]
  | _ => intro _ _; rfl

theorem inst_closed {ρ : Nat → Tm} {t : Tm} (h : t.Closed) (d : Nat) : t.inst ρ d = t := inst_below (below_mono (Nat.zero_le d) h)

theorem below_inst {ρ : Nat → Tm} (hρ : ∀ i, (ρ i).Closed) {t : Tm} : ∀ {d : Nat}, (t.inst ρ d).Below d := by
  induction t with
  | bvar i =>
    intro d; simp only [inst]; split
    · assumption
    · exact below_mono (Nat.zero_le d) (hρ _)
  | app f a ihf iha => intro d; exact ⟨ihf, iha⟩
  | lam t b iht ihb => intro d; exact ⟨iht, ihb⟩
  | pi t b iht ihb => intro d; exact ⟨iht, ihb⟩
  | letE t v b iht ihv ihb => intro d; exact ⟨iht, ihv, ihb⟩
  | proj s i x ih => intro d; exact ih
  | data m x ih => intro d; exact ih
  | _ => intro _; trivial

/-- The body of a binder, with its own variable put in last. -/
theorem inst_inst {ρ : Nat → Tm} (hρ : ∀ i, (ρ i).Closed) (a : Tm) (ρ' : Nat → Tm) {t : Tm} : ∀ {d : Nat}, (t.inst ρ (d + 1)).inst (cons a ρ') d = t.inst (cons a ρ) d := by
  induction t with
  | bvar i =>
    intro d
    simp only [inst]
    by_cases h : i < d
    · simp [h, show i < d + 1 by omega, inst]
    · by_cases h' : i = d
      · subst h'; simp [inst, cons]
      · have : ¬ i < d + 1 := by omega
        simp only [h, this, ite_false]
        rw [inst_closed (hρ _)]
        obtain ⟨k, hk⟩ : ∃ k, i - d = k + 1 := ⟨i - d - 1, by omega⟩
        rw [hk, show i - (d + 1) = k by omega]; rfl
  | app f a' ihf iha => intro d; simp only [inst, ihf, iha]
  | lam t b iht ihb => intro d; simp only [inst, iht, ihb]
  | pi t b iht ihb => intro d; simp only [inst, iht, ihb]
  | letE t v b iht ihv ihb => intro d; simp only [inst, iht, ihv, ihb]
  | proj s i x ih => intro d; simp only [inst, ih]
  | data m x ih => intro d; simp only [inst, ih]
  | _ => intro _; rfl

theorem inst_apps {ρ : Nat → Tm} {d : Nat} : ∀ (as : List Tm) (f : Tm), (f.apps as).inst ρ d = (f.inst ρ d).apps (as.map (·.inst ρ d))
  | [], _ => rfl
  | a :: as, f => inst_apps as (.app f a)

theorem apps_append (f : Tm) (as bs : List Tm) : f.apps (as ++ bs) = (f.apps as).apps bs := by simp [apps]

theorem apps_closed {f : Tm} (hf : f.Closed) : ∀ {as : List Tm}, (∀ a ∈ as, a.Closed) → (f.apps as).Closed
  | [], _ => hf
  | a :: _, h => apps_closed (f := .app f a) ⟨hf, h a (List.mem_cons_self ..)⟩ fun b m => h b (List.mem_cons_of_mem _ m)

theorem closed_apps_iff {f : Tm} : ∀ {as : List Tm}, (f.apps as).Closed ↔ f.Closed ∧ ∀ a ∈ as, a.Closed
  | [] => ⟨fun h => ⟨h, fun _ m => by simp at m⟩, fun h => h.1⟩
  | a :: as => by
    have := closed_apps_iff (f := .app f a) (as := as)
    refine ⟨fun h => ?_, fun h => apps_closed h.1 h.2⟩
    obtain ⟨h1, h2⟩ := this.1 h
    exact ⟨h1.1, fun b m => by rcases List.mem_cons.1 m with rfl | m; exact h1.2; exact h2 b m⟩

/-- A body with closed terms for the variables that it has is closed. -/
theorem inst1_closed {a b : Tm} (ha : a.Closed) (hb : b.Below 1) : (b.inst (cons a .bvar) 0).Closed := by
  have : ∀ {t : Tm} {d : Nat}, t.Below (d + 1) → (t.inst (cons a .bvar) d).Below d := by
    intro t
    induction t with
    | bvar i =>
      intro d h; simp only [Below] at h; simp only [inst]; split
      · assumption
      · have : i - d = 0 := by omega
        rw [this]; exact below_mono (Nat.zero_le d) ha
    | app f a ihf iha => intro d h; exact ⟨ihf h.1, iha h.2⟩
    | lam t b iht ihb => intro d h; exact ⟨iht h.1, ihb h.2⟩
    | pi t b iht ihb => intro d h; exact ⟨iht h.1, ihb h.2⟩
    | letE t v b iht ihv ihb => intro d h; exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
    | proj s i x ih => intro d h; exact ih h
    | data m x ih => intro d h; exact ih h
    | _ => intro _ _; trivial
  exact this hb

end Tm

/-- `n` arguments on a head, taken apart from outside in. -/
def Tm.spine : Tm → List Tm → Tm × List Tm
  | .app f a, as => f.spine (a :: as)
  | t, as => (t, as)

theorem Tm.spine_eq : ∀ {t : Tm} {as : List Tm}, (t.spine as).1.apps (t.spine as).2 = t.apps as := by
  intro t
  induction t with
  | app f a ihf _ => intro as; exact ihf (as := a :: as)
  | _ => intro _; rfl

/-! ## The environment -/

/-- A recursor: its numbers, and its rules, each with its constructor and how many fields that has. (Their right sides are `World.side`.) -/
structure Recursor where
  params : Nat
  motives : Nat
  minors : Nat
  indices : Nat
  k : Bool
  /-- The type of its major premise (`get_major_induct`). -/
  of : Nat
  rules : List (Nat × Nat)

def Recursor.first (r : Recursor) : Nat := r.params + r.motives + r.minors
def Recursor.major (r : Recursor) : Nat := r.first + r.indices

/-- What the kernel knows of the constants, whatever they're worth: nothing is asked of them. `O`: the operations on numbers. -/
structure World (O : Type) where
  /-- A definition's value at these levels, if there are as many as it has. -/
  value : Nat → Nat → Option Tm
  /-- A constructor's type, and how many parameters and fields it has. -/
  ctor : Nat → Option (Nat × Nat × Nat)
  recursor : Nat → Option Recursor
  /-- A recursor's rule (by its place) at these levels, if there are as many as it has. -/
  side : Nat → Nat → Nat → Option Tm
  /-- The operation that a constant without levels is. -/
  op : Nat → Option O
  /-- What it gives. -/
  gives : O → Nat → Nat → Option (Nat ⊕ Bool)
  /-- Addition: a successor is computed as a sum. -/
  add : O
  add_gives : ∀ {m n r}, gives add m n = some r → r = .inl (m + n)
  /-- `Nat.zero`, `Nat.succ`, if `Nat` is Lean's own; the numbers of the empty list of levels, `Bool.false` and `Bool.true`. -/
  zero : Option Nat
  succ : Option Nat
  noLevels : Nat
  bool : Bool → Nat
  /-- What a text is taken for. -/
  text : Nat → Option Tm
  /-- Whether it's one of the constants of `Quot`'s, but for the two that a rule is for: `Quot.mk` is a constructor here, with two parameters and one field, and `Quot.lift` a recursor whose
  one rule is `fun α r β f h a => f a` (`Machine::of_a_quotient`). -/
  quot : Nat → Bool
  /-- The name of the type that `Quot.mk` is a constructor of. -/
  quotient : Nat
  /-- A constant's declared type at these levels, if there are as many as it has; a type's first constructor; whether a level is always 0. -/
  type : Nat → Nat → Option Tm
  firstCtor : Nat → Option Nat
  isZero : Nat → Bool
  /-- A constant's declared type as it stands, with its own universe parameters. -/
  says : Nat → Option Tm
  /-- Whether the kernel has checked itself all that the question rests on (`Grounding`): only then something is known of types. -/
  grounded : Bool

/-- `Nat.succ`, as the kernel knows it by its name: where a recursor asks which constructor stands there, what's behind it is computed first (`reduce_nat`). Then it's a number, or it stays as
it is; and where nobody can compute what's behind it, for a wrong import made it so, the kernel ends with an error. -/
def World.Succ {O : Type} (E : World O) (c ls : Nat) : Prop := E.succ = some c ∧ ls = E.noLevels

/-- The type that the kernel infers for a constant with arguments (`infer_type`, `infer_only`): the declared one, with the arguments put in. -/
inductive Ty {O : Type} (E : World O) : Tm → Tm → Prop where
  | const {c ls t} (h : E.type c ls = some t) (cl : t.Closed) : Ty E (.const c ls) t
  | app {f a t b} (h : Ty E f (.pi t b)) (cl : a.Closed) : Ty E (.app f a) (b.inst (Tm.cons a .bvar) 0)
  /-- (Metadata around the type is looked through where a function type is needed, and by the test for a proposition.) -/
  | data {e m t} (h : Ty E e (.data m t)) : Ty E e t
  /-- A term with metadata around it has the term's type. -/
  | mdata {e m t} (h : Ty E e t) : Ty E (.data m e) t

/-- No rule of the kernel's looks at this constant where two terms are compared. -/
def World.Still {O : Type} (E : World O) (c : Nat) : Prop := E.recursor c = none ∧ E.quot c = false ∧ c ≠ E.bool true

/-- Two terms that the kernel finds equal at once: they're one; or they're two proofs of one proposition (`is_def_eq_proof_irrel`), each a constant with arguments that no rule of the
kernel's looks at. (It steps both sides before it asks what they are: a recursor, or one of `Quot`'s constants, may come to something else than its declared type says. And beside `true` it
computes the other side first. A wrong import can say anything of a constant's type: adversarial-tests.) -/
inductive Same1 {O : Type} (E : World O) (R : Tm → Tm → Prop) : Tm → Tm → Prop where
  | one (a) : Same1 E R a a
  | proofs {c ls c' ls' l} {as bs : List Tm} {T U : Tm} (still : E.Still c) (still' : E.Still c') (ha : Ty E ((Tm.const c ls).apps as) T) (prop : Ty E T (.sort l)) (hl : E.isZero l = true)
      (hb : Ty E ((Tm.const c' ls').apps bs) U) (h : R T U) : Same1 E R ((Tm.const c ls).apps as) ((Tm.const c' ls').apps bs)

inductive Sames {O : Type} (E : World O) (R : Tm → Tm → Prop) : List Tm → List Tm → Prop where
  | nil : Sames E R [] []
  | cons {a b as bs} (h : Same1 E R a b) (hs : Sames E R as bs) : Sames E R (a :: as) (b :: bs)
/-- One step of the kernel's at the head of a closed term. `R`: when two types are equal, which only `K` asks. -/
inductive Red {O : Type} (E : World O) (R : Tm → Tm → Prop) : Tm → Tm → Prop where
  | beta {t b a} (h : a.Closed) : Red E R (.app (.lam t b) a) (b.inst (Tm.cons a .bvar) 0)
  | zeta {t v b} (h : v.Closed) : Red E R (.letE t v b) (b.inst (Tm.cons v .bvar) 0)
  | data {m x} : Red E R (.data m x) x
  | delta {c ls v} (h : E.value c ls = some v) : Red E R (.const c ls) v
  /-- (The kernel takes a field only of an inductive type's constructor: `reduce_proj_core`.) -/
  | field {c ls s np nf i a} {as : List Tm} (h : E.ctor c = some (s, np, nf)) (nq : s ≠ E.quotient) (at_ : as[np + i]? = some a) : Red E R (.proj s i ((Tm.const c ls).apps as)) a
  /-- The first rule with the constructor's name, on as many fields as it says; what's before them is the constructor's parameters. (The kernel takes the last argument as far as it goes
  before it looks for a rule by its name, so the name has to be a constructor's: a definition would be unfolded. In a wrong import a rule can have any name: soundness-redteam. And not
  `Nat.succ`'s: a number has the rules below. Of a quotient's constructor all the arguments have to be there: `quot_reduce_rec`.) -/
  | rule {c ls r j d ls' s np n' nf side} {as ps fs : List Tm} (h : E.recursor c = some r) (nk : r.k = false) (n : as.length = r.major) (is_ : E.ctor d = some (s, np, n'))
      (whole : s = E.quotient → ps.length = np) (ns : ¬E.Succ d ls')
      (first : r.rules.findIdx? (·.1 = d) = some j) (it : r.rules[j]? = some (d, nf)) (s : E.side c j ls = some side) (l : fs.length = nf) :
      Red E R (.app ((Tm.const c ls).apps as) ((Tm.const d ls').apps (ps ++ fs))) (side.apps (as.take r.first ++ fs))
  | op {c o a b n} (h : E.op c = some o) (g : E.gives o a b = some (.inl n)) : Red E R (.app (.app (.const c E.noLevels) (.num a)) (.num b)) (.num n)
  | opBit {c o a b x} (h : E.op c = some o) (g : E.gives o a b = some (.inr x)) :
      Red E R (.app (.app (.const c E.noLevels) (.num a)) (.num b)) (.const (E.bool x) E.noLevels)
  | zero {c} (h : E.zero = some c) : Red E R (.const c E.noLevels) (.num 0)
  | succ {c n} (h : E.succ = some c) : Red E R (.app (.const c E.noLevels) (.num n)) (.num (n + 1))
  /-- A recursor takes a number for `Nat.zero` or for the successor of the one before (`nat_lit_to_constructor`), and goes on by the first rule with that name. -/
  | ruleZero {c ls r j d side} {as : List Tm} (h : E.recursor c = some r) (nk : r.k = false) (n : as.length = r.major) (z : E.zero = some d)
      (first : r.rules.findIdx? (·.1 = d) = some j) (it : r.rules[j]? = some (d, 0)) (s : E.side c j ls = some side) :
      Red E R (.app ((Tm.const c ls).apps as) (.num 0)) (side.apps (as.take r.first))
  | ruleSucc {c ls r j d side m} {as : List Tm} (h : E.recursor c = some r) (nk : r.k = false) (n : as.length = r.major) (z : E.succ = some d)
      (first : r.rules.findIdx? (·.1 = d) = some j) (it : r.rules[j]? = some (d, 1)) (s : E.side c j ls = some side) :
      Red E R (.app ((Tm.const c ls).apps as) (.num (m + 1))) (side.apps (as.take r.first ++ [.num m]))
  | text {s t} (h : E.text s = some t) : Red E R (.str s) t
  /-- A recursor of `K`'s kind takes any proof for the first constructor of the proof's type, with that type's parameters, if both have one type (`to_cnstr_when_K`); and goes on by the
  first rule with that constructor's name, if it has no fields. The kernel finds the two types equal: here only where each argument is the same one on both sides, or where two are proofs by
  what's declared of them (`Same1`). (Of any two others it steps, infers and compares in an order of its own.) -/
  | ruleK {c ls r j d us side p t} {as ps rest own : List Tm} (h : E.recursor c = some r) (k : r.k = true) (n : as.length = r.major)
      (tp : Ty E p t) (whnf : R t ((Tm.const r.of us).apps (ps ++ rest))) (lp : ps.length = r.params) (ctor : E.firstCtor r.of = some d)
      -- (another name than a constructor's can be a definition, which the kernel would unfold: adversarial-tests)
      (is_ : (E.ctor d).isSome)
      (td : Ty E ((Tm.const d us).apps ps) ((Tm.const r.of us).apps own)) (alike : Sames E R (ps ++ rest) own)
      -- (two types that aren't one term: the kernel infers the first one's type before it looks at the parts: soundness-redteam)
      (sort : ps ++ rest = own ∨ ∃ l, Ty E ((Tm.const r.of us).apps (ps ++ rest)) (.sort l))
      (first : r.rules.findIdx? (·.1 = d) = some j) (it : r.rules[j]? = some (d, 0)) (s : E.side c j ls = some side) :
      Red E R (.app ((Tm.const c ls).apps as) p) (side.apps (as.take r.first))
  /-- Where everything is well typed nobody has to ask the proof: it's of the type that the recursor takes there, by the recursor's own declared type with its other arguments in it. If the first
  constructor, with that type's parameters, is of the same type, it goes on by that one's rule. -/
  | ruleKv {c ls r j d us side p b} {as ps rest own : List Tm} (g : E.grounded = true) (h : E.recursor c = some r) (k : r.k = true) (n : as.length = r.major)
      (takes : Ty E ((Tm.const c ls).apps as) (.pi ((Tm.const r.of us).apps (ps ++ rest)) b)) (lp : ps.length = r.params) (ctor : E.firstCtor r.of = some d) (is_ : (E.ctor d).isSome)
      (td : Ty E ((Tm.const d us).apps ps) ((Tm.const r.of us).apps own)) (same : R ((Tm.const r.of us).apps (ps ++ rest)) ((Tm.const r.of us).apps own))
      (first : r.rules.findIdx? (·.1 = d) = some j) (it : r.rules[j]? = some (d, 0)) (s : E.side c j ls = some side) :
      Red E R (.app ((Tm.const c ls).apps as) p) (side.apps (as.take r.first))

/-- The declared type `t` with these arguments for its first binders, metadata between them looked through (`declared`): what's under them, for the variables from inside out. -/
inductive Binders : Nat → Tm → Tm → Prop where
  | none {e} : Binders 0 e e
  | data {n m e b} (h : Binders n e b) : Binders n (.data m e) b
  | pi {n t e b} (h : Binders n e b) : Binders (n + 1) (.pi t e) b

/-- The type `a` behind binders of the types `Γ`, the innermost first, is a proposition by its head's declared type: a constant's, or the one of such a binder (`p x`, where `p` is of the
type `α → Prop`). -/
inductive IsAProp {O : Type} (E : World O) : List Tm → Tm → Prop where
  | data {Γ m a} (h : IsAProp E Γ a) : IsAProp E Γ (.data m a)
  | pi {Γ a b} (h : IsAProp E (a :: Γ) b) : IsAProp E Γ (.pi a b)
  | const {Γ c ls t l} {as : List Tm} (h : E.type c ls = some t) (bi : Binders as.length t (.sort l)) (hl : E.isZero l = true) : IsAProp E Γ ((Tm.const c ls).apps as)
  | var {Γ : List Tm} {i t l} {as : List Tm} (h : Γ[i]? = some t) (bi : Binders as.length t (.sort l)) (hl : E.isZero l = true) : IsAProp E Γ ((Tm.bvar i).apps as)

/-- Whatever is of the type `t` takes a proof as its `j`-th argument, by such a type. -/
inductive TakesAProof {O : Type} (E : World O) : List Tm → Tm → Nat → Prop where
  | data {Γ m t j} (h : TakesAProof E Γ t j) : TakesAProof E Γ (.data m t) j
  | here {Γ a b} (h : IsAProp E Γ a) : TakesAProof E Γ (.pi a b) 0
  | later {Γ a b j} (h : TakesAProof E (a :: Γ) b j) : TakesAProof E Γ (.pi a b) (j + 1)

/-- What's known of terms and of their equality: which ones are good, and when two good ones are equal. "It has a type" and "they're definitionally equal" of a theory like Lean's are such a
pair where the imports are right; that they are is known of the theory and isn't proved here. Each law begins with a good term, and nothing is said of one that isn't.

Behind each law stands where official Lean's own kernel rests on it (`src/kernel/`, v4.36.0): it takes the same for granted, for it checks a term once and then steps, compares and infers types
without another check (`infer_only`). `trans`, `app`, `proj`, `vars` and `step` need that a term has one type up to equality, which is a conjecture in the form that anybody has written down
(Carneiro, "Lean4Lean", TYPES 2025: Conjecture 7); `cargo xtask oracle decide-runs` asks official Lean about every law at random. -/
structure Theory {O : Type} (E : World O) where
  ok : Tm → Prop
  eq : Tm → Tm → Prop
  /-- `quick_is_def_eq` and `is_equal`: one and the same term is equal to itself, and nobody asks for its type. -/
  refl : ∀ {a}, ok a → eq a a
  /-- `cache_success`: two that were found equal are kept without their order. -/
  symm : ∀ {a b}, eq a b → eq b a
  /-- `is_def_eq_core`: in the place of two terms it compares what they come to. -/
  trans : ∀ {a b c}, eq a b → eq b c → eq a c
  /-- `is_def_eq_proof_irrel`: of either side of a comparison it infers the type. (The other one by `symm`.) -/
  left : ∀ {a b}, eq a b → ok a
  /-- The parts of a good term that the machine goes on with, each by itself. `whnf_core`: so does the kernel, with a function, -/
  fn : ∀ {f a}, ok (.app f a) → ok f
  /-- a recursor's last argument or a number of an operation's (`inductive_reduce_rec`, `reduce_bin_nat_op`), -/
  arg : ∀ {f a}, ok (.app f a) → ok a
  /-- a `let`'s value -/
  value : ∀ {t v b}, ok (.letE t v b) → ok v
  /-- what a field is taken of (`reduce_proj`), -/
  inner : ∀ {s i x}, ok (.proj s i x) → ok x
  /-- and what a function type takes (`infer_app` hands it on as an argument's type). -/
  dom : ∀ {a b}, ok (.pi a b) → ok a
  /-- Equal ones in the place of parts of a good term. `is_def_eq_app`, `is_def_eq_args`: two calls are equal once their parts are, whatever types these have, -/
  app : ∀ {f g a b}, ok (.app f a) → eq f g → eq a b → eq (.app f a) (.app g b)
  /-- and so are two fields (`is_def_eq_core`, where both sides are one). -/
  proj : ∀ {s i a b}, ok (.proj s i a) → eq a b → eq (.proj s i a) (.proj s i b)
  /-- And in the places of a term's variables, under its binders, too. `is_def_eq_binding`: two functions are equal once their types and their bodies are. -/
  vars : ∀ {ρ ρ' : Nat → Tm} {t : Tm}, (∀ i, (ρ i).Closed) → (∀ i, (ρ' i).Closed) → (∀ i, ρ i = ρ' i ∨ eq (ρ i) (ρ' i)) → ok (t.inst ρ 0) → eq (t.inst ρ 0) (t.inst ρ' 0)
  /-- A step from a good term. `whnf`: it goes on with what came out, and never asks again whether that has a type. -/
  step : ∀ {a b}, Red E eq a b → a.Closed → b.Closed → ok a → eq a b
  /-- The type that's declared of a good term. `is_prop`: of a type that it has inferred it infers the type. -/
  type : ∀ {a t}, ok a → Ty E a t → ok t
  /-- A good type's first constructor, with that type's parameters. `to_cnstr_when_K`: it makes that term and infers its type. -/
  first : ∀ {c r d us} {ps rest : List Tm}, E.recursor c = some r → r.k = true → E.firstCtor r.of = some d → (E.ctor d).isSome → ps.length = r.params →
    ok ((Tm.const r.of us).apps (ps ++ rest)) → ok ((Tm.const d us).apps ps)
  /-- Numbers, where `Nat` is Lean's own. `nat_lit_to_constructor`: it takes a literal for one of these. -/
  num : ∀ {c n}, E.succ = some c → ok (.app (.const c E.noLevels) (.num n))
  zero : ∀ {c}, E.zero = some c → ok (.const c E.noLevels)
  /-- That two terms are of one type. What's known of that holds where everything is well typed, and it's said of no other world: an import can have a value that isn't of its type. -/
  one : Tm → Tm → Prop
  /-- Equal terms are of equal types. -/
  one_eq : E.grounded = true → ∀ {a b a' b'}, one a b → eq a a' → eq b b' → one a' b'
  /-- What two equal functions get is of one type. `infer_app`: an argument is of the type that its function says, with the arguments before it put in. -/
  one_arg : E.grounded = true → ∀ {f g a b}, ok (.app f a) → ok (.app g b) → eq f g → one a b
  /-- Two of one type are equal if that's a proposition, by what's declared of the function that gets the first one. `is_def_eq_proof_irrel`: it infers whether it is one. -/
  proof : E.grounded = true → ∀ {c ls t j a b} {as : List Tm}, (E.type c ls = some t ∨ E.says c = some t) → TakesAProof E [] t j → ok ((Tm.const c ls).apps as) → as[j]? = some a → ok b →
    one a b → eq a b
  /-- One constructor in two terms of one type has the same levels and parameters in both. `is_def_eq_app`: two types with one name are equal by their levels and arguments alone. -/
  con : E.grounded = true → ∀ {c ls ls' s np nf} {ps ps' fs gs : List Tm}, E.ctor c = some (s, np, nf) → ps.length = np → ps'.length = np → fs.length = gs.length →
    ok ((Tm.const c ls).apps (ps ++ fs)) → ok ((Tm.const c ls').apps (ps' ++ gs)) → one ((Tm.const c ls).apps (ps ++ fs)) ((Tm.const c ls').apps (ps' ++ gs)) →
    eq ((Tm.const c ls').apps (ps' ++ gs)) ((Tm.const c ls).apps (ps ++ gs))

/-- The least equality that has the kernel's steps: both ways, in any part of a term that's closed. (A wrong import can have a loose variable in a definition's value, a rule's side or a
type: such a step isn't one.) -/
inductive Eqv {O : Type} (E : World O) : Tm → Tm → Prop where
  | red {a b} (h : Red E (Eqv E) a b) (cl : a.Closed) (cl' : b.Closed) : Eqv E a b
  | refl (a) : Eqv E a a
  | symm {a b} (h : Eqv E a b) : Eqv E b a
  | trans {a b c} (h : Eqv E a b) (h' : Eqv E b c) : Eqv E a c
  | app {f g a b} (h : Eqv E f g) (h' : Eqv E a b) : Eqv E (.app f a) (.app g b)
  | lam {t u a b} (h : Eqv E t u) (h' : Eqv E a b) : Eqv E (.lam t a) (.lam u b)
  | pi {t u a b} (h : Eqv E t u) (h' : Eqv E a b) : Eqv E (.pi t a) (.pi u b)
  | letE {t u v w a b} (h : Eqv E t u) (h' : Eqv E v w) (h'' : Eqv E a b) : Eqv E (.letE t v a) (.letE u w b)
  | proj {s i a b} (h : Eqv E a b) : Eqv E (.proj s i a) (.proj s i b)
  | data {m a b} (h : Eqv E a b) : Eqv E (.data m a) (.data m b)

variable {O : Type} {E : World O}

/-- With equal terms for its variables a term is the same. -/
theorem Eqv.inst {ρ ρ' : Nat → Tm} (h : ∀ i, Eqv E (ρ i) (ρ' i)) (t : Tm) : ∀ d, Eqv E (t.inst ρ d) (t.inst ρ' d) := by
  induction t with
  | bvar i => intro d; simp only [Tm.inst]; split; exact .refl _; exact h _
  | app f a ihf iha => intro d; exact .app (ihf d) (iha d)
  | lam t b iht ihb => intro d; exact .lam (iht d) (ihb _)
  | pi t b iht ihb => intro d; exact .pi (iht d) (ihb _)
  | letE t v b iht ihv ihb => intro d; exact .letE (iht d) (ihv d) (ihb _)
  | proj s i x ih => intro d; exact .proj (ih d)
  | data m x ih => intro d; exact .data (ih d)
  | _ => intro _; exact .refl _

/-- For every environment, a forged one too: every term is good, and two are equal where the kernel's steps lead from one to the other. (Of types it knows nothing.) -/
def Theory.least (E : World O) (nothing : E.grounded = false) : Theory E where
  ok _ := True
  eq := Eqv E
  refl _ := .refl _
  symm := .symm
  trans := .trans
  left _ := trivial
  fn _ := trivial
  arg _ := trivial
  value _ := trivial
  inner _ := trivial
  dom _ := trivial
  app _ := .app
  proj _ := .proj
  vars _ _ h _ := Eqv.inst (fun i => (h i).elim (fun e => e ▸ .refl _) id) _ 0
  step h c c' _ := .red h c c'
  type _ _ := trivial
  first _ _ _ _ _ _ := trivial
  num _ := trivial
  zero _ := trivial
  one _ _ := False
  one_eq h := by rw [nothing] at h; cases h
  one_arg h := by rw [nothing] at h; cases h
  proof h := by rw [nothing] at h; cases h
  con h := by rw [nothing] at h; cases h

/-- `b` is `a` without some of the metadata around it. -/
inductive Tm.Within : Tm → Tm → Prop where
  | it {a} : Within a a
  | data {m a b} (h : Within a b) : Within (.data m a) b

namespace Theory
variable (T : Theory E)

theorem right {a b : Tm} (h : T.eq a b) : T.ok b := T.left (T.symm h)

/-- One term, or two that are equal. (So each term is the same as itself, a good one or not.) -/
def Same (a b : Tm) : Prop := a = b ∨ T.eq a b

variable {T}

theorem Same.refl (a : Tm) : T.Same a a := .inl rfl
theorem Same.symm {a b : Tm} : T.Same a b → T.Same b a
  | .inl h => .inl h.symm
  | .inr h => .inr (T.symm h)
theorem Same.trans {a b c : Tm} : T.Same a b → T.Same b c → T.Same a c
  | .inl h, h' => h ▸ h'
  | .inr h, .inl h' => .inr (h' ▸ h)
  | .inr h, .inr h' => .inr (T.trans h h')
theorem Same.good {a b : Tm} : T.Same a b → T.ok a → T.ok b
  | .inl h, k => h ▸ k
  | .inr h, _ => T.right h
/-- Of a good term it's the equality. -/
theorem Same.eq {a b : Tm} (k : T.ok a) : T.Same a b → T.eq a b
  | .inl h => h ▸ T.refl k
  | .inr h => h

theorem ok_apps {f : Tm} : ∀ {as : List Tm}, T.ok (f.apps as) → T.ok f ∧ ∀ a ∈ as, T.ok a
  | [], h => ⟨h, fun _ m => by simp at m⟩
  | a :: as, h => by
    obtain ⟨h1, h2⟩ := ok_apps (f := .app f a) (as := as) h
    exact ⟨T.fn h1, fun b m => by rcases List.mem_cons.1 m with rfl | m; exact T.arg h1; exact h2 b m⟩

theorem Same.app {f g a b : Tm} (k : T.ok (.app f a)) (e : T.Same f g) (e' : T.Same a b) : T.Same (.app f a) (.app g b) := .inr (T.app k (e.eq (T.fn k)) (e'.eq (T.arg k)))
theorem Same.proj {s i : Nat} {a b : Tm} (k : T.ok (.proj s i a)) (e : T.Same a b) : T.Same (.proj s i a) (.proj s i b) := .inr (T.proj k (e.eq (T.inner k)))
theorem Same.step {a b : Tm} (k : T.ok a) (h : Red E T.eq a b) (cl : a.Closed) (cl' : b.Closed) : T.Same a b := .inr (T.step h cl cl' k)
theorem Same.within {a b : Tm} (h : a.Within b) : a.Closed → T.ok a → b.Closed ∧ T.Same a b := by
  induction h with
  | it => exact fun cl _ => ⟨cl, .refl _⟩
  | data _ ih =>
    intro cl k
    have e := Same.step k .data cl cl
    obtain ⟨cl', e'⟩ := ih cl (e.good k)
    exact ⟨cl', e.trans e'⟩

theorem Same.vars {ρ ρ' : Nat → Tm} {t : Tm} (c : ∀ i, (ρ i).Closed) (c' : ∀ i, (ρ' i).Closed) (h : ∀ i, T.Same (ρ i) (ρ' i)) (k : T.ok (t.inst ρ 0)) :
    T.Same (t.inst ρ 0) (t.inst ρ' 0) := .inr (T.vars c c' h k)

theorem Same.apps {f g : Tm} {as bs : List Tm} (k : T.ok (f.apps as)) (e : T.Same f g) (h : All T.Same as bs) : T.Same (f.apps as) (g.apps bs) := by
  induction h generalizing f g with
  | nil => exact e
  | cons r _ ih => exact ih k (.app (ok_apps (f := .app f _) k).1 e r)

theorem all_same_refl : ∀ as : List Tm, All T.Same as as
  | [] => .nil
  | a :: as => .cons (.refl a) (all_same_refl as)

theorem all_same_symm {as bs : List Tm} (h : All T.Same as bs) : All T.Same bs as := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons r.symm ih

/-- The same arguments. -/
theorem Same.head {f g : Tm} {as : List Tm} (k : T.ok (f.apps as)) (e : T.Same f g) : T.Same (f.apps as) (g.apps as) := .apps k e (all_same_refl as)

/-- Sums of equal numbers are equal. (That only one number equals itself nobody knows of an environment that's forged.) -/
theorem Same.add {c : Nat} (h : E.succ = some c) {n k : Nat} (e : T.Same (.num n) (.num k)) : ∀ m, T.Same (.num (m + n)) (.num (m + k))
  | 0 => by simpa using e
  | m + 1 => by
    have : ∀ i, T.Same (.num (m + 1 + i)) (.app (.const c E.noLevels) (.num (m + i))) := fun i => by
      rw [show m + 1 + i = m + i + 1 by omega]; exact (Same.step (T.num h) (.succ h) ⟨trivial, trivial⟩ trivial).symm
    exact (this n).trans ((Same.app (T.num h) (.refl _) (Same.add h e m)).trans (this k).symm)

end Theory

/-! ## Types of constants with arguments -/

/-- A term whose type begins with as many binders has, with that many arguments, what's under them. -/
theorem Binders.ty {n : Nat} {t b : Tm} (h : Binders n t b) : ∀ {f : Tm} {as : List Tm} {ρ : Nat → Tm}, as.length = n → (∀ a ∈ as, a.Closed) → (∀ i, (ρ i).Closed) →
    Ty E f (t.inst ρ 0) → Ty E (f.apps as) (b.inst (as.foldl (fun ρ a => Tm.cons a ρ) ρ) 0) := by
  induction h with
  | none => intro f as ρ l _ _ h; cases as with | nil => exact h | cons => cases l
  | data _ ih => intro f as ρ l hs hρ h; exact ih l hs hρ (.data h)
  | pi _ ih =>
    intro f as ρ l hs hρ h
    cases as with
    | nil => cases l
    | cons a as =>
      have ha := hs a (List.mem_cons_self ..)
      have := Ty.app h ha
      rw [Tm.inst_inst hρ] at this
      refine ih (f := .app f a) (as := as) (ρ := Tm.cons a ρ) (by simpa using l) (fun b m => hs b (List.mem_cons_of_mem _ m)) (fun i => ?_) this
      cases i with
      | zero => exact ha
      | succ i => exact hρ i

end Rules
