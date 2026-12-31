import KernelDecide.Functions
/-!
# The code that puts a value into a variable (`Machine::{var, later, now, value, call}`)

A relation again: which code may stand there for what's looked at. Each rule is an arm of the maker's, and for each it's shown that the variable then stands for what was meant.
-/
namespace Rules
variable {O : Type} {E : World O} {T : Theory E}

/-- How far the maker is: the next place of the code, the next variable, and what it knows of the slots. -/
structure Place where
  pc : Nat
  n : Nat
  S : Slots

def Place.next (p : Place) : Place := { p with pc := p.pc + 1, n := p.n + 1 }
def Place.know (p : Place) (s : Nat) (v : Val) : Place := { p with S := p.S.set s v }
def Place.fact (p : Place) (f : Fact) : Place := { p with S := p.S.add f }

/-- The variable that has the slot. -/
def Val.var? : Val → Option Nat
  | .var x => some x
  | _ => none

/-- What some code is for. -/
inductive Want where
  /-- The slot is in the variable. -/
  | var (s x : Nat)
  | vars (ss xs : List Nat)
  /-- What's meant is in the variable. -/
  | value (at_ : Look_) (ctx : List Frame) (x : Nat)
  /-- What's meant is this function on these variables, all that it takes. -/
  | fn (at_ : Look_) (ctx : List Frame) (f : Nat) (xs : List Nat)
  /-- What's meant is this variable on those. -/
  | app (at_ : Look_) (ctx : List Frame) (y : Nat) (xs : List Nat)

/-- A word that stands for the closed term `e` (`at_once`). -/
def WordFor (E : World O) (terms : Nat → CTm) (e : Tm) : Word → Prop
  | .idle k => (terms k).1 = e
  | .con0 k c => (terms k).1 = e ∧ ∃ ls t, e = .const c ls ∧ E.ctor c = some (t, 0, 0) ∧ ¬E.Succ c ls
  | .num n => e = .num n ∨ (n = 0 ∧ ∃ c, E.zero = some c ∧ e = .const c E.noLevels)
  | .hole => True
  | .ref _ => False

/-- `N`: how many variables the function has. -/
inductive Mk (E : World O) (P : Program Nat O) (terms : Nat → CTm) (fns : Nat → Fn) (named : List Nat) (N : Nat) : Want → Place → Place → Prop where
  -- a slot's variable
  | known {s x p} (h : p.S.vals[s]? = some (.var x)) : Mk E P terms fns named N (.var s x) p p
  | learn {s e env x p q} (h : p.S.vals[s]? = some (.term e env)) (m : Mk E P terms fns named N (.value (.term e env) [] x) p q) :
      Mk E P terms fns named N (.var s x) p (q.know s (.var x))
  /-- (A type or a proof stays the term that it is: somebody can still ask for its type.) -/
  | stays {s e env x p q} (h : p.S.vals[s]? = some (.term e env)) (m : Mk E P terms fns named N (.value (.term e env) [] x) p q) : Mk E P terms fns named N (.var s x) p q
  | made_closed {s e env c its x p q} (h : p.S.vals[s]? = some (.made e env c its)) (cl : e.Closed) (m : Mk E P terms fns named N (.value (.term e env) [] x) p q) :
      Mk E P terms fns named N (.var s x) p ((q.fact (.con x c its)).know s (.var x))
  | made {s e env c its xs p q} (h : p.S.vals[s]? = some (.made e env c its)) (m : Mk E P terms fns named N (.vars its xs) p q) (at_ins : P.code q.pc = some (.con q.n c xs)) (l : q.n < N) :
      Mk E P terms fns named N (.var s q.n) p ((q.next.fact (.con q.n c its)).know s (.var q.n))
  | nil {p} : Mk E P terms fns named N (.vars [] []) p p
  | cons {s x ss xs p q r} (m : Mk E P terms fns named N (.var s x) p q) (ms : Mk E P terms fns named N (.vars ss xs) q r) : Mk E P terms fns named N (.vars (s :: ss) (x :: xs)) p r
  -- what's looked at
  | step {at_ at' ctx ctx' S' x p q} (h : MStep E named at_ ctx p.S at' ctx' S') (m : Mk E P terms fns named N (.value at' ctx' x) { p with S := S' } q) :
      Mk E P terms fns named N (.value at_ ctx x) p q
  | stepFn {at_ at' ctx ctx' S' f xs p q} (h : MStep E named at_ ctx p.S at' ctx' S') (m : Mk E P terms fns named N (.fn at' ctx' f xs) { p with S := S' } q) :
      Mk E P terms fns named N (.fn at_ ctx f xs) p q
  | stepApp {at_ at' ctx ctx' S' y xs p q} (h : MStep E named at_ ctx p.S at' ctx' S') (m : Mk E P terms fns named N (.app at' ctx' y xs) { p with S := S' } q) :
      Mk E P terms fns named N (.app at_ ctx y xs) p q
  | slot {s x p q} (m : Mk E P terms fns named N (.var s x) p q) : Mk E P terms fns named N (.value (.slot s) [] x) p q
  | word {e env w p} (cl : e.Closed) (h : WordFor E terms e w) (at_ins : P.code p.pc = some (.word p.n w)) (l : p.n < N) :
      Mk E P terms fns named N (.value (.term e env) [] p.n) p p.next
  | hole {at_ ctx p} (at_ins : P.code p.pc = some (.word p.n .hole)) (l : p.n < N) : Mk E P terms fns named N (.value at_ ctx p.n) p p.next
  | closed {e env k p} (cl : e.Closed) (h : (terms k).1 = e) (at_ins : P.code p.pc = some (.closed p.n k)) (l : p.n < N) :
      Mk E P terms fns named N (.value (.term e env) [] p.n) p p.next
  -- a constant
  | con {c ls env t np nf ps fs xs p q} (h : E.ctor c = some (t, np, nf)) (ns : ¬E.Succ c ls) (lp : ps.length = np) (lf : fs.length = nf) (m : Mk E P terms fns named N (.vars fs xs) p q)
      (at_ins : P.code q.pc = some (.con q.n c xs)) (l : q.n < N) : Mk E P terms fns named N (.value (.term (.const c ls) env) ((ps ++ fs).map .arg) q.n) p q.next
  | few {c ls env k f ss xs p q} (is : fns f = .const c ls k) (lt : ss.length < k) (m : Mk E P terms fns named N (.vars ss xs) p q) (at_ins : P.code q.pc = some (.closure q.n f xs)) (l : q.n < N) :
      Mk E P terms fns named N (.value (.term (.const c ls) env) (ss.map .arg) q.n) p q.next
  | all {c ls env f ss xs p q} (is : fns f = .const c ls ss.length) (m : Mk E P terms fns named N (.vars ss xs) p q) :
      Mk E P terms fns named N (.fn (.term (.const c ls) env) (ss.map .arg) f xs) p q
  | op {c o env a b y z p q} (h : E.op c = some o) (m : Mk E P terms fns named N (.vars [a, b] [y, z]) p q) (at_ins : P.code q.pc = some (.op q.n o y z)) (l : q.n < N) :
      Mk E P terms fns named N (.value (.term (.const c E.noLevels) env) [.arg a, .arg b] q.n) p q.next
  | succ {c env a y p q} (h : E.succ = some c) (m : Mk E P terms fns named N (.var a y) p q) (c1 : P.code q.pc = some (.word q.n (.num 1)))
      (c2 : P.code (q.pc + 1) = some (.op (q.n + 1) E.add y q.n)) (l : q.n + 1 < N) :
      Mk E P terms fns named N (.value (.term (.const c E.noLevels) env) [.arg a] (q.n + 1)) p q.next.next
  -- a term as a function of the variables that it names
  | lam {e env inner ss xs lams f p q} (is : fns f = .term e inner lams) (hn : e.NamesOf inner 0) (h : All (fun i s => slotOf named env i = some s) inner ss) (m : Mk E P terms fns named N (.vars ss xs) p q)
      (some_ : 0 < lams) (at_ins : P.code q.pc = some (.closure q.n f xs)) (l : q.n < N) : Mk E P terms fns named N (.value (.term e env) [] q.n) p q.next
  | later {e env inner ss xs f p q} (is : fns f = .term e inner 0) (hn : e.NamesOf inner 0) (h : All (fun i s => slotOf named env i = some s) inner ss) (m : Mk E P terms fns named N (.vars ss xs) p q)
      (at_ins : P.code q.pc = some (.later q.n f xs)) (l : q.n < N) : Mk E P terms fns named N (.value (.term e env) [] q.n) p q.next
  | lift {e env inner ss xs f p q} (is : fns f = .term e inner 0) (hn : e.NamesOf inner 0) (h : All (fun i s => slotOf named env i = some s) inner ss) (m : Mk E P terms fns named N (.vars ss xs) p q) :
      Mk E P terms fns named N (.fn (.term e env) [] f xs) p q
  -- what becomes of it
  | call {at_ ctx f xs p q} (m : Mk E P terms fns named N (.fn at_ ctx f xs) p q) (at_ins : P.code q.pc = some (.call q.n f xs)) (l : q.n < N) :
      Mk E P terms fns named N (.value at_ ctx q.n) p q.next
  | args {at_ ctx y ss xs p q r} (m : Mk E P terms fns named N (.value at_ ctx y) p q) (ms : Mk E P terms fns named N (.vars ss xs) q r) :
      Mk E P terms fns named N (.app at_ (ctx ++ ss.map .arg) y xs) p r
  | apply {at_ ctx y xs p q} (m : Mk E P terms fns named N (.app at_ ctx y xs) p q) (at_ins : P.code q.pc = some (.apply q.n y xs)) (l : q.n < N) :
      Mk E P terms fns named N (.value at_ ctx q.n) p q.next
  | proj {at_ ctx y s i p q} (nq : s ≠ E.quotient) (m : Mk E P terms fns named N (.value at_ ctx y) p q) (at_ins : P.code q.pc = some (.proj q.n y s i)) (l : q.n < N) :
      Mk E P terms fns named N (.value at_ (ctx ++ [.proj s i]) q.n) p (q.next.fact (.field y i s q.n))

/-- The variables that a fact names are set. -/
def Fact.in_ (n : Nat) : Fact → Prop
  | .con x _ _ => x < n
  | .field x _ _ y => x < n ∧ y < n

theorem Fact.in_mono {n m : Nat} (l : n ≤ m) : ∀ {f : Fact}, f.in_ n → f.in_ m
  | .con .., h => Nat.lt_of_lt_of_le h l
  | .field .., h => ⟨Nat.lt_of_lt_of_le h.1 l, Nat.lt_of_lt_of_le h.2 l⟩

/-! ## What's right of a place -/

structure Fine (T : Theory E) (D : Den) (named : List Nat) (σ : List CTm) (N : Nat) (p : Place) : Prop where
  ok : Ok T D named σ p.S
  len : σ.length = N
  /-- (A variable that isn't set yet is nobody's.) -/
  vars : ∀ (s x : Nat), p.S.vals[s]? = some (.var x) → x < p.n
  facts : ∀ f ∈ p.S.facts, f.in_ p.n
  terms : ∀ (s x : Nat), p.S.terms[s]? = some (.var x) → x < p.n

/-- Some instructions that set variables, one after the other. -/
inductive Puts {T F O : Type} (K : Kernel T F) (P : Program F O) : Nat → List T → Nat → List T → Prop where
  | none {pc σ} : Puts K P pc σ pc σ
  | more {pc σ i x a pc' σ'} (c : P.code pc = some i) (s : Sets K P σ i x a) (r : Puts K P (pc + 1) (σ.set x a) pc' σ') : Puts K P pc σ pc' σ'

theorem Puts.trans {T F O : Type} {K : Kernel T F} {P : Program F O} {a c e : Nat} {b d f : List T} (h : Puts K P a b c d) (h' : Puts K P c d e f) : Puts K P a b e f := by
  induction h with
  | none => exact h'
  | more c s _ ih => exact .more c s (ih h')

theorem Puts.gives {T F O : Type} {K : Kernel T F} {P : Program F O} {a c : Nat} {b d : List T} {t : T} (h : Puts K P a b c d) (h' : Gives K P c d t) : Gives K P a b t := by
  induction h with
  | none => exact h'
  | more c s _ ih => exact .next c s (ih h')

/-- From one place to another: more slots, more variables, and what there was is as it was. -/
structure Moves (T : Theory E) (P : Program Nat O) (terms : Nat → CTm) (fns : Nat → Fn) (named : List Nat) (N : Nat) (D : Den) (σ : List CTm) (p : Place) (D' : Den) (σ' : List CTm) (q : Place) :
    Prop where
  alike : Alike p.S.length D D'
  fine : Fine T D' named σ' N q
  slots : p.S.length ≤ q.S.length
  next : p.n ≤ q.n
  keep : ∀ x, x < p.n → σ'[x]? = σ[x]?
  puts : Puts (theKernel T terms fns) P p.pc σ q.pc σ'

variable {P : Program Nat O} {terms : Nat → CTm} {fns : Nat → Fn} {named : List Nat} {N : Nat}

theorem Moves.refl {D : Den} {σ : List CTm} {p : Place} (f : Fine T D named σ N p) : Moves T P terms fns named N D σ p D σ p :=
  ⟨fun _ _ => rfl, f, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, .none⟩

theorem Moves.trans {D D' D'' : Den} {σ σ' σ'' : List CTm} {p q r : Place} (h : Moves T P terms fns named N D σ p D' σ' q) (h' : Moves T P terms fns named N D' σ' q D'' σ'' r) :
    Moves T P terms fns named N D σ p D'' σ'' r :=
  ⟨h.alike.trans h'.alike h.slots, h'.fine, Nat.le_trans h.slots h'.slots, Nat.le_trans h.next h'.next,
    fun x hx => (h'.keep x (Nat.lt_of_lt_of_le hx h.next)).trans (h.keep x hx), h.puts.trans h'.puts⟩

/-- The variable has `t`. -/
def Has (T : Theory E) (σ : List CTm) (n x : Nat) (t : Tm) : Prop := x < n ∧ ∃ u, σ[x]? = some u ∧ T.Same u.1 t

theorem Has.moved {D D' : Den} {σ σ' : List CTm} {p q : Place} (m : Moves T P terms fns named N D σ p D' σ' q) {x : Nat} {t : Tm} (h : Has T σ p.n x t) : Has T σ' q.n x t := by
  obtain ⟨l, u, e, eq⟩ := h
  exact ⟨Nat.lt_of_lt_of_le l m.next, u, (m.keep x l).trans e, eq⟩

/-- What the code was for is so. -/
def Want.done (T : Theory E) (fns : Nat → Fn) (D : Den) (named : List Nat) (σ : List CTm) (q : Place) : Want → Prop
  | .var s x => Has T σ q.n x (D s).1
  | .vars ss xs => All (fun s x => Has T σ q.n x (D s).1) ss xs
  | .value at_ ctx x => Has T σ q.n x (D.all named at_ ctx)
  | .fn at_ ctx f xs => xs.length = (fns f).params ∧ ∃ ts, At σ xs ts ∧ T.Same (D.all named at_ ctx) ((fns f).term_ (ts.map (·.1))) ∧ ∀ t ∈ ts, T.ok t.1
  | .app at_ ctx y xs => ∃ g ts, σ[y]? = some g ∧ At σ xs ts ∧ T.Same (D.all named at_ ctx) (g.1.apps (ts.map (·.1)))

/-- What's meant is good. (Of slots that's known anyway: `Ok.good`.) -/
def Want.good (T : Theory E) (D : Den) (named : List Nat) : Want → Prop
  | .var .. | .vars .. => True
  | .value at_ ctx _ | .fn at_ ctx _ _ | .app at_ ctx _ _ => T.ok (D.all named at_ ctx)

/-- What it's for names only slots that are there. -/
def Want.in_ (n : Nat) : Want → Prop
  | .var s _ => s < n
  | .vars ss _ => ∀ s ∈ ss, s < n
  | .value at_ ctx _ | .fn at_ ctx _ _ | .app at_ ctx _ _ => There n at_ ctx

/-- What's known where only variables from `p.n` on have been set since. -/
theorem Fine.other {D : Den} {σ σ' : List CTm} {p : Place} (f : Fine T D named σ N p) (l : σ'.length = N) (k : ∀ x, x < p.n → σ'[x]? = σ[x]?) {pc n : Nat} (hn : p.n ≤ n) :
    Fine T D named σ' N { pc := pc, n := n, S := p.S } := by
  refine ⟨⟨f.ok.first, f.ok.there, fun s v h => ?_, f.ok.facts_in, fun g m => ?_, f.ok.size, f.ok.there', fun s v h => ?_, f.ok.good⟩, l, fun s x h => Nat.lt_of_lt_of_le (f.vars s x h) hn, fun g m => Fact.in_mono hn (f.facts g m),
    fun s x h => Nat.lt_of_lt_of_le (f.terms s x h) hn⟩
  · have K := f.ok.knows s v h
    cases v with
    | var x => simpa only [Knows, k x (f.vars s x h)] using K
    | term => exact K
    | made => exact K
  · have K := f.ok.facts g m
    have I := f.facts g m
    cases g with
    | con x c its => simpa only [IsSo, k x I] using K
    | field x i t y => simpa only [IsSo, k x I.1, k y I.2] using K
  · have K := f.ok.stands s v h
    cases v with
    | var x => simpa only [Stands, k x (f.terms s x h)] using K
    | term => exact K
    | made => exact K

/-- An instruction sets the next variable. -/
theorem Fine.next {D : Den} {σ : List CTm} {p : Place} (f : Fine T D named σ N p) {i : Ins Nat O} {a : CTm} (c : P.code p.pc = some i)
    (s : Sets (theKernel T terms fns) P σ i p.n a) (l : p.n < N) : Moves T P terms fns named N D σ p D (σ.set p.n a) p.next ∧ (σ.set p.n a)[p.n]? = some a := by
  have k : ∀ x, x < p.n → (σ.set p.n a)[x]? = σ[x]? := fun x hx => List.getElem?_set_ne (Nat.ne_of_gt hx)
  exact ⟨⟨fun _ _ => rfl, f.other (by rw [List.length_set]; exact f.len) k (Nat.le_succ _), Nat.le_refl _, Nat.le_succ _, k, .more c s .none⟩,
    by rw [List.getElem?_set_self (by rw [f.len]; exact l)]⟩

/-- Something is learnt of a slot. -/
theorem Moves.know {D D' : Den} {σ σ' : List CTm} {p q : Place} (m : Moves T P terms fns named N D σ p D' σ' q) {s : Nat} {v : Val} (hv : ∀ i, v.slots named i → i < q.S.length)
    (k : Knows T D' named σ' s v) (x : ∀ x, v = .var x → x < q.n) : Moves T P terms fns named N D σ p D' σ' (q.know s v) := by
  refine ⟨m.alike, ⟨m.fine.ok.learn hv k, m.fine.len, fun s' y h => ?_, m.fine.facts, m.fine.terms⟩, by rw [show (q.know s v).S = q.S.set s v from rfl, length_set]; exact m.slots, m.next, m.keep, m.puts⟩
  rcases get_set h with ⟨_, e⟩ | h
  · exact x y e.symm
  · exact m.fine.vars s' y h

/-- And of a variable. -/
theorem Moves.fact {D D' : Den} {σ σ' : List CTm} {p q : Place} (m : Moves T P terms fns named N D σ p D' σ' q) {f : Fact} (hf : ∀ i, f.slots i → i < q.S.length)
    (h : IsSo T D' σ' f) (x : f.in_ q.n) : Moves T P terms fns named N D σ p D' σ' (q.fact f) :=
  ⟨m.alike, ⟨m.fine.ok.fact hf h, m.fine.len, m.fine.vars, fun g mg => by rcases List.mem_cons.1 mg with rfl | mg; exact x; exact m.fine.facts g mg, m.fine.terms⟩, m.slots, m.next, m.keep, m.puts⟩

theorem has_at {σ : List CTm} {n : Nat} {ts : List Tm} : ∀ {xs : List Nat}, All (fun t x => Has T σ n x t) ts xs → ∃ us, At σ xs us ∧ All T.Same (us.map (·.1)) ts := by
  intro xs h
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons r _ ih =>
    obtain ⟨us, a, e⟩ := ih
    obtain ⟨_, u, hu, eq⟩ := r
    exact ⟨u :: us, by simp [At, hu, show _ = _ from a], .cons eq e⟩

theorem all_map {α β γ : Type} {R : β → γ → Prop} {f : α → β} : ∀ {as : List α} {cs : List γ}, All (fun a c => R (f a) c) as cs → All R (as.map f) cs := by
  intro as cs h
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons r ih

/-- The variables of some slots, as arguments. -/
theorem vars_at {D : Den} {σ : List CTm} {n : Nat} {ss xs : List Nat} (h : All (fun s x => Has T σ n x (D s).1) ss xs) :
    xs.length = ss.length ∧ ∃ us, At σ xs us ∧ All T.Same (us.map (·.1)) (ss.map fun s => (D s).1) :=
  ⟨h.length.symm, has_at (all_map h)⟩

theorem const_args (D : Den) (c ls : Nat) (env ss : List Nat) : D.all named (.term (.const c ls) env) (ss.map .arg) = (Tm.const c ls).apps (ss.map fun s => (D s).1) := by
  have := frames_args D ss [] (D.look named (.term (.const c ls) env))
  simp only [List.append_nil, List.foldl_nil] at this
  exact this

theorem all_append (D : Den) (at_ : Look_) (ctx more : List Frame) : D.all named at_ (ctx ++ more) = more.foldl D.frame (D.all named at_ ctx) := by
  simp [Den.all]

theorem there_append {n : Nat} {at_ : Look_} {ctx more : List Frame} (h : There n at_ (ctx ++ more)) : There n at_ ctx ∧ ∀ f ∈ more, f.in_ n :=
  ⟨⟨h.1, fun f m => h.2 f (List.mem_append_left _ m)⟩, fun f m => h.2 f (List.mem_append_right _ m)⟩

theorem slots_of_args {n : Nat} {ss : List Nat} (h : ∀ f ∈ ss.map Frame.arg, f.in_ n) : ∀ s ∈ ss, s < n := fun s m => h _ (List.mem_map.2 ⟨s, m, rfl⟩)

theorem inner_in {env inner ss : List Nat} (h : All (fun i s => slotOf named env i = some s) inner ss) {n : Nat} (hn : named.length ≤ n) (he : ∀ s ∈ env, s < n) :
    ∀ s ∈ ss, s < n := by
  induction h with
  | nil => intro s m; simp at m
  | cons r _ ih =>
    intro s m
    rcases List.mem_cons.1 m with rfl | m
    · exact slotOf_lt r hn he
    · exact ih s m

end Rules
