import KernelDecide.Choices
/-!
# The maker, once more

What `make.rs` does, step by step and with the same counters, against the code that's there. Where the maker writes an instruction, this says which one it would be and looks whether it's
the next one there. Each part gives what it did with the proof that it's by the rules (`Mk`, `Code`), so nothing else has to be known of it.

| here | in the code | as read |
|---|---|---|
| `wordFor` | `engines/slean-kernel/src/rules/make.rs` `Machine::at_once` | `8eb37c84` |
| the same, `.con0` | `engines/slean-kernel/src/rules/make.rs` `Machine::nothing_in_it` | `5d94112f` |
| `closed_` | `engines/slean-kernel/src/rules/make.rs` `Machine::closed` | `310b2c84` |
| `var_` | `engines/slean-kernel/src/rules/make.rs` `Machine::var` | `6c746293` |
| `varNow` | `engines/slean-kernel/src/rules/make.rs` `Machine::var_now` | `8e59ee0a` |
| `later_` | `engines/slean-kernel/src/rules/make.rs` `Machine::later` | `6b50a9cb` |
| `lift_` | `engines/slean-kernel/src/rules/make.rs` `Machine::lift` | `886d0444` |
-/
namespace Rules

/-- An instruction in words, for a message. -/
def Ins.says {O : Type} : Ins Nat O → String
  | .word x _ => s!"{x} := a word"
  | .closed x k => s!"{x} := the closed term {k}"
  | .con x c xs => s!"{x} := constructor {c} {xs}"
  | .closure x f xs => s!"{x} := closure {f} {xs}"
  | .later x f xs => s!"{x} := later {f} {xs}"
  | .call x f xs => s!"{x} := call {f} {xs}"
  | .apply x y xs => s!"{x} := {y} of {xs}"
  | .op x _ y z => s!"{x} := an operation of {y} {z}"
  | .proj x y s i => s!"{x} := {y}.{s}.{i}"
  | .case x _ b => s!"a choice by {x}, fields from {b}"
  | .nat x z b => s!"a choice by the number {x}, {z} {b}"
  | .twin x y other => s!"twin {x} {y}, else {other}"
  | .ret x => s!"return {x}"
  | .goes f xs => s!"goes to {f} {xs}"
  | .gives y xs => s!"goes to {y} of {xs}"
  | .leave => "leave"
variable {O : Type}

/-- Where the checker is: the next place in the code, the next variable, what it knows, and how much may still be looked at and put into the function. `left`: the kernel has to answer
whatever comes here (`Under::left`), and all that was written since the way began is cut off again. -/
structure Now where
  pc : Nat
  n : Nat
  S : Knows_
  parts : Nat
  unfolds : Nat
  choices : Nat
  left : Bool := false
  deriving Repr, Inhabited

/-- What's the same for all of a function. -/
structure Fun_ (O : Type) where
  B : Book O
  named : List Nat
  N : Nat
  /-- The closed term that the function is (`Under::whole`). -/
  whole : Option Nat
  /-- What's written here was cut off: it's only counted. -/
  quiet : Bool := false

variable {F : Fun_ O}

def Now.place (c : Now) (t : Table) : Place := { pc := c.pc, n := c.n, S := c.S.up t }

abbrev Fun_.Mk (F : Fun_ O) (w : Want) (c d : Now) : Prop := Rules.Mk F.B.E F.B.P F.B.terms F.B.fns F.named F.N w (c.place F.B.t) (d.place F.B.t)

/-- Whether what's written is still there in the end. -/
def Fun_.Stays (F : Fun_ O) (d : Now) : Prop := F.quiet = false ∧ d.left = false

/-- What a part of the maker's gives: a variable, and where it is then; that's right if it stays. -/
structure Out (F : Fun_ O) (w : Nat → Want) (c : Now) where
  x : Nat
  d : Now
  mono : c.left = true → d.left = true
  ok : F.Stays d → F.Mk (w x) c d

abbrev Res (F : Fun_ O) (w : Nat → Want) (c : Now) := Err (Out F w c)

/-- The same said of an equal purpose. -/
def Out.to {F : Fun_ O} {w w' : Nat → Want} {c : Now} (o : Out F w c) (h : ∀ x, w x = w' x) : Out F w' c := ⟨o.x, o.d, o.mono, fun st => h o.x ▸ o.ok st⟩

/-- The same for some variables. -/
structure Outs (F : Fun_ O) (ss : List Nat) (c : Now) where
  xs : List Nat
  d : Now
  mono : c.left = true → d.left = true
  ok : F.Stays d → F.Mk (.vars ss xs) c d

theorem Fun_.Stays.before {c d : Now} (h : F.Stays d) (m : c.left = true → d.left = true) : F.Stays c := by
  refine ⟨h.1, ?_⟩
  cases hc : c.left with
  | false => rfl
  | true => have := m hc; rw [h.2] at this; cases this

/-- The kernel has to answer whatever comes here (`leave`). -/
def leaves (F : Fun_ O) (w : Nat → Want) (c : Now) : Out F w c := ⟨0, { c with left := true }, fun _ => rfl, fun h => by cases h.2⟩

/-- After an instruction that sets a variable. -/
def Now.done (c : Now) : Now := { c with pc := c.pc + 1, n := c.n + 1 }
def Now.fact (c : Now) (f : Fact) : Now := { c with S := c.S.add f }
/-- (A slot is only learnt of where the code stays.) -/
def Now.know (c : Now) (s : Nat) (k : Know) : Now := if c.left then c else { c with S := c.S.set s k }

theorem know_left (c : Now) (s : Nat) (k : Know) : (c.know s k).left = c.left := by unfold Now.know; split <;> rfl

theorem place_know (t : Table) {c : Now} (h : c.left = false) (s : Nat) (k : Know) : (c.know s k).place t = (c.place t).know s (k.up t) := by
  simp only [Now.place, Now.know, h, Bool.false_eq_true, ite_false, up_set]; rfl

/-- The maker writes `i` here. -/
def Fun_.puts [DecidableEq O] (F : Fun_ O) (c : Now) (i : Ins Nat O) : Err (PLift (F.Stays c → F.B.P.code c.pc = some i ∧ c.n < F.N)) :=
  if h : F.quiet = true ∨ c.left = true then .ok ⟨fun s => by rcases h with h | h; rw [s.1] at h; cases h; rw [s.2] at h; cases h⟩
  else if h : F.B.P.code c.pc = some i ∧ c.n < F.N then .ok ⟨fun _ => h⟩
  else .error s!"at {c.pc} there's something else than what the maker writes, {i.says}"

/-! ## Walks before the code -/

theorem Mk.walk {E : World O} {P : Program Nat O} {terms : Nat → CTm} {fns : Nat → Fn} {named : List Nat} {N : Nat} {a a' : Look_} {ctx ctx' : List Frame} {S S' : Slots}
    (w : Walk E named a ctx S a' ctx' S') {x : Nat} {q : Place} {pc n : Nat} (m : Mk E P terms fns named N (.value a' ctx' x) { pc := pc, n := n, S := S' } q) :
    Mk E P terms fns named N (.value a ctx x) { pc := pc, n := n, S := S } q := by
  induction w with
  | none => exact m
  | more _ h ih => exact ih (.step h m)

theorem Mk.walkFn {E : World O} {P : Program Nat O} {terms : Nat → CTm} {fns : Nat → Fn} {named : List Nat} {N : Nat} {a a' : Look_} {ctx ctx' : List Frame} {S S' : Slots}
    (w : Walk E named a ctx S a' ctx' S') {f : Nat} {xs : List Nat} {q : Place} {pc n : Nat} (m : Mk E P terms fns named N (.fn a' ctx' f xs) { pc := pc, n := n, S := S' } q) :
    Mk E P terms fns named N (.fn a ctx f xs) { pc := pc, n := n, S := S } q := by
  induction w with
  | none => exact m
  | more _ h ih => exact ih (.stepFn h m)

theorem Mk.walkApp {E : World O} {P : Program Nat O} {terms : Nat → CTm} {fns : Nat → Fn} {named : List Nat} {N : Nat} {a a' : Look_} {ctx ctx' : List Frame} {S S' : Slots}
    (w : Walk E named a ctx S a' ctx' S') {y : Nat} {xs : List Nat} {q : Place} {pc n : Nat} (m : Mk E P terms fns named N (.app a' ctx' y xs) { pc := pc, n := n, S := S' } q) :
    Mk E P terms fns named N (.app a ctx y xs) { pc := pc, n := n, S := S } q := by
  induction w with
  | none => exact m
  | more _ h ih => exact ih (.stepApp h m)

/-- The same for a whole way. -/
theorem Code.walk {E : World O} {P : Program Nat O} {terms : Nat → CTm} {fns : Nat → Fn} {named : List Nat} {N : Nat} {a a' : Look_} {ctx ctx' : List Frame} {S S' : Slots}
    (w : Walk E named a ctx S a' ctx' S') {pc n : Nat} (m : Code E P terms fns named N a' ctx' { pc := pc, n := n, S := S' }) :
    Code E P terms fns named N a ctx { pc := pc, n := n, S := S } := by
  induction w with
  | none => exact m
  | more _ h ih => exact ih (.step h m)

/-! ## Words and closed terms -/

/-- Metadata around a term taken off. -/
theorem bare_walk (t : Table) (E : World O) (named : List Nat) (S : Slots) (ctx : List Frame) : ∀ (n e : Nat) (env : List Nat),
    Walk E named (.term (t.tm e) env) ctx S (.term (t.tm (t.bare n e)) env) ctx S
  | 0, _, _ => .none
  | n + 1, e, env => by
    simp only [Table.bare]
    split
    · rename_i h; rw [view_tm h]
      exact (Walk.more .none .data).trans (bare_walk t E named S ctx n _ env)
    · exact .none

/-- Whether the word stands for the closed term `e`. -/
def wordFor (B : Book O) (e : Nat) : Word → Bool
  | .idle k => B.termOf k = e
  | .con0 k c => B.termOf k = e && match B.t.view e with
    | .const c' ls => c' = c && !B.isNumbers c ls && match B.E.ctor c with
      | some (_, 0, 0) => true
      | _ => false
    | _ => false
  | .num n => match B.t.view e with
    | .num m => m = n
    | .const c ls => n = 0 && B.E.zero = some c && ls = B.E.noLevels
    | _ => false
  | .hole => true
  | .ref _ => false

theorem wordFor_ok {B : Book O} {e : Nat} {w : Word} (h : wordFor B e w = true) : WordFor B.E B.terms (B.t.tm e) w := by
  cases w with
  | idle k => have h : B.termOf k = e := of_decide_eq_true h; show (B.terms k).1 = _; rw [B.termOf_ok, h]
  | con0 k c =>
    simp only [wordFor, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h⟩ := h
    split at h
    · rename_i c' ls hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, ns⟩, h⟩ := h
      split at h
      · rename_i t hc; exact ⟨by rw [B.termOf_ok, h1], ls, t, view_tm hv, hc, B.numbers_ok ns⟩
      · cases h
    · cases h
  | num n =>
    simp only [wordFor] at h
    split at h
    · rename_i m hv; have := of_decide_eq_true h; subst this; exact .inl (view_tm hv)
    · rename_i c ls hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h1⟩, rfl⟩ := h
      exact .inr ⟨rfl, c, h1, view_tm hv⟩
    · cases h
  | hole => trivial
  | ref a => cases h

variable [DecidableEq O]

/-- One instruction that sets a variable, by a rule `m`. -/
def Fun_.one (F : Fun_ O) {w : Nat → Want} (c : Now) (i : Ins Nat O) (m : F.B.P.code c.pc = some i → c.n < F.N → F.Mk (w c.n) c c.done) : Res F w c := do
  let ⟨h⟩ ← F.puts c i
  .ok ⟨c.n, c.done, id, fun s => m (h s).1 (h s).2⟩

/-- The code that puts the closed term `e` into a variable (`closed`): a word for one that nobody computes with, or its number. -/
def closed_ (F : Fun_ O) (e : Nat) (env : List Nat) (c : Now) : Res F (.value (.term (F.B.t.tm e) env) []) c :=
  if hq : F.quiet = true ∨ c.left = true then
    .ok ⟨c.n, c.done, id, fun s => by rcases hq with h | h; rw [s.1] at h; cases h; have := s.2; simp only [Now.done] at this; rw [h] at this; cases this⟩
  else
  let b := F.B.t.bare (e + 1) e
  if hc : F.B.t.isClosed b = true then
    match hi : F.B.P.code c.pc with
    | some (.word x w) =>
      if h : x = c.n ∧ c.n < F.N ∧ wordFor F.B b w = true then
        .ok ⟨c.n, c.done, id, fun _ => Mk.walk (bare_walk F.B.t F.B.E F.named _ [] (e + 1) e env)
          (.word (p := c.place F.B.t) (F.B.t.closed F.B.good hc) (wordFor_ok h.2.2) (show F.B.P.code c.pc = some (.word c.n w) by rw [← h.1]; exact hi) h.2.1)⟩
      else .error s!"another word at {c.pc}"
    | some (.closed x k) =>
      if h : x = c.n ∧ c.n < F.N ∧ F.B.termOf k = b then
        .ok ⟨c.n, c.done, id, fun _ => Mk.walk (bare_walk F.B.t F.B.E F.named _ [] (e + 1) e env)
          (.closed (p := c.place F.B.t) (F.B.t.closed F.B.good hc) (by rw [F.B.termOf_ok, h.2.2]) (show F.B.P.code c.pc = some (.closed c.n k) by rw [← h.1]; exact hi) h.2.1)⟩
      else .error s!"another closed term at {c.pc}"
    | _ => .error s!"no closed term at {c.pc}"
  else .error s!"the term {e} isn't closed"

/-- What a part of the maker's comes to, but for its last instruction if that's a call: it's written as one (`commit`), or as the function's end. -/
inductive Last (F : Fun_ O) (a : Look_) (ctx : List Frame) (c : Now) where
  | set (o : Out F (.value a ctx) c)
  | fn (f : Nat) (xs : List Nat) (d : Now) (mono : c.left = true → d.left = true) (ok : F.Stays d → F.Mk (.fn a ctx f xs) c d)
  | app (y : Nat) (xs : List Nat) (d : Now) (mono : c.left = true → d.left = true) (ok : F.Stays d → F.Mk (.app a ctx y xs) c d)

def Last.commit {a : Look_} {ctx : List Frame} {c : Now} : Last F a ctx c → Res F (.value a ctx) c
  | .set o => .ok o
  | .fn f xs d mono ok => do
    let ⟨h⟩ ← F.puts d (.call d.n f xs)
    .ok ⟨d.n, d.done, mono, fun st => .call (ok st) (h st).1 (h st).2⟩
  | .app y xs d mono ok => do
    let ⟨h⟩ ← F.puts d (.apply d.n y xs)
    .ok ⟨d.n, d.done, mono, fun st => .apply (ok st) (h st).1 (h st).2⟩

def Last.to {a : Look_} {ctx ctx' : List Frame} {c : Now} (l : Last F a ctx c) (h : ctx = ctx') : Last F a ctx' c := h ▸ l

/-- The same after some steps, which write nothing. -/
def Last.after {a a' : Look_} {ctx ctx' : List Frame} {c d : Now} (w : Walk F.B.E F.named a ctx (c.S.up F.B.t) a' ctx' (d.S.up F.B.t)) (here : d.pc = c.pc ∧ d.n = c.n ∧ d.left = c.left)
    (l : Last F a' ctx' d) : Last F a ctx c :=
  have e : d.place F.B.t = { pc := c.pc, n := c.n, S := d.S.up F.B.t } := by simp only [Now.place, here.1, here.2.1]
  match l with
  | .set o => .set ⟨o.x, o.d, fun h => o.mono (here.2.2 ▸ h), fun st => by have m := o.ok st; simp only [Fun_.Mk, e] at m; exact Mk.walk w m⟩
  | .fn f xs d' mono ok => .fn f xs d' (fun h => mono (here.2.2 ▸ h)) fun st => by have m := ok st; simp only [Fun_.Mk, e] at m; exact Mk.walkFn w m
  | .app y xs d' mono ok => .app y xs d' (fun h => mono (here.2.2 ▸ h)) fun st => by have m := ok st; simp only [Fun_.Mk, e] at m; exact Mk.walkApp w m

/-- What the parts of the maker call one another by. -/
structure Makers (F : Fun_ O) where
  var : (s : Nat) → (c : Now) → Res F (.var s) c
  /-- `isLast`: this is what the function gives, so nobody looks at a slot behind it. (Its last call isn't written yet: it can be the function's own.) -/
  now : (isLast : Bool) → (e : Nat) → (env : List Nat) → (c : Now) → Err (Last F (.term (F.B.t.tm e) env) [] c)

/-- The variables of some slots, one after the other (`vars`). -/
def varsBy (M : Makers F) : (ss : List Nat) → (c : Now) → Err (Outs F ss c)
  | [], c => .ok ⟨[], c, id, fun _ => .nil⟩
  | s :: ss, c => do
    let o ← M.var s c
    let os ← varsBy M ss o.d
    .ok ⟨o.x :: os.xs, os.d, fun h => os.mono (o.mono h), fun h => .cons (o.ok (h.before os.mono)) (os.ok h)⟩

/-- The function of a term, and the variables that it's called with (`lift`). -/
structure Lifted (F : Fun_ O) (e lams : Nat) (env : List Nat) (c : Now) where
  f : Nat
  xs : List Nat
  d : Now
  mono : c.left = true → d.left = true
  ok : F.Stays d → ∃ inner ss, F.B.fns f = .term (F.B.t.tm e) inner lams ∧ (F.B.t.tm e).NamesOf inner 0 ∧ All (fun i s => slotOf F.named env i = some s) inner ss ∧ F.Mk (.vars ss xs) c d

def lift_ (M : Makers F) (e lams : Nat) (env : List Nat) (c : Now) : Err (Lifted F e lams env c) :=
  match F.B.termFun e lams with
  | none => .ok ⟨0, [], { c with left := true }, fun _ => rfl, fun h => by cases h.2⟩
  | some f => match hw : F.B.whose f with
    | some (.inr (e', inner, lams')) =>
      if h : e' = e ∧ lams' = lams ∧ F.B.t.names e inner = true then
        match hs : slotsAt F.named env inner with
        | none => .ok ⟨f, [], { c with left := true }, fun _ => rfl, fun h => by cases h.2⟩
        | some ss => do
          let os ← varsBy M ss c
          .ok ⟨f, os.xs, os.d, os.mono, fun s => ⟨inner, ss, by have := F.B.whose_ok hw; simp only at this; rw [this, h.1, h.2.1], Table.names_ok F.B.good h.2.2, slotsAt_ok hs, os.ok s⟩⟩
      else .error s!"the function {f} is another term's"
    | _ => .error s!"the function {f} is no term's"

/-- The variable of a slot where it's looked at now (`var_now`). -/
def varNow (M : Makers F) (s : Nat) (c : Now) : Res F (.var s) c := match h : c.S.vals[s]? with
  | some (.term e env) => do
    let o ← (← M.now false e env c).commit
    .ok ⟨o.x, o.d.know s (.var o.x), fun h => by rw [know_left]; exact o.mono h, fun st => by
      have st' : F.Stays o.d := ⟨st.1, by rw [← know_left o.d s (.var o.x)]; exact st.2⟩
      show Rules.Mk ..
      rw [place_know _ st'.2]
      exact .learn (up_get (t := F.B.t) h) (o.ok st')⟩
  | _ => M.var s c

/-- What makes an object and nothing else isn't put off. -/
def isAnObject (B : Book O) (e : Nat) : Bool :=
  let (h, as) := B.t.spine (e + 1) e []
  match B.t.view h with
  | .lam .. => as.isEmpty
  | .const n ls => (match B.arity n with | some k => as.length < k | none => false) || (match B.info n with | some { kind := .ctor .., .. } => !B.isNumbers n ls | _ => false)
  | _ => false

/-- A variable with what `e` is, for whoever looks at it (`later`). -/
def later_ (M : Makers F) (e : Nat) (env : List Nat) (c : Now) : Res F (.value (.term (F.B.t.tm e) env) []) c :=
  if c.left then .ok (leaves F _ c) else
  let b := F.B.t.bare (e + 1) e
  let w : ∀ {x d}, F.Mk (.value (.term (F.B.t.tm b) env) [] x) c d → F.Mk (.value (.term (F.B.t.tm e) env) [] x) c d := fun m => Mk.walk (bare_walk F.B.t F.B.E F.named _ [] (e + 1) e env) m
  match hv : F.B.t.view b with
  | .bvar i => match hs : slotOf F.named env i with
    | some s => do
      let o ← M.var s c
      .ok ⟨o.x, o.d, o.mono, fun st => w (by rw [view_tm hv]; exact .step (.var hs) (.slot (o.ok st)))⟩
    | none => .ok (leaves F _ c)
  | _ =>
    if F.B.t.isClosed b then do
      let o ← closed_ F b env c
      .ok ⟨o.x, o.d, o.mono, fun st => w (o.ok st)⟩
    else if (F.B.idle b).isSome then F.one c (.word c.n .hole) fun h l => Rules.Mk.hole (p := c.place F.B.t) h l
    else if isAnObject F.B b && c.parts > 0 then do
      let o ← (← M.now false b env c).commit
      .ok ⟨o.x, o.d, o.mono, fun st => w (o.ok st)⟩
    else do
      let l ← lift_ M b 0 env c
      let ⟨h⟩ ← F.puts l.d (.later l.d.n l.f l.xs)
      .ok ⟨l.d.n, l.d.done, l.mono, fun st => w (by obtain ⟨inner, ss, h1, h2, h3, m⟩ := l.ok st; exact .later h1 h2 h3 m (h st).1 (h st).2)⟩

/-- The variable that has the slot `s` (`var`). -/
def var_ (M : Makers F) (s : Nat) (c : Now) : Res F (.var s) c := match h : c.S.vals[s]? with
  | none => .error s!"no slot {s}"
  | some (.var x) => .ok ⟨x, c, id, fun _ => .known (up_get (t := F.B.t) h)⟩
  | some (.term e env) => do
    let o ← later_ M e env c
    if (F.B.idle e).isSome then .ok ⟨o.x, o.d, o.mono, fun st => .stays (up_get (t := F.B.t) h) (o.ok st)⟩
    else .ok ⟨o.x, o.d.know s (.var o.x), fun h => by rw [know_left]; exact o.mono h, fun st => by
      have st' : F.Stays o.d := ⟨st.1, by rw [← know_left o.d s (.var o.x)]; exact st.2⟩
      show Rules.Mk ..
      rw [place_know _ st'.2]
      exact .learn (up_get (t := F.B.t) h) (o.ok st')⟩
  | some (.made e env n its) =>
    if hc : F.B.t.isClosed e = true then do
      let o ← closed_ F e env c
      .ok ⟨o.x, (o.d.fact (.con o.x n its)).know s (.var o.x), fun h => by rw [know_left]; exact o.mono h, fun st => by
        have st' : F.Stays o.d := ⟨st.1, by have := st.2; rw [know_left] at this; exact this⟩
        show Rules.Mk ..
        rw [place_know _ (show (o.d.fact _).left = false from st'.2)]
        exact .made_closed (up_get (t := F.B.t) h) (F.B.t.closed F.B.good hc) (o.ok st')⟩
    else do
      let os ← varsBy M its c
      let ⟨i⟩ ← F.puts os.d (.con os.d.n n os.xs)
      .ok ⟨os.d.n, (os.d.done.fact (.con os.d.n n its)).know s (.var os.d.n), fun h => by rw [know_left]; exact os.mono h, fun st => by
        have st' : F.Stays os.d := ⟨st.1, by have := st.2; rw [know_left] at this; exact this⟩
        show Rules.Mk ..
        rw [place_know _ (show (os.d.done.fact _).left = false from st'.2)]
        exact .made (up_get (t := F.B.t) h) (os.ok st') (i st').1 (i st').2⟩

end Rules
