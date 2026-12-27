/-!
# Terms that can't match are left out before they are matched (spec 027 FR80, spec 006 FR19)

`grind` instantiates a theorem with several patterns by trying the terms of the goal at each pattern in turn. A second pattern that has a variable of
the first one's fails at most of the terms with its head: the variable has a value, and the term's argument is in another class. Lean's `matchArgs?`
goes through the arguments, the last one first, notes a constraint for each that's a pattern of its own, and drops what it noted when it fails. slean
asks a term's classes first (`AskedArgs::refuse`), with questions that it makes once from the pattern and the variables' values (`asked_first`).

What has to hold: **a term that's refused wouldn't have matched, and nothing would be left of the attempt** (`refused`), so the terms that are left
give what all of them give (`same_choices`), in the same order, with the same state behind them.

## The model

A pattern's argument is one of `Arg`'s. A choice `Choice` has the variables' values, and constraints, which only grow. `eqv` says whether two terms are
in one class. `isDefEq` answers from a state `S` (`Meta`'s: names taken, caches) and leaves another one; so may whatever else happens at an offset
pattern or at a generalized one (`other`). `matchArgs` goes through the arguments as Lean's does, `asked` and `refuse` are slean's.

slean asks with the variables' values in the choice that it's given, Lean matches with that choice after `assignGenInfo?`: a generalized pattern
(`Grind.genPattern h x pat`) gives `x` and `h` values, or says that the whole class doesn't match. That choice knows all that the first one knows
(`Choice.below_withGen`), so what's refused with the first one's values doesn't match with the other one's either.

## What's taken for granted

- The classes don't change while the terms at one pattern are tried: `eqv` is the same function throughout. `isDefEq` doesn't know of the goal, and
  what a match finds is put on a stack that's looked at after the walk.
- That a term has too few arguments for the pattern is asked before anything else, by both (`matchArgsPrefix?`'s `guard`): it isn't in the model.
- With E-matching's diagnostics on, a choice notes where a term comes from (`saveSource`): that's in the choice, which is dropped.
- A generalized pattern's `h` and `x` are variables of its theorem, as `grind` makes it. For one made by hand with others Lean's `assignGenInfo?` reports
  unreachable code for each term, and slean for those that aren't refused; none matches.

| here | in the code | as read |
|---|---|---|
| `asked` | `ports/slean-lean/src/grind/e_match.rs` `asked_first` | `8185b624` |
| `refuse` | `ports/slean-lean/src/grind/egraph_store.rs` `AskedArgs::refuse` | `dd2594e7` |
| `matchArg` | `ports/slean-lean/src/grind/e_match.rs` `match_arg_q` | `85a61905` |
| `assign`, for a variable | `ports/slean-lean/src/grind/e_match.rs` `assign_q` | `64e6be7e` |
| `ground`, for a ground pattern | `ports/slean-lean/src/grind/e_match.rs` `match_ground_pattern` | `813404fc` |
| `matchArgs` | `ports/slean-lean/src/grind/e_match.rs` `match_args_q` | `e34cb752` |
| `Choice.withGen` | `ports/slean-lean/src/grind/e_match.rs` `assign_gen_info_q` | `60b0fd24` |
| `Choice.withGen`, `x` and `h` | `ports/slean-lean/src/grind/e_match.rs` `gen_pattern_info_assign_q` | `d1ae6c4a` |
| `Choice.withGen`, `h` | `ports/slean-lean/src/grind/e_match.rs` `assign_delayed_eq_proof_q` | `468ed46b` |
| `choices` | `ports/slean-lean/src/grind/e_match.rs` `process_continue` | `650361ba` |
| `choices`, for a term's class | `ports/slean-lean/src/grind/e_match.rs` `process_match` | `1a63424e` |
-/

namespace CandidatesRefused

/-- An argument of a pattern. -/
inductive Arg (T : Type) where
  /-- Any term will do. -/
  | dontCare
  /-- A variable of the theorem's. -/
  | var (i : Nat)
  /-- A term without variables; `lvl`: with universe metavariables, so that `isDefEq` alone is asked. -/
  | ground (t : T) (lvl : Bool)
  /-- A pattern of its own: a constraint, for later. -/
  | app (n : Nat)
  /-- An offset pattern or a generalized one. -/
  | other (n : Nat)

/-- What's known of the variables, and what's to be looked at later. -/
structure Choice (T : Type) where
  val : Nat → Option T
  later : List (Nat × T)

section
variable {T S : Type} (eqv : T → T → Bool) (isDefEq : T → T → S → Bool × S) (other : Nat → Choice T → T → S → Option (Choice T) × S)

/-- `assign?` -/
def assign (c : Choice T) (i : Nat) (e : T) : Option (Choice T) :=
  match c.val i with
  | none => some { c with val := fun j => if j = i then some e else c.val j }
  | some v => if eqv v e then some c else none

/-- `matchGroundPattern` -/
def ground (t : T) (lvl : Bool) (e : T) (s : S) : Bool × S :=
  if !lvl && eqv t e then (true, s) else isDefEq t e s

/-- `matchArg?` -/
def matchArg (c : Choice T) (p : Arg T) (e : T) (s : S) : Option (Choice T) × S :=
  match p with
  | .dontCare => (some c, s)
  | .var i => (assign eqv c i e, s)
  | .ground t lvl =>
    let (r, s) := ground eqv isDefEq t lvl e s
    (if r then some c else none, s)
  | .app n => (some { c with later := (n, e) :: c.later }, s)
  | .other n => other n c e s

/-- `matchArgs?`: the arguments of the pattern and of the term, the last ones first. -/
def matchArgs (c : Choice T) : List (Arg T) → List T → S → Option (Choice T) × S
  | p :: ps, e :: es, s =>
    match matchArg eqv isDefEq other c p e s with
    | (some c, s) => matchArgs c ps es s
    | (none, s) => (none, s)
  | _, _, s => (some c, s)

/-- A question: nothing; the class of a variable's value; that of a ground term. -/
inductive Asked (T : Type) where
  | nothing
  | classOf (v : T)
  | classOfOrMore (t : T)

/-- `asked_first`: from the pattern and the values at the start. -/
def asked (c : Choice T) : List (Arg T) → List (Asked T)
  | [] => []
  | .dontCare :: ps | .app _ :: ps => .nothing :: asked c ps
  | .var i :: ps => (match c.val i with | none => .nothing | some v => .classOf v) :: asked c ps
  | .ground t false :: ps => .classOfOrMore t :: asked c ps
  | .ground _ true :: _ | .other _ :: _ => []

/-- `AskedArgs::refuse` -/
def refuse : List (Asked T) → List T → Bool
  | .nothing :: qs, _ :: es => refuse qs es
  | .classOf v :: qs, e :: es => if eqv v e then refuse qs es else true
  | .classOfOrMore t :: qs, e :: es => if eqv t e then refuse qs es else false
  | _, _ => false

/-- What `c` knows, `c'` knows. -/
def Choice.Below (c c' : Choice T) : Prop := ∀ i v, c.val i = some v → c'.val i = some v

/-- A term that's refused doesn't match, and the state stays what it was. -/
theorem refused (c c' : Choice T) (below : c.Below c') (ps : List (Arg T)) (es : List T) (s : S)
    (no : refuse eqv (asked c ps) es = true) : matchArgs eqv isDefEq other c' ps es s = (none, s) := by
  induction ps generalizing c' es s with
  | nil => simp [asked, refuse] at no
  | cons p ps ih =>
    cases es with
    | nil =>
      cases p with
      | ground t lvl => cases lvl <;> simp [asked, refuse] at no
      | _ => simp [asked, refuse] at no
    | cons e es =>
      cases p with
      | dontCare => simpa [matchArgs, matchArg] using ih c' below es s (by simpa [asked, refuse] using no)
      | app n =>
        simpa [matchArgs, matchArg] using
          ih { c' with later := (n, e) :: c'.later } (fun i v h => below i v h) es s (by simpa [asked, refuse] using no)
      | other n => simp [asked, refuse] at no
      | ground t lvl =>
        cases lvl with
        | true => simp [asked, refuse] at no
        | false =>
          simp only [asked, refuse] at no
          split at no
          · next same => simpa [matchArgs, matchArg, ground, same] using ih c' below es s no
          · cases no
      | var i =>
        cases h : c.val i with
        | none =>
          simp only [asked, h, refuse] at no
          cases h' : c'.val i with
          | none =>
            simp only [matchArgs, matchArg, assign, h']
            refine ih _ (fun j v hj => ?_) es s no
            by_cases ji : j = i
            · subst ji; rw [h] at hj; cases hj
            · simpa [ji] using below j v hj
          | some v =>
            by_cases same : eqv v e
            · simpa [matchArgs, matchArg, assign, h', same] using ih c' below es s no
            · simp [matchArgs, matchArg, assign, h', same]
        | some v =>
          simp only [asked, h, refuse] at no
          have h' := below i v h
          by_cases same : eqv v e
          · simp only [same, ite_true] at no
            simpa [matchArgs, matchArg, assign, h', same] using ih c' below es s no
          · simp [matchArgs, matchArg, assign, h', same]

/-- `assignGenInfo?`: with a generalized pattern, `x` gets the term `e` whose class is walked, and `h`, if it has no value yet, `delayed`. -/
def Choice.withGen (c : Choice T) (gen : Option (Nat × Nat)) (delayed e : T) : Option (Choice T) :=
  match gen with
  | none => some c
  | some (h, x) => (assign eqv c x e).map fun c =>
    match c.val h with
    | none => { c with val := fun j => if j = h then some delayed else c.val j }
    | some _ => c

theorem assign_below {c c' : Choice T} {i : Nat} {e : T} (h : assign eqv c i e = some c') : c.Below c' := by
  intro j v hj
  unfold assign at h
  split at h
  · next free =>
    cases h
    by_cases ji : j = i
    · subst ji; rw [free] at hj; cases hj
    · simpa [ji] using hj
  · split at h
    · cases h; exact hj
    · cases h

/-- What the choice knows, the one after `assignGenInfo?` knows. -/
theorem Choice.below_withGen {c c' : Choice T} {gen : Option (Nat × Nat)} {delayed e : T} (h : c.withGen eqv gen delayed e = some c') : c.Below c' := by
  unfold Choice.withGen at h
  split at h
  · cases h; exact fun _ _ h => h
  · next i x =>
    cases a : assign eqv c x e with
    | none => simp [a] at h
    | some c₁ =>
      simp only [a, Option.map_some, Option.some.injEq] at h
      intro j v hj
      have hj := assign_below eqv a j v hj
      split at h
      · next free =>
        subst h
        by_cases ji : j = i
        · subst ji; rw [free] at hj; cases hj
        · simpa [ji] using hj
      · subst h; exact hj

/-- The terms tried one after the other with `c`, and what each that matches gives. `none`: `assignGenInfo?` says that none does. -/
def choices (c : Option (Choice T)) (ps : List (Arg T)) : List (List T) → S → List (Choice T) × S
  | [], s => ([], s)
  | e :: es, s =>
    let (r, s) := match c with | none => (none, s) | some c => matchArgs eqv isDefEq other c ps e s
    let (rs, s) := choices c ps es s
    (r.toList ++ rs, s)

/-- Without the terms that are refused: the same choices, in the same order, and the same state. slean asks with `c`, Lean matches with `c'`. -/
theorem same_choices_of_below (c : Choice T) (c' : Option (Choice T)) (below : ∀ d, c' = some d → c.Below d) (ps : List (Arg T)) (es : List (List T))
    (s : S) : choices eqv isDefEq other c' ps (es.filter fun e => !refuse eqv (asked c ps) e) s = choices eqv isDefEq other c' ps es s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    by_cases no : refuse eqv (asked c ps) e
    · cases c' with
      | none => simp [no, ih, choices]
      | some d => simp [no, ih, choices, refused eqv isDefEq other c d (below d rfl) ps e s no]
    · simp [no, ih, choices]

/-- `processContinue`: the terms of the whole goal with the pattern's head. -/
theorem same_choices (c : Choice T) (ps : List (Arg T)) (es : List (List T)) (s : S) :
    choices eqv isDefEq other (some c) ps (es.filter fun e => !refuse eqv (asked c ps) e) s = choices eqv isDefEq other (some c) ps es s :=
  same_choices_of_below eqv isDefEq other c _ (by rintro d ⟨⟩; exact fun _ _ h => h) ps es s

/-- `processMatch`: the terms of the class of `e`, where the pattern can be a generalized one. -/
theorem same_choices_of_class (c : Choice T) (gen : Option (Nat × Nat)) (delayed e : T) (ps : List (Arg T)) (es : List (List T)) (s : S) :
    choices eqv isDefEq other (c.withGen eqv gen delayed e) ps (es.filter fun e => !refuse eqv (asked c ps) e) s =
      choices eqv isDefEq other (c.withGen eqv gen delayed e) ps es s :=
  same_choices_of_below eqv isDefEq other c _ (fun _ h => Choice.below_withGen eqv h) ps es s
end

/-! ## Controls: what goes wrong without each of the conditions -/

/-- Two terms are in one class if they are the same. `isDefEq` counts how often it's asked. -/
def eqN (a b : Nat) : Bool := a == b
def ask (a b : Nat) (s : Nat) : Bool × Nat := (a % 10 == b % 10, s + 1)
def no (_ : Nat) (c : Choice Nat) (_ : Nat) (s : Nat) : Option (Choice Nat) × Nat := (some c, s + 1)
def known : Choice Nat := { val := fun i => if i = 0 then some 7 else none, later := [] }

/-- `refuse` that also refuses at a ground pattern in another class: a term that matches by `isDefEq` is lost. -/
def tooMuch : List (Asked Nat) → List Nat → Bool
  | .nothing :: qs, _ :: es => tooMuch qs es
  | .classOf v :: qs, e :: es | .classOfOrMore v :: qs, e :: es => if eqN v e then tooMuch qs es else true
  | _, _ => false

example : tooMuch (asked known [.ground 3 false]) [13] = true ∧ (matchArgs eqN ask no known [.ground 3 false] [13] 0).1.isSome := by decide

/-- One that looks at the arguments behind such a pattern: the answer is right, but `isDefEq` was asked in between, and that's left out. -/
def tooFar : List (Asked Nat) → List Nat → Bool
  | .nothing :: qs, _ :: es => tooFar qs es
  | .classOf v :: qs, e :: es => if eqN v e then tooFar qs es else true
  | .classOfOrMore _ :: qs, _ :: es => tooFar qs es
  | _, _ => false

example : tooFar (asked known [.ground 3 false, .var 0]) [13, 8] = true ∧
    (matchArgs eqN ask no known [.ground 3 false, .var 0] [13, 8] 0) matches (none, 1) := by decide

/-- A pattern's argument that isn't asked for before those behind it (`asked` stops there): an offset pattern can leave something, too. -/
example : (matchArgs eqN ask no known [.other 0, .var 0] [5, 8] 0) matches (none, 1) := by decide

end CandidatesRefused

#print axioms CandidatesRefused.refused
#print axioms CandidatesRefused.same_choices
#print axioms CandidatesRefused.same_choices_of_class
