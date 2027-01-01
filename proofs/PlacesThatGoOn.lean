/-!
# A place in the file that a function only hands on (`engines/slean-ir/src/places.rs`, spec 043 FR35)

Some of Lean's functions give the byte at which a syntax stands, or its range. They tell of it (FR30): an edit above that makes the text longer or shorter makes it
another one, and nobody knows what the code that called does with it. But most of that code asks whether there's a place, takes the bytes out and hands them to another of
Lean's functions, which has the file's text and says itself what's asked of it (a line, or nothing yet, for a declaration's range). There the first one is told
to say nothing.

The analysis (`only_go_on`) finds the variables that hold the place or a part of it (`H` here), and refuses if one of them is used in any other way: it may be counted,
asked whether it's shared or, if it's an `Option`, which of the two it is, taken apart, given to a join point, and handed to such a function in the argument that
it takes a place in. Lean's compiler puts the result into the very cell of the `Option` that it got, so a variable whose cell got something else
isn't one of them from there on (`over`).

**`runs_alike`: two runs that differ in the place do the same and give the same, as long as the functions that it's handed to answer the same.** So the place itself decides
nothing, and whether these answers are others now is what these functions tell. (Which functions give and take, by their names, is the tables'
word, `GIVE` and `TAKE`; tests/incr-reads/places_handed_on.lean calls each.)

The controls: Lean's own function, as its compiler has it (`Controls.lean_s`), passes, and so does a program that asks for a line; one that gives a byte back
doesn't, and two runs of it differ.

| here | in the code | as read |
|---|---|---|
| `Instr.Goes`, `Body.Goes`, `Instr.over`| `engines/slean-ir/src/places.rs` `Goes::through` | `f1a8f2c8` |
| `held`| `engines/slean-ir/src/places.rs` `Goes::held` | `ef0797b5` |
| the same of all that an instruction uses| `engines/slean-ir/src/places.rs` `Goes::none_of` | `c2f2427e` |
| `H`: until no turn finds another variable| `engines/slean-ir/src/places.rs` `Goes::on` | `395d3dab` |
| the same: a variable holds one kind of place| `engines/slean-ir/src/places.rs` `Goes::hold` | `1f294988` |
| `joins`: the body of each join point| `engines/slean-ir/src/places.rs` `found` | `8375a83d` |
| `Place.field`| `engines/slean-ir/src/places.rs` `Place::field` | `c527b5d9` |
| `Place.isPerhaps`| `engines/slean-ir/src/places.rs` `Place::is_perhaps` | `3d457e8e` |
| `T`| `engines/slean-ir/src/places.rs` `Known::takes` | `e6b48592` |
| who gives and who takes is Lean's own, as slean has it: by the interpreter| `engines/slean-ir/src/interp.rs` `Interp::is_leans_own` | `745bcdfb` |
| the same: by just-in-time code| `engines/slean-ir/src/jit/mod.rs` `Jit::is_leans_own` | `5587acf2` |
| the one that gives the place takes the word that it only goes on, and says nothing| `engines/slean-rt-core/src/observe.rs` `reads` | `a911329c` |
| `World.Answers`: a line is told as one| `ports/slean-lean/src/env/raw_fields.rs` `lines_of` | `646a2b5e` |
| the same: a declaration's range says nothing yet| `ports/slean-lean/src/env/raw_fields.rs` `range_of` | `a93ecefb` |
| the same: both only of the command's own bytes, by its file's map| `ports/slean-lean/src/env/raw_fields.rs` `are_own` | `4bd86e53` |
-/

namespace PlacesThatGoOn

/-- What a variable holds of a place. -/
inductive Place where
  | byte
  | range
  | perhapsByte
  | perhapsRange
  deriving DecidableEq, Repr

def Place.field : Place → Nat → Option Place
  | .perhapsByte, 0 => some .byte
  | .perhapsRange, 0 => some .range
  | .range, 0 => some .byte
  | .range, 1 => some .byte
  | _, _ => none

def Place.isPerhaps : Place → Bool
  | .perhapsByte | .perhapsRange => true
  | _ => false

abbrev Var := Nat

inductive Val where
  | num (n : Nat)
  | obj (a : Nat)
  deriving DecidableEq, Repr

structure Cell where
  tag : Nat
  fields : Nat → Val
  shared : Bool

abbrev Heap := Nat → Option Cell

inductive Instr where
  /-- A count up or down. -/
  | count (x : Var)
  /-- `let x := isShared y` -/
  | shared (x y : Var)
  /-- `let x := proj[i] y` -/
  | proj (x : Var) (i : Nat) (y : Var)
  /-- `set x[0] := y` -/
  | set (x y : Var)
  /-- `setTag x := t`: the cell becomes another type's constructor. -/
  | tag (x : Var) (t : Nat)
  /-- `let x := f xs`, for one of the functions that take a place. -/
  | take (x : Var) (f : Nat) (xs : List Var)
  /-- Any other instruction, by the variables that it uses: a call, a constructor, a closure. -/
  | other (x : Var) (f : Nat) (xs : List Var)

inductive Body where
  | seq (i : Instr) (b : Body)
  | case (x : Var) (alts : Nat → Body)
  | jmp (j : Nat) (ys : List Var)
  | ret (x : Var)

structure Fn where
  params : Nat → List Var
  body : Nat → Body

/-! ## The analysis -/

/-- What `x` holds, where something else was put into the cells of `over`. -/
def held (H : Var → Option Place) (over : List Var) (x : Var) : Option Place := if x ∈ over then none else H x

/-- `through`, at one instruction: `T f n` is the kind of place that the function `f` takes in its argument `n`. -/
def Instr.Goes (T : Nat → Nat → Option Place) (H : Var → Option Place) (over : List Var) : Instr → Prop
  | .count _ => True
  | .shared x _ => x ∉ over
  | .proj x i y => x ∉ over ∧ ∀ k, held H over y = some k → ∃ k', k.field i = some k' ∧ H x = some k'
  | .set x y => held H over y = none ∧ ∀ k, held H over x = some k → k.isPerhaps = true
  | .tag x _ => ∀ k, held H over x = some k → k.isPerhaps = true
  | .take x f xs => x ∉ over ∧ ∀ n y, xs[n]? = some y → ∀ k, held H over y = some k → T f n = some k
  | .other x _ xs => x ∉ over ∧ ∀ y ∈ xs, held H over y = none

/-- The variables whose cells hold something else behind the instruction. -/
def Instr.over (over : List Var) : Instr → List Var
  | .set x _ => x :: over
  | _ => over

def Body.Goes (T : Nat → Nat → Option Place) (fn : Fn) (H : Var → Option Place) : List Var → Body → Prop
  | over, .seq i b => i.Goes T H over ∧ b.Goes T fn H (i.over over)
  | over, .case x alts => (∀ k, held H over x = some k → k.isPerhaps = true) ∧ ∀ t, (alts t).Goes T fn H over
  | over, .jmp j ys => ∀ p y, (p, y) ∈ (fn.params j).zip ys → ∀ k, held H over y = some k → H p = some k
  | over, .ret x => held H over x = none

/-! ## A run -/

/-- What isn't said here: what the functions do, by their arguments and the heap. -/
structure World where
  call : Nat → List Val → Heap → Val × Heap
  take : Nat → List Val → Heap → Val × Heap

structure State where
  env : Var → Val
  heap : Heap

def put (f : Nat → A) (a : Nat) (b : A) : Nat → A := fun x => if x = a then b else f x

def gives (env : Var → Val) (ps : List Var) (vs : List Val) : Var → Val :=
  (ps.zip vs).foldr (fun (p, v) env => put env p v) env

def step (wd : World) (s : State) : Instr → Option State
  | .count _ => some s
  | .shared x y =>
    match s.env y with
    | .num _ => none
    | .obj a => (s.heap a).map fun c => { s with env := put s.env x (.num c.shared.toNat) }
  | .proj x i y =>
    match s.env y with
    | .num _ => none
    | .obj a => (s.heap a).map fun c => { s with env := put s.env x (c.fields i) }
  | .set x y =>
    match s.env x with
    | .num _ => none
    | .obj a => (s.heap a).map fun c => { s with heap := put s.heap a (some { c with fields := put c.fields 0 (s.env y) }) }
  | .tag x t =>
    match s.env x with
    | .num _ => none
    | .obj a => (s.heap a).map fun c => { s with heap := put s.heap a (some { c with tag := t }) }
  | .take x f xs =>
    let (v, heap) := wd.take f (xs.map s.env) s.heap
    some ⟨put s.env x v, heap⟩
  | .other x f xs =>
    let (v, heap) := wd.call f (xs.map s.env) s.heap
    some ⟨put s.env x v, heap⟩

def tagOf (heap : Heap) : Val → Option Nat
  | .num n => some n
  | .obj a => (heap a).map (·.tag)

inductive Ends where
  | gives (v : Val) (heap : Heap)
  | stuck
  | runs

def run (wd : World) (fn : Fn) : Nat → State → Body → Ends
  | 0, _, _ => .runs
  | n + 1, s, .seq i b =>
    match step wd s i with
    | none => .stuck
    | some s => run wd fn n s b
  | n + 1, s, .case x alts =>
    match tagOf s.heap (s.env x) with
    | none => .stuck
    | some t => run wd fn n s (alts t)
  | n + 1, s, .jmp j ys => run wd fn n { s with env := gives s.env (fn.params j) (ys.map s.env) } (fn.body j)
  | _ + 1, s, .ret x => .gives (s.env x) s.heap

/-! ## Two runs -/

/-- Which cells are a place's, and of which kind. -/
abbrev Cells := Nat → Option Place

/-- No place, nor an object of one. -/
def Plain (P : Cells) : Val → Prop
  | .num _ => True
  | .obj a => P a = none

/-- Two values that are places of the kind `k`: other bytes, or the same cell, which has others. -/
def Both (P : Cells) (k : Place) (v v' : Val) : Prop :=
  match k with
  | .byte => ∃ n n', v = .num n ∧ v' = .num n'
  | k => ∃ a, v = .obj a ∧ v' = .obj a ∧ P a = some k

/-- What a variable has in the two runs, if it `holds` that: a place, or the same. (`none` is the same; so is an `Option` once something else is in its cell.) -/
def Near (P : Cells) (holds : Option Place) (v v' : Val) : Prop :=
  v = v' ∧ Plain P v ∨ ∃ k, holds = some k ∧ Both P k v v'

/-- The same cells but for the bytes of places, and none but a place's has one in it. -/
def Like (P : Cells) (h h' : Heap) : Prop :=
  ∀ a, match h a, h' a with
    | none, none => True
    | some c, some c' => c.tag = c'.tag ∧ c.shared = c'.shared ∧ ∀ i, Near P ((P a).bind (·.field i)) (c.fields i) (c'.fields i)
    | _, _ => False

/-- The other functions get no place, and none finds one. -/
def World.Blind (wd : World) : Prop :=
  ∀ {P h h'} f vs, (∀ v ∈ vs, Plain P v) → Like P h h' →
    (wd.call f vs h).1 = (wd.call f vs h').1 ∧ Plain P (wd.call f vs h).1 ∧ Like P (wd.call f vs h).2 (wd.call f vs h').2

/-- Those that take places answer the same in both runs. -/
def World.Answers (wd : World) (T : Nat → Nat → Option Place) : Prop :=
  ∀ {P h h'} f vs vs', vs.length = vs'.length → (∀ (n : Nat) v v', vs[n]? = some v → vs'[n]? = some v' → Near P (T f n) v v') → Like P h h' →
    (wd.take f vs h).1 = (wd.take f vs' h').1 ∧ Plain P (wd.take f vs h).1 ∧ Like P (wd.take f vs h).2 (wd.take f vs' h').2

structure Same (P : Cells) (H : Var → Option Place) (over : List Var) (s s' : State) : Prop where
  env : ∀ x, Near P (held H over x) (s.env x) (s'.env x)
  heap : Like P s.heap s'.heap

theorem Near.same {P : Cells} {v : Val} (h : Plain P v) (holds) : Near P holds v v := .inl ⟨rfl, h⟩

theorem Near.of_none {P : Cells} {v v' : Val} (h : Near P none v v') : v = v' ∧ Plain P v := by
  rcases h with h | ⟨k, hk, _⟩
  · exact h
  · cases hk

theorem Near.more {P : Cells} {holds : Option Place} {over : List Var} {H : Var → Option Place} {x v v'} (h : Near P (held H over x) v v')
    (hh : holds = held H over x ∨ holds = H x) : Near P holds v v' := by
  rcases h with h | ⟨k, hk, hb⟩
  · exact .inl h
  · refine .inr ⟨k, ?_, hb⟩
    rcases hh with rfl | rfl
    · exact hk
    · unfold held at hk
      split at hk
      · cases hk
      · exact hk

/-- An object of one run is the same one in the other. -/
theorem Near.object {P : Cells} {holds v v' a} (h : Near P holds v v') (hv : v = .obj a) (nb : ∀ k, holds = some k → k ≠ .byte) :
    v' = .obj a ∧ (P a = none ∨ P a = holds) := by
  subst hv
  rcases h with ⟨rfl, h⟩ | ⟨k, hk, hb⟩
  · exact ⟨rfl, .inl h⟩
  · cases k with
    | byte => exact absurd rfl (nb _ hk)
    | _ =>
      obtain ⟨b, h1, h2, h3⟩ := hb
      cases h1
      exact ⟨h2, .inr (by rw [h3, hk])⟩

theorem perhaps_not_byte {k : Place} (h : k.isPerhaps = true) : k ≠ .byte := by rintro rfl; cases h

theorem put_near {P : Cells} {H : Var → Option Place} {over : List Var} {e e' : Var → Val} {x : Var} {v v' : Val}
    (h : ∀ y, Near P (held H over y) (e y) (e' y)) (hx : Near P (held H over x) v v') :
    ∀ y, Near P (held H over y) (put e x v y) (put e' x v' y) := by
  intro y
  by_cases hy : y = x
  · simpa [put, hy] using hx
  · simpa [put, hy] using h y

/-- `none` of a kind that has fields is what it is; whatever is asked for its tag has the same in both runs. -/
theorem tags {P : Cells} {holds v v' h h'} (n : Near P holds v v') (nb : ∀ k, holds = some k → k.isPerhaps = true) (like : Like P h h') :
    tagOf h v = tagOf h' v' := by
  cases hv : v with
  | num m =>
    subst hv
    rcases n with ⟨rfl, _⟩ | ⟨k, hk, hb⟩
    · rfl
    · have := nb k hk
      cases k <;> simp_all [Both, Place.isPerhaps]
  | obj a =>
    have := (n.object hv fun k hk => perhaps_not_byte (nb k hk)).1
    subst this
    have it := like a
    simp only [tagOf]
    split at it <;> simp_all

/-- One instruction: both runs go on or neither does, and they're the same again behind it, with something else in a cell that got it. -/
theorem step_alike {wd : World} {T} (blind : wd.Blind) (answers : wd.Answers T) {P : Cells} {H : Var → Option Place} {over : List Var} {s s' : State}
    (same : Same P H over s s') {i : Instr} (goes : i.Goes T H over) :
    match step wd s i, step wd s' i with
    | none, none => True
    | some t, some t' => ∃ P', Same P' H (i.over over) t t'
    | _, _ => False := by
  cases i with
  | count x => exact ⟨P, same⟩
  | shared x y =>
    simp only [step]
    have hy := same.env y
    cases hv : s.env y with
    | num n =>
      rw [hv] at hy
      rcases hy with ⟨h, _⟩ | ⟨k, _, hb⟩
      · simp [← h]
      · cases k with
        | byte => obtain ⟨_, _, _, h⟩ := hb; simp [h]
        | _ => obtain ⟨_, h, _⟩ := hb; cases h
    | obj a =>
      rw [hv] at hy
      have : s'.env y = .obj a := by
        rcases hy with ⟨h, _⟩ | ⟨k, _, hb⟩
        · exact h.symm
        · cases k with
          | byte => obtain ⟨_, _, h, _⟩ := hb; cases h
          | _ => obtain ⟨b, h, h', _⟩ := hb; cases h; exact h'
      rw [this]
      have it := same.heap a
      simp only
      split at it
      · simp_all
      · rename_i c c' h h'
        simp only [h, h', Option.map_some]
        refine ⟨P, put_near same.env ?_, same.heap⟩
        rw [it.2.1]
        exact .inl ⟨rfl, trivial⟩
      · exact it.elim
  | proj x i y =>
    simp only [step]
    have hy := same.env y
    cases hv : s.env y with
    | num n =>
      rw [hv] at hy
      rcases hy with ⟨h, _⟩ | ⟨k, _, hb⟩
      · simp [← h]
      · cases k with
        | byte => obtain ⟨_, _, _, h⟩ := hb; simp [h]
        | _ => obtain ⟨_, h, _⟩ := hb; cases h
    | obj a =>
      have nb : ∀ k, held H over y = some k → k ≠ .byte := by
        rintro k hk rfl
        obtain ⟨k', h, _⟩ := goes.2 _ hk
        cases i <;> cases h
      obtain ⟨hv', hP⟩ := hy.object hv nb
      rw [hv']
      have it := same.heap a
      simp only
      split at it
      · simp_all
      · rename_i c c' h h'
        simp only [h, h', Option.map_some]
        refine ⟨P, put_near same.env ?_, same.heap⟩
        rcases it.2.2 i with hsame | ⟨k', hk', hb⟩
        · exact .inl hsame
        · refine .inr ⟨k', ?_, hb⟩
          cases hPa : P a with
          | none => rw [hPa] at hk'; cases hk'
          | some k =>
            rw [hPa] at hP hk'
            have hh : held H over y = some k := (hP.resolve_left nofun).symm
            obtain ⟨k'', h1, h2⟩ := goes.2 k hh
            have : k' = k'' := by
              have : k.field i = some k' := hk'
              rw [h1] at this; exact (Option.some.inj this).symm
            simp only [held, goes.1, ite_false, h2, this, Instr.over]
      · exact it.elim
  | set x y =>
    simp only [step]
    have hx := same.env x
    have nb : ∀ k, held H over x = some k → k.isPerhaps = true := goes.2
    obtain ⟨hyy, hyp⟩ := (goes.1 ▸ same.env y : Near P none _ _).of_none
    cases hv : s.env x with
    | num n =>
      rw [hv] at hx
      rcases hx with ⟨h, _⟩ | ⟨k, hk, hb⟩
      · simp [← h]
      · cases k with
        | byte => exact absurd rfl (perhaps_not_byte (nb _ hk))
        | _ => obtain ⟨_, h, _⟩ := hb; cases h
    | obj a =>
      obtain ⟨hv', hP⟩ := hx.object hv fun k hk => perhaps_not_byte (nb k hk)
      rw [hv']
      have it := same.heap a
      simp only
      split at it
      · simp_all
      · rename_i c c' h h'
        simp only [h, h', Option.map_some]
        -- (what's in the cell from now on is no place)
        have plain : ∀ {v}, Plain P v → Plain (put P a none) v := by
          intro v hv
          cases v with
          | num => trivial
          | obj b => by_cases hb : b = a <;> simp_all [Plain, put]
        have near : ∀ {holds v v'}, Near P holds v v' → Near (put P a none) holds v v' := by
          rintro holds v v' (⟨rfl, hp⟩ | ⟨k, hk, hb⟩)
          · exact .inl ⟨rfl, plain hp⟩
          · cases k with
            | byte => exact .inr ⟨_, hk, hb⟩
            | _ =>
              obtain ⟨b, rfl, rfl, hPb⟩ := hb
              by_cases hba : b = a
              · exact .inl ⟨rfl, by simp [Plain, put, hba]⟩
              · exact .inr ⟨_, hk, b, rfl, rfl, by simp [put, hba, hPb]⟩
        refine ⟨put P a none, fun z => ?_, fun b => ?_⟩
        · by_cases hz : z = x
          · subst hz
            exact .inl ⟨by rw [hv, hv'], by simp [hv, Plain, put]⟩
          · have := near (same.env z)
            simpa [Instr.over, held, hz] using this
        · by_cases hb : b = a
          · subst hb
            simp only [put, ite_true]
            refine ⟨it.1, it.2.1, fun j => ?_⟩
            by_cases hj : j = 0
            · subst hj
              simp only [ite_true, Option.bind_none]
              exact .inl ⟨hyy, plain hyp⟩
            · simp only [hj, ite_false, Option.bind_none]
              rcases it.2.2 j with ⟨h1, h2⟩ | ⟨k', hk', _⟩
              · exact .inl ⟨h1, plain h2⟩
              · -- an `Option` has the one field
                rcases hP with hP | hP
                · simp [hP] at hk'
                · cases hh : held H over x with
                  | none => rw [hP, hh] at hk'; cases hk'
                  | some k =>
                    rw [hP, hh] at hk'
                    have := nb k hh
                    cases k <;> cases j <;> simp_all [Place.field, Place.isPerhaps]
          · have it' := same.heap b
            simp only [put, hb, ite_false]
            split at it'
            · simp_all
            · exact ⟨it'.1, it'.2.1, fun j => near (it'.2.2 j)⟩
            · exact it'.elim
      · exact it.elim
  | tag x t =>
    simp only [step]
    have hx := same.env x
    cases hv : s.env x with
    | num n =>
      rw [hv] at hx
      rcases hx with ⟨h, _⟩ | ⟨k, hk, hb⟩
      · simp [← h]
      · cases k with
        | byte => exact absurd rfl (perhaps_not_byte (goes _ hk))
        | _ => obtain ⟨_, h, _⟩ := hb; cases h
    | obj a =>
      obtain ⟨hv', _⟩ := hx.object hv fun k hk => perhaps_not_byte (goes k hk)
      rw [hv']
      have it := same.heap a
      simp only
      split at it
      · simp_all
      · rename_i c c' h h'
        simp only [h, h', Option.map_some]
        refine ⟨P, same.env, fun b => ?_⟩
        by_cases hb : b = a
        · subst hb
          simp only [put, ite_true]
          exact ⟨trivial, it.2.1, it.2.2⟩
        · simp only [put, hb, ite_false]
          exact same.heap b
      · exact it.elim
  | take x f xs =>
    have args : ∀ n v v', (xs.map s.env)[n]? = some v → (xs.map s'.env)[n]? = some v' → Near P (T f n) v v' := by
      intro n v v' h h'
      simp only [List.getElem?_map, Option.map_eq_some_iff] at h h'
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨y', hy', rfl⟩ := h'
      rw [hy] at hy'; cases hy'
      rcases same.env y with h | ⟨k, hk, hb⟩
      · exact .inl h
      · exact .inr ⟨k, goes.2 n y hy k hk, hb⟩
    obtain ⟨h1, h2, h3⟩ := answers f _ _ (by simp) args same.heap
    exact ⟨P, put_near same.env (.inl ⟨h1, h2⟩), h3⟩
  | other x f xs =>
    have args : xs.map s.env = xs.map s'.env ∧ ∀ v ∈ xs.map s.env, Plain P v := by
      have each : ∀ y ∈ xs, s.env y = s'.env y ∧ Plain P (s.env y) := fun y hy => (goes.2 y hy ▸ same.env y : Near P none _ _).of_none
      refine ⟨List.map_congr_left fun y hy => (each y hy).1, fun v hv => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
      exact (each y hy).2
    obtain ⟨h1, h2, h3⟩ := blind f _ args.2 same.heap
    simp only [step, ← args.1]
    exact ⟨P, put_near same.env (.inl ⟨h1, h2⟩), h3⟩

theorem gives_near {P : Cells} {H : Var → Option Place} {over : List Var} {e e' : Var → Val} (h : ∀ x, Near P (held H over x) (e x) (e' x)) :
    ∀ {ps ys : List Var}, (∀ p y, (p, y) ∈ ps.zip ys → ∀ k, held H over y = some k → H p = some k) →
      ∀ x, Near P (H x) (gives e ps (ys.map e) x) (gives e' ps (ys.map e') x)
  | [], _, _, x => by simpa [gives] using (h x).more (.inr rfl)
  | _ :: _, [], _, x => by simpa [gives] using (h x).more (.inr rfl)
  | p :: ps, y :: ys, goes, x => by
    have rest := gives_near h (ps := ps) (ys := ys) (fun q z hq => goes q z (List.mem_cons_of_mem _ hq)) x
    simp only [gives, List.map_cons, List.zip_cons_cons, List.foldr_cons, put] at rest ⊢
    by_cases hp : x = p
    · subst hp
      simp only [ite_true]
      rcases h y with hs | ⟨k, hk, hb⟩
      · exact .inl hs
      · exact .inr ⟨k, goes x y (by simp) k hk, hb⟩
    · simpa [hp] using rest

/-- Both have the same result, with the same heap but for the bytes of places, or end the same way without one. -/
def Alike : Ends → Ends → Prop
  | .gives v h, .gives v' h' => v = v' ∧ ∃ P, Plain P v ∧ Like P h h'
  | .stuck, .stuck => True
  | .runs, .runs => True
  | _, _ => False

/-- **Where the analysis finds that a place only goes on, two runs from behind the call that gave it, with other bytes in it, do the same**, as long as those that take
it answer the same. -/
theorem runs_alike {wd : World} {T} (blind : wd.Blind) (answers : wd.Answers T) {fn : Fn} {H : Var → Option Place} (joins : ∀ j, (fn.body j).Goes T fn H []) :
    ∀ (n : Nat) {P : Cells} {over : List Var} {s s' : State} {b : Body}, Same P H over s s' → b.Goes T fn H over → Alike (run wd fn n s b) (run wd fn n s' b)
  | 0, _, _, _, _, _, _, _ => trivial
  | n + 1, P, over, s, s', .seq i b, same, goes => by
    have it := step_alike blind answers same goes.1
    simp only [run]
    cases h : step wd s i <;> cases h' : step wd s' i <;> simp only [h, h'] at it
    · trivial
    · obtain ⟨P', same'⟩ := it
      exact runs_alike blind answers joins n same' goes.2
  | n + 1, P, over, s, s', .case x alts, same, goes => by
    simp only [run, tags (same.env x) goes.1 same.heap]
    split
    · trivial
    · exact runs_alike blind answers joins n same (goes.2 _)
  | n + 1, P, over, s, s', .jmp j ys, same, goes =>
    runs_alike blind answers joins n ⟨fun x => by simpa [held] using gives_near same.env goes x, same.heap⟩ (joins j)
  | n + 1, P, over, s, s', .ret x, same, goes => by
    obtain ⟨h1, h2⟩ := (goes ▸ same.env x : Near P none _ _).of_none
    exact ⟨h1, P, h2, same.heap⟩

/-! ## Controls -/

namespace Controls

/-- `ofStringPositions`: a map, and two bytes. -/
def T : Nat → Nat → Option Place
  | 0, 1 => some .byte
  | 0, 2 => some .byte
  | _, _ => none

/-- `getDeclarationRange?` as Lean's compiler makes it for a program's monad, from behind `x_5 := getRange? x_1`. The join points are 1 and 2; the function 1 is
a constructor. -/
def lean_s : Body :=
  .case 5 fun
    | 1 => .seq (.proj 6 0 2) (.seq (.proj 7 0 5) (.seq (.shared 17 5) (.case 17 fun
        | 0 => .jmp 1 [5, 17]
        | _ => .seq (.count 7) (.seq (.count 5) (.seq (.other 20 2 []) (.jmp 1 [20, 17]))))))
    | _ => .seq (.count 5) (.seq (.other 18 1 []) (.seq (.other 19 1 [18]) (.ret 19)))

def fn : Fn where
  params | 1 => [8, 9] | 2 => [14] | _ => []
  body
    | 1 => .seq (.proj 10 1 6) (.seq (.proj 11 0 7) (.seq (.count 11) (.seq (.proj 12 1 7) (.seq (.count 12) (.seq (.count 7) (.seq (.take 13 0 [10, 11, 12])
        (.case 9 fun
          | 0 => .seq (.set 8 13) (.jmp 2 [8])
          | _ => .seq (.other 16 1 [13]) (.jmp 2 [16]))))))))
    | _ => .seq (.other 15 1 [14]) (.ret 15)

def H : Var → Option Place
  | 5 | 8 => some .perhapsRange
  | 7 => some .range
  | 11 | 12 => some .byte
  | _ => none

theorem lean_s_goes_on : lean_s.Goes T fn H [] ∧ ∀ j, (fn.body j).Goes T fn H [] := by
  refine ⟨⟨by simp [held, H, Place.isPerhaps], fun t => ?_⟩, fun j => ?_⟩
  · dsimp only
    split
    · simp only [Body.Goes, Instr.Goes, Instr.over, held, List.not_mem_nil, ite_false, H, not_false_eq_true, true_and]
      refine ⟨by simp, by simp [Place.field], by simp, fun t => ?_⟩
      split <;> simp [Body.Goes, Instr.Goes, Instr.over, held, H, fn] <;> rintro p y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) k hk <;>
        first
          | exact hk
          | cases hk
    · simp [Body.Goes, Instr.Goes, Instr.over, held, H]
  · dsimp only [fn]
    split
    · simp only [Body.Goes, Instr.Goes, Instr.over, held, List.not_mem_nil, ite_false, H, not_false_eq_true, true_and]
      refine ⟨by simp, by simp [Place.field], by simp [Place.field], ?_, by simp, fun t => ?_⟩
      · intro n y hy k hk
        match n with
        | 0 => cases hy; cases hk
        | 1 | 2 => cases hy; cases hk; rfl
        | n + 3 => cases hy
      · split
        · simp [Body.Goes, Instr.Goes, Instr.over, held, H, Place.isPerhaps]
        · simp [Body.Goes, Instr.Goes, Instr.over, held, H]
    · simp [Body.Goes, Instr.Goes, Instr.over, held, H]

/-- The same for a program that asks for a line (`toPosition`, here the function 0), and whose result, a text, goes into the `Option`'s cell as another type's constructor. -/
def a_line : Body :=
  .case 5 fun
    | 1 => .seq (.proj 11 0 5) (.seq (.shared 17 5) (.case 17 fun
        | 0 => .jmp 1 [5, 17]
        | _ => .seq (.count 11) (.seq (.count 5) (.seq (.other 20 2 []) (.jmp 1 [20, 17])))))
    | _ => .seq (.count 5) (.seq (.other 18 1 []) (.ret 18))

def line : Fn where
  params | 1 => [8, 9] | 2 => [14] | _ => []
  body
    | 1 => .seq (.other 10 3 [2]) (.seq (.take 13 0 [10, 11]) (.seq (.count 11) (.seq (.other 12 4 [13]) (.case 9 fun
        | 0 => .seq (.tag 8 0) (.seq (.set 8 12) (.jmp 2 [8]))
        | _ => .seq (.other 16 1 [12]) (.jmp 2 [16])))))
    | _ => .ret 14

def L : Var → Option Place
  | 5 | 8 => some .perhapsByte
  | 11 => some .byte
  | _ => none

theorem a_line_goes_on : a_line.Goes T line L [] ∧ ∀ j, (line.body j).Goes T line L [] := by
  refine ⟨⟨by simp [held, L, Place.isPerhaps], fun t => ?_⟩, fun j => ?_⟩
  · dsimp only
    split
    · simp only [Body.Goes, Instr.Goes, Instr.over, held, List.not_mem_nil, ite_false, L, not_false_eq_true, true_and]
      refine ⟨by simp [Place.field], by simp, fun t => ?_⟩
      split <;> simp [Body.Goes, Instr.Goes, Instr.over, held, L, line] <;> rintro p y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) k hk <;>
        first
          | exact hk
          | cases hk
    · simp [Body.Goes, Instr.Goes, Instr.over, held, L]
  · dsimp only [line]
    split
    · simp only [Body.Goes, Instr.Goes, Instr.over, held, List.not_mem_nil, ite_false, L, not_false_eq_true, true_and]
      refine ⟨by simp, ?_, by simp, by simp, fun t => ?_⟩
      · intro n y hy k hk
        match n with
        | 0 => cases hy; cases hk
        | 1 => cases hy; cases hk; rfl
        | n + 2 => cases hy
      · split
        · simp [Body.Goes, Instr.Goes, Instr.over, held, L, Place.isPerhaps]
        · simp [Body.Goes, Instr.Goes, Instr.over, held, L]
    · simp [Body.Goes, held, L]

/-- `let x := proj[0] y; let z := proj[0] x; ret z`: a byte given back. -/
def back : Body := .seq (.proj 1 0 0) (.seq (.proj 2 0 1) (.ret 2))

def heap (n : Nat) : Heap
  | 0 => some ⟨1, fun _ => .obj 1, false⟩
  | 1 => some ⟨0, fun _ => .num n, false⟩
  | _ => none

def wd : World := ⟨fun _ _ h => (.num 0, h), fun _ _ h => (.num 0, h)⟩

def number : Ends → Option Nat
  | .gives (.num n) _ => some n
  | _ => none

/-- Two runs of it differ, and no choice of variables passes. -/
theorem given_back :
    number (run wd fn 9 ⟨fun _ => .obj 0, heap 3⟩ back) ≠ number (run wd fn 9 ⟨fun _ => .obj 0, heap 4⟩ back) ∧
      ∀ H, H 0 = some .perhapsRange → ¬ back.Goes T fn H [] := by
  refine ⟨by decide, fun H h0 goes => ?_⟩
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, h3⟩ := goes
  simp only [held, Instr.over, List.not_mem_nil, ite_false] at h1 h2 h3
  obtain ⟨_, hk, h1⟩ := h1 _ h0
  cases hk
  obtain ⟨_, hk, h2⟩ := h2 _ h1
  rw [show H 2 = none from h3] at h2
  cases h2

end Controls

#print axioms runs_alike
#print axioms Controls.lean_s_goes_on
#print axioms Controls.a_line_goes_on
#print axioms Controls.given_back

end PlacesThatGoOn
