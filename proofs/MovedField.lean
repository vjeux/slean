/-!
# What only moves (spec 043 FR34)

Lean's core context has the count of heartbeats that a command began with. Whoever does something with that number runs again after each edit below,
for it's another one then. But a program that sets an option, or a namespace, makes a copy of the context, and reads each field of the old one for
that. So the field's watcher isn't told of such a read (`slean_ir::field_reads`: `moving`): the function counts who holds the value, gives it to
join points, and puts it into the same field of an object with the same header, no more.

A header says how many fields an object has, not of which structure it is: a `MetavarContext` has as many as the context, and so can a structure of a
user's have, with any number in that field. But whatever is a count was taken for one: slean's own code notes each number that it takes (`count_taken`),
before it can be in any object. So nobody is told of an object with that header that holds something else in the field, or a number that wasn't taken
(`State.counts`).

What has to hold: **what the function does, and what it leaves, doesn't depend on a count.** Here a function runs twice, on two heaps that
are the same but for the counts in the watched field of the objects with that header (`Like`): the second one has any other number there. `runs_alike`: as long
as nobody is told of a read in the first run, the second one does the same, step by step, and both end with heaps that are the same but for counts, and with
results that are the same. So whoever learns something of a count read the field himself later, in this function or in another one, and was told of it.
(Whether anybody would be told in the second run is nothing to it: that's the one which `lake build` leaves out.)

* `Moves` is what `moving` finds: a set of variables closed under what a jump gives, none of which is used otherwise.
* `told`: a read of the field into any other variable is told, if a count is in it.
* Controls: a value put into another field (`Controls.another_field`) or given back (`Controls.returned`) makes the two runs end otherwise,
  and neither variable moves. `Controls.another_structure`: of an object that holds no number there, nobody is told, nor of one that holds a number which
  wasn't taken. `Controls.not_noted`: were a count in an object that nobody took, two runs would end otherwise untold.

The byte that a command begins at goes by the same (spec 043 FR35: `cmdPos`, which a program's `withRef` copies with the rest of its command's context): every number but 0 is one there, taken or
not, so `State.counts` has all of these from the start. So does the set of the quotation contexts that are taken (`usedQuotCtxts` of a command's state): a number stands for each such tree here, for
whoever wasn't told has never looked into it. (Byte 0 is the file's first command's, which is elaborated again once it moves: so where the first run has a 0, the second one has it, too.)

Not here: that a function that's called does the same with the same arguments and heaps, and takes a count before it puts that somewhere (`World.call`; it's another
function of the same kind, or Lean's own, which is watched by itself: one that goes through an object whatever it is has every field of it, and tells of that,
`read_whole`; and who gives Lean's code the count itself tells of that, too), and the counts of references: an object is freed at the same step in both runs, since
nobody counts the value but as one of the two.

| here | in the code | as read |
|---|---|---|
| `Moves`, `used`, `closed` | `engines/slean-ir/src/field_reads.rs` `moving` | `9050afdb` |
| `told`: by the interpreter | `engines/slean-ir/src/field_reads.rs` `field` | `05a9ba86` |
| the same: which reads | `engines/slean-ir/src/field_reads.rs` `tell_those` | `490d7df7` |
| the same: by just-in-time code | `engines/slean-ir/src/jit/mod.rs` `Translator::tell_read` | `aeda5aec` |
| the same: before the reads of one object, and for an object that may be one that's watched alone (that nobody's left out by that: proofs/AskedOnce.lean) | `engines/slean-ir/src/jit/mod.rs` `Translator::tell_reads` | `bb77fc44` |
| who has all of an object has the field, too | `engines/slean-ir/src/field_reads.rs` `read_whole` | `77371aa2` |
| the fields that are watched so, each for itself: a variable can move for one and not for another | `ports/slean-lean/src/env/raw_fields.rs` `tells_of_moves` | `423b734a` |
| `Val.isOne`: what the object holds there is a number | `engines/slean-rt-core/src/layout.rs` `Held::is_in` | `c82e3d76` |
| the same: by just-in-time code | `engines/slean-ir/src/jit/mod.rs` `Translator::go_on_if_held` | `cfb7fc42` |
| the same: one that was taken | `engines/slean-rt/src/containers/asked.rs` `count_read` | `4852ddb3` |
| `State.counts`, which only grows | `engines/slean-rt/src/containers/asked.rs` `count_taken` | `5e14f669` |
| the same: slean's own code notes what it takes | `ports/lean-types/src/externs/init/system/io.rs` `get_num_heartbeats` | `e47bd24f` |
| the same: an import that another run made has the counts of that one | `engines/slean-rt/src/containers/asked.rs` `as_well` | `b1dc700c` |
-/

namespace MovedField

/-- A value: a number, however large, or another object by its address. -/
inductive Val where
  | num (n : Nat)
  | obj (a : Nat)
  deriving DecidableEq

/-- Whether it's one of `counts`. -/
def Val.isOne (counts : Nat → Bool) : Val → Bool
  | .num n => counts n
  | .obj _ => false

abbrev Var := Nat
abbrev Join := Nat

/-- What a constructor's object is, as a header tells: which constructor, how many fields. -/
structure Head where
  tag : Nat
  size : Nat
  deriving DecidableEq

structure Cell where
  head : Head
  field : Nat → Val

abbrev Heap := Nat → Option Cell

/-- The instructions that a field's value can be in. `other` is any other one: it uses `xs`, and what it does is `World.call`'s. -/
inductive Instr where
  /-- `let x := proj[i] y` -/
  | proj (x : Var) (i : Nat) (y : Var)
  /-- `let x := ctor ys`, in a new cell or in one that's free again. -/
  | ctor (x : Var) (h : Head) (ys : List Var)
  /-- `inc x`, `dec x` -/
  | count (x : Var)
  | other (x : Var) (f : Nat) (xs : List Var)

inductive Body where
  | seq (i : Instr) (b : Body)
  /-- `case x of`: by the tag of an object or by a number -/
  | case (x : Var) (alts : Nat → Body)
  | jmp (j : Join) (ys : List Var)
  | ret (x : Var)

/-- A function: each join point's parameters and body, by its number (no two have one). -/
structure Fn where
  params : Join → List Var
  body : Join → Body

/-- The field that's watched: which one, and the header of the objects that have it. -/
structure Watched where
  field : Nat
  head : Head

/-! ## What `moving` says -/

/-- The variables that an instruction uses, but to move them. -/
def Instr.used (w : Watched) : Instr → List Var
  | .proj _ _ y => [y]
  | .ctor _ h ys => (ys.zipIdx.filter fun (_, k) => !(decide (h = w.head) && k == w.field)).map (·.1)
  | .count _ => []
  | .other _ _ xs => xs

/-- `M` is a set of variables that only move in `b`: none is used otherwise, and what a jump gives to a parameter that isn't one of them isn't either. -/
def Moves (w : Watched) (fn : Fn) (M : Var → Prop) : Body → Prop
  | .seq i b => (∀ x ∈ i.used w, ¬ M x) ∧ Moves w fn M b
  | .case x alts => ¬ M x ∧ ∀ k, Moves w fn M (alts k)
  | .jmp j ys => ∀ p y, (p, y) ∈ (fn.params j).zip ys → M y → M p
  | .ret x => ¬ M x

/-! ## How it runs -/

/-- What isn't said here: where a new object goes, and what any other instruction does, by its arguments' values and the heap: also which counts it takes. -/
structure World where
  /-- The next free address. -/
  new : Heap → Nat
  call : Nat → List Val → Heap → Val × Heap
  /-- The counts that it takes. -/
  takes : Nat → List Val → Heap → Nat → Bool

structure State where
  env : Var → Val
  heap : Heap
  /-- The counts that were taken so far. -/
  counts : Nat → Bool

def set (f : Nat → A) (a : Nat) (b : A) : Nat → A := fun x => if x = a then b else f x

def gives (env : Var → Val) (ps : List Var) (vs : List Val) : Var → Val :=
  (ps.zip vs).foldr (fun (p, v) env => set env p v) env

/-- The instruction, run: `none` where it can't be (a field of what's no object). And whether the watcher is told: at a read of the field, of an object
with that header that holds a count there, into a variable that isn't one of `M`. -/
def step (wd : World) (w : Watched) (M : Var → Prop) [DecidablePred M] (s : State) : Instr → Option (State × Bool)
  | .proj x i y =>
    match s.env y with
    | .num _ => none
    | .obj a =>
      match s.heap a with
      | none => none
      | some c =>
        some ({ s with env := set s.env x (c.field i) }, decide (i = w.field ∧ c.head = w.head ∧ (c.field i).isOne s.counts = true ∧ ¬ M x))
  | .ctor x h ys =>
    let a := wd.new s.heap
    let heap := fun b => if b = a then some ⟨h, fun k => (ys[k]?).elim (.num 0) s.env⟩ else s.heap b
    some ({ s with env := set s.env x (.obj a), heap }, false)
  | .count _ => some (s, false)
  | .other x f xs =>
    let (v, heap) := wd.call f (xs.map s.env) s.heap
    let takes := wd.takes f (xs.map s.env) s.heap
    some (⟨set s.env x v, heap, fun n => s.counts n || takes n⟩, false)

def tagOf (heap : Heap) : Val → Option Nat
  | .num n => some n
  | .obj a => (heap a).map (·.head.tag)

/-- What's left of a run: its result with the heap, or that it's still running after so many steps, or can't go on; or that somebody was told. -/
inductive Ends where
  | gives (v : Val) (heap : Heap)
  | told
  | stuck
  | runs

/-- The body, for `n` steps at most; where `watches` says so, up to the first time that somebody is told. -/
def run (wd : World) (w : Watched) (fn : Fn) (M : Var → Prop) [DecidablePred M] (watches : Bool) : Nat → State → Body → Ends
  | 0, _, _ => .runs
  | n + 1, s, .seq i b =>
    match step wd w M s i with
    | none => .stuck
    | some (s, told) => if watches && told then .told else run wd w fn M watches n s b
  | n + 1, s, .case x alts =>
    match tagOf s.heap (s.env x) with
    | none => .stuck
    | some k => run wd w fn M watches n s (alts k)
  | n + 1, s, .jmp j ys => run wd w fn M watches n { s with env := gives s.env (fn.params j) (ys.map s.env) } (fn.body j)
  | _, s, .ret x => .gives (s.env x) s.heap

/-! ## Two runs -/

/-- The same, or a count and any other number. -/
def Val.Near (counts : Nat → Bool) (v v' : Val) : Prop := v = v' ∨ v.isOne counts = true ∧ ∃ n, v' = .num n

/-- The same objects, but for the counts in the watched field. -/
def Like (w : Watched) (counts : Nat → Bool) (h h' : Heap) : Prop :=
  ∀ a, match h a, h' a with
    | none, none => True
    | some c, some c' =>
      c.head = c'.head ∧ ∀ k, (c.field k).Near counts (c'.field k) ∧ (¬(k = w.field ∧ c.head = w.head) → c.field k = c'.field k)
    | _, _ => False

/-- What's near stays so when more counts are taken. -/
theorem Val.Near.more {counts more : Nat → Bool} {v v' : Val} (h : v.Near counts v') : v.Near (fun n => counts n || more n) v' := by
  rcases h with h | ⟨h, n, hn⟩
  · exact .inl h
  · refine .inr ⟨?_, n, hn⟩
    cases v <;> simp_all [Val.isOne]

/-- What the other functions do and where a new object goes doesn't depend on a count in the field: whoever reads it is told there. And a count that one of them
puts into an object, where the second run has another one, was taken. -/
structure World.Blind (wd : World) (w : Watched) : Prop where
  new : ∀ {counts h h'}, Like w counts h h' → wd.new h = wd.new h'
  call : ∀ {counts h h'} f vs, Like w counts h h' →
    (wd.call f vs h).1 = (wd.call f vs h').1 ∧ Like w (fun n => counts n || wd.takes f vs h n) (wd.call f vs h).2 (wd.call f vs h').2

/-- Two states: the same variables but for those of `M`, where the first can have a count and the second another number, and like heaps. -/
structure Same (w : Watched) (M : Var → Prop) (s s' : State) : Prop where
  env : ∀ x, ¬ M x → s.env x = s'.env x
  near : ∀ x, (s.env x).Near s.counts (s'.env x)
  heap : Like w s.counts s.heap s'.heap

theorem map_same {M : Var → Prop} {e e' : Var → Val} (h : ∀ x, ¬ M x → e x = e' x) :
    ∀ {xs : List Var}, (∀ x ∈ xs, ¬ M x) → xs.map e = xs.map e'
  | [], _ => rfl
  | x :: xs, hx => by
    simp only [List.map_cons, h x (hx x (by simp)), map_same h fun y hy => hx y (List.mem_cons_of_mem _ hy)]

/-- One instruction: both runs can go on or neither; and unless somebody is told in the first one, the states behind it are the same again. -/
theorem step_alike {wd : World} {w : Watched} (blind : wd.Blind w) {M : Var → Prop} [DecidablePred M] {s s' : State} (same : Same w M s s')
    {i : Instr} (used : ∀ x ∈ i.used w, ¬ M x) :
    match step wd w M s i, step wd w M s' i with
    | none, none => True
    | some (_, true), some _ => True
    | some (t, false), some (t', _) => Same w M t t'
    | _, _ => False := by
  cases i with
  | count x => simpa [step] using same
  | other x f xs =>
    have args := map_same same.env (xs := xs) used
    have it := blind.call f (xs.map s'.env) same.heap
    simp only [step, args]
    refine ⟨fun y hy => ?_, fun y => ?_, it.2⟩
    · by_cases h : y = x
      · simp [set, h, it.1]
      · simp [set, h, same.env y hy]
    · by_cases h : y = x
      · simp [set, h, it.1, Val.Near]
      · simpa [set, h] using (same.near y).more
  | proj x i y =>
    have hy := same.env y (used y (by simp [Instr.used]))
    simp only [step, hy]
    cases s'.env y with
    | num n => trivial
    | obj a =>
      have it := same.heap a
      simp only
      split at it <;> simp_all only
      rename_i c c' _ _
      obtain ⟨head, fields⟩ := it
      by_cases told : i = w.field ∧ c'.head = w.head ∧ (c.field i).isOne s.counts = true ∧ ¬ M x
      · simp [← told.1, told.2]
      · simp only [told, decide_false]
        refine ⟨fun z hz => ?_, fun z => ?_, same.heap⟩
        · by_cases h : z = x
          · subst h
            simp only [set, ite_true]
            by_cases there : i = w.field ∧ c'.head = w.head
            · rcases (fields i).1 with same | one
              · exact same
              · exact absurd ⟨there.1, there.2, one.1, hz⟩ told
            · exact (fields i).2 (by rwa [head])
          · simp [set, h, same.env z hz]
        · by_cases h : z = x
          · simpa [set, h] using (fields i).1
          · simpa [set, h] using same.near z
  | ctor x h ys =>
    have new := blind.new same.heap
    simp only [step, new]
    refine ⟨fun y hy => ?_, fun y => ?_, fun a => ?_⟩
    · by_cases h : y = x <;> simp [set, h, same.env y hy]
    · by_cases h : y = x
      · simp [set, h, Val.Near]
      · simpa [set, h] using same.near y
    · by_cases ha : a = wd.new s'.heap
      · simp only [ha, ite_true, true_and]
        intro k
        cases hy : ys[k]? with
        | none => exact ⟨.inl rfl, fun _ => rfl⟩
        | some y =>
          refine ⟨same.near y, fun hk => same.env y (used y ?_)⟩
          simp only [Instr.used, List.mem_map, List.mem_filter]
          refine ⟨(y, k), ⟨?_, ?_⟩, rfl⟩
          · exact List.mk_mem_zipIdx_iff_getElem?.mpr hy
          · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
            by_cases hh : h = w.head
            · exact .inr fun hf => hk ⟨hf, hh⟩
            · exact .inl hh
      · simp only [ha, ite_false]
        exact same.heap a

theorem gives_alike {M : Var → Prop} {e e' : Var → Val} (h : ∀ x, ¬ M x → e x = e' x) :
    ∀ {ps ys : List Var}, (∀ p y, (p, y) ∈ ps.zip ys → M y → M p) →
      ∀ x, ¬ M x → gives e ps (ys.map e) x = gives e' ps (ys.map e') x
  | [], _, _, x, hx => by simpa [gives] using h x hx
  | _ :: _, [], _, x, hx => by simpa [gives] using h x hx
  | p :: ps, y :: ys, moves, x, hx => by
    have rest := gives_alike h (ps := ps) (ys := ys) (fun q z hq => moves q z (List.mem_cons_of_mem _ hq)) x hx
    simp only [gives, List.map_cons, List.zip_cons_cons, List.foldr_cons, set] at rest ⊢
    by_cases hp : x = p
    · subst hp
      simpa using h y fun hy => hx (moves x y (by simp) hy)
    · simpa [hp] using rest

theorem gives_near {counts : Nat → Bool} {e e' : Var → Val} (h : ∀ x, (e x).Near counts (e' x)) :
    ∀ {ps ys : List Var} (x), (gives e ps (ys.map e) x).Near counts (gives e' ps (ys.map e') x)
  | [], _, x => by simpa [gives] using h x
  | _ :: _, [], x => by simpa [gives] using h x
  | p :: ps, y :: ys, x => by
    have rest := gives_near h (ps := ps) (ys := ys) x
    simp only [gives, List.map_cons, List.zip_cons_cons, List.foldr_cons, set] at rest ⊢
    by_cases hp : x = p
    · simpa [hp] using h y
    · simpa [hp] using rest

/-- Somebody was told in the first run; or both have the same result, with like heaps, or end the same way without one. -/
def Alike (w : Watched) : Ends → Ends → Prop
  | .told, _ => True
  | .gives v h, .gives v' h' => v = v' ∧ ∃ counts, Like w counts h h'
  | .stuck, .stuck => True
  | .runs, .runs => True
  | _, _ => False

/-- **A run in which nobody is told does the same with any other number in the place of a count, and leaves the same but for counts.** -/
theorem runs_alike {wd : World} {w : Watched} (blind : wd.Blind w) {fn : Fn} {M : Var → Prop} [DecidablePred M]
    (moves : ∀ j, Moves w fn M (fn.body j)) :
    ∀ (n : Nat) {s s' : State} {b : Body}, Same w M s s' → Moves w fn M b → Alike w (run wd w fn M true n s b) (run wd w fn M false n s' b)
  | 0, s, s', b, same, hb => by
    cases b <;> first
      | trivial
      | exact ⟨same.env _ hb, _, same.heap⟩
  | n + 1, s, s', .seq i b, same, hb => by
    have it := step_alike blind same hb.1
    simp only [run]
    cases first : step wd w M s i with
    | none => cases second : step wd w M s' i <;> simp_all [Alike]
    | some t =>
      obtain ⟨t, told⟩ := t
      cases second : step wd w M s' i with
      | none => cases told <;> simp_all
      | some t' =>
        cases told with
        | true => simp [Alike]
        | false =>
          simp only [first, second] at it
          simpa using runs_alike blind moves n it hb.2
  | n + 1, s, s', .case x alts, same, hb => by
    have tag : tagOf s.heap (s.env x) = tagOf s'.heap (s'.env x) := by
      rw [same.env x hb.1]
      cases s'.env x with
      | num n => rfl
      | obj a =>
        have it := same.heap a
        simp only [tagOf]
        split at it <;> simp_all
    simp only [run, tag]
    cases tagOf s'.heap (s'.env x) with
    | none => trivial
    | some k => exact runs_alike blind moves n same (hb.2 k)
  | n + 1, s, s', .jmp j ys, same, hb =>
    runs_alike blind moves n ⟨gives_alike same.env hb, gives_near same.near, same.heap⟩ (moves j)
  | _ + 1, _, _, .ret _, same, hb => ⟨same.env _ hb, _, same.heap⟩

/-! ## Controls -/

namespace Controls

def w : Watched := ⟨1, ⟨0, 2⟩⟩

/-- One object at address 0, with `v` in its watched field. -/
def heap (v : Nat) : Heap := fun a => if a = 0 then some ⟨w.head, fun k => .num (if k = 1 then v else 7)⟩ else none

def wd : World := ⟨fun _ => 1, fun _ _ h => (.num 0, h), fun _ _ _ _ => false⟩

/-- Every number was taken but 9. -/
def start (v : Nat) : State := ⟨fun _ => .obj 0, heap v, (· != 9)⟩

def fn : Fn := ⟨fun _ => [], fun _ => .ret 0⟩

/-- What the object that a run gives back has in its field 0, or the number that it gives. -/
def shown : Ends → Option Val
  | .gives (.obj a) h => (h a).map (·.field 0)
  | .gives v _ => some v
  | _ => none

/-- `let x := proj[1] y; let z := ctor x x`: the value in the other field, too, and nobody was told of it. -/
def another : Body := .seq (.proj 1 1 0) (.seq (.ctor 2 w.head [1, 1]) (.ret 2))

/-- If `x_1` counted as one that moves, two runs would leave different objects untold; so it doesn't. -/
theorem another_field :
    shown (run wd w fn (· = 1) true 9 (start 3) another) ≠ shown (run wd w fn (· = 1) false 9 (start 4) another) ∧ ¬ Moves w fn (· = 1) another := by
  refine ⟨by decide, fun h => ?_⟩
  exact h.2.1 1 (by decide) rfl

/-- `let x := proj[1] y; ret x` -/
def back : Body := .seq (.proj 1 1 0) (.ret 1)

theorem returned :
    shown (run wd w fn (· = 1) true 9 (start 3) back) ≠ shown (run wd w fn (· = 1) false 9 (start 4) back) ∧ ¬ Moves w fn (· = 1) back :=
  ⟨by decide, fun h => h.2 rfl⟩

/-- `let x := proj[1] y; let z := ctor y x; ret z`: a copy. `x_1` moves, and the object that's left has the same in field 0. -/
def copy : Body := .seq (.proj 1 1 0) (.seq (.ctor 2 w.head [0, 1]) (.ret 2))

theorem a_copy_moves : Moves w fn (· = 1) copy ∧ (run wd w fn (· = 1) true 9 (start 3) copy matches .gives ..) = true := by
  refine ⟨⟨by simp [Instr.used], by simp [Instr.used, w], by simp [Moves]⟩, by decide⟩

/-- The same object, but the field holds another object: a structure with as many fields. -/
def other : State := ⟨fun _ => .obj 0, fun a => if a = 0 then some ⟨w.head, fun k => if k = 1 then .obj 5 else .num 7⟩ else none, (· != 9)⟩

/-- Of that nobody is told, nor of the number 9, which wasn't taken; and of any other number he is. -/
theorem another_structure :
    (run wd w fn (fun _ => False) true 9 other back matches .gives ..) = true ∧ (run wd w fn (fun _ => False) true 9 (start 9) back matches .gives ..) = true ∧
      (run wd w fn (fun _ => False) true 9 (start 3) back matches .told) = true := by
  decide

/-- Were 9 a count all the same, the two runs would end otherwise, and nobody would be told: so each has to be noted before it's in an object. -/
theorem not_noted :
    shown (run wd w fn (fun _ => False) true 9 (start 9) back) ≠ shown (run wd w fn (fun _ => False) false 9 (start 4) back) ∧
      ¬ Like w (start 9).counts (start 9).heap (start 4).heap := by
  refine ⟨by decide, fun h => ?_⟩
  have it := (h 0).2 1
  rcases it.1 with h | h
  · exact absurd h (by decide)
  · exact absurd h.1 (by decide)

end Controls

end MovedField

#print axioms MovedField.runs_alike
