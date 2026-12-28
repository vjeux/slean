/-!
# What only moves (spec 043 FR34)

Lean's core context has the count of heartbeats that a command began with. Whoever does something with that number runs again after each edit below,
for it's another one then. But a program that sets an option, or a namespace, makes a copy of the context, and reads each field of the old one for
that. So the field's watcher isn't told of such a read (`slean_ir::field_reads`: `moving`): the function counts who holds the value, gives it to
join points, and puts it into the same field of an object with the same header, no more.

A header says how many fields an object has, not of which structure it is: a `MetavarContext` has as many as the context. But a count is a number, and
the other one holds a map there. So nobody is told of an object with that header that holds something else in the field (`COUNTS`).

What has to hold: **what the function does, and what it leaves, doesn't depend on the number.** Here a function runs twice, on two heaps that
are the same but for the number in the watched field of the objects with that header (`Like`). `runs_alike`: as long as nobody is told of a read, both runs
do the same, step by step, and end with heaps that are the same but for that number, and with results that are the same. So whoever learns
something of it read the field himself later, in this function or in another one, and was told of it.

* `Moves` is what `moving` finds: a set of variables closed under what a jump gives, none of which is used otherwise.
* `told`: a read of the field into any other variable is told.
* Two controls: a value put into another field (`Controls.another_field`) or given back (`Controls.returned`) makes the two runs end otherwise,
  and neither variable moves. `Controls.another_structure`: of an object that holds no number there, nobody is told.

Not here: that a function that's called does the same with the same arguments and heaps (`World.call`; it's another function of the same kind, or Lean's own, which
is watched by itself: one that goes through an object whatever it is has every field of it, and tells of that, `read_whole`), and the counts: an object is freed at
the same step in both runs, since nobody counts the value but as one of the two.

| here | in the code | as read |
|---|---|---|
| `Moves`, `used`, `closed` | `engines/slean-ir/src/field_reads.rs` `moving` | `9050afdb` |
| `told`: by the interpreter | `engines/slean-ir/src/field_reads.rs` `field` | `f275ad8d` |
| the same: which reads | `engines/slean-ir/src/field_reads.rs` `tell_those` | `42a8c650` |
| the same: by just-in-time code | `engines/slean-ir/src/jit/mod.rs` `Translator::tell_field_read` | `41389cd7` |
| who has all of an object has the field, too | `engines/slean-ir/src/field_reads.rs` `read_whole` | `77371aa2` |
| the one field that's watched so | `ports/slean-lean/src/env/raw_fields.rs` `tells_of_moves` | `6d20d2ce` |
| `Val.isNum`: what the object holds there | `engines/slean-rt-core/src/layout.rs` `Held::is_in` | `799d26fd` |
| the same: by just-in-time code | `engines/slean-ir/src/jit/mod.rs` `Translator::go_on_if_held` | `b5fb4322` |
-/

namespace MovedField

/-- A value: a number, however large, or another object by its address. -/
inductive Val where
  | num (n : Nat)
  | obj (a : Nat)
  deriving DecidableEq

def Val.isNum : Val → Bool
  | .num _ => true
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

/-- What isn't said here: where a new object goes, and what any other instruction does, by its arguments' values and the heap. -/
structure World where
  /-- The next free address. -/
  new : Heap → Nat
  call : Nat → List Val → Heap → Val × Heap

structure State where
  env : Var → Val
  heap : Heap

def set (f : Nat → A) (a : Nat) (b : A) : Nat → A := fun x => if x = a then b else f x

def gives (env : Var → Val) (ps : List Var) (vs : List Val) : Var → Val :=
  (ps.zip vs).foldr (fun (p, v) env => set env p v) env

/-- The instruction, run: `none` where it can't be (a field of what's no object). And whether the watcher is told: at a read of the field, of an object
with that header that holds a number there, into a variable that isn't one of `M`. -/
def step (wd : World) (w : Watched) (M : Var → Prop) [DecidablePred M] (s : State) : Instr → Option (State × Bool)
  | .proj x i y =>
    match s.env y with
    | .num _ => none
    | .obj a =>
      match s.heap a with
      | none => none
      | some c => some (⟨set s.env x (c.field i), s.heap⟩, decide (i = w.field ∧ c.head = w.head ∧ (c.field i).isNum = true ∧ ¬ M x))
  | .ctor x h ys =>
    let a := wd.new s.heap
    some (⟨set s.env x (.obj a), fun b => if b = a then some ⟨h, fun k => (ys[k]?).elim (.num 0) s.env⟩ else s.heap b⟩, false)
  | .count _ => some (s, false)
  | .other x f xs =>
    let (v, heap) := wd.call f (xs.map s.env) s.heap
    some (⟨set s.env x v, heap⟩, false)

def tagOf (heap : Heap) : Val → Option Nat
  | .num n => some n
  | .obj a => (heap a).map (·.head.tag)

/-- What's left of a run: its result with the heap, or that it's still running after so many steps, or can't go on; or that somebody was told. -/
inductive Ends where
  | gives (v : Val) (heap : Heap)
  | told
  | stuck
  | runs

/-- The body, for `n` steps at most, up to the first time that somebody is told. -/
def run (wd : World) (w : Watched) (fn : Fn) (M : Var → Prop) [DecidablePred M] : Nat → State → Body → Ends
  | 0, _, _ => .runs
  | n + 1, s, .seq i b =>
    match step wd w M s i with
    | none => .stuck
    | some (_, true) => .told
    | some (s, false) => run wd w fn M n s b
  | n + 1, s, .case x alts =>
    match tagOf s.heap (s.env x) with
    | none => .stuck
    | some k => run wd w fn M n s (alts k)
  | n + 1, s, .jmp j ys => run wd w fn M n ⟨gives s.env (fn.params j) (ys.map s.env), s.heap⟩ (fn.body j)
  | _, s, .ret x => .gives (s.env x) s.heap

/-! ## Two runs -/

/-- The same, or two numbers. -/
def Val.Near (v v' : Val) : Prop := v = v' ∨ v.isNum = true ∧ v'.isNum = true

/-- The same objects, but for the number in the watched field. -/
def Like (w : Watched) (h h' : Heap) : Prop :=
  ∀ a, match h a, h' a with
    | none, none => True
    | some c, some c' => c.head = c'.head ∧ ∀ k, (c.field k).Near (c'.field k) ∧ (¬(k = w.field ∧ c.head = w.head) → c.field k = c'.field k)
    | _, _ => False

/-- What the other functions do and where a new object goes doesn't depend on what's in the field: whoever reads it is told there. -/
structure World.Blind (wd : World) (w : Watched) : Prop where
  new : ∀ {h h'}, Like w h h' → wd.new h = wd.new h'
  call : ∀ {h h'} f vs, Like w h h' → (wd.call f vs h).1 = (wd.call f vs h').1 ∧ Like w (wd.call f vs h).2 (wd.call f vs h').2

/-- Two states: the same variables but for those of `M`, which are numbers where they aren't the same, and like heaps. -/
structure Same (w : Watched) (M : Var → Prop) (s s' : State) : Prop where
  env : ∀ x, ¬ M x → s.env x = s'.env x
  near : ∀ x, (s.env x).Near (s'.env x)
  heap : Like w s.heap s'.heap

theorem map_same {M : Var → Prop} {e e' : Var → Val} (h : ∀ x, ¬ M x → e x = e' x) :
    ∀ {xs : List Var}, (∀ x ∈ xs, ¬ M x) → xs.map e = xs.map e'
  | [], _ => rfl
  | x :: xs, hx => by
    simp only [List.map_cons, h x (hx x (by simp)), map_same h fun y hy => hx y (List.mem_cons_of_mem _ hy)]

/-- One instruction: both runs can go on or neither, both are told or neither, and the states behind it are the same again. -/
theorem step_alike {wd : World} {w : Watched} (blind : wd.Blind w) {M : Var → Prop} [DecidablePred M] {s s' : State} (same : Same w M s s')
    {i : Instr} (used : ∀ x ∈ i.used w, ¬ M x) :
    match step wd w M s i, step wd w M s' i with
    | none, none => True
    | some (_, true), some (_, true) => True
    | some (t, false), some (t', false) => Same w M t t'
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
      · simpa [set, h] using same.near y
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
      have both : (c.field i).isNum = (c'.field i).isNum := by
        rcases (fields i).1 with h | h
        · rw [h]
        · rw [h.1, h.2]
      by_cases told : i = w.field ∧ c'.head = w.head ∧ (c'.field i).isNum = true ∧ ¬ M x
      · have one : (c.field i).isNum = true := both.trans told.2.2.1
        simp [← told.1, one, told.2]
      · have no : ¬(i = w.field ∧ c.head = w.head ∧ (c.field i).isNum = true ∧ ¬ M x) := by rwa [head, both]
        simp only [told, both, decide_false]
        refine ⟨fun z hz => ?_, fun z => ?_, same.heap⟩
        · by_cases h : z = x
          · subst h
            simp only [set, ite_true]
            by_cases there : i = w.field ∧ c.head = w.head
            · rcases (fields i).1 with same | nums
              · exact same
              · exact absurd ⟨there.1, there.2, nums.1, hz⟩ no
            · exact (fields i).2 there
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

theorem gives_near {e e' : Var → Val} (h : ∀ x, (e x).Near (e' x)) :
    ∀ {ps ys : List Var} (x), (gives e ps (ys.map e) x).Near (gives e' ps (ys.map e') x)
  | [], _, x => by simpa [gives] using h x
  | _ :: _, [], x => by simpa [gives] using h x
  | p :: ps, y :: ys, x => by
    have rest := gives_near h (ps := ps) (ys := ys) x
    simp only [gives, List.map_cons, List.zip_cons_cons, List.foldr_cons, set] at rest ⊢
    by_cases hp : x = p
    · simpa [hp] using h y
    · simpa [hp] using rest

/-- The same result, with like heaps; or both the same way without one. -/
def Alike (w : Watched) : Ends → Ends → Prop
  | .gives v h, .gives v' h' => v = v' ∧ Like w h h'
  | .told, .told => True
  | .stuck, .stuck => True
  | .runs, .runs => True
  | _, _ => False

/-- **Two runs whose heaps differ in the watched field's number alone do the same until somebody is told, and leave the same but for that number.** -/
theorem runs_alike {wd : World} {w : Watched} (blind : wd.Blind w) {fn : Fn} {M : Var → Prop} [DecidablePred M]
    (moves : ∀ j, Moves w fn M (fn.body j)) :
    ∀ (n : Nat) {s s' : State} {b : Body}, Same w M s s' → Moves w fn M b → Alike w (run wd w fn M n s b) (run wd w fn M n s' b)
  | 0, s, s', b, same, hb => by
    cases b <;> first
      | trivial
      | exact ⟨same.env _ hb, same.heap⟩
  | n + 1, s, s', .seq i b, same, hb => by
    have it := step_alike blind same hb.1
    simp only [run]
    split at it <;> simp_all only [Alike]
    exact runs_alike blind moves n it hb.2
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
  | _ + 1, _, _, .ret _, same, hb => ⟨same.env _ hb, same.heap⟩

/-! ## Controls -/

namespace Controls

def w : Watched := ⟨1, ⟨0, 2⟩⟩

/-- One object at address 0, with `v` in its watched field. -/
def heap (v : Nat) : Heap := fun a => if a = 0 then some ⟨w.head, fun k => .num (if k = 1 then v else 7)⟩ else none

def wd : World := ⟨fun _ => 1, fun _ _ h => (.num 0, h)⟩

def start (v : Nat) : State := ⟨fun _ => .obj 0, heap v⟩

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
    shown (run wd w fn (· = 1) 9 (start 3) another) ≠ shown (run wd w fn (· = 1) 9 (start 4) another) ∧ ¬ Moves w fn (· = 1) another := by
  refine ⟨by decide, fun h => ?_⟩
  exact h.2.1 1 (by decide) rfl

/-- `let x := proj[1] y; ret x` -/
def back : Body := .seq (.proj 1 1 0) (.ret 1)

theorem returned :
    shown (run wd w fn (· = 1) 9 (start 3) back) ≠ shown (run wd w fn (· = 1) 9 (start 4) back) ∧ ¬ Moves w fn (· = 1) back :=
  ⟨by decide, fun h => h.2 rfl⟩

/-- `let x := proj[1] y; let z := ctor y x; ret z`: a copy. `x_1` moves, and the object that's left has the same in field 0. -/
def copy : Body := .seq (.proj 1 1 0) (.seq (.ctor 2 w.head [0, 1]) (.ret 2))

theorem a_copy_moves : Moves w fn (· = 1) copy ∧ (run wd w fn (· = 1) 9 (start 3) copy matches .gives ..) = true := by
  refine ⟨⟨by simp [Instr.used], by simp [Instr.used, w], by simp [Moves]⟩, by decide⟩

/-- The same object, but the field holds another object: a structure with as many fields. -/
def other : State := ⟨fun _ => .obj 0, fun a => if a = 0 then some ⟨w.head, fun k => if k = 1 then .obj 5 else .num 7⟩ else none⟩

/-- Of that nobody is told, and of the number he is. -/
theorem another_structure :
    (run wd w fn (fun _ => False) 9 other back matches .gives ..) = true ∧ (run wd w fn (fun _ => False) 9 (start 3) back matches .told) = true := by
  decide

end Controls

end MovedField

#print axioms MovedField.runs_alike
