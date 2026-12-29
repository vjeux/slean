/-!
# Closures that go straight into compiled code (spec 015 FR9)

In official Lean a closure over a function of the program's holds the environment that it was made in. Called while an evaluation of that very
environment is on, it runs there; else it begins one of its own, with constants of its own. slean's interpreter asks at each such call which it
is, by a door that costs some 70 ns. Nearly always the evaluation that's on is the one that made the closure, or another one of the same
environment.

So a closure over compiled code has one word that stands for its environment: the address of an object that the interpreter it was made on has for
that, or in a session of `lake build` the environment's number. Where the interpreter that's on has the same word, the closure goes straight into
the code, and nobody asks the door. Where it has another one, and the door finds that the environment is the same, as in a task, it has the closure's
from then on.

This file has all that this turns on: evaluations within one another, constants that each evaluation computes for itself, closures, tasks, objects that
are freed and whose addresses are taken again, the interpreter that a thread keeps for its next evaluation, and what an interpreter says of itself (that
it doesn't wait, or stands for machine code of Lean's). It proves, for any functions and constants and whatever the allocator and the session choose:

* **every program gives the same and leaves the same behind, whether its closures go straight in or through the door each time**
  (`straight_in_is_through_the_door`);
* as long as a closure is there, its word stands for the environment that it was made in (`a_closure_holds_where_it_was_made`);
* the straight way is the one that's taken: in the evaluation that made the closure (`who_made_a_closure_lets_it_in`), and in any other one of its
  environment from its second call on (`who_came_by_the_door_goes_straight_in_the_next_time`).

What it rests on: nobody can have an object's address while another one holds that object. The closure holds the object that its word is, and so does each
interpreter that has it. And no number is given twice.

Not here: two threads at the same moment (an interpreter is one thread's, and nobody writes to the object that stands for an environment); a closure whose
session is over (its number is nobody's then, so it goes to the door); that the code of a function does what its declaration says (spec 015 FR16).

| here | in the code | as read |
|---|---|---|
| `Interp.letsIn` | `engines/slean-ir/src/interp/home.rs` `Interp::lets_in` | `49cd1aaa` |
| `State.call`: which one is asked | `engines/slean-ir/src/interp/home.rs` `is_on` | `033a3c8a` |
| `State.homeOf`, outside a session and in one | `engines/slean-ir/src/interp/home.rs` `Interp::home` | `6d44ef46` |
| `State.make` | `engines/slean-ir/src/interp/home.rs` `Interp::closure_at_home` | `c583f08b` |
| `taken` | `engines/slean-ir/src/interp/home.rs` `Interp::takes` | `4988b85b` |
| `State.door` | `engines/slean-ir/src/interp/home.rs` `go_in` | `2068eaa4` |
| `State.names` | `engines/slean-ir/src/interp/home.rs` `context` | `a344700b` |
| `State.evaluate`: in the one that's on | `engines/slean-ir/src/interp.rs` `is_home` | `3bd06db1` |
| `State.evaluate`: in one of the same environment, or in none | `engines/slean-ir/src/interp.rs` `run_elsewhere` | `33159a99` |
| `State.evaluate`: with the closure's word | `engines/slean-ir/src/interp.rs` `Over::run` | `e8c5fb38` |
| `State.evaluate`: in one of its own | `engines/slean-ir/src/interp.rs` `enter` | `1f8e05f9` |
| `State.evaluate`: where the interpreter stood for machine code | `engines/slean-ir/src/interp.rs` `Interp::runs_next` | `1d9410c2` |
| `World.number`: none is given twice | `engines/slean-ir/src/interp.rs` `stub_env_id` | `27e3b22a` |
-/

namespace ClosuresAtHome

/-- A value: a number, or a closure by its address. -/
inductive Val where
  | num (n : Nat)
  | clo (a : Nat)

/-- What stands for an environment in a closure: the object at an address, or in a session a number. -/
inductive Word where
  | obj (a : Nat)
  | num (n : Nat)
deriving DecidableEq

/-- What lies at an address: an object that stands for an environment, or a closure: what stands for its environment, the environment that it was made
in (which nobody reads: it's for the proof), the code of its function, and the arguments that it has. An environment is a number here. -/
inductive Cell where
  | both (env : Nat)
  | closure (home : Word) (made : Nat) (code : Nat) (args : List Val)

/-- The interpreter of an evaluation: its environment, what stands for that in the closures that are made there (nothing before the first), the
constants that it computed, whether it waits, and whether it stands for machine code of Lean's. -/
structure Interp where
  env : Nat
  home : Option Word
  values : Nat → Option Val
  waits : Bool
  forNative : Bool

structure State where
  cell : Nat → Option Cell
  /-- The environments that a session gave numbers. -/
  numbered : Nat → Option Nat
  /-- The evaluations on this thread; the first one runs. -/
  on : List Interp
  /-- All others that are on: of the threads that wait for this one. -/
  others : List Interp
  /-- The interpreter that this thread keeps for its next evaluation. -/
  kept : Option Interp
  /-- Those that the tasks' threads keep. -/
  pool : List Interp
  /-- What a constant can read that's another each time. -/
  world : Nat

/-- What code does, compiled or interpreted: each step, and how it goes on from what that gave. -/
inductive Prog where
  | ret (v : Val)
  /-- Reads the constant `k` of the evaluation that's on. -/
  | read (k : Nat) (next : Val → Prog)
  | count (next : Nat → Prog)
  | make (code : Nat) (args : List Val) (next : Val → Prog)
  | call (f x : Val) (next : Val → Prog)
  /-- Has a task call the closure, on a thread that has no evaluation on: one of those that did so before, or a new one. -/
  | task (f x : Val) (next : Val → Prog)
  /-- Runs `p` in an evaluation of `env`. -/
  | evaluate (env : Nat) (p : Prog) (next : Val → Prog)
  /-- Runs `p` while the interpreter that's on says something else of itself: that it doesn't wait, as in a call back from compiled code, or that it
  stands for machine code of Lean's. -/
  | within (waits forNative : Bool) (p : Prog) (next : Val → Prog)
  /-- The object at `a` goes. -/
  | free (a : Nat) (next : Prog)

/-- What a program is made of, and what the allocator and the session decide: anything. -/
structure World where
  code : Nat → List Val → Prog
  constant : Nat → Nat → Prog
  place : (Nat → Option Cell) → Nat
  session : Bool
  number : (Nat → Option Nat) → Nat → Nat
  thread : List Interp → Nat

abbrev Run := Prog → State → Option (Val × State)

def put {α : Type} (f : Nat → Option α) (a : Nat) (x : Option α) : Nat → Option α := fun b => if b = a then x else f b

/-- The environment that `w` stands for: who holds an object can read it, and a number is looked up. -/
def State.names (s : State) : Word → Option Nat
  | .obj a => match s.cell a with
    | some (.both e) => some e
    | _ => none
  | .num n => s.numbered n

/-- `Interp::home`: what stands for `i`'s environment in a closure that's made there. No number is given twice, and an object comes where none is. -/
def State.homeOf (W : World) (s : State) (i : Interp) : Option (Word × State) :=
  if W.session then
    let n := W.number s.numbered i.env
    match s.numbered n with
    | none => some (.num n, { s with numbered := put s.numbered n (some i.env) })
    | some e => if e = i.env then some (.num n, s) else none
  else
    match i.home with
    | some (.obj a) => some (.obj a, s)
    | _ =>
      let a := W.place s.cell
      match s.cell a with
      | none => some (.obj a, { s with cell := put s.cell a (some (.both i.env)) })
      | some _ => none

/-- `closure_at_home`: a closure that's made in the evaluation that's on. -/
def State.make (W : World) (s : State) (code : Nat) (args : List Val) : Option (Val × State) :=
  match s.on with
  | [] => none
  | i :: rest =>
    match s.homeOf W i with
    | none => none
    | some (w, t) =>
      let a := W.place t.cell
      match t.cell a with
      | none =>
        some (.clo a, { t with cell := put t.cell a (some (.closure w i.env code args)), on := { i with home := some w } :: rest })
      | some _ => none

/-- All interpreters that there are. -/
def State.all (s : State) : List Interp := s.on ++ (s.others ++ (s.kept.toList ++ s.pool))

/-- Nobody has a reference to the object at `a` that stands for an environment: no closure, and no interpreter. -/
def State.Unused (s : State) (a : Nat) : Prop :=
  (∀ b w e c as, s.cell b = some (.closure w e c as) → w ≠ .obj a) ∧ ∀ i ∈ s.all, i.home ≠ some (.obj a)

open Classical in
/-- An object goes once nobody has a reference to it. (A closure whose address a program still has can't be called afterwards.) -/
noncomputable def State.free (s : State) (a : Nat) : Option State :=
  match s.cell a with
  | none => none
  | some (.closure ..) => some { s with cell := put s.cell a none }
  | some (.both _) => if s.Unused a then some { s with cell := put s.cell a none } else none

/-- What an interpreter says of itself is after a call what it was before (`AsBefore`). -/
def asBefore (i : Interp) : List Interp → List Interp
  | [] => []
  | j :: rest => { j with waits := i.waits, forNative := i.forNative } :: rest

/-- `takes`: the word that an interpreter has from now on, where a closure came with one. -/
def taken (w : Option Word) (home : Option Word) : Option Word :=
  match w with
  | some w => some w
  | none => home

/-- `enter`: runs `p` in an evaluation of `e`, for a closure with the word `w`, or for nobody's. That's the one that's on, if it's of that environment: it
waits then, and stands for no machine code; where it did, what it had computed goes (`runs_next`, `ends_call`). Else it's one of its own. Where none is
on, the interpreter that was kept takes it, without the values that it had, if it's of that environment. Whoever takes it has the closure's word for
the environment from then on. -/
def State.evaluate (run : Run) (e : Nat) (w : Option Word) (p : Prog) (s : State) : Option (Val × State) :=
  match s.on with
  | [] =>
    let home := taken w (match s.kept with
      | some k => if k.env = e then k.home else none
      | none => none)
    match run p { s with on := [⟨e, home, fun _ => none, true, false⟩], kept := none } with
    | none => none
    | some (v, t) => some (v, { t with on := [], kept := t.on.head? })
  | i :: rest =>
    if i.env = e then
      let values := if i.forNative then fun _ => none else i.values
      match run p { s with on := ⟨e, taken w i.home, values, true, false⟩ :: rest } with
      | none => none
      | some (v, t) => some (v, { t with on := asBefore i t.on })
    else
      match run p { s with on := ⟨e, w, fun _ => none, true, false⟩ :: i :: rest } with
      | none => none
      | some (v, t) => some (v, { t with on := t.on.tail })

/-- `go_in`, which asks what the interpreter's own closures ask each time: the function runs in an evaluation of the environment that `w` stands for. -/
def State.door (run : Run) (w : Word) (p : Prog) (s : State) : Option (Val × State) :=
  match s.names w with
  | none => none
  | some e => s.evaluate run e (some w) p

/-- `lets_in`: the one comparison, and what the interpreter says of itself. -/
def Interp.letsIn (i : Interp) (w : Word) : Bool := decide (i.home = some w) && i.waits && !i.forNative

/-- A closure is called: with `straight`, it goes straight into its code where the interpreter that's on lets it in; else, and without, through the
door. -/
def State.call (W : World) (straight : Bool) (run : Run) (f x : Val) (s : State) : Option (Val × State) :=
  match f with
  | .num _ => none
  | .clo a =>
    match s.cell a with
    | some (.closure w _ c args) =>
      let p := W.code c (args ++ [x])
      match s.on with
      | [] => s.door run w p
      | i :: _ => if straight && i.letsIn w then run p s else s.door run w p
    | _ => none

/-- The value of the constant `k` in the evaluation that's on, which computes it once. -/
def State.read (W : World) (run : Run) (k : Nat) (s : State) : Option (Val × State) :=
  match s.on with
  | [] => none
  | i :: _ =>
    match i.values k with
    | some v => some (v, s)
    | none =>
      match run (W.constant i.env k) s with
      | none => none
      | some (v, t) =>
        some (v, { t with on := match t.on with
          | [] => []
          | j :: rest => { j with values := put j.values k (some v) } :: rest })

/-- What a program does, for `n` steps deep. -/
noncomputable def run (W : World) (straight : Bool) : Nat → Run
  | 0, _, _ => none
  | n + 1, p, s =>
    match p with
    | .ret v => some (v, s)
    | .read k next => (s.read W (run W straight n) k).bind fun (v, t) => run W straight n (next v) t
    | .count next => run W straight n (next s.world) { s with world := s.world + 1 }
    | .make c args next => (s.make W c args).bind fun (v, t) => run W straight n (next v) t
    | .call f x next => (s.call W straight (run W straight n) f x).bind fun (v, t) => run W straight n (next v) t
    | .task f x next =>
      let k := W.thread s.pool
      let there := { s with on := [], others := s.on ++ (s.others ++ s.kept.toList), kept := s.pool[k]?, pool := s.pool.eraseIdx k }
      (there.call W straight (run W straight n) f x).bind fun (v, t) =>
        run W straight n (next v) { t with on := s.on, others := s.others, kept := s.kept, pool := t.kept.toList ++ t.pool }
    | .evaluate e p next => (s.evaluate (run W straight n) e none p).bind fun (v, t) => run W straight n (next v) t
    | .within waits forNative p next =>
      match s.on with
      | [] => (run W straight n p s).bind fun (v, t) => run W straight n (next v) t
      | i :: rest =>
        (run W straight n p { s with on := { i with waits, forNative } :: rest }).bind fun (v, t) =>
          run W straight n (next v) { t with on := asBefore i t.on }
    | .free a next => (s.free a).bind fun t => run W straight n next t

/-- Each closure, and each interpreter that made one, has what stands for its own environment. -/
def State.Good (s : State) : Prop :=
  (∀ a w e c as, s.cell a = some (.closure w e c as) → s.names w = some e) ∧
    ∀ i ∈ s.all, ∀ w, i.home = some w → s.names w = some i.env

/-- What a run leaves as it was: which evaluations are on, whether the first one waits and what it stands for, and all others. -/
def Same (s t : State) : Prop :=
  (∀ i rest, s.on = i :: rest → ∃ j, t.on = j :: rest ∧ j.env = i.env ∧ j.waits = i.waits ∧ j.forNative = i.forNative) ∧
    (s.on = [] → t.on = []) ∧ t.others = s.others

theorem Same.refl (s : State) : Same s s := ⟨fun i _ h => ⟨i, h, rfl, rfl, rfl⟩, id, rfl⟩

theorem Same.trans {s t u : State} (h : Same s t) (k : Same t u) : Same s u := by
  refine ⟨fun i rest e => ?_, fun e => k.2.1 (h.2.1 e), k.2.2.trans h.2.2⟩
  obtain ⟨j, e', a, b, c⟩ := h.1 i rest e
  obtain ⟨l, e'', a', b', c'⟩ := k.1 j rest e'
  exact ⟨l, e'', a'.trans a, b'.trans b, c'.trans c⟩

/-- The two ways do the same from every good state, and leave a good one. -/
def Agree (r r' : Run) : Prop :=
  ∀ p s, s.Good → r p s = r' p s ∧ ∀ v t, r' p s = some (v, t) → t.Good ∧ Same s t

/-- `names` goes by what lies in memory and by the numbers alone. -/
theorem names_of {s t : State} (c : t.cell = s.cell) (n : t.numbered = s.numbered) (w : Word) : t.names w = s.names w := by
  cases w <;> simp only [State.names, c, n]

/-- A state with the same memory is good where each of its interpreters has the environment and the word of one that was there, or a word that stands
for its environment. -/
theorem State.Good.of {s t : State} (h : s.Good) (c : t.cell = s.cell) (n : t.numbered = s.numbered)
    (a : ∀ i ∈ t.all, (∀ w, i.home = some w → s.names w = some i.env) ∨ ∃ j ∈ s.all, i.home = j.home ∧ i.env = j.env) : t.Good := by
  refine ⟨fun x w e k as hx => ?_, fun i hi w hw => ?_⟩
  · rw [names_of c n]; exact h.1 x w e k as (c ▸ hx)
  · rw [names_of c n]
    rcases a i hi with h0 | ⟨j, hj, e, e'⟩
    · exact h0 w hw
    · rw [e']; exact h.2 j hj w (e ▸ hw)

/-- What an interpreter has after a closure with the word `w` stands for its environment, if `w` does and what it had before did. -/
theorem taken_names {s : State} {e : Nat} {w home : Option Word} (hw : ∀ v, w = some v → s.names v = some e)
    (hh : ∀ v, home = some v → s.names v = some e) (v : Word) (h : taken w home = some v) : s.names v = some e := by
  cases w with
  | none => exact hh v h
  | some w => exact hw v h

/-- What an interpreter says of itself is put back, and nothing else of the evaluations changes. -/
theorem before_is_good {t : State} (g : t.Good) (i : Interp) : State.Good { t with on := asBefore i t.on } := by
  refine g.of rfl rfl fun k hk => .inr ?_
  cases ht : t.on with
  | nil => rw [ht] at hk; exact ⟨k, by simpa [State.all, asBefore, ht] using hk, rfl, rfl⟩
  | cons j rest =>
    rw [ht] at hk
    simp only [State.all, asBefore, List.cons_append, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact ⟨j, by simp [State.all, ht], rfl, rfl⟩
    · exact ⟨k, by simp only [State.all, ht, List.cons_append, List.mem_cons]; exact .inr hk, rfl, rfl⟩

theorem evaluate_agrees {r r' : Run} (h : Agree r r') (e : Nat) (w : Option Word) (p : Prog) {s : State} (g : s.Good)
    (hw : ∀ v, w = some v → s.names v = some e) :
    s.evaluate r e w p = s.evaluate r' e w p ∧ ∀ v t, s.evaluate r' e w p = some (v, t) → t.Good ∧ Same s t := by
  unfold State.evaluate
  cases hs : s.on with
  | nil =>
    simp only
    generalize hh : taken w (match s.kept with
      | some k => if k.env = e then k.home else none
      | none => none) = home
    have g' : State.Good { s with on := [⟨e, home, fun _ => none, true, false⟩], kept := none } := by
      refine g.of rfl rfl fun j hj => ?_
      simp only [State.all, List.cons_append, List.nil_append, Option.toList_none, List.mem_cons] at hj
      rcases hj with rfl | hj
      · refine .inl fun v hv => taken_names hw (fun u hu => ?_) v (hh.trans hv)
        cases hk : s.kept with
        | none => simp [hk] at hu
        | some k =>
          by_cases he : k.env = e
          · simp only [hk, he, ite_true] at hu
            exact he ▸ g.2 k (by simp [State.all, hk]) u hu
          · simp [hk, he] at hu
      · refine .inr ⟨j, ?_, rfl, rfl⟩
        simp only [State.all, List.mem_append] at hj ⊢
        exact .inr (hj.imp id .inr)
    obtain ⟨q, l⟩ := h p _ g'
    rw [q]
    refine ⟨rfl, fun v t ht => ?_⟩
    cases hr : r' p { s with on := [⟨e, home, fun _ => none, true, false⟩], kept := none } with
    | none => rw [hr] at ht; cases ht
    | some x =>
      obtain ⟨v', t'⟩ := x
      rw [hr] at ht
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      obtain ⟨gt, m⟩ := l _ _ hr
      obtain ⟨j, hj, -⟩ := m.1 _ [] rfl
      refine ⟨gt.of rfl rfl fun k hk => .inr ⟨k, ?_, rfl, rfl⟩, ?_⟩
      · simp only [State.all, hj, List.head?_cons, Option.toList_some, List.nil_append, List.mem_append, List.mem_singleton] at hk ⊢
        rcases hk with hk | rfl | hk
        · exact .inr (.inl hk)
        · exact .inl rfl
        · exact .inr (.inr (.inr hk))
      · exact ⟨fun i' rest e' => by simp [hs] at e', fun _ => rfl, m.2.2⟩
  | cons i rest =>
    simp only
    by_cases he : i.env = e
    · subst he
      simp only [ite_true]
      generalize (if i.forNative then fun _ => none else i.values : Nat → Option Val) = values
      have g' : State.Good { s with on := ⟨i.env, taken w i.home, values, true, false⟩ :: rest } := by
        refine g.of rfl rfl fun k hk => ?_
        simp only [State.all, List.cons_append, List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact .inl (taken_names hw (g.2 i (by simp [State.all, hs])))
        · exact .inr ⟨k, by simp only [State.all, hs, List.cons_append, List.mem_cons]; exact .inr hk, rfl, rfl⟩
      obtain ⟨q, l⟩ := h p _ g'
      rw [q]
      refine ⟨rfl, fun v t ht => ?_⟩
      cases hr : r' p { s with on := ⟨i.env, taken w i.home, values, true, false⟩ :: rest } with
      | none => rw [hr] at ht; cases ht
      | some x =>
        obtain ⟨v', t'⟩ := x
        rw [hr] at ht
        simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        obtain ⟨gt, m⟩ := l _ _ hr
        refine ⟨before_is_good gt i, fun i' rest' e' => ?_, fun e' => by simp [hs] at e', m.2.2⟩
        rw [hs] at e'
        obtain ⟨rfl, rfl⟩ := List.cons.inj e'
        obtain ⟨k, hk, ke, -⟩ := m.1 _ rest rfl
        exact ⟨{ k with waits := i.waits, forNative := i.forNative }, by simp [hk, asBefore], ke, rfl, rfl⟩
    · simp only [he, ite_false]
      have g' : State.Good { s with on := ⟨e, w, fun _ => none, true, false⟩ :: i :: rest } := by
        refine g.of rfl rfl fun j hj => ?_
        simp only [State.all, List.cons_append, List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact .inl hw
        · exact .inr ⟨j, by simpa [State.all, hs] using hj, rfl, rfl⟩
      obtain ⟨q, l⟩ := h p _ g'
      rw [q]
      refine ⟨rfl, fun v t ht => ?_⟩
      cases hr : r' p { s with on := ⟨e, w, fun _ => none, true, false⟩ :: i :: rest } with
      | none => rw [hr] at ht; cases ht
      | some x =>
        obtain ⟨v', t'⟩ := x
        rw [hr] at ht
        simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        obtain ⟨gt, m⟩ := l _ _ hr
        obtain ⟨j, hj, -⟩ := m.1 _ _ rfl
        refine ⟨gt.of rfl rfl fun k hk => .inr ⟨k, ?_, rfl, rfl⟩, ?_⟩
        · simp only [State.all, hj, List.tail_cons] at hk
          simpa [State.all, hj] using Or.inr hk
        · refine ⟨fun i' rest' e' => ⟨i, ?_⟩, fun e' => by simp [hs] at e', m.2.2⟩
          rw [hs] at e'
          obtain ⟨rfl, rfl⟩ := List.cons.inj e'
          exact ⟨by simp [hj], rfl, rfl, rfl⟩

theorem door_agrees {r r' : Run} (h : Agree r r') (w : Word) (p : Prog) {s : State} (g : s.Good) :
    s.door r w p = s.door r' w p ∧ ∀ v t, s.door r' w p = some (v, t) → t.Good ∧ Same s t := by
  unfold State.door
  cases hn : s.names w with
  | none => exact ⟨rfl, fun _ _ h => by cases h⟩
  | some e => exact evaluate_agrees h e (some w) p g fun v hv => by cases hv; exact hn

/-- Where the interpreter that's on lets a closure in, the door leads to the same: into the evaluation that's on, as it is. -/
theorem straight_is_the_door {r r' : Run} (h : Agree r r') (w : Word) (p : Prog) {s : State} (g : s.Good) {i : Interp} {rest : List Interp}
    (hs : s.on = i :: rest) (hl : i.letsIn w = true) : r p s = s.door r' w p := by
  simp only [Interp.letsIn, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
  obtain ⟨⟨hw, h1⟩, h2⟩ := hl
  have hn : s.names w = some i.env := g.2 i (by simp [State.all, hs]) w hw
  have hi : (⟨i.env, taken (some w) i.home, if i.forNative then fun _ => none else i.values, true, false⟩ : Interp) = i := by
    obtain ⟨_, _, _, _, _⟩ := i
    simp_all [taken]
  have hsi : { s with on := i :: rest } = s := by rw [← hs]
  unfold State.door State.evaluate
  simp only [hn, hs, ite_true, hi, hsi]
  obtain ⟨q, l⟩ := h p s g
  rw [q]
  cases hr : r' p s with
  | none => rfl
  | some x =>
    obtain ⟨v, t⟩ := x
    obtain ⟨-, m⟩ := l _ _ hr
    obtain ⟨j, hj, -, a, b⟩ := m.1 i rest hs
    have : asBefore i t.on = t.on := by
      rw [hj, asBefore, ← a, ← b]
    simp only [this]

theorem call_agrees {W : World} {r r' : Run} (h : Agree r r') (f x : Val) {s : State} (g : s.Good) :
    s.call W true r f x = s.call W false r' f x ∧ ∀ v t, s.call W false r' f x = some (v, t) → t.Good ∧ Same s t := by
  unfold State.call
  cases f with
  | num n => exact ⟨rfl, fun _ _ h => by cases h⟩
  | clo a =>
    simp only
    cases s.cell a with
    | none => exact ⟨rfl, fun _ _ h => by cases h⟩
    | some c =>
      cases c with
      | both e => exact ⟨rfl, fun _ _ h => by cases h⟩
      | closure w e c as =>
        simp only
        cases hs : s.on with
        | nil => exact door_agrees h w _ g
        | cons i rest =>
          simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false]
          refine ⟨?_, (door_agrees h w _ g).2⟩
          by_cases hl : i.letsIn w = true
          · simp only [hl, ite_true]
            exact straight_is_the_door h w _ g hs hl
          · simp only [hl, Bool.false_eq_true, ite_false]
            exact (door_agrees h w _ g).1

theorem read_agrees {W : World} {r r' : Run} (h : Agree r r') (k : Nat) {s : State} (g : s.Good) :
    s.read W r k = s.read W r' k ∧ ∀ v t, s.read W r' k = some (v, t) → t.Good ∧ Same s t := by
  unfold State.read
  cases hs : s.on with
  | nil => exact ⟨rfl, fun _ _ h => by cases h⟩
  | cons i rest =>
    simp only
    cases i.values k with
    | some v =>
      refine ⟨rfl, fun v' t ht => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨-, rfl⟩ := ht
      exact ⟨g, Same.refl s⟩
    | none =>
      simp only
      obtain ⟨q, l⟩ := h (W.constant i.env k) s g
      rw [q]
      refine ⟨rfl, fun v t ht => ?_⟩
      cases hr : r' (W.constant i.env k) s with
      | none => rw [hr] at ht; cases ht
      | some x =>
        obtain ⟨v', t'⟩ := x
        rw [hr] at ht
        simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        obtain ⟨gt, m⟩ := l _ _ hr
        obtain ⟨j, hj, a, b, c⟩ := m.1 i rest hs
        refine ⟨gt.of rfl rfl fun k' hk => .inr ?_, fun i' rest' e' => ?_, fun e' => by simp [hs] at e', m.2.2⟩
        · simp only [State.all, hj, List.cons_append, List.mem_cons] at hk
          rcases hk with rfl | hk
          · exact ⟨j, by simp [State.all, hj], rfl, rfl⟩
          · exact ⟨k', by simp only [State.all, hj, List.cons_append, List.mem_cons]; exact .inr hk, rfl, rfl⟩
        · rw [hs] at e'
          obtain ⟨rfl, rfl⟩ := List.cons.inj e'
          exact ⟨{ j with values := put j.values k (some v') }, by simp [hj], a, b, c⟩

/-- Something new in memory changes no name, where nothing was before. -/
theorem names_put {s : State} {a : Nat} (h : s.cell a = none) (x : Cell) {w : Word} {e : Nat} (n : s.names w = some e) :
    State.names { s with cell := put s.cell a (some x) } w = some e := by
  cases w with
  | num m => exact n
  | obj b =>
    have : b ≠ a := by
      rintro rfl
      simp [State.names, h] at n
    simpa [State.names, put, this] using n

theorem homeOf_is_good {W : World} {s t : State} {i : Interp} {w : Word} (g : s.Good) (hi : i ∈ s.all) (h : s.homeOf W i = some (w, t)) :
    t.Good ∧ t.on = s.on ∧ t.others = s.others ∧ t.kept = s.kept ∧ t.names w = some i.env := by
  unfold State.homeOf at h
  split at h
  · simp only at h
    split at h
    · next hn =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have keep : ∀ {w e}, s.names w = some e → State.names { s with numbered := put s.numbered (W.number s.numbered i.env) (some i.env) } w = some e := by
        intro w e n
        cases w with
        | obj b => exact n
        | num m =>
          have : m ≠ W.number s.numbered i.env := by
            rintro rfl
            simp [State.names, hn] at n
          simpa [State.names, put, this] using n
      refine ⟨⟨fun a w e c as hc => keep (g.1 a w e c as hc), fun j hj w hw => keep (g.2 j hj w hw)⟩, rfl, rfl, rfl, ?_⟩
      simp [State.names, put]
    · next e hn =>
      split at h
      · next he =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨g, rfl, rfl, rfl, by simp only [State.names, hn, he]⟩
      · cases h
  · split at h
    · next a ha =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨g, rfl, rfl, rfl, g.2 i hi _ ha⟩
    · simp only at h
      split at h
      · next hn =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨⟨fun a w e c as hc => ?_, fun j hj w hw => names_put hn _ (g.2 j hj w hw)⟩, rfl, rfl, rfl, by simp [State.names, put]⟩
        by_cases ha : a = W.place s.cell
        · simp [put, ha] at hc
        · simp only [put, ha, ite_false] at hc
          exact names_put hn _ (g.1 a w e c as hc)
      · cases h

theorem make_is_good {W : World} {s t : State} {c : Nat} {as : List Val} {v : Val} (g : s.Good) (h : s.make W c as = some (v, t)) :
    t.Good ∧ Same s t := by
  unfold State.make at h
  cases hs : s.on with
  | nil => rw [hs] at h; cases h
  | cons i rest =>
    rw [hs] at h
    simp only at h
    cases hh : s.homeOf W i with
    | none => rw [hh] at h; cases h
    | some x =>
      obtain ⟨w, u⟩ := x
      rw [hh] at h
      simp only at h
      obtain ⟨gu, uon, uoth, ukept, un⟩ := homeOf_is_good g (by simp [State.all, hs]) hh
      split at h
      · next hn =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have keep := fun {w e} => @names_put u (W.place u.cell) hn (.closure w i.env c as) w e
        refine ⟨⟨fun a w' e c' as' hc => ?_, fun j hj w' hw => ?_⟩, fun i' rest' e' => ?_, fun e' => by simp [hs] at e', uoth⟩
        · by_cases ha : a = W.place u.cell
          · simp only [put, ha, ite_true, Option.some.injEq, Cell.closure.injEq] at hc
            obtain ⟨rfl, rfl, -, -⟩ := hc
            exact names_put hn _ un
          · simp only [put, ha, ite_false] at hc
            exact names_put hn _ (gu.1 a w' e c' as' hc)
        · simp only [State.all, List.cons_append, List.mem_cons] at hj
          rcases hj with rfl | hj
          · simp only [Option.some.injEq] at hw
            subst hw
            exact names_put hn _ un
          · exact names_put hn _ (gu.2 j (by simp only [State.all, uon, hs, List.cons_append, List.mem_cons]; exact .inr hj) w' hw)
        · rw [hs] at e'
          obtain ⟨rfl, rfl⟩ := List.cons.inj e'
          exact ⟨{ i with home := some w }, rfl, rfl, rfl, rfl⟩
      · cases h

theorem free_is_good {s t : State} {a : Nat} (g : s.Good) (h : s.free a = some t) : t.Good ∧ Same s t := by
  unfold State.free at h
  have gone : ∀ {w : Word} {e : Nat}, w ≠ .obj a → s.names w = some e → State.names { s with cell := put s.cell a none } w = some e := by
    intro w e hw n
    cases w with
    | num m => exact n
    | obj b =>
      have : b ≠ a := fun h => hw (h ▸ rfl)
      simpa [State.names, put, this] using n
  have old : ∀ {b : Nat} {x : Cell}, put s.cell a none b = some x → s.cell b = some x := by
    intro b x hb
    by_cases h : b = a
    · simp [put, h] at hb
    · simpa [put, h] using hb
  split at h
  · cases h
  · next w e c as hc =>
    simp only [Option.some.injEq] at h
    subst h
    have ne : ∀ {w' : Word} {e' : Nat}, s.names w' = some e' → w' ≠ .obj a := by
      rintro w' e' n rfl
      simp [State.names, hc] at n
    exact ⟨⟨fun b w' e' c' as' hb => gone (ne (g.1 b w' e' c' as' (old hb))) (g.1 b w' e' c' as' (old hb)),
      fun j hj w' hw => gone (ne (g.2 j hj w' hw)) (g.2 j hj w' hw)⟩, Same.refl s⟩
  · split at h
    · next hu =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨⟨fun b w' e' c' as' hb => gone (hu.1 b w' e' c' as' (old hb)) (g.1 b w' e' c' as' (old hb)),
        fun j hj w' hw => gone (fun h => hu.2 j hj (h ▸ hw)) (g.2 j hj w' hw)⟩, Same.refl s⟩
    · cases h

theorem bind_agrees {r r' : Run} (h : Agree r r') {x y : Option (Val × State)} {s : State} (next : Val → Prog) (hxy : x = y)
    (post : ∀ v t, y = some (v, t) → t.Good ∧ Same s t) :
    (x.bind fun (v, t) => r (next v) t) = (y.bind fun (v, t) => r' (next v) t) ∧
      ∀ v t, (y.bind fun (v, t) => r' (next v) t) = some (v, t) → t.Good ∧ Same s t := by
  subst hxy
  cases x with
  | none => exact ⟨rfl, fun _ _ h => by cases h⟩
  | some z =>
    obtain ⟨v, t⟩ := z
    obtain ⟨gt, st⟩ := post v t rfl
    obtain ⟨q, l⟩ := h (next v) t gt
    exact ⟨q, fun v' t' ht => ⟨(l v' t' ht).1, st.trans (l v' t' ht).2⟩⟩

theorem runs_agree (W : World) (n : Nat) : Agree (run W true n) (run W false n) := by
  induction n with
  | zero => exact fun p s _ => ⟨rfl, fun _ _ h => by cases h⟩
  | succ n ih =>
    intro p s g
    cases p with
    | ret v =>
      refine ⟨rfl, fun v' t h => ?_⟩
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨g, Same.refl s⟩
    | read k next =>
      obtain ⟨q, l⟩ := read_agrees (W := W) ih k g
      exact bind_agrees ih next q l
    | count next =>
      have g' : State.Good { s with world := s.world + 1 } := g.of rfl rfl fun j hj => .inr ⟨j, hj, rfl, rfl⟩
      exact ih (next s.world) _ g'
    | make c as next => exact bind_agrees ih next rfl fun v t h => make_is_good g h
    | call f x next =>
      obtain ⟨q, l⟩ := call_agrees (W := W) ih f x g
      exact bind_agrees ih next q l
    | task f x next =>
      simp only [run]
      generalize hthere : ({ s with on := [], others := s.on ++ (s.others ++ s.kept.toList), kept := s.pool[W.thread s.pool]?, pool := s.pool.eraseIdx (W.thread s.pool) } : State) = there
      have g' : there.Good := by
        subst hthere
        refine g.of rfl rfl fun j hj => .inr ⟨j, ?_, rfl, rfl⟩
        simp only [State.all, List.nil_append, List.mem_append, Option.mem_toList] at hj ⊢
        rcases hj with (h | h | h) | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (List.mem_of_getElem? h)))
        · exact .inr (.inr (.inr (List.mem_of_mem_eraseIdx h)))
      obtain ⟨q, l⟩ := call_agrees (W := W) ih f x g'
      rw [q]
      cases hr : there.call W false (run W false n) f x with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some z =>
        obtain ⟨v, t⟩ := z
        obtain ⟨gt, -, -, ho⟩ := l v t hr
        have gt' : State.Good { t with on := s.on, others := s.others, kept := s.kept, pool := t.kept.toList ++ t.pool } := by
          refine gt.of rfl rfl fun j hj => .inr ⟨j, ?_, rfl, rfl⟩
          simp only [State.all, List.mem_append, ho, ← hthere] at hj ⊢
          rcases hj with h | h | h | h | h
          · exact .inr (.inl (.inl h))
          · exact .inr (.inl (.inr (.inl h)))
          · exact .inr (.inl (.inr (.inr h)))
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
        obtain ⟨q', l'⟩ := ih (next v) _ gt'
        refine ⟨q', fun v' t' ht => ⟨(l' v' t' ht).1, ?_⟩⟩
        exact Same.trans ⟨fun i rest e => ⟨i, e, rfl, rfl, rfl⟩, id, rfl⟩ (l' v' t' ht).2
    | evaluate e p next =>
      obtain ⟨q, l⟩ := evaluate_agrees ih e none p g fun v hv => by cases hv
      exact bind_agrees ih next q l
    | within waits forNative p next =>
      simp only [run]
      cases hs : s.on with
      | nil =>
        obtain ⟨q, l⟩ := ih p s g
        exact bind_agrees ih next q l
      | cons i rest =>
        simp only
        have g' : State.Good { s with on := { i with waits, forNative } :: rest } := by
          refine g.of rfl rfl fun k hk => .inr ?_
          simp only [State.all, List.cons_append, List.mem_cons] at hk
          rcases hk with rfl | hk
          · exact ⟨i, by simp [State.all, hs], rfl, rfl⟩
          · exact ⟨k, by simp only [State.all, hs, List.cons_append, List.mem_cons]; exact .inr hk, rfl, rfl⟩
        obtain ⟨q, l⟩ := ih p _ g'
        rw [q]
        cases hr : run W false n p { s with on := { i with waits, forNative } :: rest } with
        | none => exact ⟨rfl, fun _ _ h => by cases h⟩
        | some z =>
          obtain ⟨v, t⟩ := z
          obtain ⟨gt, m⟩ := l v t hr
          obtain ⟨q', l'⟩ := ih (next v) _ (before_is_good gt i)
          have st : Same s { t with on := asBefore i t.on } := by
            refine ⟨fun i' rest' e' => ?_, fun e' => by simp [hs] at e', m.2.2⟩
            rw [hs] at e'
            obtain ⟨rfl, rfl⟩ := List.cons.inj e'
            obtain ⟨k, hk, ke, -⟩ := m.1 _ _ rfl
            exact ⟨{ k with waits := i.waits, forNative := i.forNative }, by simp [hk, asBefore], ke, rfl, rfl⟩
          exact ⟨q', fun v' t' ht => ⟨(l' v' t' ht).1, st.trans (l' v' t' ht).2⟩⟩
    | free a next =>
      simp only [run]
      cases hf : s.free a with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some t =>
        obtain ⟨gt, st⟩ := free_is_good g hf
        obtain ⟨q, l⟩ := ih next t gt
        exact ⟨q, fun v' t' ht => ⟨(l v' t' ht).1, st.trans (l v' t' ht).2⟩⟩

/-- And the straight way is the one that's taken: the evaluation that made a closure lets it in, and all others that were made in it. -/
theorem who_made_a_closure_lets_it_in {W : World} {s t : State} {i : Interp} {rest : List Interp} {c : Nat} {as : List Val} {v : Val}
    (hs : s.on = i :: rest) (hw : i.waits = true) (hn : i.forNative = false) (h : s.make W c as = some (v, t)) :
    ∃ a w j, v = .clo a ∧ t.cell a = some (.closure w i.env c as) ∧ t.on = j :: rest ∧ j.letsIn w = true ∧
      (W.session = false → ∀ w', i.home = some (.obj w') → w = .obj w') := by
  simp only [State.make, hs] at h
  cases hh : s.homeOf W i with
  | none => simp [hh] at h
  | some x =>
    obtain ⟨w, u⟩ := x
    simp only [hh] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨_, w, { i with home := some w }, rfl, by simp [put], rfl, by simp [Interp.letsIn, hw, hn], fun hW w' hw' => ?_⟩
      simp only [State.homeOf, hW, hw', Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hh
      exact hh.1.symm
    · cases h

/-- Whoever is let in by the door is in an evaluation that lets the same word in: the next closure with it goes straight in there. -/
theorem who_came_by_the_door_goes_straight_in_the_next_time {s : State} {w : Word} {e : Nat} (hn : s.names w = some e) :
    ∃ (t : State) (back : State → State) (i : Interp) (rest : List Interp), t.on = i :: rest ∧ i.env = e ∧ i.letsIn w = true ∧
      ∀ (r : Run) (p : Prog), s.door r w p = (r p t).map fun (v, u) => (v, back u) := by
  unfold State.door State.evaluate
  simp only [hn]
  cases hs : s.on with
  | nil =>
    let i : Interp := ⟨e, some w, fun _ => none, true, false⟩
    refine ⟨{ s with on := [i], kept := none }, fun t => { t with on := [], kept := t.on.head? }, i, [], rfl, rfl, by simp [Interp.letsIn, i],
      fun r p => ?_⟩
    simp only [taken]
    cases r p _ <;> rfl
  | cons j rest =>
    by_cases he : j.env = e
    · let i : Interp := ⟨e, some w, if j.forNative then fun _ => none else j.values, true, false⟩
      refine ⟨{ s with on := i :: rest }, fun t => { t with on := asBefore j t.on }, i, rest, rfl, rfl, by simp [Interp.letsIn, i], fun r p => ?_⟩
      simp only [he, ite_true, taken]
      cases r p _ <;> rfl
    · let i : Interp := ⟨e, some w, fun _ => none, true, false⟩
      refine ⟨{ s with on := i :: j :: rest }, fun t => { t with on := t.on.tail }, i, j :: rest, rfl, rfl, by simp [Interp.letsIn, i], fun r p => ?_⟩
      simp only [he, ite_false]
      cases r p _ <;> rfl

/-- Before anything runs. -/
def nothing : State := ⟨fun _ => none, fun _ => none, [], [], none, [], 0⟩

/-- **Every program does the same whether its closures go straight in or through the door each time:** what it gives, and what lies in memory after it.
For any functions and constants, whatever the allocator and the session choose, and as deep as one likes. -/
theorem straight_in_is_through_the_door (W : World) (n : Nat) (p : Prog) : run W true n p nothing = run W false n p nothing :=
  (runs_agree W n p nothing ⟨fun _ _ _ _ _ h => by simp [nothing] at h, fun _ h => by simp [nothing, State.all] at h⟩).1

/-- And as long as a closure is there, what it holds stands for the environment that it was made in. -/
theorem a_closure_holds_where_it_was_made (W : World) (n : Nat) (p : Prog) {v : Val} {t : State} (h : run W true n p nothing = some (v, t))
    {a : Nat} {w : Word} {e c : Nat} {as : List Val} (ha : t.cell a = some (.closure w e c as)) : t.names w = some e := by
  have g : nothing.Good := ⟨fun _ _ _ _ _ h => by simp [nothing] at h, fun _ h => by simp [nothing, State.all] at h⟩
  have h' := (runs_agree W n p nothing g).1 ▸ h
  exact ((runs_agree W n p nothing g).2 v t h').1.1 a w e c as ha

end ClosuresAtHome

#print axioms ClosuresAtHome.straight_in_is_through_the_door
#print axioms ClosuresAtHome.a_closure_holds_where_it_was_made
#print axioms ClosuresAtHome.who_made_a_closure_lets_it_in
#print axioms ClosuresAtHome.who_came_by_the_door_goes_straight_in_the_next_time
