/-!
# Initializers that have run are asked for nothing (spec 044 FR18)

As an import comes to a module, Lean looks for the module's native initializer (`runModInit`) and calls it. That of a module of Lean's own library ran as the
process began, so it returns at once: by a flag of its own, which it sets as it begins the first time. Mathlib's modules have 1,074 of Lean's own among
their imports in the middle, and each was asked again, for each phase, in every import.

Now the process remembers which modules' initializers were called and had come back without an error, and an import passes them over. What's proved:
**where the table says so, asking has exactly the outcomes that doing nothing has** (`as_asked`), at every point of every history: whatever other threads do
meanwhile, and whatever was asked before. The same for a module that has no initializer at all, of which an import only notes that it has it (`noted`), or nothing if
it's one of Lean's.

* `once_run`: after a call that came back without an error, the flag of each function that was called is set, and nothing sets one back.
* `again`: a call of functions whose flags are set does nothing.
* `is_right`: what the table says is so, by the generation that it says it for.

What's taken for granted, and where it's from:

* **A function's flag is set once it's called, and nobody sets it back** (`Program`). An initializer that's put off returns without its flag (spec 031 FR85). That's
  only while a program begins, and nothing is noted of a module that was asked then.
* **Which functions the process finds for a module goes by the generation** (`Import.finds`): which libraries it has loaded, and which regions were freed, since the
  module's data stands for the module there. A number is counted up after each load and at each freeing. A thread that asks takes the number before it asks,
  and what it found is noted only where the number is still the same.
* A module is known by its data and by its name, since one file can be two modules by two directories of the search path; and by what the import asks of it (which phases).
* On Lean 4.37 asking a module also gives whether it has no native code (`hasNonNativeImport`): a module that imports such a one has none either, and isn't asked by the table.
  One of Lean's own always has some, as in official Lean; one that's noted as having no initializer at all has none. Both ways say the same, and it goes by the same key.

| here | in the code | as read |
|---|---|---|
| `Program`, `Runs.first`, `Runs.again`: a module's runtime initializer | `ports/slean-leanobj/src/port.rs` `run_runtime` | `b87928cd` |
| the same for `meta` | `ports/slean-leanobj/src/port.rs` `run_meta` | `86b8c6c0` |
| the same of both, with the imports' | `ports/slean-leanobj/src/port.rs` `run_init` | `9ff0bcd0` |
| the same where it's put off | `ports/slean-leanobj/src/port.rs` `defer_now` | `ea3c534b` |
| the same of what slean's compiler makes of `Init` and `Std` | `engines/slean-ir/src/jit/aot.rs` `init_fn` | `b77646ec` |
| the same of a module whose initializer nothing needs: it does nothing, the first time as later | `engines/slean-rt-core/src/init.rs` `slean_noop_module_initializer` | `f421ce50` |
| `Import.finds`: by its name, and whose it is | `ports/slean-ir-capi/src/lib.rs` `run_mod_init` | `64dce02e` |
| the same: the name | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `run_native_init` | `fb40eae2` |
| `Asks`: a module without the table; `found`: what's worth a note | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `run_init_attr_for_mod_inits` | `cc0ce67a` |
| `Step.asks`: the number is taken before | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `run_init_attr_for_mod` | `721be6a8` |
| `Step.notes` | `engines/slean-base/src/natives.rs` `KnownInits::note` | `5603b334` |
| `System.says` | `engines/slean-base/src/natives.rs` `KnownInits::with` | `7d5bdd45` |
| `System.now` | `engines/slean-base/src/natives.rs` `generation` | `4aa3dd75` |
| `Step.moves`: the number is another once the initializers of a library or of compiled code are found | `engines/slean-ir/src/abi.rs` `load_library` | `d155b8d9` |
| the same | `ports/slean-ir-capi/src/dynlib.rs` `lean_dynlib_load` | `6131d08a` |
| the same | `engines/slean-ir/src/abi.rs` `register_symbol` | `b90371db` |
| the same: those of a package that the program hid | `engines/slean-ir/src/abi.rs` `reveal_package` | `0888615f` |
| the same: a region is freed | `engines/slean-base/src/regions.rs` `count_freed` | `b1c47748` |
| `Key` | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `idle_key` | `339c62f9` |
| `Skips`: what an import does with one of the table, and what it says of its native code | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `Idle::passes_over` | `bc1c9235` |
| who asks the table | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `run_init_attrs` | `15c7ad15` |
-/

namespace InitializersThatRan

variable {Fn Key W Err : Type}

/-- The process: whose flags are set, and everything else that an initializer or an import can see or change. -/
structure State (Fn W : Type) where
  ran : Fn → Bool
  rest : W

/-- Nothing that had run hasn't now. -/
def Grows (s t : State Fn W) : Prop := ∀ f, s.ran f = true → t.ran f = true

theorem Grows.refl (s : State Fn W) : Grows s s := fun _ h => h
theorem Grows.trans {s t u : State Fn W} (a : Grows s t) (b : Grows t u) : Grows s u := fun f h => b f (a f h)

/-- What an initializer does, one thing after the other: it calls another one, or does something of its own. -/
inductive Doing (Fn W Err : Type) where
  | call (f : Fn)
  | own (h : State Fn W → Except Err Unit × State Fn W)

/-- slean's native initializers, and what other threads do meanwhile. -/
structure Program (Fn W Err : Type) where
  /-- What each does the first time, behind the setting of its flag. -/
  body : Fn → List (Doing Fn W Err)
  others : State Fn W → State Fn W → Prop
  own_grows : ∀ {f h}, .own h ∈ body f → ∀ s, Grows s (h s).2
  others_grow : ∀ {s t}, others s t → Grows s t

section
variable [DecidableEq Fn]

/-- The flag of `f` is set. -/
def State.mark (s : State Fn W) (f : Fn) : State Fn W := { s with ran := fun g => g = f || s.ran g }

/-- Only other threads did something from `s` to `t`. -/
inductive Meanwhile (P : Program Fn W Err) : State Fn W → State Fn W → Prop
  | nothing {s} : Meanwhile P s s
  | then {s t u} : P.others s t → Meanwhile P t u → Meanwhile P s u

/-- `l`, one after the other, from `s` on: it ends with `r` in `t`. A call returns at once where the flag is set. -/
inductive Runs (P : Program Fn W Err) :
    List (Doing Fn W Err) → State Fn W → Except Err Unit → State Fn W → Prop
  | done {s} : Runs P [] s (.ok ()) s
  | meanwhile {l s t u r} : P.others s t → Runs P l t r u → Runs P l s r u
  | again {f l s t r} : s.ran f = true → Runs P l s r t → Runs P (.call f :: l) s r t
  | first {f l s t u r} : s.ran f = false → Runs P (P.body f) (s.mark f) (.ok ()) t → Runs P l t r u →
      Runs P (.call f :: l) s r u
  | fails {f l s t e} : s.ran f = false → Runs P (P.body f) (s.mark f) (.error e) t →
      Runs P (.call f :: l) s (.error e) t
  | own {h l s t u r} : h s = (.ok (), t) → Runs P l t r u → Runs P (.own h :: l) s r u
  | ownFails {h l s t e} : h s = (.error e, t) → Runs P (.own h :: l) s (.error e) t

/-- A list of doings none of which sets a flag back. -/
def Fine (l : List (Doing Fn W Err)) : Prop := ∀ h, .own h ∈ l → ∀ s, Grows s (h s).2

theorem mark_grows (s : State Fn W) (f : Fn) : Grows s (s.mark f) := by
  intro g h; simp [State.mark, h]

theorem runs_grow {P : Program Fn W Err} {l s r t} (h : Runs P l s r t) (fine : Fine l) : Grows s t := by
  induction h with
  | done => exact Grows.refl _
  | meanwhile o _ ih => exact (P.others_grow o).trans (ih fine)
  | again _ _ ih => exact ih fun h m => fine h (.tail _ m)
  | first _ _ _ ih ih' =>
    exact (mark_grows _ _).trans ((ih fun _ m => P.own_grows m).trans (ih' fun h m => fine h (.tail _ m)))
  | fails _ _ ih => exact (mark_grows _ _).trans (ih fun _ m => P.own_grows m)
  | @own _ _ s _ _ _ e _ ih =>
    have g := fine _ (.head _) s
    rw [e] at g
    exact g.trans (ih fun h m => fine h (.tail _ m))
  | @ownFails _ _ s _ _ e =>
    have g := fine _ (.head _) s
    rw [e] at g
    exact g

/-- The calls of `fs`. -/
def calls (fs : List Fn) : List (Doing Fn W Err) := fs.map .call

omit [DecidableEq Fn] in
theorem calls_fine (fs : List Fn) : Fine (calls fs : List (Doing Fn W Err)) := by
  intro h m
  simp [calls] at m

/-- **After calls that all came back without an error, all of these have run.** -/
theorem once_run {P : Program Fn W Err} {fs s t} (h : Runs P (calls fs) s (.ok ()) t) :
    ∀ f ∈ fs, t.ran f = true := by
  generalize el : calls fs = l at h
  generalize er : (Except.ok () : Except Err Unit) = r at h
  induction h generalizing fs with
  | done => intro f m; cases fs <;> simp_all [calls]
  | meanwhile _ _ ih => exact ih el er
  | @again g l s t r set rest ih =>
    match fs, el with
    | f :: fs, el =>
      obtain ⟨rfl, rest_is⟩ : f = g ∧ calls fs = l := by simpa [calls] using el
      clear el
      intro f' m
      rcases List.mem_cons.mp m with rfl | m
      · exact runs_grow rest (rest_is ▸ calls_fine fs) _ set
      · exact ih rest_is er f' m
  | @first g l s t u r _ body rest _ ih =>
    match fs, el with
    | f :: fs, el =>
      obtain ⟨rfl, rest_is⟩ : f = g ∧ calls fs = l := by simpa [calls] using el
      clear el
      intro f' m
      rcases List.mem_cons.mp m with rfl | m
      · refine runs_grow rest (rest_is ▸ calls_fine fs) _ (runs_grow body (fun _ m => P.own_grows m) _ ?_)
        simp [State.mark]
      · exact ih rest_is er f' m
  | fails => cases er
  | own => cases fs <;> simp [calls] at el
  | ownFails => cases er

omit [DecidableEq Fn] in
theorem Meanwhile.trans {P : Program Fn W Err} {s t u} (a : Meanwhile P s t) (b : Meanwhile P t u) : Meanwhile P s u := by
  induction a with
  | nothing => exact b
  | «then» o _ ih => exact .then o (ih b)

omit [DecidableEq Fn] in
theorem meanwhile_grows {P : Program Fn W Err} {s t} (h : Meanwhile P s t) : Grows s t := by
  induction h with
  | nothing => exact Grows.refl _
  | «then» o _ ih => exact (P.others_grow o).trans ih

/-- **Calls of what has run have the outcomes that doing nothing has.** -/
theorem again {P : Program Fn W Err} {fs s r t} (ran : ∀ f ∈ fs, s.ran f = true) :
    Runs P (calls fs) s r t ↔ r = .ok () ∧ Meanwhile P s t := by
  constructor
  · intro h
    generalize el : calls fs = l at h
    induction h generalizing fs with
    | done => exact ⟨rfl, .nothing⟩
    | meanwhile o _ ih =>
      have ⟨a, b⟩ := ih (fun f m => P.others_grow o f (ran f m)) el
      exact ⟨a, .then o b⟩
    | again _ _ ih =>
      match fs, el with
      | f :: fs, el =>
        simp only [calls, List.map_cons, List.cons.injEq] at el
        exact ih (fun f m => ran f (.tail _ m)) el.2
    | first no | fails no =>
      match fs, el with
      | f :: fs, el =>
        simp only [calls, List.map_cons, List.cons.injEq, Doing.call.injEq] at el
        obtain ⟨rfl, _⟩ := el
        simp [ran _ (.head _)] at no
    | own | ownFails => cases fs <;> simp [calls] at el
  · rintro ⟨rfl, h⟩
    induction h with
    | nothing =>
      induction fs with
      | nil => exact .done
      | cons f fs ih => exact .again (ran f (.head _)) (ih fun g m => ran g (.tail _ m))
    | «then» o _ ih => exact .meanwhile o (ih fun f m => P.others_grow o f (ran f m))

/-! ## The table -/

/-- What an import does with a module that it needn't ask: it notes that it has it, or nothing. -/
inductive Idle where
  | noted
  | passedOver
  deriving DecidableEq

/-- What the process finds for a module, for the phases that an import asks for. -/
inductive Finds (Fn W Err : Type) where
  /-- No native initializer, and no `[init]` entries. -/
  | none
  /-- Those of slean's own. -/
  | leans (f : Fn) (fs : List Fn)
  /-- Anything else: a library's, or entries that the interpreter runs. -/
  | other (l : List (Doing Fn W Err))

structure Import (Fn Key W Err : Type) where
  finds : Nat → Key → Finds Fn W Err
  other_fine : ∀ {g k l}, finds g k = .other l → Fine l
  /-- Whether it's one of Lean's library, by its name and as no package's. -/
  ofLeans : Key → Bool
  /-- An import has the module: it notes that (`note_module_inits`). -/
  notes : Key → State Fn W → State Fn W
  notes_grow : ∀ k s, Grows s (notes k s)

/-- What an import notes of a module that has nothing to initialize: of one of Lean's nothing. -/
def Import.idle (I : Import Fn Key W Err) (k : Key) (s : State Fn W) : State Fn W :=
  if I.ofLeans k then s else I.notes k s

/-- Without the table: an import comes to the module `k`. -/
def Asks (P : Program Fn W Err) (I : Import Fn Key W Err) (g : Nat) (k : Key) (s : State Fn W)
    (r : Except Err Unit) (t : State Fn W) : Prop :=
  match I.finds g k with
  | .none => ∃ u, Meanwhile P s u ∧ r = .ok () ∧ Meanwhile P (I.idle k u) t
  | .leans f fs => Runs P (calls (f :: fs)) s r t
  | .other l => Runs P l s r t

/-- With it: what an import does where the table says `i`. -/
def Skips (P : Program Fn W Err) (I : Import Fn Key W Err) (i : Idle) (k : Key) (s : State Fn W)
    (r : Except Err Unit) (t : State Fn W) : Prop :=
  match i with
  | .noted => ∃ u, Meanwhile P s u ∧ r = .ok () ∧ Meanwhile P (I.notes k u) t
  | .passedOver => r = .ok () ∧ Meanwhile P s t

/-- What's found of a module that was asked, if that's worth a note. -/
def found (ofLeans : Bool) (f : Finds Fn W Err) (r : Except Err Unit) : Option Idle :=
  match f, r with
  | .none, .ok _ => some (if ofLeans then .passedOver else .noted)
  | .leans .., .ok _ => if ofLeans then some .passedOver else none
  | _, _ => none

structure System (Fn Key W : Type) where
  state : State Fn W
  /-- `IdleModules::now`. -/
  now : Nat
  /-- The table, each with the generation that it's of. -/
  table : Key → Option (Nat × Idle)
  /-- What threads have found and not noted yet, with the generation from before they asked. -/
  carried : List (Key × Nat × Idle)

/-- What the table says now. -/
def System.says (y : System Fn Key W) (k : Key) : Option Idle :=
  match y.table k with
  | some (g, i) => if g = y.now then some i else none
  | none => none

variable [DecidableEq Key]

inductive Step (P : Program Fn W Err) (I : Import Fn Key W Err) : System Fn Key W → System Fn Key W → Prop
  /-- An import comes to a module that the table says something of. -/
  | skips {y k i r t} : y.says k = some i → Skips P I i k y.state r t → Step P I y { y with state := t }
  /-- One that it doesn't. (The number is taken before the module is asked.) -/
  | asks {y k r t} : Asks P I y.now k y.state r t →
      Step P I y { y with state := t, carried := (match found (I.ofLeans k) (I.finds y.now k) r with
        | some i => (k, y.now, i) :: y.carried
        | none => y.carried) }
  /-- A thread notes what it found, unless the number is another by now. -/
  | notes {y k g i} : (k, g, i) ∈ y.carried → g = y.now →
      Step P I y { y with table := fun k' => if k' = k then some (g, i) else y.table k' }
  /-- A library is loaded, or a region freed: the number is another, which it never was before. -/
  | moves {y n} : y.now < n → Step P I y { y with now := n }
  | others {y t} : P.others y.state t → Step P I y { y with state := t }

/-- That the table may say `i` of `k` at the generation `g`. -/
def Right (I : Import Fn Key W Err) (s : State Fn W) (g : Nat) (k : Key) (i : Idle) : Prop :=
  match i with
  | .noted => I.finds g k = .none ∧ I.ofLeans k = false
  | .passedOver => (I.finds g k = .none ∧ I.ofLeans k = true) ∨ ∃ f fs, I.finds g k = .leans f fs ∧ ∀ h ∈ f :: fs, s.ran h = true

omit [DecidableEq Fn] [DecidableEq Key] in
theorem Right.grows {I : Import Fn Key W Err} {s t : State Fn W} {g k i} (a : Grows s t) (h : Right I s g k i) :
    Right I t g k i := by
  cases i with
  | noted => exact h
  | passedOver =>
    rcases h with h | ⟨f, fs, e, ran⟩
    · exact .inl h
    · exact .inr ⟨f, fs, e, fun h m => a h (ran h m)⟩

structure Inv (I : Import Fn Key W Err) (y : System Fn Key W) : Prop where
  table : ∀ {k g i}, y.table k = some (g, i) → Right I y.state g k i
  carried : ∀ {k g i}, (k, g, i) ∈ y.carried → Right I y.state g k i

omit [DecidableEq Fn] [DecidableEq Key] in
theorem skips_grow {P : Program Fn W Err} {I : Import Fn Key W Err} {i k s r t} (h : Skips P I i k s r t) : Grows s t := by
  cases i with
  | noted =>
    obtain ⟨u, a, _, b⟩ := h
    exact (meanwhile_grows a).trans ((I.notes_grow k u).trans (meanwhile_grows b))
  | passedOver => exact meanwhile_grows h.2

omit [DecidableEq Fn] [DecidableEq Key] in
theorem idle_grows (I : Import Fn Key W Err) (k : Key) (s : State Fn W) : Grows s (I.idle k s) := by
  unfold Import.idle
  split
  · exact Grows.refl s
  · exact I.notes_grow k s

omit [DecidableEq Key] in
theorem asks_grow {P : Program Fn W Err} {I : Import Fn Key W Err} {g k s r t} (h : Asks P I g k s r t) : Grows s t := by
  unfold Asks at h
  split at h
  · obtain ⟨u, a, _, b⟩ := h
    exact (meanwhile_grows a).trans ((idle_grows I k u).trans (meanwhile_grows b))
  · exact runs_grow h (calls_fine _)
  · next e => exact runs_grow h (I.other_fine e)

theorem Inv.step {P : Program Fn W Err} {I : Import Fn Key W Err} {y z : System Fn Key W} (h : Inv I y)
    (st : Step P I y z) : Inv I z := by
  cases st with
  | skips _ a =>
    exact ⟨fun m => (h.table m).grows (skips_grow a), fun m => (h.carried m).grows (skips_grow a)⟩
  | @asks k r t a =>
    refine ⟨fun m => (h.table m).grows (asks_grow a), fun {k' g i} m => ?_⟩
    dsimp only at m ⊢
    split at m
    · next i' e =>
      rcases List.mem_cons.mp m with e' | m
      · cases e'
        unfold found at e
        split at e
        · next e₁ =>
          cases e
          split
          · next l => exact .inl ⟨e₁, l⟩
          · next l => exact ⟨e₁, by simpa using l⟩
        · next f fs _ e₁ =>
          split at e
          · cases e
            unfold Asks at a
            rw [e₁] at a
            exact .inr ⟨f, fs, e₁, once_run a⟩
          · cases e
        · cases e
      · exact (h.carried m).grows (asks_grow a)
    · exact (h.carried m).grows (asks_grow a)
  | @notes k g i m e =>
    refine ⟨fun {k' g' i'} n => ?_, h.carried⟩
    dsimp only at n
    split at n
    · next e' => cases n; subst e'; exact h.carried m
    · exact h.table n
  | moves => exact ⟨h.table, h.carried⟩
  | others o =>
    exact ⟨fun m => (h.table m).grows (P.others_grow o), fun m => (h.carried m).grows (P.others_grow o)⟩

inductive Reached (P : Program Fn W Err) (I : Import Fn Key W Err) : System Fn Key W → Prop
  | begins {s n} : Reached P I { state := s, now := n, table := fun _ => none, carried := [] }
  | goes {y z} : Reached P I y → Step P I y z → Reached P I z

theorem is_right {P : Program Fn W Err} {I : Import Fn Key W Err} {y} (h : Reached P I y) : Inv I y := by
  induction h with
  | begins => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | goes _ st ih => exact ih.step st

/-- **Where the table says something of a module, an import that goes by it has exactly the outcomes of one that asks the module.** -/
theorem as_asked {P : Program Fn W Err} {I : Import Fn Key W Err} {y : System Fn Key W} (h : Reached P I y) {k i r t}
    (says : y.says k = some i) : Skips P I i k y.state r t ↔ Asks P I y.now k y.state r t := by
  unfold System.says at says
  split at says
  · next g i' e =>
    split at says
    · next now =>
      cases says
      subst now
      have right := (is_right h).table e
      cases i with
      | noted =>
        have ⟨e, l⟩ := right
        simp only [Skips, Asks, e, Import.idle, l]
        exact Iff.rfl
      | passedOver =>
        rcases right with ⟨e, l⟩ | ⟨f, fs, e, ran⟩
        · simp only [Skips, Asks, e, Import.idle, l, ite_true]
          exact ⟨fun ⟨a, b⟩ => ⟨_, .nothing, a, b⟩, fun ⟨_, a, b, c⟩ => ⟨b, a.trans c⟩⟩
        · simp only [Skips, Asks, e]
          exact (again ran).symm
    · cases says
  · cases says

end

/-! ## Controls: what goes wrong without -/
namespace Controls

/-- One initializer, which puts up a counter. -/
def count : Program Unit Nat Unit where
  body _ := [.own fun s => (.ok (), { s with rest := s.rest + 1 })]
  others _ _ := False
  own_grows := by
    intro f h m s
    simp only [List.mem_singleton, Doing.own.injEq] at m
    subst m
    exact fun _ h => h
  others_grow h := h.elim

/-- **A module whose initializer hasn't run mustn't be passed over:** asked, it does something. -/
theorem not_before_it_ran :
    ∃ t, Runs count (calls [()]) ⟨fun _ => false, 0⟩ (.ok ()) t ∧ ¬ Meanwhile count ⟨fun _ => false, 0⟩ t := by
  refine ⟨⟨fun _ => true, 1⟩, .first rfl (.own rfl .done) ?_, ?_⟩
  · have e : (⟨fun _ => true, 1⟩ : State Unit Nat)
        = { (State.mark ⟨fun _ => false, 0⟩ ()) with rest := 0 + 1 } := by
      simp [State.mark]
    rw [e]
    exact .done
  · intro h
    generalize es : (⟨fun _ => false, 0⟩ : State Unit Nat) = s at h
    cases h with
    | nothing => exact absurd (congrArg (fun s : State Unit Nat => s.rest) es) (by decide)
    | «then» o _ => exact o

/-- **Nor one that a library has given another initializer since:** what was found at one number says nothing at the next. -/
theorem not_after_a_load :
    ∃ (I : Import Unit Unit Nat Unit) (s : State Unit Nat),
      Right I s 0 () .passedOver ∧ ¬ Right I s 1 () .passedOver := by
  refine ⟨⟨fun g _ => if g = 0 then .none else .leans () [], ?_, fun _ => true, fun _ s => s, fun _ s => Grows.refl s⟩, ⟨fun _ => false, 0⟩, .inl ⟨rfl, rfl⟩, ?_⟩
  · intro g k l h
    split at h <;> cases h
  · rintro (⟨h, _⟩ | ⟨f, fs, _, ran⟩)
    · cases h
    · exact absurd (ran f (.head _)) (by simp)

end Controls

#print axioms once_run
#print axioms again
#print axioms is_right
#print axioms as_asked
#print axioms Controls.not_before_it_ran
#print axioms Controls.not_after_a_load

end InitializersThatRan
