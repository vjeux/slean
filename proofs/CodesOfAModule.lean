/-!
# The codes of an imported module, kept for all files that have the same of it, and found ahead of an import's evaluations (spec 015 FR36, FR128)

A file asks for the code of a function by its name. Which of its imports has the name is the file's to say. What that import has for the
name goes by what the file has of it, `Had`: the module's data and its IR declarations, each by the address of an object that stays as it
is, its world (FR73) and whether it's of Lean's own library. Each file worked it out again: whether the module has a name twice, whether the
function is one of two, and its code. Now the first file that asks keeps it for the others.

`found_is_own`: whatever is kept, a file gets what it would find itself. `stays_right`: what a file finds is kept rightly, whoever keeps something
meanwhile, and so by any number of files (`all_right`). Controls: kept by the name alone it would be wrong, and by the world alone, too.

What stands behind `File.Fits` and isn't proved here: that the answers go by nothing else than `Had`. They're read from the module's two objects,
which are persistent, and from what the world is of: the modules that this one imports, directly and through others, and the names that it shares
with another one (`worlds` compares all that whole). A module that the run loaded as a library has its codes there, and none of them is kept. And
that no address is another object's later: once a region is released, everything kept is forgotten, and what an answer was found with stays until
then (`ByAddr`, spec 003 FR17).

**Files that begin with one import** (spec 033 FR2). What one of them has found is there for the others, so long as it's a code: `each_file_is_told_its_own`. Control: that a name has no code may not be there for all, since it can be one file's own.

**Ahead of the import.** At its end an import evaluates what the entries of `syntax`, `macro` and `elab` declarations name, and runs what `initialize` declarations name. Threads that have nothing else to do
look for the code of all that from the moment on that the import has its entries, through what each body names, and read these bodies. `ahead_changes_nothing`: whatever they look for, however far they get and
whatever other files do meanwhile, the import is told what it would find alone, one name after the other, and ends with the error with which it would end alone, if a file that it needs can't be read. Two controls:
an error that ends the run where nobody needs what can't be read is another end, and so is an answer that's noted of such a file.

What that takes from the code:

* **What's found goes by the imports alone**, and these are there before anybody looks: which module has a name, each module's data and its IR declarations, the worlds, which modules are Lean's own, the libraries that
  the run had loaded as the import began. An initializer, which can put other extensions into Lean's list and give them other names, changes none of it: a declaration is looked for in the entries that the modules'
  `.ir` files have (or their `.olean` files, which count as those where there's no other), which are laid out once, before the first initializer runs (`irBaseExts`).
* **What isn't there yet as the import begins nobody asks ahead:** whether a program's function has native code (an initializer may load a library first, and the answer is kept with the code), and what the files say of
  modules that the import hides (`LeanEnv::on_disk`: it counts for all runs of the process, spec 043 FR34).
* **Nothing is evaluated ahead**, and nobody hears that something was looked for: a run's record has what the import evaluates, by whoever does that (`by_code`), and heartbeats are each thread's own.
* **A body is read once, with its code.** Who runs it is given it, or the error that whoever read it first got (`Code::body`).
* **A look ahead is only tried** (`tries`): where it comes to a file that can't be read it's left, and what it had found isn't noted. The threads hold no lock where that can be: what others wait for is worked out before it's put
  there (`native::of`, `LeanEnv::imports`, `LeanEnv::exports`, `LeanEnv::names_one_twice`, `LeanEnv::imported_module`).
* **Noted is what was found**, of some of the names with all that they lead to at once: whenever that is, it's what the file finds then, too (`found_is_own`).
* **Which names are looked for is nobody's matter:** the theorem says it of any. What a module's entries name is looked for ahead of one import of the process, the first that has the module (`is_new`): in a build the others find it kept.
* **It's over before the import is** (`HandedIn::ends`): the program can free the modules' files then.

| here | in the code | as read |
|---|---|---|
| `Had` | `ports/slean-ir-capi/src/lib.rs` `codes_of` | `314a48a3` |
| `File.had` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::codes_in` | `3726e16d` |
| `found`, `Kept.keep`; `Process.notes`: a code that the process keeps is there for all | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::code_in` | `f8203645` |
| `File.twice`, `Kept.keepTwice` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::names_one_twice` | `5cde5819` |
| `File.isTwo` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::has_two_of` | `2db65cbc` |
| `File.reads` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::read_code` | `df139506` |
| `Known.asks`, `Process.asks` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::found` | `fb890d4c` |
| `Known.own`, and before it `Process.forAll` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::known` | `8195b8ff` |
| `File.place` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::finds` | `d03b231c` |
| the same: the module that has a name | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::imported_module` | `5ad112d5` |
| `Known.asks`: for the function that a closure of the interpreter's is over, unless that's the file's own, which the closure's declaration has | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::stub_code` | `0b8122fc` |
| `Known.notes`; `Process.notes`: what isn't there for all is this file's | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::note_found` | `fd26f6d9` |
| `Process.forAll` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::found_for_all` | `23481ea4` |
| `Process.shared`: there's such a table for each import of before the sessions, with the codes that the process has found till then | `ports/slean-ir-capi/src/lib.rs` `slean_ir_know_imports` | `40a5868f` |
| the same: what the process has found | `engines/slean-ir/src/code.rs` `ByImports::hand_over` | `d0d67d05` |
| `Step.ahead`: any names | `ports/slean-ir-capi/src/ahead.rs` `Ahead::finds` | `9c7ca8de` |
| the same: those that a body names; a program's function isn't asked whether it has native code | `ports/slean-ir-capi/src/ahead.rs` `Ahead::goes_on` | `44c543f2` |
| the same: what an import evaluates | `ports/slean-ir-capi/src/ahead.rs` `evaluated` | `5d3f7069` |
| the same: each of them tried, and none once the import is over | `ports/slean-ir-capi/src/ahead.rs` `begin` | `7292ecf1` |
| the same: the import waits for that | `ports/slean-lean/src/env/parallel_import.rs` `HandedIn::ends` | `d4e790cf` |
| the same: whether a function of Lean's own runs as slean's program has it | `engines/slean-ir/src/native.rs` `is_sleans` | `6dea9562` |
| the same: that's looked for before anybody waits for it | `engines/slean-ir/src/native.rs` `of` | `03b508df` |
| the same of what the imports are | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::sees_imports` | `8a9b99d6` |
| the same of the names under which their modules export definitions | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::sees_exports` | `275436e4` |
| `Known.asks`, where a file can't be read: the import's error | `engines/slean-ir/src/interp.rs` `raise` | `3cb7d217` |
| the same: the run's end | `engines/slean-rt-core/src/ending.rs` `run_fails` | `4edcde1b` |
| the same, ahead: nobody hears of it | `engines/slean-rt-core/src/second_stack.rs` `gives_up_a_try` | `88356501` |
| the same | `engines/slean-rt-core/src/second_stack.rs` `tries` | `e0954bee` |
| a body, or the error that it can't be read | `engines/slean-ir/src/code.rs` `Code::body` | `bc66eccd` |
| the names in one | `engines/slean-ir/src/code.rs` `Body::names` | `ec67bf6d` |
-/

namespace CodesOfAModule

variable {Name Module Had Code : Type}

/-- What a file finds by itself. -/
structure File (Name Module Had Code : Type) where
  /-- The import that has the name. -/
  place : Name → Option Module
  had : Module → Had
  /-- Whether the module has two functions of one name, whatever name. -/
  twice : Module → Bool
  /-- Whether this name is one of two there. It's asked of a module that has a name twice. -/
  isTwo : Module → Name → Bool → Bool
  /-- The code read from the module's declaration of the function, or of its boxed version. -/
  reads : Module → Name → Bool → Option Code

/-- What the module has for the name: none where it has two. -/
def File.code (F : File Name Module Had Code) (m : Module) (n : Name) (boxed : Bool) : Option Code :=
  if F.twice m && F.isTwo m n boxed then none else F.reads m n boxed

/-- What a file finds: no answer where none of its imports has the name. -/
def File.finds (F : File Name Module Had Code) (n : Name) (boxed : Bool) : Option (Option Code) :=
  (F.place n).map fun m => F.code m n boxed

/-- What it all goes by. -/
structure ByHad (Name Had Code : Type) where
  twice : Had → Bool
  code : Had → Name → Bool → Option Code

def File.Fits (F : File Name Module Had Code) (W : ByHad Name Had Code) : Prop :=
  (∀ m, F.twice m = W.twice (F.had m)) ∧ ∀ m n b, F.code m n b = W.code (F.had m) n b

/-- What the process keeps: `ModuleCodes`, for each `Had`. -/
structure Kept (Name Had Code : Type) where
  twice : Had → Option Bool
  code : Had → Name → Bool → Option (Option Code)

def Kept.Right (K : Kept Name Had Code) (W : ByHad Name Had Code) : Prop :=
  (∀ h t, K.twice h = some t → t = W.twice h) ∧ ∀ h n b c, K.code h n b = some c → c = W.code h n b

/-- Whether the module has a name twice, asked of what's kept first. -/
def twice (K : Kept Name Had Code) (F : File Name Module Had Code) (m : Module) : Bool :=
  (K.twice (F.had m)).getD (F.twice m)

/-- What the file gets: what's kept, else what it finds now. -/
def found (K : Kept Name Had Code) (F : File Name Module Had Code) (n : Name) (boxed : Bool) : Option (Option Code) :=
  (F.place n).map fun m =>
    (K.code (F.had m) n boxed).getD (if twice K F m && F.isTwo m n boxed then none else F.reads m n boxed)

theorem twice_is_own {K : Kept Name Had Code} {W : ByHad Name Had Code} (right : K.Right W) {F : File Name Module Had Code} (fits : F.Fits W)
    (m : Module) : twice K F m = F.twice m := by
  unfold twice
  cases h : K.twice (F.had m) with
  | none => rfl
  | some t => rw [Option.getD_some, right.1 _ _ h, fits.1 m]

/-- **Theorem.** A file gets what it would find itself. -/
theorem found_is_own {K : Kept Name Had Code} {W : ByHad Name Had Code} (right : K.Right W) {F : File Name Module Had Code} (fits : F.Fits W)
    (n : Name) (boxed : Bool) : found K F n boxed = F.finds n boxed := by
  unfold found File.finds
  cases F.place n with
  | none => rfl
  | some m =>
    simp only [Option.map_some, twice_is_own right fits, Option.some.injEq]
    cases h : K.code (F.had m) n boxed with
    | none => rfl
    | some c => rw [Option.getD_some, right.2 _ _ _ _ h, fits.2 m]

/-- One more answer, unless there's one already. -/
def Kept.keep [DecidableEq Name] [DecidableEq Had] (K : Kept Name Had Code) (h : Had) (n : Name) (boxed : Bool) (c : Option Code) :
    Kept Name Had Code :=
  { K with code := fun h' n' b' => (K.code h' n' b').or (if h' = h ∧ n' = n ∧ b' = boxed then some c else none) }

/-- The same of whether a module has a name twice. -/
def Kept.keepTwice [DecidableEq Had] (K : Kept Name Had Code) (h : Had) (t : Bool) : Kept Name Had Code :=
  { K with twice := fun h' => (K.twice h').or (if h' = h then some t else none) }

/-- **Theorem.** What a file finds may be kept, whatever was kept since it asked. -/
theorem stays_right [DecidableEq Name] [DecidableEq Had] {K : Kept Name Had Code} {W : ByHad Name Had Code} (right : K.Right W)
    {F : File Name Module Had Code} (fits : F.Fits W) (m : Module) (n : Name) (boxed : Bool) :
    (K.keep (F.had m) n boxed (F.code m n boxed)).Right W ∧ (K.keepTwice (F.had m) (F.twice m)).Right W := by
  refine ⟨⟨right.1, fun h' n' b' c h => ?_⟩, ⟨fun h' t h => ?_, right.2⟩⟩
  · simp only [Kept.keep] at h
    cases hk : K.code h' n' b' with
    | some c' => rw [hk, Option.some_or, Option.some.injEq] at h; exact h ▸ right.2 _ _ _ _ hk
    | none =>
      rw [hk, Option.none_or] at h
      split at h
      · rename_i e
        obtain ⟨rfl, rfl, rfl⟩ := e
        cases h
        exact fits.2 m _ _
      · cases h
  · simp only [Kept.keepTwice] at h
    cases hk : K.twice h' with
    | some t' => rw [hk, Option.some_or, Option.some.injEq] at h; exact h ▸ right.1 _ _ hk
    | none =>
      rw [hk, Option.none_or] at h
      split at h
      · rename_i e
        subst e
        cases h
        exact fits.1 m
      · cases h

/-- What can be kept after any files have asked for any names, in any order, and after regions were released. -/
inductive Reached [DecidableEq Name] [DecidableEq Had] (W : ByHad Name Had Code) : Kept Name Had Code → Prop
  | none : Reached W ⟨fun _ => .none, fun _ _ _ => .none⟩
  | code {K} (F : File Name Module Had Code) (fits : F.Fits W) (m : Module) (n : Name) (boxed : Bool) :
      Reached W K → Reached W (K.keep (F.had m) n boxed (F.code m n boxed))
  | twice {K} (F : File Name Module Had Code) (fits : F.Fits W) (m : Module) : Reached W K → Reached W (K.keepTwice (F.had m) (F.twice m))

/-- **Theorem.** It's right at any time. -/
theorem all_right [DecidableEq Name] [DecidableEq Had] {W : ByHad Name Had Code} {K : Kept Name Had Code} (h : Reached (Module := Module) W K) :
    K.Right W := by
  induction h with
  | none => exact ⟨fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  | code F fits m n boxed _ ih => exact (stays_right ih fits m n boxed).1
  | twice F fits m _ ih =>
    refine ⟨fun h' t h => ?_, ih.2⟩
    simp only [Kept.keepTwice] at h
    split at h
    · rename_i e; subst e
      cases hk : Kept.twice _ (F.had m) with
      | some t' => rw [hk, Option.some_or, Option.some.injEq] at h; exact h ▸ ih.1 _ _ hk
      | none => rw [hk, Option.none_or, Option.some.injEq] at h; exact h ▸ fits.1 m
    · rw [Option.or_none] at h; exact ih.1 _ _ h

/-! ## The answers for one file's imports, and who looks ahead -/

/-- What all environments of one file's imports know (`FOUND_BY_IMPORTS`), beside what's kept of the modules. -/
structure Known (Name Had Code : Type) where
  kept : Kept Name Had Code
  own : Name → Bool → Option (Option (Option Code))

/-- Everybody knows from now on that this was found. -/
def Known.notes [DecidableEq Name] [DecidableEq Had] (K : Known Name Had Code) (F : File Name Module Had Code) (n : Name) (boxed : Bool) (a : Option (Option Code)) : Known Name Had Code where
  kept := match F.place n, a with
    | some m, some c => K.kept.keep (F.had m) n boxed c
    | _, _ => K.kept
  own := fun n' b' => if n' = n ∧ b' = boxed then some a else K.own n' b'

/-- Somebody who has these imports asks for a name: he's told what's known, or finds it, and then all know it. `wrong`: what's wrong with a file that has to be read for it, if anything is; then that's the end,
and nothing is noted. -/
def Known.asks {E : Type} [DecidableEq Name] [DecidableEq Had] (K : Known Name Had Code) (F : File Name Module Had Code) (wrong : Name → Bool → Option E) (n : Name) (boxed : Bool) :
    Except E (Option (Option Code)) × Known Name Had Code :=
  match K.own n boxed, wrong n boxed with
  | some a, _ => (.ok a, K)
  | none, some e => (.error e, K)
  | none, none => (.ok (found K.kept F n boxed), K.notes F n boxed (found K.kept F n boxed))

/-- What happens while an import evaluates. -/
inductive Step (Name Had Code : Type) where
  /-- The import asks for a name, and goes by the answer. -/
  | asks (n : Name) (boxed : Bool)
  /-- Somebody looks for one ahead of it. Nobody hears what came of that. -/
  | ahead (n : Name) (boxed : Bool)
  /-- Other files have found something of the modules, or a region was released: this is kept now. -/
  | others (kept : Kept Name Had Code)
  /-- What was known for these imports is forgotten: there's room for a few sets of imports only. -/
  | forgets

/-- What the import is told, one question after the other: it's over with the first error. -/
def Known.run {E : Type} [DecidableEq Name] [DecidableEq Had] (F : File Name Module Had Code) (wrong : Name → Bool → Option E) :
    Known Name Had Code → List (Step Name Had Code) → List (Except E (Option (Option Code)))
  | _, [] => []
  | K, .asks n b :: l => match K.asks F wrong n b with
    | (.error e, _) => [.error e]
    | (.ok a, K') => .ok a :: K'.run F wrong l
  | K, .ahead n b :: l => (K.asks F wrong n b).2.run F wrong l
  | K, .others kept :: l => { K with kept }.run F wrong l
  | K, .forgets :: l => { K with own := fun _ _ => none }.run F wrong l

/-- What it's told where nobody else is there and nothing is kept: what it finds, name by name. -/
def File.alone {E : Type} (F : File Name Module Had Code) (wrong : Name → Bool → Option E) : List (Step Name Had Code) → List (Except E (Option (Option Code)))
  | [] => []
  | .asks n b :: l => match wrong n b with
    | some e => [.error e]
    | none => .ok (F.finds n b) :: F.alone wrong l
  | _ :: l => F.alone wrong l

/-- All that's known is what the file would find, and of nothing that can't be read. -/
def Known.Right {E : Type} (K : Known Name Had Code) (W : ByHad Name Had Code) (F : File Name Module Had Code) (wrong : Name → Bool → Option E) : Prop :=
  K.kept.Right W ∧ ∀ n b a, K.own n b = some a → wrong n b = none ∧ a = F.finds n b

theorem notes_right {E : Type} [DecidableEq Name] [DecidableEq Had] {K : Known Name Had Code} {W : ByHad Name Had Code} {F : File Name Module Had Code} {wrong : Name → Bool → Option E}
    (right : K.Right W F wrong) (fits : F.Fits W) {n : Name} {b : Bool} (fine : wrong n b = none) : (K.notes F n b (F.finds n b)).Right W F wrong := by
  refine ⟨?_, fun n' b' a h => ?_⟩
  · unfold Known.notes File.finds
    cases F.place n with
    | none => exact right.1
    | some m => exact (stays_right right.1 fits m n b).1
  · simp only [Known.notes] at h
    split at h
    · rename_i same
      obtain ⟨rfl, rfl⟩ := same
      cases h
      exact ⟨fine, rfl⟩
    · exact right.2 _ _ _ h

/-- Whoever asks is told what the file finds, or the error; and all that's known stays right. -/
theorem asks_right {E : Type} [DecidableEq Name] [DecidableEq Had] {K : Known Name Had Code} {W : ByHad Name Had Code} {F : File Name Module Had Code} {wrong : Name → Bool → Option E}
    (right : K.Right W F wrong) (fits : F.Fits W) (n : Name) (b : Bool) :
    (K.asks F wrong n b).2.Right W F wrong ∧ (K.asks F wrong n b).1 = match wrong n b with
      | some e => .error e
      | none => .ok (F.finds n b) := by
  unfold Known.asks
  cases known : K.own n b with
  | some a =>
    obtain ⟨fine, rfl⟩ := right.2 _ _ _ known
    simp only [fine]
    exact ⟨right, trivial⟩
  | none =>
    cases fine : wrong n b with
    | some e => exact ⟨right, rfl⟩
    | none =>
      simp only [found_is_own right.1 fits]
      exact ⟨notes_right right fits fine, trivial⟩

/-- **Theorem.** Whatever somebody looks for ahead of the import, and whatever other files do, it's told what it would find alone, and ends as it would alone. -/
theorem ahead_changes_nothing {E : Type} [DecidableEq Name] [DecidableEq Had] {W : ByHad Name Had Code} {F : File Name Module Had Code} (fits : F.Fits W) {wrong : Name → Bool → Option E}
    (l : List (Step Name Had Code)) (kept : ∀ K, Step.others K ∈ l → K.Right W) (K : Known Name Had Code) (right : K.Right W F wrong) : K.run F wrong l = F.alone wrong l := by
  induction l generalizing K with
  | nil => rfl
  | cons step l ih =>
    have ih := ih fun K h => kept K (List.mem_cons_of_mem _ h)
    cases step with
    | asks n b =>
      obtain ⟨after, said⟩ := asks_right right fits n b
      simp only [Known.run, File.alone]
      cases asked : K.asks F wrong n b with
      | mk a K' =>
        rw [asked] at after said
        simp only at said after
        cases fine : wrong n b with
        | some e => simp only [fine] at said; simp only [said]
        | none => simp only [fine] at said; simp only [said, ih K' after]
    | ahead n b => exact ih _ (asks_right right fits n b).1
    | others kept' => exact ih _ ⟨kept _ (List.mem_cons_self ..), right.2⟩
    | forgets => exact ih _ ⟨right.1, fun _ _ _ h => nomatch h⟩

/-! ## Several files that begin with one import

`slean check` imports once what several files begin with, before the process has any session, and each file is a session of its own. What the import has for a
name is the same to all of them, `F`: it goes by the import's header and by what its modules are (`Imports`), and both are that import's. So a code that one of
them has found is there for the others (`Imports::codes_found`). That a name has no code there isn't: whose such a name is goes by the file's own module. -/

/-- What a file is told of a name (`Found`): the code that the import has for it, that there's none, or that it's the file's own, which looks for it itself. -/
inductive Told (Code : Type) where
  | code (c : Code)
  | nothing
  | own

/-- What a file is told that finds `a` in its import. `isOwn`: whether a name that no import has is its own. -/
def toldOf (isOwn : Bool) : Option (Option Code) → Told Code
  | some (some c) => .code c
  | some none => .nothing
  | none => if isOwn then .own else .nothing

/-- What's known in the process: what it keeps of the modules; what each file was told, by the file's number, as far as the others aren't told it; and the codes
that are there for all files. Once regions were released nobody asks for these any more, nor adds to them. -/
structure Process (Name Had Code : Type) where
  kept : Kept Name Had Code
  own : Nat → Name → Bool → Option (Told Code)
  shared : Option (Name → Bool → Option Code)

/-- The code of the name, if it's there for all files. -/
def Process.forAll (P : Process Name Had Code) (n : Name) (b : Bool) : Option Code := P.shared.bind fun s => s n b

/-- The file `i` is told what it finds, `a`: a code is there for all of them from now on, as long as there's such a table, and all else for this one. `all`:
whether the process keeps this code. It doesn't where the run has loaded the module as a library, nor where the module's objects can go: then it's this file's
alone, too. -/
def Process.notes [DecidableEq Name] [DecidableEq Had] (P : Process Name Had Code) (F : File Name Module Had Code) (i : Nat) (n : Name) (b all : Bool)
    (a : Told Code) : Process Name Had Code :=
  let kept := match F.place n with
    | none => P.kept
    | some m => P.kept.keep (F.had m) n b (F.code m n b)
  let mine := { P with kept, own := fun j n' b' => if j = i ∧ n' = n ∧ b' = b then some a else P.own j n' b' }
  match P.shared, a, all with
  | some s, .code c, true => { P with kept, shared := some fun n' b' => if n' = n ∧ b' = b then some c else s n' b' }
  | _, _, _ => mine

/-- The file `i` asks for a name. `wrong`: the error of a file of the import's that can't be read and that the name leads to; nothing is noted then. -/
def Process.asks {E : Type} [DecidableEq Name] [DecidableEq Had] (P : Process Name Had Code) (F : File Name Module Had Code) (isOwn : Nat → Name → Bool)
    (wrong : Name → Bool → Option E) (i : Nat) (n : Name) (b all : Bool) : Except E (Told Code) × Process Name Had Code :=
  match P.forAll n b with
  | some c => (.ok (.code c), P)
  | none => match P.own i n b with
    | some a => (.ok a, P)
    | none => match wrong n b with
      | some e => (.error e, P)
      | none =>
        let a := toldOf (isOwn i n) (found P.kept F n b)
        (.ok a, P.notes F i n b all a)

/-- What happens, one after the other: some file of the import asks; files of other imports keep something; regions are released. -/
inductive Happens (Name Had Code : Type) where
  | asks (i : Nat) (n : Name) (b all : Bool)
  | others (kept : Kept Name Had Code)
  | releases

/-- What each that asks is told. -/
def Process.run {E : Type} [DecidableEq Name] [DecidableEq Had] (F : File Name Module Had Code) (isOwn : Nat → Name → Bool)
    (wrong : Name → Bool → Option E) : Process Name Had Code → List (Happens Name Had Code) → List (Except E (Told Code))
  | _, [] => []
  | P, .asks i n b all :: l => (P.asks F isOwn wrong i n b all).1 :: (P.asks F isOwn wrong i n b all).2.run F isOwn wrong l
  | P, .others kept :: l => { P with kept }.run F isOwn wrong l
  | _, .releases :: l => Process.run F isOwn wrong ⟨⟨fun _ => none, fun _ _ _ => none⟩, fun _ _ _ => none, none⟩ l

/-- What the file `i` is told where it's alone in its process, and nobody has asked for anything before. -/
def File.tells {E : Type} (F : File Name Module Had Code) (isOwn : Nat → Name → Bool) (wrong : Name → Bool → Option E) (i : Nat) (n : Name) (b : Bool) :
    Except E (Told Code) :=
  match wrong n b with
  | some e => .error e
  | none => .ok (toldOf (isOwn i n) (F.finds n b))

def File.eachAlone {E : Type} (F : File Name Module Had Code) (isOwn : Nat → Name → Bool) (wrong : Name → Bool → Option E) :
    List (Happens Name Had Code) → List (Except E (Told Code))
  | [] => []
  | .asks i n b _ :: l => F.tells isOwn wrong i n b :: F.eachAlone isOwn wrong l
  | _ :: l => F.eachAlone isOwn wrong l

def Process.Right {E : Type} (P : Process Name Had Code) (W : ByHad Name Had Code) (F : File Name Module Had Code) (isOwn : Nat → Name → Bool)
    (wrong : Name → Bool → Option E) : Prop :=
  P.kept.Right W ∧ (∀ i n b a, P.own i n b = some a → wrong n b = none ∧ a = toldOf (isOwn i n) (F.finds n b)) ∧
    ∀ n b c, P.forAll n b = some c → wrong n b = none ∧ F.finds n b = some (some c)

theorem kept_right [DecidableEq Name] [DecidableEq Had] {K : Kept Name Had Code} {W : ByHad Name Had Code} (right : K.Right W)
    {F : File Name Module Had Code} (fits : F.Fits W) (n : Name) (b : Bool) :
    (match F.place n with | none => K | some m => K.keep (F.had m) n b (F.code m n b)).Right W := by
  cases F.place n with
  | none => exact right
  | some m => exact (stays_right right fits m n b).1

theorem process_notes_right {E : Type} [DecidableEq Name] [DecidableEq Had] {P : Process Name Had Code} {W : ByHad Name Had Code}
    {F : File Name Module Had Code} {isOwn : Nat → Name → Bool} {wrong : Name → Bool → Option E} (right : P.Right W F isOwn wrong) (fits : F.Fits W)
    {i : Nat} {n : Name} {b : Bool} (all : Bool) (fine : wrong n b = none) :
    (P.notes F i n b all (toldOf (isOwn i n) (F.finds n b))).Right W F isOwn wrong := by
  have kept := kept_right right.1 fits n b
  have mine : Process.Right { P with
      kept := match F.place n with | none => P.kept | some m => P.kept.keep (F.had m) n b (F.code m n b)
      own := fun j n' b' => if j = i ∧ n' = n ∧ b' = b then some (toldOf (isOwn i n) (F.finds n b)) else P.own j n' b' } W F isOwn wrong := by
    refine ⟨kept, fun j n' b' a h => ?_, right.2.2⟩
    simp only at h
    split at h
    · rename_i same
      obtain ⟨rfl, rfl, rfl⟩ := same
      cases h
      exact ⟨fine, rfl⟩
    · exact right.2.1 _ _ _ _ h
  unfold Process.notes
  cases shared : P.shared with
  | none => simpa only [shared] using mine
  | some s =>
    cases told : toldOf (isOwn i n) (F.finds n b) with
    | nothing => simpa only [shared, told] using mine
    | own => simpa only [shared, told] using mine
    | code c =>
      cases all with
      | false => simpa only [shared, told] using mine
      | true =>
        refine ⟨kept, right.2.1, fun n' b' c' h => ?_⟩
        simp only [Process.forAll, Option.bind_some] at h
        split at h
        · rename_i same
          obtain ⟨rfl, rfl⟩ := same
          cases h
          refine ⟨fine, ?_⟩
          unfold toldOf at told
          split at told
          · rename_i found; cases told; exact found
          · cases told
          · split at told <;> cases told
        · exact right.2.2 _ _ _ (by simpa only [Process.forAll, shared, Option.bind_some] using h)

/-- Whoever asks is told what he'd find alone, and all that's known stays right, for every file. -/
theorem process_asks_right {E : Type} [DecidableEq Name] [DecidableEq Had] {P : Process Name Had Code} {W : ByHad Name Had Code}
    {F : File Name Module Had Code} {isOwn : Nat → Name → Bool} {wrong : Name → Bool → Option E} (right : P.Right W F isOwn wrong) (fits : F.Fits W)
    (i : Nat) (n : Name) (b all : Bool) :
    (P.asks F isOwn wrong i n b all).1 = F.tells isOwn wrong i n b ∧ (P.asks F isOwn wrong i n b all).2.Right W F isOwn wrong := by
  unfold Process.asks File.tells
  cases there : P.forAll n b with
  | some c =>
    obtain ⟨fine, finds⟩ := right.2.2 _ _ _ there
    simp only [fine, finds, toldOf]
    exact ⟨trivial, right⟩
  | none =>
    cases own : P.own i n b with
    | some a =>
      obtain ⟨fine, rfl⟩ := right.2.1 _ _ _ _ own
      simp only [fine]
      exact ⟨trivial, right⟩
    | none =>
      cases fine : wrong n b with
      | some e => exact ⟨rfl, right⟩
      | none =>
        simp only [found_is_own right.1 fits]
        exact ⟨trivial, process_notes_right right fits all fine⟩

/-- **Theorem.** Whatever files begin with the import, whatever they ask for and in whatever order, whatever files of other imports do meanwhile, and whenever
regions are released: each is told what it would find alone in its process. -/
theorem each_file_is_told_its_own {E : Type} [DecidableEq Name] [DecidableEq Had] {W : ByHad Name Had Code} {F : File Name Module Had Code}
    (fits : F.Fits W) (isOwn : Nat → Name → Bool) (wrong : Name → Bool → Option E) (l : List (Happens Name Had Code))
    (kept : ∀ K, Happens.others K ∈ l → K.Right W) (P : Process Name Had Code) (right : P.Right W F isOwn wrong) :
    P.run F isOwn wrong l = F.eachAlone isOwn wrong l := by
  induction l generalizing P with
  | nil => rfl
  | cons step l ih =>
    have ih := ih fun K h => kept K (List.mem_cons_of_mem _ h)
    cases step with
    | asks i n b all =>
      obtain ⟨said, after⟩ := process_asks_right right fits i n b all
      simp only [Process.run, File.eachAlone, said, ih _ after]
    | others kept' => exact ih _ ⟨kept _ (List.mem_cons_self ..), right.2⟩
    | releases =>
      refine ih _ ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro _ _ h; cases h
      · intro _ _ _ _ h; cases h
      · intro _ _ _ _ h; cases h
      · intro _ _ _ h; cases h

/-- Control: the import has nothing by the name 0, which is the file 1's own. If that there's nothing were there for all of them once the file 0 was told so, the
file 1 would be told it, too, and not look among its own functions. -/
example : (⟨fun _ => none, fun _ => (), fun _ => false, fun _ _ _ => false, fun _ _ _ => none⟩ : File Nat Unit Unit Nat).eachAlone
    (fun i _ => i = 1) (fun _ _ => (none : Option String)) [.asks 0 0 false true, .asks 1 0 false true] = [.ok .nothing, .ok .own] := rfl

/-- Control: two files with another version of the module each find another code. What's kept by the name alone would be wrong in one of them. -/
example : ∃ (F G : File Unit Unit Nat Nat) (W : ByHad Unit Nat Nat), F.Fits W ∧ G.Fits W ∧ F.finds () false ≠ G.finds () false := by
  refine ⟨⟨fun _ => some (), fun _ => 1, fun _ => false, fun _ _ _ => false, fun _ _ _ => some 1⟩,
    ⟨fun _ => some (), fun _ => 2, fun _ => false, fun _ _ _ => false, fun _ _ _ => some 2⟩, ⟨fun _ => false, fun h _ _ => some h⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp [File.finds, File.code]

/-- Control: by the world alone, too. Here a file has a world of the module and a part: 0 the types, 1 all the code. -/
example : ∃ (F G : File Unit Unit (Nat × Nat) Nat) (W : ByHad Unit (Nat × Nat) Nat), F.Fits W ∧ G.Fits W ∧ (F.had ()).1 = (G.had ()).1 ∧
    F.finds () false ≠ G.finds () false := by
  refine ⟨⟨fun _ => some (), fun _ => (1, 0), fun _ => false, fun _ _ _ => false, fun _ _ _ => none⟩,
    ⟨fun _ => some (), fun _ => (1, 1), fun _ => false, fun _ _ _ => false, fun _ _ _ => some 7⟩,
    ⟨fun _ => false, fun h _ _ => if h.2 = 0 then none else some 7⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl, ?_⟩ <;> simp [File.finds, File.code]

/-- A file with one module, which has a code for each name; and the name 1 leads to a file that can't be read. -/
def two : File Nat Unit Unit Nat := ⟨fun _ => some (), fun _ => (), fun _ => false, fun _ _ _ => false, fun _ n _ => some n⟩
def damaged : Nat → Bool → Option String := fun n _ => if n = 1 then some "cut short" else none
def nothing : Known Nat Unit Nat := ⟨⟨fun _ => none, fun _ _ _ => none⟩, fun _ _ => none⟩

/-- Control: somebody looks for the name 1 ahead, which the import never asks for. If the error that he comes to ended the run, the import would end with it, and alone it doesn't. -/
example : (nothing.asks two damaged 1 false).1 = .error "cut short" ∧ nothing.run two damaged [.ahead 1 false, .asks 0 false] = [.ok (some (some 0))] := ⟨rfl, rfl⟩

/-- Control: where he notes that there's no code by such a name, and nobody says more, the import goes on with that; alone it ends with the error. -/
example : (nothing.notes two 1 false (some none)).run two damaged [.asks 1 false] = [.ok (some none)] ∧ two.alone damaged [.asks 1 false] = [.error "cut short"] := ⟨rfl, rfl⟩

end CodesOfAModule

#print axioms CodesOfAModule.found_is_own
#print axioms CodesOfAModule.stays_right
#print axioms CodesOfAModule.all_right
#print axioms CodesOfAModule.ahead_changes_nothing
#print axioms CodesOfAModule.each_file_is_told_its_own
