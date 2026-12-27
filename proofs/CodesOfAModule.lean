/-!
# The codes of an imported module, kept for all files that have the same of it (spec 015 FR36)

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

In a process that writes down what its runs ask in vain (spec 043 FR34) each file has codes of its own: `Kept` is that file's then, and all of this is said
of any `Kept` that's `Right`.

| here | in the code | as read |
|---|---|---|
| `Had` | `ports/slean-ir-capi/src/lib.rs` `codes_of` | `8cf57586` |
| `File.had` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::codes_in` | `43fcde91` |
| `found`, `Kept.keep` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::code_in` | `4942a04d` |
| `File.twice`, `Kept.keepTwice` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::names_one_twice` | `1e9e5779` |
| `File.isTwo` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::has_two_of` | `2db65cbc` |
| `File.reads` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::read_code` | `df139506` |
| `File.place` | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::found` | `84a29d73` |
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

end CodesOfAModule

#print axioms CodesOfAModule.found_is_own
#print axioms CodesOfAModule.stays_right
#print axioms CodesOfAModule.all_right
