/-!
# A file that a process knows isn't opened again (spec 011 FR33, spec 017 FR74)

What slean has made of a file, a pack above all, it keeps by the *version* of the file: a number that `slean_olean::file::open` gives. `open` opens the file, takes its identity (`stat` of what it has
opened), and gives the number that this file had with that identity before, or a new one. Now whoever asks what is at a path takes one look at it first (`known_at`), and opens nothing where that says it.

**What is to be shown:** where the look says a version, `open` would have given that very one (`the_same_version`), so a reader gets what he got before (`the_same_pack`); and that this version still holds
what it held when it was read (`it_holds_what_it_held`).

**What the kernel promises** is the only thing taken for granted, and `open` goes by it as well (`Told`): it can say of a file, when it's opened, that its identity tells of every change from now on. So for as
long as a file has an identity that tells all, it holds what it held (`Tells`). Of a file for which the kernel doesn't say so, the look says nothing (`Told.all` in `knownAt`): the control has a file whose
bytes were changed and whose identity stayed (a store through a mapping): there the look alone would have been wrong, and it doesn't go by it.

| here | in the code | as read |
|---|---|---|
| `World.leads`, `World.id`: one look | `engines/slean-olean/src/file.rs` `is_now` | `72aa9a7c` |
| `knownAt` | `engines/slean-olean/src/file.rs` `known_at` | `51a38526` |
| the same: its condition | `engines/slean-olean/src/file.rs` `Held::is_all` | `1de9163c` |
| the same, of one version that somebody has | `engines/slean-olean/src/file.rs` `Known::is_at` | `0f7859f4` |
| the same: the number alone | `engines/slean-olean/src/file.rs` `version` | `ab4b577a` |
| `opens` | `engines/slean-olean/src/file.rs` `open` | `e66686ad` |
| `Tells`: when the kernel says so | `engines/slean-olean/src/file.rs` `told_of` | `3f61f05a` |
| `packAt` | `engines/slean-pack/src/install.rs` `open` | `90f7b66e` |
| `packOf`: what's kept by the version | `engines/slean-pack/src/install.rs` `Raw::pack` | `0f43dcd6` |
| the same: one that's kept | `engines/slean-base/src/open_cache.rs` `OpenCache::get` | `c4dc2d38` |
-/

namespace KnownByOneLook

variable {Path File Id Bytes : Type} [DecidableEq File] [DecidableEq Id]

/-- What there is at one moment: which file a path leads to, and each file's identity and bytes. -/
structure World (Path File Id Bytes : Type) where
  leads : Path → Option File
  id : File → Id
  holds : File → Bytes

/-- What the process knows of the version of a file that it opened last (`Held`): its identity, whether that tells of every change (`Told::All`), and its number. -/
structure Held (Id : Type) where
  id : Id
  all : Bool
  number : Nat

/-- What it knows of each file (`OPENED`), and the next number. -/
structure Known (File Id : Type) where
  held : File → Option (Held Id)
  next : Nat

/-- `open`: the number of what's at `p` now, and what the process knows then. What the kernel says of the file is `tells`; where the identity doesn't tell all, the file's start is compared, too
(`same`), and that isn't looked into here: whatever it says, one of the two numbers comes out. -/
def opens (w : World Path File Id Bytes) (k : Known File Id) (tells : File → Bool) (same : File → Bool) (p : Path) : Option (File × Nat) × Known File Id :=
  match w.leads p with
  | none => (none, k)
  | some f =>
    let new := (some (f, k.next), { held := fun g => if g = f then some ⟨w.id f, tells f, k.next⟩ else k.held g, next := k.next + 1 })
    match k.held f with
    | some h => if h.id = w.id f ∧ (h.all ∨ same f) then (some (f, h.number), k) else new
    | none => new

/-- `known_at`: one look at `p`. -/
def knownAt (w : World Path File Id Bytes) (k : Known File Id) (p : Path) : Option (File × Nat) :=
  match w.leads p with
  | none => none
  | some f => match k.held f with
    | some h => if h.id = w.id f ∧ h.all then some (f, h.number) else none
    | none => none

/-- Where the look says a version, `open` gives that one, and the process knows what it knew. -/
theorem the_same_version (w : World Path File Id Bytes) (k : Known File Id) (tells same : File → Bool) (p : Path) {v : File × Nat} (is : knownAt w k p = some v) :
    opens w k tells same p = (some v, k) := by
  unfold knownAt at is
  unfold opens
  cases at_p : w.leads p with
  | none => simp [at_p] at is
  | some f =>
    simp only [at_p] at is
    cases held : k.held f with
    | none => simp [held] at is
    | some h =>
      simp only [held] at is
      split at is
      · rename_i both
        cases is
        simp [held, both.1, both.2]
      · cases is

/-- What a process keeps by the version, a pack say (`PACKS`): the one of that version, or what `make` makes of the file and is kept from then on. -/
def packOf {Pack : Type} (packs : File × Nat → Option Pack) (make : File → Pack) (v : File × Nat) : Pack := (packs v).getD (make v.1)

/-- `install::open`: the look first, and where it has a pack for what it says, that's the answer. Else as before. -/
def packAt {Pack : Type} (w : World Path File Id Bytes) (k : Known File Id) (tells same : File → Bool) (packs : File × Nat → Option Pack) (make : File → Pack) (p : Path) : Option Pack :=
  match (knownAt w k p).bind packs with
  | some pack => some pack
  | none => (opens w k tells same p).1.map (packOf packs make)

/-- Whoever asks for a pack gets the one that he got before. -/
theorem the_same_pack {Pack : Type} (w : World Path File Id Bytes) (k : Known File Id) (tells same : File → Bool) (packs : File × Nat → Option Pack) (make : File → Pack) (p : Path) :
    packAt w k tells same packs make p = (opens w k tells same p).1.map (packOf packs make) := by
  unfold packAt
  cases look : knownAt w k p with
  | none => rfl
  | some v =>
    cases its : packs v with
    | none => simp [its]
    | some pack => simp [its, the_same_version w k tells same p look, packOf]

/-- The kernel's promise: between `before` and `now` each file whose identity told of every change holds what it held, if it has that identity. -/
def Tells (tells : File → Bool) (before now : World Path File Id Bytes) : Prop := ∀ f, tells f = true → now.id f = before.id f → now.holds f = before.holds f

omit [DecidableEq File] in
/-- And what was made of the file is right still: it holds what it held when it was opened, at `before`, whatever has happened since. -/
theorem it_holds_what_it_held {before now : World Path File Id Bytes} {tells : File → Bool} (promise : Tells tells before now) {k : Known File Id}
    (known : ∀ f h, k.held f = some h → h.all = true → tells f = true ∧ h.id = before.id f) {p : Path} {f : File} {n : Nat} (is : knownAt now k p = some (f, n)) :
    now.leads p = some f ∧ now.holds f = before.holds f := by
  unfold knownAt at is
  cases at_p : now.leads p with
  | none => simp [at_p] at is
  | some g =>
    simp only [at_p] at is
    cases held : k.held g with
    | none => simp [held] at is
    | some h =>
      simp only [held] at is
      split at is
      · rename_i both
        have same : g = f := by simpa using congrArg (fun v => v.map Prod.fst) is
        subst same
        obtain ⟨all, id⟩ := known g h held both.2
        exact ⟨rfl, promise g all (both.1 ▸ id)⟩
      · cases is

namespace Controls

/-- One file, `7`, whose bytes are 1 and then 2, with the identity 5 all the time: somebody has it mapped, and wrote through that. -/
def before : World Unit Nat Nat Nat := ⟨fun _ => some 7, fun _ => 5, fun _ => 1⟩
def after : World Unit Nat Nat Nat := ⟨fun _ => some 7, fun _ => 5, fun _ => 2⟩

/-- The kernel hasn't said that the identity tells all of it: the look says nothing, and the file is opened, where its start is compared. -/
theorem of_such_a_file_it_says_nothing : knownAt after ⟨fun _ => some ⟨5, false, 0⟩, 1⟩ () = none := by decide

/-- One that went by the identity alone would have said the version from before, which held something else. -/
theorem the_identity_alone_is_wrong : ((⟨5, false, 0⟩ : Held Nat).id = after.id 7) ∧ after.holds 7 ≠ before.holds 7 := by decide

/-- A file that was written again has another identity: it's opened, and gets another number. -/
theorem one_written_again_is_another :
    let now : World Unit Nat Nat Nat := ⟨fun _ => some 7, fun _ => 6, fun _ => 2⟩
    let k : Known Nat Nat := ⟨fun _ => some ⟨5, true, 0⟩, 1⟩
    knownAt now k () = none ∧ (opens now k (fun _ => true) (fun _ => false) ()).1 = some (7, 1) := by decide

end Controls

#print axioms the_same_version
#print axioms the_same_pack
#print axioms it_holds_what_it_held
#print axioms Controls.of_such_a_file_it_says_nothing
#print axioms Controls.the_identity_alone_is_wrong
#print axioms Controls.one_written_again_is_another

end KnownByOneLook
