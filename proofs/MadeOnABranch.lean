/-!
# What a proof makes on a branch of its own (spec 043 FR36)

Lean makes the proof of a theorem on a branch of the environment, which leaves the file's there. What it has worked out for a constant from above, `f.congr_simp` or `f.eq_1`, is
on that branch then, and in what the kernel has, which gets everything from every branch. A command further down finds none of it on its own branch: if it wants
`f.congr_simp`, it has that worked out itself, and gets the same, since that's made in `f`'s own context.

So when an edited proof makes one more of these than before, or one less, the commands below it are given back unless one of them asked for what's otherwise now. A question to a command's
own branch is one of these names' only where its own branch has it otherwise. A question of the kernel's counts where the branch that it checks for hasn't the constant itself
(`slean_record::for_a_branch`): what that branch has is there whatever others made.

(Or a command in between made the name, too: then it's there in either case.) And the states that these commands left get what a run on the new text would have left (`patched`): what the edited commands left on the file's branch as it is now; and in what the kernel has each name
that only one of the two runs made, unless one of the commands below up to there made it as well, for then it's there in either case.

**`given_back`: a run of the commands below from the edited ones' new state says the same, command by command, and leaves exactly the old states so patched.**

**`uses_given_back`: the lists of the modules in use are put right as well.** These aren't told apart by who made what: a module may be in the kernel's list many times, and once more for each thing worked out that
uses it (`replayConsts` puts in what's there already, and nothing else). So who has something worked out has asked the kernel for each use that comes with it, and is run again where one is otherwise,
noted by a proof or by the file's own branch.

What this rests on, and isn't said here: that a command does the same if everything that it asked for is the same (`Cmd.Tells`: that's spec 031 FR88's records); that who puts a name on the file's
branch has asked whether it's there (Lean refuses a second one, `Cmd.AsksFirst`); and that whoever has something worked out under a name gets the same (`Good`: `realizeConst`). A name's value here is the constant with
all that the extensions keep by its name (`Lean.Meta.congrKindsExt`, `Lean.defeqAttr`, ..), which are made with it.

Not in the model either: what a stateful linter hands on to that of the next command. It's no part of the environment, and no command but one that looks at it itself asks for it. `conflicts` has it as one more
question (`Read::LinterStates`), which the recording of such a linter always has, and `changes` says whether it's otherwise behind the edited commands. Where it is, or where linters above run again, those of every
command below that are handed something run again, one behind the other (`splice`), and a command that has none, or that looks at it itself, is elaborated.

The controls: a question of the kernel's for a name that the asking branch hasn't got does make a difference (`Controls.asked_by_hand`), and so does taking a name out that a command below made too
(`Controls.taken_out_for_all`), a use that only the file's branch has otherwise (`Controls.noted_by_the_file`), and an earlier version of an edited constant above who was given back (`Controls.by_the_constant`).

| here | in the code | as read |
|---|---|---|
| `State.own`: what a branch has itself | `ports/slean-lean/src/env/environment.rs` `has_itself` | `43be7700` |
| `Asked`: a question to one's own branch or to all, of a constant | `ports/slean-lean/src/env/environment.rs` `record_local` | `7846fdb0` |
| the same: of an extension's state, or of one of its keys | `ports/slean-lean/src/env/environment.rs` `record_state_read` | `4edce4bf` |
| the same: which states a branch has | `ports/slean-lean/src/env/environment.rs` `is_own` | `4e1f9b06` |
| the same: the kernel's, or `Meta`'s | `ports/slean-kernel-lean/src/nbe_bridge.rs` `Loader::record_read` | `9fb66b63` |
| the same: while it works for a branch | `engines/slean-record/src/lib.rs` `record_checked` | `e78e5147` |
| `Fine` | `ports/slean-reuse/src/fast.rs` `conflicts` | `917b6938` |
| `a` and `b`: what's otherwise, and where | `ports/slean-reuse/src/lean.rs` `changes` | `3981310c` |
| the same: a map by names is what's under each of them, whatever tree has them | `ports/slean-reuse/src/lean.rs` `same_by_name` | `f221d1a3` |
| `Known.and` | `ports/slean-reuse/src/fast.rs` `Changed::add` | `34a91d55` |
| `left_the_same`: nothing is otherwise | `ports/slean-reuse/src/fast.rs` `Changed::is_nothing` | `680672de` |
| the same: then the ones behind go on from what these would have left; `more`, where something is | `ports/slean-reuse/src/splice.rs` `Since::end` | `1c4bb797` |
| `x.and ..`, behind those that ran again | `ports/slean-reuse/src/lean.rs` `Effects::at` | `8f1b8534` |
| `Allowed`; `edited`: which are given back, and which run again behind them | `ports/slean-reuse/src/splice.rs` `splice` | `41191917` |
| `below` | `ports/slean-lean/src/env/environment.rs` `MadeBelow::has` | `6ec3b896` |
| the same: up to which command | `ports/slean-lean/src/env/environment.rs` `MadeBelow::of` | `d7b8c482` |
| `ownOnes` | `ports/slean-lean/src/env/environment.rs` `Above::added_on` | `0ddee1dc` |
| the same: of a branch that left such a one | `ports/slean-lean/src/env/environment.rs` `Above::made_for` | `886e8a05` |
| `patched`: constants; what neither has itself stays as it is | `ports/slean-lean/src/env/environment.rs` `replace_local_constants` | `431fbce2` |
| the same: what the extensions keep by their names | `ports/slean-lean/src/env/environment.rs` `replace_checked_map_keys` | `688433df` |
| the same: a constant is taken out of what the kernel has | `ports/slean-kernel-lean/src/environment.rs` `without_constant` | `fd223900` |
| `Step.workedOut`, `Step.aside`: who asks the kernel for a module's use | `ports/slean-lean/src/env/extra_mod_uses.rs` `asks_who_noted` | `6d0c88dd` |
| the same: which uses are new there | `ports/slean-lean/src/env/extra_mod_uses.rs` `noted_since` | `f5edbaf1` |
| `Same`: the uses that one of the two runs has alone | `ports/slean-lean/src/env/extra_mod_uses.rs` `in_one_alone` | `4ba0f0f0` |
| the same: or a command in between noted it | `ports/slean-lean/src/env/extra_mod_uses.rs` `noted_between` | `efb4ddce` |
| `patchedUses` | `ports/slean-lean/src/env/environment.rs` `patch_dedup_list` | `4fcfb2e8` |
-/

namespace MadeOnABranch

/-- A constant's name, and what is known of it: the constant, and what the extensions say of it. -/
abbrev Name := Nat
abbrev Val := Nat
abbrev Map := Name → Option Val

/-- The environment between two commands. -/
structure State where
  /-- What the file's branch has. -/
  own : Map
  /-- What the kernel has: that, and what every proof made on a branch of its own. -/
  checked : Map

/-- What a command leaves: on the file's branch, on its proofs' branches, and what it says. -/
structure Out where
  own : Map
  beside : Map
  said : Nat

/-- `m`, and what `more` has besides. -/
def also (m more : Map) : Map := fun k => (m k).or (more k)

def State.after (s : State) (o : Out) : State := ⟨also s.own o.own, also (also s.checked o.own) o.beside⟩

/-- What a run asked: names of the file's branch, among them those for which the kernel looked there; and names of the kernel's that the branch that asked hasn't got itself. -/
structure Asked where
  own : Name → Prop
  checked : Name → Prop

structure Cmd where
  run : State → Out
  asked : State → Asked

/-- What everybody gets who has something worked out under that name. -/
abbrev Worked := Name → Val

/-- Whatever was worked out (`w`) is what everybody gets. -/
def Good (made : Worked) (w : Name → Prop) (m : Map) : Prop := ∀ k v, w k → m k = some v → v = made k

/-- The run is another one only if an answer is. -/
def Cmd.Tells (made : Worked) (w : Name → Prop) (c : Cmd) : Prop :=
  ∀ s s', Good made w s.checked → Good made w s'.checked → (∀ k, (c.asked s).own k → s.own k = s'.own k) →
    (∀ k, (c.asked s).checked k → s.checked k = s'.checked k) → c.run s = c.run s'

/-- Nothing gets onto the file's branch under a name that wasn't asked for. -/
def Cmd.AsksFirst (c : Cmd) : Prop := ∀ s k, (c.run s).own k ≠ none → (c.asked s).own k

/-- What it has worked out is what everybody gets, and nothing else is made on a proof's branch under a name that an edit can change: a lemma of the proof's own has the theorem's name before it, and that one is no
other command's. -/
def Cmd.Works (made : Worked) (w : Name → Prop) (c : Cmd) : Prop := ∀ s, Good made w s.checked → Good made w (c.run s).own ∧ Good made w (c.run s).beside

/-- The commands' answers one after the other, and the state behind them. -/
def runs : State → List Cmd → List Out × State
  | s, [] => ([], s)
  | s, c :: cs => let o := c.run s; let (os, t) := runs (s.after o) cs; (o :: os, t)

/-! ## The decision and the patch -/

/-- Whether one of these made the name `k`, on the file's branch or on a proof's. -/
def below (os : List Out) (k : Name) : Bool := os.any fun o => (o.own k).isSome || (o.beside k).isSome

/-- No question of the old run's has another answer: `a` is the state that the edited commands left before the edit, `b` the one that they leave now, and `os` what the commands
between them and these left. (What one of those worked out, too, is there in either case.) -/
def Fine (w : Name → Prop) (a b : State) : List Out → State → List Cmd → Prop
  | _, _, [] => True
  | os, s, c :: cs => (∀ k, (c.asked s).own k → a.own k = b.own k) ∧ (∀ k, (c.asked s).checked k → a.checked k = b.checked k ∨ w k ∧ below os k = true) ∧
      Fine w a b (c.run s :: os) (s.after (c.run s)) cs

/-- The state `s` that the commands left which said `os`, put right. -/
noncomputable def patched (a b : State) (os : List Out) (s : State) : State :=
  open Classical in
  { own := fun k => if a.own k = b.own k then s.own k else b.own k
    checked := fun k => if a.checked k = b.checked k then s.checked k else if below os k then s.checked k else b.checked k }

/-! ## The proof -/

theorem also_same {m m' more : Map} {k : Name} (h : m k = m' k) : also m more k = also m' more k := by simp [also, h]

/-- Where nobody below made the name it's as the edited commands left it. -/
theorem untouched : ∀ {cs : List Cmd} {s : State} {k : Name}, below (runs s cs).1 k = false → (runs s cs).2.checked k = s.checked k
  | [], _, _, _ => rfl
  | c :: cs, s, k, h => by
    simp only [runs, below, List.any_cons, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [runs]
    rw [untouched (cs := cs) (s := s.after (c.run s)) (k := k) h3]
    simp [State.after, also, h1, h2]

theorem good_after {made : Worked} {w : Name → Prop} {s : State} {o : Out} (h : Good made w s.checked) (own : Good made w o.own) (beside : Good made w o.beside) :
    Good made w (s.after o).checked := by
  intro k v hk hv
  simp only [State.after, also] at hv
  cases h1 : s.checked k with
  | some x => rw [h1] at hv; simp at hv; subst hv; exact h k x hk h1
  | none =>
    cases h2 : o.own k with
    | some x => rw [h1, h2] at hv; simp at hv; subst hv; exact own k x hk h2
    | none => rw [h1, h2] at hv; simp at hv; exact beside k v hk hv

/-- What's worked out and there in both states is the same in both. -/
theorem good_same {made : Worked} {w : Name → Prop} {m m' : Map} (h : Good made w m) (h' : Good made w m') {k : Name} (hk : w k) (one : m k ≠ none) (two : m' k ≠ none) : m k = m' k := by
  cases h1 : m k with
  | none => exact absurd h1 one
  | some x =>
    cases h2 : m' k with
    | none => exact absurd h2 two
    | some y => rw [h k x hk h1, h' k y hk h2]

/-- What a command made is there behind it, and what was there is, too. -/
theorem there {s : State} {o : Out} {k : Name} (h : ((o.own k).isSome || (o.beside k).isSome) = true ∨ s.checked k ≠ none) : (s.after o).checked k ≠ none := by
  simp only [State.after, also]
  cases h0 : s.checked k <;> cases h1 : o.own k <;> cases h2 : o.beside k <;> simp_all

/-- What two runs have in common when one goes on from `s` and the other from `t`, both with `os` behind them. -/
structure Both (made : Worked) (w : Name → Prop) (a b : State) (os : List Out) (s t : State) : Prop where
  good : Good made w s.checked
  good' : Good made w t.checked
  own : ∀ k, a.own k = b.own k → s.own k = t.own k
  checked : ∀ k, a.checked k = b.checked k ∨ w k ∧ below os k = true → s.checked k = t.checked k
  /-- What isn't the same on the file's branch is as the edited commands left it. -/
  left : ∀ k, a.own k ≠ b.own k → s.own k = a.own k ∧ t.own k = b.own k

theorem alike {made : Worked} {w : Name → Prop} {a b : State} :
    ∀ {cs : List Cmd} {os : List Out} {s t : State}, (∀ c ∈ cs, c.Tells made w ∧ c.Works made w ∧ c.AsksFirst) → Both made w a b os s t → Fine w a b os s cs →
      (runs s cs).1 = (runs t cs).1 ∧ Both made w a b ((runs s cs).1.reverse ++ os) (runs s cs).2 (runs t cs).2
  | [], _, _, _, _, both, _ => ⟨rfl, both⟩
  | c :: cs, os, s, t, all, both, fine => by
    obtain ⟨tells, works, first⟩ := all c (List.mem_cons_self ..)
    have same : c.run s = c.run t := tells s t both.good both.good' (fun k hk => both.own k (fine.1 k hk)) (fun k hk => both.checked k (fine.2.1 k hk))
    obtain ⟨go, gb⟩ := works s both.good
    have next : Both made w a b (c.run s :: os) (s.after (c.run s)) (t.after (c.run t)) := by
      rw [← same]
      have g := good_after both.good go gb
      have g' := good_after both.good' go gb
      refine ⟨g, g', fun k hk => also_same (both.own k hk), fun k hk => ?_, fun k hk => ?_⟩
      · rcases hk with hk | ⟨hw, hk⟩
        · exact also_same (also_same (both.checked k (.inl hk)))
        · by_cases old : below os k = true
          · exact also_same (also_same (both.checked k (.inr ⟨hw, old⟩)))
          · have : ((c.run s).own k).isSome || ((c.run s).beside k).isSome := by
              simp only [below, List.any_cons, Bool.or_eq_true] at hk ⊢
              rcases hk with hk | hk
              · exact hk
              · exact absurd hk old
            exact good_same g g' hw (there (.inl this)) (there (.inl this))
      · have none : (c.run s).own k = none := by
          cases h : (c.run s).own k with
          | none => rfl
          | some v => exact absurd (fine.1 k (first s k (by simp [h]))) hk
        obtain ⟨h1, h2⟩ := both.left k hk
        simp [State.after, also, none, h1, h2]
    obtain ⟨said, rest⟩ := alike (cs := cs) (fun d hd => all d (List.mem_cons_of_mem _ hd)) next fine.2.2
    simp only [runs]
    exact ⟨by rw [said, same], by simpa using rest⟩

theorem below_reverse {os more : List Out} {k : Name} : below (os.reverse ++ more) k = (below os k || below more k) := by simp [below]

/-- **The commands below, run again from the state that the edited ones leave now, say what they said before, and leave the states that they left before, put right.** (`worked`: what's otherwise in
the kernel's hands and made by one of them as well was worked out for a constant from above.) -/
theorem given_back {made : Worked} {w : Name → Prop} {a b : State} {cs : List Cmd} (all : ∀ c ∈ cs, c.Tells made w ∧ c.Works made w ∧ c.AsksFirst)
    (ga : Good made w a.checked) (gb : Good made w b.checked) (fine : Fine w a b [] a cs) (worked : ∀ k, a.checked k ≠ b.checked k → below (runs a cs).1 k = true → w k) :
    (runs b cs).1 = (runs a cs).1 ∧ (runs b cs).2 = patched a b (runs a cs).1 (runs a cs).2 := by
  have both : Both made w a b [] a b := ⟨ga, gb, fun _ h => h, fun k h => h.elim id fun h => by simp [below] at h, fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨said, both⟩ := alike all both fine
  refine ⟨said.symm, ?_⟩
  have own_eq : (runs b cs).2.own = (patched a b (runs a cs).1 (runs a cs).2).own := by
    funext k
    simp only [patched]
    split
    · rename_i h; exact (both.own k h).symm
    · rename_i h; exact (both.left k h).2
  have checked_eq : (runs b cs).2.checked = (patched a b (runs a cs).1 (runs a cs).2).checked := by
    funext k
    simp only [patched]
    split
    · rename_i h; exact (both.checked k (.inl h)).symm
    · rename_i h
      split
      · rename_i hb
        exact (both.checked k (.inr ⟨worked k h hb, by rw [below_reverse, hb]; rfl⟩)).symm
      · rename_i hb
        exact untouched (by rw [← said]; simpa using hb)
  cases h : (runs b cs).2
  simp only [h] at own_eq checked_eq
  simp [patched] at own_eq checked_eq ⊢
  exact ⟨own_eq, checked_eq⟩

/-! ## Behind a command that runs again (spec 043 FR42)

One of the commands below asked for something that's otherwise now, and runs again. Those behind it are asked about anew, by the state that it leaves now. What's otherwise there is known without a look at all
of it: what the edited commands left otherwise, and what the one that ran again left otherwise than it would have if it had been given back, too. -/

/-- What's known to be otherwise: on the file's branch, and in what the kernel has. -/
structure Known where
  own : Name → Prop
  checked : Name → Prop

/-- Whatever is another in `b` than in `a` is known to be. -/
def Known.Covers (x : Known) (a b : State) : Prop := (∀ k, a.own k ≠ b.own k → x.own k) ∧ (∀ k, a.checked k ≠ b.checked k → x.checked k)

def Known.and (x y : Known) : Known := ⟨fun k => x.own k ∨ y.own k, fun k => x.checked k ∨ y.checked k⟩

/-- **`s` is what a command left before, and `now` what it leaves now that it ran again. If `y` has all that's otherwise in `now` than in `s` put right, `x` and `y` have all that's otherwise in `now` than in `s`.** -/
theorem covers_behind {x y : Known} {a b s now : State} {os : List Out} (h : x.Covers a b) (more : y.Covers (patched a b os s) now) : (x.and y).Covers s now := by
  constructor
  · intro k hk
    by_cases same : a.own k = b.own k
    · refine .inr (more.1 k ?_)
      simpa [patched, same] using hk
    · exact .inl (h.1 k same)
  · intro k hk
    by_cases same : a.checked k = b.checked k
    · refine .inr (more.2 k ?_)
      simpa [patched, same] using hk
    · exact .inl (h.2 k same)

/-- Where nothing is otherwise in what the one that ran again left, the ones behind it go on from what it would have left: that's the same state. -/
theorem left_the_same {y : Known} {a b s now : State} {os : List Out} (more : y.Covers (patched a b os s) now) (none : ∀ k, ¬ y.own k ∧ ¬ y.checked k) : now = patched a b os s := by
  have own : (patched a b os s).own = now.own := funext fun k => Classical.byContradiction fun h => (none k).1 (more.1 k h)
  have checked : (patched a b os s).checked = now.checked := funext fun k => Classical.byContradiction fun h => (none k).2 (more.2 k h)
  cases now
  simp_all [patched]

/-- `Fine`, as it's found: no question is about a name that's known to be otherwise. -/
def FineBy (x : Known) (w : Name → Prop) : List Out → State → List Cmd → Prop
  | _, _, [] => True
  | os, s, c :: cs => (∀ k, (c.asked s).own k → ¬ x.own k) ∧ (∀ k, (c.asked s).checked k → ¬ x.checked k ∨ w k ∧ below os k = true) ∧ FineBy x w (c.run s :: os) (s.after (c.run s)) cs

theorem fine_by {x : Known} {w : Name → Prop} {a b : State} (h : x.Covers a b) : ∀ {cs : List Cmd} {os : List Out} {s : State}, FineBy x w os s cs → Fine w a b os s cs
  | [], _, _, _ => trivial
  | _ :: _, _, _, f =>
    ⟨fun k hk => Classical.byContradiction fun no => f.1 k hk (h.1 k no),
      fun k hk => (f.2.1 k hk).imp (fun not => Classical.byContradiction fun no => not (h.2 k no)) id, fine_by h f.2.2⟩

/-- The commands below an edit as the editor goes through them: some that are given back, some that run again, and so on. -/
abbrev Below := List (List Cmd × List Cmd)

def Below.all (all : Below) : List Cmd := all.flatMap fun (given, again) => given ++ again

/-- What the editor makes of them, where `a` is what was left above them before, and `b` what's left there now: what they say, and the state behind them. -/
noncomputable def edited : State → State → Below → List Out × State
  | _, b, [] => ([], b)
  | a, b, (given, again) :: rest =>
    let was := runs a given
    let now := runs (patched a b was.1 was.2) again
    let behind := edited (runs was.2 again).2 now.2 rest
    (was.1 ++ now.1 ++ behind.1, behind.2)

/-- What the editor asks before it gives any of them back. `x` is what's known to be otherwise above them, and `more` finds what one that ran again left otherwise. -/
def Allowed (made : Worked) (w : Name → Prop) (more : State → State → Known) : Known → State → State → Below → Prop
  | _, _, _, [] => True
  | x, a, b, (given, again) :: rest =>
    let was := runs a given
    let old := runs was.2 again
    let now := runs (patched a b was.1 was.2) again
    let would := patched a b (was.1 ++ old.1) old.2
    FineBy x w [] a given ∧ (∀ k, a.checked k ≠ b.checked k → below was.1 k = true → w k) ∧ Allowed made w more (x.and (more would now.2)) old.2 now.2 rest

theorem runs_append : ∀ {cs ds : List Cmd} {s : State}, runs s (cs ++ ds) = ((runs s cs).1 ++ (runs (runs s cs).2 ds).1, (runs (runs s cs).2 ds).2)
  | [], _, _ => rfl
  | c :: cs, ds, s => by simp [runs, runs_append (cs := cs) (ds := ds) (s := s.after (c.run s))]

theorem good_behind {made : Worked} {w : Name → Prop} : ∀ {cs : List Cmd} {s : State}, (∀ c ∈ cs, c.Works made w) → Good made w s.checked → Good made w (runs s cs).2.checked
  | [], _, _, h => h
  | c :: cs, s, all, h => by
    obtain ⟨own, beside⟩ := all c (List.mem_cons_self ..) s h
    exact good_behind (cs := cs) (fun d hd => all d (List.mem_cons_of_mem _ hd)) (good_after h own beside)

/-- **What the editor makes of the commands below an edit is what a run of all of them makes: each says the same, and the state behind them is the same,** however often one runs again and the editor goes
on behind it, as long as `more` misses nothing that's otherwise. -/
theorem goes_on {made : Worked} {w : Name → Prop} {more : State → State → Known} (finds : ∀ s t, (more s t).Covers s t) :
    ∀ {all : Below} {x : Known} {a b : State}, (∀ c ∈ all.all, c.Tells made w ∧ c.Works made w ∧ c.AsksFirst) → Good made w a.checked → Good made w b.checked → x.Covers a b →
      Allowed made w more x a b all → edited a b all = runs b all.all
  | [], _, _, _, _, _, _, _, _ => rfl
  | (given, again) :: rest, x, a, b, all, ga, gb, known, ok => by
    have inGiven : ∀ c ∈ given, c.Tells made w ∧ c.Works made w ∧ c.AsksFirst := fun c h => all c (by simp [Below.all, h])
    have inAgain : ∀ c ∈ again, c.Tells made w ∧ c.Works made w ∧ c.AsksFirst := fun c h => all c (by simp [Below.all, h])
    have inRest : ∀ c ∈ Below.all rest, c.Tells made w ∧ c.Works made w ∧ c.AsksFirst := fun c h => all c (by
      simp only [Below.all, List.flatMap_cons, List.mem_append] at h ⊢
      exact .inr h)
    obtain ⟨fine, worked, next⟩ := ok
    obtain ⟨said, state⟩ := given_back inGiven ga gb (fine_by known fine) worked
    have ga' := good_behind (fun c h => (inAgain c h).2.1) (good_behind (fun c h => (inGiven c h).2.1) ga)
    have gb' := good_behind (fun c h => (inAgain c h).2.1) (good_behind (fun c h => (inGiven c h).2.1) gb)
    rw [state] at gb'
    have behind := goes_on finds (all := rest) inRest ga' gb' (covers_behind known (finds _ _)) next
    have split : Below.all ((given, again) :: rest) = given ++ (again ++ Below.all rest) := by simp [Below.all]
    simp only [edited, behind, split, runs_append, said, state, List.append_assoc]

/-! ## Who made it, as the code finds that out

`below` goes by what the runs left. The code has only the branches: the list of a branch's constants, the last one first, each with the branch that it was made on. Behind a branch's own ones are those
of the branch that it left, **as they were when it left it**: a command that was given back below an edit has an earlier version of the edited constants there, with all that their proofs made then. So a
branch's own ones end where the first name comes that is above it. They don't end where the first constant comes that is the same as above it (`Controls.by_the_constant`). -/

/-- A constant on a branch: its name, which version of it this is, and what was made for it on a branch of its own. -/
structure Const where
  name : Name
  version : Nat
  made : List Name
deriving DecidableEq

/-- The branch's own constants, where these names are above it. -/
def ownOnes (above : List Name) (branch : List Const) : List Const := branch.takeWhile fun c => c.name ∉ above

/-- **They're those that were made there,** whichever versions of the ones above it has. (Nobody makes a constant whose name is above it: `Cmd.AsksFirst`. And an edit after which the file's branch has other names gives no command
back.) -/
theorem own_ones {own above : List Const} {names : List Name} (new : ∀ c ∈ own, c.name ∉ names) (same : above.map (·.name) = names) : ownOnes names (own ++ above) = own := by
  subst same
  have none : ownOnes (above.map (·.name)) above = [] := by
    cases above with
    | nil => rfl
    | cons c cs => simp [ownOnes]
  rw [ownOnes, List.takeWhile_append_of_pos (by simpa using new)]
  exact (congrArg (own ++ ·) none).trans (List.append_nil own)

/-! ## The modules in use

What the kernel has of these is a list, not such a map: a module is in it once for each branch that noted its use, a proof's or the file's own, and once more for each time that something was worked
out which uses it (`replayConsts` adds again what's there already, and leaves out what isn't). -/

abbrev Module := Nat

/-- What a branch has noted, and what the kernel has, the oldest first. -/
structure Uses where
  own : List Module
  checked : List Module

/-- What a branch does about a module that it uses. -/
inductive Step where
  /-- It notes the use, unless it has noted that. -/
  | note (m : Module)
  /-- It has something worked out that uses it, in a context that isn't the branch's: a constant's. -/
  | workedOut (m : Module)
  /-- It works aside, as Aesop does, in a context that comes from the branch: there the use is noted only if it isn't on the branch. -/
  | aside (m : Module)

/-- `replayConsts`. -/
def Uses.again (u : Uses) (m : Module) : Uses := if m ∈ u.checked then ⟨u.own, u.checked ++ [m]⟩ else u

def Uses.step (u : Uses) : Step → Uses
  | .note m => if m ∈ u.own then u else ⟨u.own ++ [m], u.checked ++ [m]⟩
  | .workedOut m => u.again m
  | .aside m => if m ∈ u.own then u else u.again m

/-- A part of a command: a step on the file's branch, or a proof's steps on one that nobody sees again. -/
inductive Part where
  | here (s : Step)
  | proof (ss : List Step)

def Uses.part (u : Uses) : Part → Uses
  | .here s => u.step s
  | .proof ss => ⟨u.own, (ss.foldl Uses.step u).checked⟩

/-- The edited commands note the use on the file's branch now (`b`), and didn't before (`a`). -/
def isAdded (a b : Uses) (m : Module) : Bool := decide (m ∈ b.own) && !decide (m ∈ a.own)

/-- The question whether the kernel has `m`, asked in the old run at `u`, has the same answer now, and isn't about a use that the file's branch has noted in one of the two runs alone. -/
def Same (a b u : Uses) (m : Module) : Prop :=
  isAdded a b m = false ∧ ((m ∈ a.checked ↔ m ∈ b.checked) ∨ m ∈ u.checked.drop a.checked.length)

def FineStep (a b u : Uses) : Step → Prop
  | .note _ => True
  | .workedOut m => Same a b u m
  | .aside m => m ∉ u.own → Same a b u m

def FineSteps (a b : Uses) : Uses → List Step → Prop
  | _, [] => True
  | u, s :: ss => FineStep a b u s ∧ FineSteps a b (u.step s) ss

def FineParts (a b : Uses) : Uses → List Part → Prop
  | _, [] => True
  | u, .here s :: ps => FineStep a b u s ∧ FineParts a b (u.step s) ps
  | u, .proof ss :: ps => FineSteps a b u ss ∧ FineParts a b (u.part (.proof ss)) ps

/-- What the commands below left, put right: the edited commands' uses as they are now, then those that were noted below, but for the ones that the edited commands note on the file's branch now. -/
def patchedUses (a b u : Uses) : Uses :=
  ⟨b.own ++ (u.own.drop a.own.length).filter (!isAdded a b ·), b.checked ++ (u.checked.drop a.checked.length).filter (!isAdded a b ·)⟩

/-- The run from `a` is at `u`, and the one from `b` at `v`. -/
structure Beside (a b u v : Uses) (own checked : List Module) : Prop where
  own_u : u.own = a.own ++ own
  own_v : v.own = b.own ++ own.filter (!isAdded a b ·)
  checked_u : u.checked = a.checked ++ checked
  checked_v : v.checked = b.checked ++ checked.filter (!isAdded a b ·)

/-- A use that isn't among those is on both branches, or on none. -/
theorem Beside.same_own {a b u v : Uses} {o c : List Module} (h : Beside a b u v o c) (keeps : ∀ m ∈ a.own, m ∈ b.own) {m : Module} (hm : isAdded a b m = false) :
    m ∈ v.own ↔ m ∈ u.own := by
  have : m ∈ b.own → m ∈ a.own := by simpa [isAdded] using hm
  simp only [h.own_u, h.own_v, List.mem_append, List.mem_filter, hm, Bool.not_false, and_true]
  exact ⟨fun h => h.imp this id, fun h => h.imp (keeps m) id⟩

theorem Beside.again {a b u v : Uses} {o c : List Module} (h : Beside a b u v o c) {m : Module} (hm : Same a b u m) : ∃ c', Beside a b (u.again m) (v.again m) o c' := by
  obtain ⟨hm, same⟩ := hm
  have : m ∈ v.checked ↔ m ∈ u.checked := by
    simp only [h.checked_u, List.drop_left] at same
    simp only [h.checked_u, h.checked_v, List.mem_append, List.mem_filter, hm, Bool.not_false, and_true]
    rcases same with same | same
    · rw [same]
    · simp [same]
  by_cases hu : m ∈ u.checked
  · refine ⟨c ++ [m], ?_⟩
    simp only [Uses.again, hu, this.2 hu, ite_true]
    exact ⟨h.own_u, h.own_v, by simp [h.checked_u], by simp [h.checked_v, List.filter_append, hm]⟩
  · simp only [Uses.again, hu, mt this.1 hu, ite_false]
    exact ⟨c, h⟩

theorem Beside.step {a b u v : Uses} {o c : List Module} (keeps : ∀ m ∈ a.own, m ∈ b.own) (h : Beside a b u v o c) {s : Step} (fine : FineStep a b u s) :
    ∃ o' c', Beside a b (u.step s) (v.step s) o' c' := by
  cases s with
  | workedOut m => exact ⟨o, h.again fine⟩
  | aside m =>
    by_cases hu : m ∈ u.own
    · have hv : m ∈ v.own := by
        cases hm : isAdded a b m with
        | false => exact (h.same_own keeps hm).2 hu
        | true =>
          simp only [isAdded, Bool.and_eq_true, decide_eq_true_eq] at hm
          simp [h.own_v, hm.1]
      simp only [Uses.step, hu, hv, ite_true]
      exact ⟨o, c, h⟩
    · have same := fine hu
      simp only [Uses.step, hu, mt (h.same_own keeps same.1).1 hu, ite_false]
      exact ⟨o, h.again same⟩
  | note m =>
    cases hm : isAdded a b m with
    | false =>
      by_cases hu : m ∈ u.own
      · simp only [Uses.step, hu, (h.same_own keeps hm).2 hu, ite_true]
        exact ⟨o, c, h⟩
      · simp only [Uses.step, hu, mt (h.same_own keeps hm).1 hu, ite_false]
        exact ⟨o ++ [m], c ++ [m], by simp [h.own_u], by simp [h.own_v, List.filter_append, hm], by simp [h.checked_u], by simp [h.checked_v, List.filter_append, hm]⟩
    | true =>
      have hv : m ∈ v.own := by
        have := hm
        simp only [isAdded, Bool.and_eq_true, decide_eq_true_eq] at this
        simp [h.own_v, this.1]
      simp only [Uses.step, hv, ite_true]
      by_cases hu : m ∈ u.own
      · simp only [hu, ite_true]
        exact ⟨o, c, h⟩
      · simp only [hu, ite_false]
        exact ⟨o ++ [m], c ++ [m], by simp [h.own_u], by simp [h.own_v, List.filter_append, hm], by simp [h.checked_u], by simp [h.checked_v, List.filter_append, hm]⟩

theorem Beside.steps {a b : Uses} (keeps : ∀ m ∈ a.own, m ∈ b.own) :
    ∀ {ss : List Step} {u v : Uses} {o c : List Module}, Beside a b u v o c → FineSteps a b u ss → ∃ o' c', Beside a b (ss.foldl Uses.step u) (ss.foldl Uses.step v) o' c'
  | [], _, _, o, c, h, _ => ⟨o, c, h⟩
  | s :: ss, _, _, _, _, h, fine => by
    obtain ⟨_, _, next⟩ := h.step keeps fine.1
    exact Beside.steps (ss := ss) keeps next fine.2

theorem Beside.parts {a b : Uses} (keeps : ∀ m ∈ a.own, m ∈ b.own) :
    ∀ {ps : List Part} {u v : Uses} {o c : List Module}, Beside a b u v o c → FineParts a b u ps → ∃ o' c', Beside a b (ps.foldl Uses.part u) (ps.foldl Uses.part v) o' c'
  | [], _, _, o, c, h, _ => ⟨o, c, h⟩
  | .here s :: ps, _, _, _, _, h, fine => by
    obtain ⟨_, _, next⟩ := h.step keeps fine.1
    exact Beside.parts (ps := ps) keeps next fine.2
  | .proof ss :: ps, _, _, _, _, h, fine => by
    obtain ⟨_, _, inside⟩ := Beside.steps keeps h fine.1
    exact Beside.parts (ps := ps) keeps ⟨h.own_u, h.own_v, inside.checked_u, inside.checked_v⟩ fine.2

/-- **The commands below leave the lists of modules in use that they left before, put right,** if the edited commands still note on the file's branch what they noted there, and nobody below who
asks the kernel for a use asks for one that's otherwise. -/
theorem uses_given_back {a b : Uses} {ps : List Part} (keeps : ∀ m ∈ a.own, m ∈ b.own) (fine : FineParts a b a ps) :
    ps.foldl Uses.part b = patchedUses a b (ps.foldl Uses.part a) := by
  obtain ⟨o, c, h⟩ := Beside.parts keeps (u := a) (v := b) (o := []) (c := []) ⟨by simp, by simp, by simp, by simp⟩ fine
  cases hv : ps.foldl Uses.part b
  simp only [hv] at h
  simp [patchedUses, h.own_u, h.checked_u, ← h.own_v, ← h.checked_v]

/-! ## Controls -/

namespace Controls

def nothing : Map := fun _ => none
/-- The edited proof had the constant 7 worked out, and doesn't any more. -/
def before : State := ⟨nothing, fun k => if k = 7 then some 70 else none⟩
def now : State := ⟨nothing, nothing⟩

/-- A command that names 7 by hand, and doesn't have it worked out: the kernel finds it or doesn't. -/
def by_hand : Cmd where
  run s := ⟨nothing, nothing, (s.checked 7).getD 0⟩
  asked _ := ⟨fun _ => False, fun k => k = 7⟩

/-- It says something else, and isn't given back. -/
theorem asked_by_hand : (runs now [by_hand]).1.map (·.said) ≠ (runs before [by_hand]).1.map (·.said) ∧
    ¬ Fine (fun _ => True) before now [] before [by_hand] :=
  ⟨by decide, fun h => absurd (h.2.1 7 rfl) (by simp [below, before, now, nothing])⟩

/-- One that has it worked out itself: it asks its own branch. -/
def works_out : Cmd where
  run _ := ⟨nothing, fun k => if k = 7 then some 70 else none, 1⟩
  asked _ := ⟨fun k => k = 7, fun _ => False⟩

/-- A command that made 6, and was given back below an edit of 5, whose proof had 7 worked out before that. -/
def given_back_once : List Const := [⟨6, 0, []⟩, ⟨5, 0, [7]⟩]

/-- By its names it made 6 and nothing else. Up to the first constant that's above it now (5 in its next version) it would have made 7, too, and nobody would take that out. -/
theorem by_the_constant : ownOnes [5] given_back_once = [⟨6, 0, []⟩] ∧ (given_back_once.takeWhile (· ∉ [⟨5, 1, []⟩])).flatMap (·.made) = [7] := by decide

/-- It's given back, and 7 stays: a run from now on has it from that command. -/
theorem taken_out_for_all : Fine (fun _ => True) before now [] before [works_out] ∧ (runs now [works_out]).2.checked 7 = some 70 ∧ now.checked 7 = none :=
  ⟨⟨fun _ _ => rfl, fun _ h => h.elim, trivial⟩, by decide, rfl⟩

/-- The edited command notes the use of the module 5 itself now, and below somebody has something worked out that uses it: the kernel's list has it twice. A run that asks only what a proof noted (`a` and
`b` alike but for the file's branch) wouldn't be seen to be another. -/
theorem noted_by_the_file : ([Part.here (.workedOut 5)].foldl Uses.part ⟨[5], [5]⟩).checked = [5, 5] ∧
    (patchedUses ⟨[], []⟩ ⟨[5], [5]⟩ ([Part.here (.workedOut 5)].foldl Uses.part ⟨[], []⟩)).checked = [5] := by decide

/-- An edited command left the constant 5 otherwise. -/
def five (v : Val) : State := ⟨fun k => if k = 5 then some v else none, fun k => if k = 5 then some v else none⟩

/-- One that says what 5 is. -/
def says_five : Cmd where
  run s := ⟨nothing, nothing, (s.own 5).getD 0⟩
  asked _ := ⟨fun k => k = 5, fun _ => False⟩

/-- One that looks at the clock: it runs again each time, and leaves what it left. -/
def the_clock : Cmd where
  run _ := ⟨nothing, nothing, 0⟩
  asked _ := ⟨fun _ => False, fun _ => False⟩

/-- Behind one that ran again and left what it had left, whoever goes by that alone gives back a command that asks for what the edit changed, and that says something else now. What's known of the edit
(`x`) says that it has to run. -/
theorem forgets_the_edit : (runs (five 1) [the_clock, says_five]).1.map (·.said) ≠ (runs (five 2) [the_clock, says_five]).1.map (·.said) ∧
    FineBy ⟨fun _ => False, fun _ => False⟩ (fun _ => True) [] (five 1) [says_five] ∧
    ¬ FineBy (Known.and ⟨fun k => k = 5, fun k => k = 5⟩ ⟨fun _ => False, fun _ => False⟩) (fun _ => True) [] (five 1) [says_five] :=
  ⟨by decide, ⟨fun _ _ h => h, fun _ h => h.elim, trivial⟩, fun h => h.1 5 rfl (.inl rfl)⟩

end Controls

#print axioms given_back
#print axioms goes_on
#print axioms left_the_same
#print axioms Controls.forgets_the_edit
#print axioms uses_given_back
#print axioms own_ones
#print axioms Controls.asked_by_hand
#print axioms Controls.taken_out_for_all
#print axioms Controls.noted_by_the_file
#print axioms Controls.by_the_constant

end MadeOnABranch
