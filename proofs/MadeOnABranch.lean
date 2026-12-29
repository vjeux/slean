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

What this rests on, and isn't said here: that a command does the same if everything that it asked for is the same (`Cmd.Tells`: that's spec 031 FR88's records); that who puts a name on the file's
branch has asked whether it's there (Lean refuses a second one, `Cmd.AsksFirst`); and that whoever has something worked out under a name gets the same (`Good`: `realizeConst`). A name's value here is the constant with
all that the extensions keep by its name (`Lean.Meta.congrKindsExt`, `Lean.defeqAttr`, ..), which are made with it.

The controls: a question of the kernel's for a name that the asking branch hasn't got does make a difference (`Controls.asked_by_hand`), and so does taking a name out that a command below made too
(`Controls.taken_out_for_all`).

| here | in the code | as read |
|---|---|---|
| `State.own`: what a branch has itself | `ports/slean-lean/src/env/environment.rs` `has_itself` | `43be7700` |
| `Asked`: a question to one's own branch or to all, of a constant | `ports/slean-lean/src/env/environment.rs` `record_local` | `7846fdb0` |
| the same: of an extension's state, or of one of its keys | `ports/slean-lean/src/env/environment.rs` `record_state_read` | `4edce4bf` |
| the same: which states a branch has | `ports/slean-lean/src/env/environment.rs` `is_own` | `4e1f9b06` |
| the same: the kernel's, or `Meta`'s | `ports/slean-kernel-lean/src/nbe_bridge.rs` `Loader::record_read` | `9fb66b63` |
| the same: while it works for a branch | `engines/slean-record/src/lib.rs` `record_checked` | `e78e5147` |
| the same: whether a module's use was noted before | `ports/slean-lean/src/env/extra_mod_uses.rs` `asks_who_noted` | `6d0c88dd` |
| `Fine` | `ports/slean-lean/src/reuse/fast.rs` `conflicts` | `95175cd6` |
| the same: what's in either run, since a command in between made it | `ports/slean-lean/src/env/extra_mod_uses.rs` `noted_since` | `38db9a6e` |
| `a` and `b`: what's otherwise, and where | `ports/slean-lean/src/reuse/lean.rs` `changes` | `0b78c1fa` |
| `below` | `ports/slean-lean/src/env/environment.rs` `MadeBelow::has` | `6ec3b896` |
| the same: up to which command | `ports/slean-lean/src/env/environment.rs` `MadeBelow::of` | `4dea996c` |
| `patched`: constants | `ports/slean-lean/src/env/environment.rs` `replace_local_constants` | `4f45d2c3` |
| the same: what the extensions keep by their names | `ports/slean-lean/src/env/environment.rs` `replace_checked_map_keys` | `242df1b3` |
| the same: the modules in use | `ports/slean-lean/src/env/environment.rs` `patch_dedup_list` | `a68d3128` |
| the same: a constant is taken out of what the kernel has | `ports/slean-kernel-lean/src/environment.rs` `without_constant` | `fd223900` |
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

/-- It's given back, and 7 stays: a run from now on has it from that command. -/
theorem taken_out_for_all : Fine (fun _ => True) before now [] before [works_out] ∧ (runs now [works_out]).2.checked 7 = some 70 ∧ now.checked 7 = none :=
  ⟨⟨fun _ _ => rfl, fun _ h => h.elim, trivial⟩, by decide, rfl⟩

end Controls

#print axioms given_back
#print axioms Controls.asked_by_hand
#print axioms Controls.taken_out_for_all

end MadeOnABranch
