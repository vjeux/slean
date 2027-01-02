/-!
# What a command makes doesn't depend on the numbers of its fresh names (spec 043)

Lean's generator gives each fresh name of a file the next number, `_uniq.1`, `_uniq.2` and on, and a task that a command starts gets a number of its own and counts below that,
`_uniq.557.1`. So an edit moves the numbers of every command below it, and a command that's elaborated before its turn can't know where its own begin.

What has to hold: **a command that asked for none of its numbers, and leaves none, makes the same wherever they begin** (`the_same_wherever`). So what it made once can be
put in its place in any later run that answers its questions as the first one did, and the counter goes on by as many as it took (`a_file_put_together`).

## The model

A command is a program (`Prog`): one thing after the other, each chosen by what came before. It asks the environment something and goes on by the answer. It makes a name. It
asks something of one of its names: a name's hash, its number, its text (`shows`). It reads the number that comes next, and makes no name (`looks`). It asks whether one of its
names is an old one that an answer gave it. At its end it leaves something, in which names may stand anywhere (`Made`). Nothing is said of what the questions, the answers and
the things are.

**A generator of its own.** A program can put another one in the place of Lean's, or Lean's with another number. Then the names that come are whatever that one gives, in this command and
in those below it. So from there on a command is anything at all that goes by the environment and by the number that it began with (`own`), and it has a note
(`why_a_generator_of_its_own_is_noted`). Two ways lead there. Code makes a generator under the prefix of the command's own names with a number that it has from elsewhere, and tells of that as
it does it. Or it takes one that was there before: an older command left it somewhere, or a constant has it. Each command is given its generator with a prefix that's an object of its own, and a
generator that only counts on, or makes a child, keeps that object. So at the command's end one look at the prefix says whether what's left is what was given, however many others stood there meanwhile:
what one of those gave while the command ran had the names of another command, whose numbers are no more this one's than those of an import. (A proof that's edited at its end goes on from the run before, with the generator
that this one left there, and proofs/KeptFirstPart.lean takes the two for one. That generator has the object that the run before was given. Both began with the same state, so it counts on from the same number, and it counts as given, too.)

**What isn't made as a generator** can be taken for one: a program's own structure whose first two fields are a prefix and a number, or a pair, by unsafe code or since a function gets its fields from it. With the command's own prefix in it nobody could tell it from
the command's own later. So who makes any other object with a prefix by which the command's names begin as its first field, or puts one there, counts as one that makes a generator anew. And a number that's only counted on from
has to be read of a generator of the kind that's made of it. A name's number, too: an auxiliary declaration's name isn't known by its form, so who makes one by hand has the number shown.

A program knows a name of its own by which of them it is (`Fin k`, the `k` made so far), so two of them are the same in one run where they are in the other. The name that
the `a`th one gets where the numbers begin at `first` is `the first a`: any names, one of them for each `a`.

**An old name can have the number of a new one:** an import's names had their own file's numbers, and some stand in its tables (`_uniq.7101` in `grind`'s pattern of
`List.length_erase`). So the old names that a command was given are looked at (`Left.met`), and none may be one of its own, where it was run as where it's put.

**Where a number can't show** a program may look at all of them without a note: what it makes of them has to be the same wherever they begin (`Prog.whichever`). That's so of
the order of two of its names by their numbers, which move together, and of what's proved below for each kind of walk over a map, whose order goes by the hashes
(`whether_one_is`, `a_set_again`, `sorted_by_its_own_place`).

**A key that nobody met shows as well.** A walk over a map may end before it has met all keys, and where it ends goes by those that it didn't meet, as does whatever a
part of a map says of an old key's place (`why_a_key_that_nobody_met_is_noted`). So whoever gets at such a part has each of the command's names that's a key there shown.

**What nobody looks at:** whether an old name that a command met has the number of one of its own (`Left.New`). Lean's `grind` leaves a variable of its own in the pattern
of a theorem or two of the library, and who gets the number of that one takes the one for the other, in Lean as here. So such a command may make something else with other
numbers, by chance, though it has no note. (No command of Mathlib's did in three runs with other numbers.)

**Auxiliary declarations** outside of any declaration are counted by a generator of their own (`_private.M.0._aux_3`). All of this goes for its numbers as well, with a note of its own.

A command's heartbeats aren't part of this: a map's nodes split where two hashes are alike, so there can be a few more or less of them. Who's given their count, or meets
their limit, has asked for something that isn't here.

| here | in the code | as read |
|---|---|---|
| `Left.shown`: the note | `engines/slean-record/src/lib.rs` `a_number_shows` | `50459f1a` |
| `the first a`: from which number on a name is one of the command's own | `engines/slean-record/src/lib.rs` `numbers_from` | `738cf272` |
| the same: for whoever looks | `engines/slean-record/src/lib.rs` `numbers_looked_for` | `2fe6c84b` |
| the same: which names are | `engines/lean-obj/src/numbers.rs` `is_numbered` | `addc80ec` |
| the same: whether one is in something | `engines/lean-obj/src/numbers.rs` `is_in` | `1fbfde93` |
| the same: or there's more to look at than there's time for | `engines/slean-record/src/lib.rs` `numbers_looked_at` | `678cabf1` |
| `shows`: what goes by a hash, or by a number | `engines/lean-obj/src/numbers.rs` `show` | `83ac17d7` |
| the same: to whoever applies a closure | `engines/lean-obj/src/numbers.rs` `show_to_whom` | `370324f2` |
| the same: unless he asks by himself | `engines/slean-base/src/numbers.rs` `is_asked` | `73bf3405` |
| `shows`: a map's order, by all its keys | `engines/slean-rt/src/containers/walked.rs` `Walk::meets` | `0b306807` |
| `shows`: where a map's keys are, by a part of it | `engines/slean-rt/src/containers/walked.rs` `looked_into` | `3f066e2a` |
| the same: whether one of the command's is among them | `engines/lean-obj/src/numbers.rs` `is_a_key` | `8e0bc67d` |
| the same: which objects are a map's, and where they have their keys | `engines/lean-obj/src/numbers.rs` `has_key` | `0e862bdd` |
| `shows`: which of two comes first | `engines/slean-rt/src/containers/walked.rs` `compared` | `cbb7fc5c` |
| `shows`: a name's text | `ports/lean-types/src/names.rs` `numbers_show` | `a895189c` |
| `looks`: the generator itself, whose number is there to be read | `engines/lean-obj/src/numbers.rs` `is_fresh` | `af2acca7` |
| the same of the one that counts auxiliary declarations | `engines/lean-obj/src/numbers.rs` `is_auxiliary` | `095230d6` |
| `looks`, and `name`: which of a generator's numbers code only counts on from; `own`: whether it makes a generator anew | `engines/slean-ir/src/numbers.rs` `Counts::of` | `f83e91a2` |
| `own`: one is made anew, with the prefix of the command's own names | `engines/slean-ir/src/numbers.rs` `made_anew` | `6c307975` |
| the same: in its cell | `engines/slean-ir/src/numbers.rs` `set_anew` | `c627c80a` |
| the same: what isn't made as a generator and gets a first field | `engines/slean-ir/src/numbers.rs` `like_one` | `ab8a5685` |
| the same: with one of these prefixes | `engines/slean-ir/src/numbers.rs` `made_like_one` | `a6156486` |
| `looks`: a number that's only counted on from, of something else than a generator of that kind | `engines/slean-ir/src/numbers.rs` `counts_on` | `1149bc23` |
| the same: in compiled code | `engines/slean-ir/src/jit/mod.rs` `Translator::tell_on` | `01f71ff3` |
| the same: and who does that stays a function of its own | `engines/slean-ir/src/numbers.rs` `makes_anew` | `d9c501cd` |
| `own`: the command leaves another generator than it was given: what it's given | `ports/slean-lean/src/reuse/kept.rs` `Given::to` | `4ba167ab` |
| the same: what it leaves | `ports/slean-lean/src/reuse/kept.rs` `Given::look_at` | `70832702` |
| `shows`: a name's number, which a program reads | `ports/slean-lean/src/env/raw_fields.rs` `number_of_a_name` | `f88b6192` |
| `shows`, in a program's code: a hash | `engines/slean-ir/src/numbers.rs` `sees` | `05e8ef80` |
| the same: a part of a map | `engines/slean-ir/src/numbers.rs` `looks_into` | `4e805395` |
| the same: where nobody can look | `engines/slean-ir/src/numbers.rs` `looks_into_opened` | `d88cb47f` |
| the same: which fields are such a part | `engines/slean-ir/src/numbers.rs` `of_a_map` | `2dca055a` |
| the same: whose answer is for the caller to ask about | `engines/slean-ir/src/numbers.rs` `is_for_its_caller` | `28738799` |
| the same: which functions tell | `engines/slean-ir/src/numbers.rs` `How::of` | `d6c91264` |
| the same: of what | `engines/slean-ir/src/numbers.rs` `How::tells_of` | `8473d414` |
| the same: what a function's caller has as well | `engines/slean-ir/src/numbers.rs` `its_own` | `fca88819` |
| the same: a word, in the interpreter | `engines/slean-ir/src/interp.rs` `Interp::tell_what_answers` | `2c8391f5` |
| the same: a part of a map | `engines/slean-ir/src/interp.rs` `Interp::tell_look` | `5b83cfd7` |
| the same: a word, in code compiled just in time | `engines/slean-ir/src/jit/mod.rs` `Translator::tell_what_it_sees` | `afcb65c6` |
| the same: a part of a map | `engines/slean-ir/src/jit/mod.rs` `Translator::tell_look` | `d2731c7d` |
| `whichever`: a key is looked up | `engines/slean-ir/src/numbers.rs` `is_look` | `cae6ea1d` |
| `whichever`: the others' order, wherever its own are | `engines/slean-rt/src/containers/phash_map.rs` `order_whatever_else` | `6dd4dab9` |
| `Made.names`: in an extension's state | `ports/slean-lean/src/reuse/kept.rs` `look` | `4ebb704d` |
| the same: in a constant | `ports/slean-lean/src/reuse/kept.rs` `look_at_declaration` | `dd0a4fd8` |
| the same: in a scope | `ports/slean-lean/src/reuse/kept.rs` `look_at_scopes` | `07047c98` |
| the same: in an option | `ports/slean-lean/src/reuse/kept.rs` `look_at_options` | `df2f9b9c` |
| `Allowed`: what's asked before something is given back | `ports/slean-reuse/src/fast.rs` `conflicts` | `c2a620db` |
| `State.after`: the generators go on | `ports/slean-reuse/src/splice.rs` `Numbers::behind` | `c9fc222c` |
| the same: they count alike before and now | `ports/slean-reuse/src/splice.rs` `Numbers::new` | `a62b7683` |
-/

namespace FreshNumbers

variable {Q A X N : Type}

/-- Something made: anything at all, with names among it. -/
inductive Made (X N : Type) where
  | of (x : X)
  | name (n : N)
  | node (x : X) (l r : Made X N)

/-- The same with other names. -/
def Made.map {N M : Type} (f : N → M) : Made X N → Made X M
  | .of x => .of x
  | .name n => .name (f n)
  | .node x l r => .node x (l.map f) (r.map f)

/-- The names in it. -/
def Made.names {N : Type} : Made X N → List N
  | .of _ => []
  | .name n => [n]
  | .node _ l r => l.names ++ r.names

/-- What a command leaves that made `names` names. -/
inductive Leaves (X N : Type) (names : Nat) where
  /-- Something with some of these in it. -/
  | made (m : Made X (Fin names))
  /-- Where it put a generator of its own in the place of Lean's: something with whatever names in it, and the number that the next command's begin with. -/
  | own (m : Made X N) (next : Nat)

/-- What a command does that has made `k` names so far; `the first a` is the name that its `a`th one gets where the numbers begin at `first`. -/
inductive Prog (Q A X N : Type) (the : Nat → Nat → N) : Nat → Type 1 where
  | done {k : Nat} (made : Made X (Fin k)) : Prog Q A X N the k
  | ask {k : Nat} (q : Q) (next : A → Prog Q A X N the k) : Prog Q A X N the k
  | name {k : Nat} (next : Prog Q A X N the (k + 1)) : Prog Q A X N the k
  /-- Something of its name `a`: its hash, its number, its text. -/
  | shows {k : Nat} (a : Fin k) (next : N → Prog Q A X N the k) : Prog Q A X N the k
  /-- The name that it would make next: the generator's number. -/
  | looks {k : Nat} (next : N → Prog Q A X N the k) : Prog Q A X N the k
  /-- It puts a generator of its own in the place of Lean's: what it leaves then, and the number that the next command's names begin with. -/
  | own {k : Nat} (rest : (Q → A) → Nat → Made X N × Nat) : Prog Q A X N the k
  /-- Whether its name `a` is the old one `old`. -/
  | isOld {k : Nat} (a : Fin k) (old : N) (next : Bool → Prog Q A X N the k) : Prog Q A X N the k
  /-- Something that it works out by all of its names, and that's the same wherever the numbers begin. -/
  | whichever {k : Nat} {B : Type} (f : (Fin k → N) → B) (same : ∀ first next, (f fun a => the first a) = f fun a => the next a)
      (go : B → Prog Q A X N the k) : Prog Q A X N the k

/-- What a run leaves. -/
structure Left (Q A X N : Type) where
  /-- How many names it made. -/
  names : Nat
  made : Leaves X N names
  /-- What was asked, with the answers, in order. -/
  asked : List (Q × A)
  /-- The note: which of its names showed. -/
  shown : List Nat
  /-- The old names that it compared its own with. -/
  met : List N

def Left.asks (l : Left Q A X N) (e : Q × A) : Left Q A X N := { l with asked := e :: l.asked }
def Left.shows (l : Left Q A X N) (a : Nat) : Left Q A X N := { l with shown := a :: l.shown }
def Left.meets (l : Left Q A X N) (old : N) : Left Q A X N := { l with met := old :: l.met }

variable [DecidableEq N] {the : Nat → Nat → N}

/-- A run where the environment answers by `env`, and the numbers begin at `first`. -/
def Prog.run (env : Q → A) (first : Nat) : {k : Nat} → Prog Q A X N the k → Left Q A X N
  | k, .done made => ⟨k, .made made, [], [], []⟩
  | _, .ask q next => ((next (env q)).run env first).asks (q, env q)
  | _, .name next => next.run env first
  | _, .shows a next => ((next (the first a)).run env first).shows a
  | k, .looks next => ((next (the first k)).run env first).shows k
  | k, .own rest => ⟨k, .own (rest env first).1 (rest env first).2, [], [], []⟩
  | _, .isOld a old next => ((next (the first a = old)).run env first).meets old
  | _, .whichever f _ go => (go (f fun a => the first a)).run env first

/-- A run makes at least the names that it had. -/
theorem names_at_least (env : Q → A) (first : Nat) {k : Nat} (p : Prog Q A X N the k) : k ≤ (p.run env first).names := by
  induction p with
  | done => exact Nat.le_refl _
  | name next ih => exact Nat.le_of_succ_le ih
  | ask q next ih => exact ih _
  | shows a next ih => exact ih _
  | looks next ih => exact ih _
  | own => exact Nat.le_refl _
  | isOld a old next ih => exact ih _
  | whichever f same go ih => exact ih _

/-- It went on with Lean's generator. -/
def Left.Leans (l : Left Q A X N) : Prop := ∃ m, l.made = .made m

/-- None of the old names that a run met is one of its own, where the numbers begin at `first`. -/
def Left.New (the : Nat → Nat → N) (l : Left Q A X N) (first : Nat) : Prop := ∀ old ∈ l.met, ∀ a < l.names, the first a ≠ old

/-- **Both runs leave the same**, where the environment answers alike what the first one asked, none of that one's names showed, it went on with Lean's generator, and it met no
old name that's one of its own, by where the numbers begin in the one run or in the other. -/
theorem run_the_same (env now : Q → A) (first next : Nat) {k : Nat} (p : Prog Q A X N the k) (answers : ∀ e ∈ (p.run env first).asked, now e.1 = e.2)
    (none : (p.run env first).shown = []) (leans : (p.run env first).Leans) (new : (p.run env first).New the first) (new' : (p.run env first).New the next) :
    p.run now next = p.run env first := by
  induction p with
  | done => rfl
  | ask q go ih =>
    have here : now q = env q := answers (q, env q) (List.mem_cons_self ..)
    simp only [Prog.run, here]
    rw [ih (env q) (fun e he => answers e (List.mem_cons_of_mem _ he)) none leans new new']
  | name go ih => exact ih answers none leans new new'
  | shows a go ih => simp [Prog.run, Left.shows] at none
  | looks go ih => simp [Prog.run, Left.shows] at none
  | own rest => simp [Prog.run, Left.Leans] at leans
  | isOld a old go ih =>
    have least := names_at_least env first (go (the first a = old))
    have lt := Nat.lt_of_lt_of_le a.isLt least
    have here : decide (the first a = old) = false := by simpa using new old (List.mem_cons_self ..) a lt
    have there : decide (the next a = old) = false := by simpa using new' old (List.mem_cons_self ..) a lt
    simp only [Prog.run, here, there] at answers none leans new new' ⊢
    rw [ih false answers none leans (fun o ho => new o (List.mem_cons_of_mem _ ho)) fun o ho => new' o (List.mem_cons_of_mem _ ho)]
  | whichever f same go ih =>
    simp only [Prog.run, same next first]
    exact ih _ answers none leans new new'

omit [DecidableEq N] in
theorem map_of_none {N M : Type} (f g : N → M) (m : Made X N) (none : m.names = []) : m.map f = m.map g := by
  induction m with
  | of => rfl
  | name => simp [Made.names] at none
  | node x l r h h' =>
    simp only [Made.names, List.append_eq_nil_iff] at none
    simp [Made.map, h none.1, h' none.2]

/-- What a command left, with the names in it where the numbers begin at `first`. -/
def Left.with (the : Nat → Nat → N) (l : Left Q A X N) (first : Nat) : Made X N :=
  match l.made with
  | .made m => m.map fun a => the first a.val
  | .own m _ => m

/-- The number that the next command's names begin with, where this one's began at `first`. -/
def Left.goes_on (l : Left Q A X N) (first : Nat) : Nat :=
  match l.made with
  | .made _ => first + l.names
  | .own _ next => next

/-- `l` is what a run of `p` left whose numbers began at `first`, in some environment, none of its names shows, in what it did or in what it left, and it went on with Lean's
generator: **it has no note.** -/
structure Left.Without (l : Left Q A X N) (p : Prog Q A X N the 0) (first : Nat) : Prop where
  made_by : ∃ env, l = p.run env first
  not_shown : l.shown = []
  not_left : ∃ m, l.made = .made m ∧ m.names = []

/-- **Theorem 1.** A command without a note makes the same wherever its numbers begin, and takes as many. -/
theorem the_same_wherever {l : Left Q A X N} {p : Prog Q A X N the 0} {first : Nat} (of : l.Without p first) (new : l.New the first) (now : Q → A)
    (answers : ∀ e ∈ l.asked, now e.1 = e.2) (next : Nat) (new' : l.New the next) :
    let its := p.run now next
    its.goes_on next = next + l.names ∧ its.with the next = l.with the first := by
  obtain ⟨env, is⟩ := of.made_by
  obtain ⟨m, made, none⟩ := of.not_left
  have leans : l.Leans := ⟨m, made⟩
  have same : p.run now next = l := by
    rw [is] at answers new new' leans ⊢
    exact run_the_same env now first next p answers (is ▸ of.not_shown) leans new new'
  intro its
  have same : its = l := same
  rw [same]
  simp only [Left.goes_on, Left.with, made]
  exact ⟨trivial, map_of_none _ _ _ none⟩

/-! ## A file: one command after the other -/

/-- What a file's commands go on from: what the environment answers, and the next number. -/
structure State (Q A : Type) where
  env : Q → A
  next : Nat

/-- The state behind a command that left `made` and behind which the names begin with `next`, where `put` says what the environment answers with it. -/
def State.after (s : State Q A) (put : Made X N → (Q → A) → Q → A) (made : Made X N) (next : Nat) : State Q A := ⟨put made s.env, next⟩

/-- A run of the file's commands. -/
def runs (put : Made X N → (Q → A) → Q → A) : List (Prog Q A X N the 0) → State Q A → State Q A
  | [], s => s
  | p :: ps, s =>
    let its := p.run s.env s.next
    runs put ps (s.after put (its.with the s.next) (its.goes_on s.next))

/-- A command of a file: to be run, or with what it left before, when its numbers began at `first`. -/
inductive Step (Q A X N : Type) (the : Nat → Nat → N) where
  | run (p : Prog Q A X N the 0)
  | given (p : Prog Q A X N the 0) (first : Nat) (l : Left Q A X N)

def Step.prog : Step Q A X N the → Prog Q A X N the 0
  | .run p => p
  | .given p _ _ => p

/-- What's done with them: what was left before is put in the command's place, and the generator goes on by as many as it took then. -/
def puts (put : Made X N → (Q → A) → Q → A) : List (Step Q A X N the) → State Q A → State Q A
  | [], s => s
  | .run p :: ps, s =>
    let its := p.run s.env s.next
    puts put ps (s.after put (its.with the s.next) (its.goes_on s.next))
  | .given _ first l :: ps, s => puts put ps (s.after put (l.with the first) (s.next + l.names))

/-- What's looked at before something is put in a command's place, from the state that the file is in then. -/
def Allowed (put : Made X N → (Q → A) → Q → A) : List (Step Q A X N the) → State Q A → Prop
  | [], _ => True
  | .run p :: ps, s =>
    let its := p.run s.env s.next
    Allowed put ps (s.after put (its.with the s.next) (its.goes_on s.next))
  | .given p first l :: ps, s =>
    l.Without p first ∧ l.New the first ∧ (∀ e ∈ l.asked, s.env e.1 = e.2) ∧ l.New the s.next ∧ Allowed put ps (s.after put (l.with the first) (s.next + l.names))

/-- **Theorem 2.** A file put together of what its commands left before, wherever their numbers began then, and of runs of the others ends in the state in which a run of all of
them ends. -/
theorem a_file_put_together (put : Made X N → (Q → A) → Q → A) (steps : List (Step Q A X N the)) (s : State Q A) (allowed : Allowed put steps s) :
    puts put steps s = runs put (steps.map Step.prog) s := by
  induction steps generalizing s with
  | nil => rfl
  | cons step steps ih =>
    cases step with
    | run p => exact ih _ allowed
    | given p first l =>
      obtain ⟨of, new, answers, new', rest⟩ := allowed
      obtain ⟨goes_on, same⟩ := the_same_wherever of new s.env answers s.next new'
      simp only [puts, runs, List.map, Step.prog]
      rw [goes_on, same]
      exact ih _ rest

/-! ## Where a number can't show

What goes through a map meets its keys in an order that their hashes decide, so with other numbers in another one: `l` and `m` below are the same keys in two orders. -/

open List in
omit [DecidableEq N] in
/-- **Whether one is there** is the same in any order, whatever is asked of each. -/
theorem whether_one_is {K : Type} {l m : List K} (p : K → Bool) (same : l ~ m) : l.any p = m.any p := by
  rw [Bool.eq_iff_iff, any_eq_true, any_eq_true]
  exact ⟨fun ⟨x, h, h'⟩ => ⟨x, same.mem_iff.mp h, h'⟩, fun ⟨x, h, h'⟩ => ⟨x, same.mem_iff.mpr h, h'⟩⟩

open List in
/-- **Another set, or something for each key by itself:** what's put in one after the other gives the same in any order, where two of them can change places. -/
theorem a_set_again {K S : Type} (put : S → K → S) (change_places : ∀ s a b, put (put s a) b = put (put s b) a) (s : S) {l m : List K} (same : l ~ m) :
    l.foldl put s = m.foldl put s := by
  induction same generalizing s with
  | nil => rfl
  | cons x _ ih => exact ih _
  | swap x y l => simp only [foldl, change_places]
  | trans _ _ ih ih' => exact (ih s).trans (ih' s)

open List in
/-- **Sorted by a place of its own:** two lists of the same keys, each sorted by a number that no two of them have in common, are one list. -/
theorem sorted_by_its_own_place {K : Type} (place : K → Nat) {l m : List K} (same : l ~ m) (own : ∀ a ∈ l, ∀ b ∈ l, place a = place b → a = b)
    (sorted : l.Pairwise (place · ≤ place ·)) (sorted' : m.Pairwise (place · ≤ place ·)) : l = m :=
  Perm.eq_of_pairwise (le := (place · ≤ place ·)) (fun a b ha hb h h' => own a ha b (same.mem_iff.mpr hb) (Nat.le_antisymm h h')) sorted sorted' same

/-- **Two of a command's own names stand in the same order by their numbers** wherever these begin. -/
theorem numbers_move_together (first next a b : Nat) : decide (first + a < first + b) = decide (next + a < next + b) := by
  simp only [Nat.add_lt_add_iff_left]

/-! ## Controls: what the conditions are for. (The names are their numbers here.) -/

/-- **Control 1.** A command one of whose names shows: where the numbers begin elsewhere it leaves something else. -/
theorem why_a_name_that_shows_is_noted :
    ∃ (p : Prog Unit Unit Nat Nat (· + ·) 0) (first next : Nat), (p.run id next).with (· + ·) next ≠ (p.run id first).with (· + ·) first :=
  ⟨.name (.shows 0 fun n => .done (.of n)), 0, 1, by simp [Prog.run, Left.shows, Left.with, Made.map]⟩

/-- **Control 1b.** The same of one that only reads the number that comes next. -/
theorem why_a_look_at_the_next_number_is_noted :
    ∃ (p : Prog Unit Unit Nat Nat (· + ·) 0) (first next : Nat), (p.run id next).with (· + ·) next ≠ (p.run id first).with (· + ·) first :=
  ⟨.looks fun n => .done (.of n), 0, 1, by simp [Prog.run, Left.shows, Left.with, Made.map]⟩

/-- **Control 1c.** A command that puts a generator of its own in the place of Lean's, here Lean's with the number that it had seven names before: none of its names shows, and it leaves none.
But what's below it goes on from another number each time, and not by as many as it made. -/
theorem why_a_generator_of_its_own_is_noted :
    ∃ (p : Prog Unit Unit Unit Nat (· + ·) 0) (first next : Nat), (p.run id next).shown = [] ∧ (p.run id first).with (· + ·) first = .of () ∧
      (p.run id next).with (· + ·) next = .of () ∧ (p.run id next).goes_on next ≠ next + (p.run id first).names :=
  ⟨.own fun _ first => (.of (), first - 7), 7, 8, rfl, rfl, rfl, by simp [Prog.run, Left.goes_on]⟩

/-- **Control 2.** A command that leaves one of its names: where the numbers begin elsewhere it's another one. -/
theorem why_what_it_leaves_is_looked_through :
    ∃ (p : Prog Unit Unit Unit Nat (· + ·) 0) (first next : Nat),
      (p.run id next).shown = [] ∧ (p.run id next).with (· + ·) next ≠ (p.run id first).with (· + ·) first :=
  ⟨.name (.done (.name 0)), 0, 1, rfl, by simp [Prog.run, Left.with, Made.map]⟩

/-- **Control 3.** An old name is the same as a new one: the command takes the one for the other. -/
theorem why_old_names_are_looked_at :
    ∃ (p : Prog Unit Unit Bool Nat (· + ·) 0) (first next : Nat), (p.run id next).shown = [] ∧ (∃ m, (p.run id next).made = .made m ∧ m.names = []) ∧
      (p.run id next).with (· + ·) next ≠ (p.run id first).with (· + ·) first :=
  ⟨.name (.isOld 0 7 fun b => .done (.of b)), 0, 7, rfl, ⟨_, rfl, rfl⟩, by simp [Prog.run, Left.meets, Left.with, Made.map]⟩

/-- **Control 4.** Two that have one place: sorted as they came, they stand in another order each time. -/
theorem why_a_place_has_to_be_its_own :
    ∃ (l m : List (Nat × Nat)), l.Perm m ∧ l.Pairwise (·.1 ≤ ·.1) ∧ m.Pairwise (·.1 ≤ ·.1) ∧ l ≠ m :=
  ⟨[(1, 0), (1, 1)], [(1, 1), (1, 0)], .swap .., by simp, by simp, by simp⟩

/-- **Control 5.** The least of an old key and one of the command's own: where the numbers begin at 4 it's the old one, so a walk that ends there never meets the other; and
where they begin at 1 the walk ends at another key. -/
theorem why_a_key_that_nobody_met_is_noted : ∃ old first next : Nat, min first old = old ∧ min next old ≠ old :=
  ⟨3, 4, 1, by decide, by decide⟩

/-- **All conditions can hold together:** a command that asks something, makes two names, asks which of them has the lower number, meets an old one, and leaves something
without either; put in its place where the numbers begin elsewhere, with another answer to what it never asked. -/
example : ∃ (p : Prog Bool Nat Nat Nat (· + ·) 0) (l : Left Bool Nat Nat Nat) (now : Bool → Nat), l.Without p 5 ∧ l.New (· + ·) 5 ∧ now ≠ (fun _ => 1) ∧
    (∀ e ∈ l.asked, now e.1 = e.2) ∧ l.New (· + ·) 100 ∧ l.names = 2 ∧ l.met = [7101] := by
  let p : Prog Bool Nat Nat Nat (· + ·) 0 := .ask true fun a => .name (.name (.whichever (fun n => decide (n 0 < n 1)) (numbers_move_together · · 0 1) fun d =>
    .isOld 0 7101 fun _ => .done (.of (if d then a else 0))))
  have met : (p.run (fun _ => 1) 5).met = [7101] := rfl
  have new (first : Nat) (low : first < 7000) : (p.run (fun _ => 1) 5).New (· + ·) first := by
    intro old h a (lt : a < 2)
    rw [met, List.mem_singleton] at h
    show first + a ≠ old
    omega
  refine ⟨p, p.run (fun _ => 1) 5, fun b => if b then 1 else 2, ⟨⟨_, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩, new 5 (by omega), fun h => ?_, ?_, new 100 (by omega), rfl, met⟩
  · exact absurd (congrFun h false) (by simp)
  · simp [p, Prog.run, Left.asks, Left.meets]

#print axioms the_same_wherever
#print axioms a_file_put_together
#print axioms whether_one_is
#print axioms a_set_again
#print axioms sorted_by_its_own_place
#print axioms numbers_move_together
#print axioms why_a_name_that_shows_is_noted
#print axioms why_a_look_at_the_next_number_is_noted
#print axioms why_a_generator_of_its_own_is_noted
#print axioms why_what_it_leaves_is_looked_through
#print axioms why_old_names_are_looked_at
#print axioms why_a_place_has_to_be_its_own
#print axioms why_a_key_that_nobody_met_is_noted

end FreshNumbers
