/-!
# A module's commands, given back by the next build (spec 043 FR39)

`lake build` builds a module whose text is another now. The module's file has kept what each of its commands did to the environment, as calls of the functions that did it (`Step`), and what
each had asked. A command that's there again, and asked for nothing that's otherwise now, isn't elaborated: its calls are made again on the environment as it is now.

**`is_clean`: what comes of such a build is what a build from nothing makes: the environment behind each command, and what each says. And what it keeps of its commands is what a build from
nothing would keep.** So the next build goes on from there as from a clean one, and so does each one after that (`after_any_edits`).

What's otherwise is a set of keys that only grows (`changed`). A key is a constant, what a table says of one name, a table as a whole, or what's kept of a type class question. Of that last one it's the answers, which of them
still hold, and which constants are older than each: a call that changes something of a constant spoils the answers that are younger than it, so it goes by what's there of the very key that it changes (`Way.alone`), and by when that constant came. For that, who makes such a
call has asked for the constant, and where it came elsewhere all questions count as otherwise behind an old command's (`Was::spoils_others`; `Way.byTable`). Until Jan 1, 2027 the code had the answers alone there. A key gets into
the set in five ways, and the proof needs each:

* what ran in the place of old commands left something else there than the old commands' calls do, made again on the same environment;
* a call that changes a table by all that's in it (a program's function) had another table before it: then every key of that table (`Way.byTable`);
* the kernel makes something else of the same declaration: a recursor goes by what the definitions unfold to that its type is over (`Way.told`);
* a command stands on another line than it did, and with it whatever keeps lines (`isLine`), from there on for everybody;
* and nothing leaves it.

What this rests on, and isn't said here:

* that a command does the same if all that it asked for is the same (`Cmd.Tells`, spec 031 FR88's records, spec 043 FR19 to FR38). Among what it asked for is what the initializers of its imports asked
  outside Lean: where that has another answer now, or nobody can say what it was, no command is given back at all (`over`, `outside`);
* that a call's plain form is that call (`cargo xtask journal-check` makes each call of a project's commands again and compares);
* that a call goes by the state alone (`Step.does`). One doesn't by itself: what's worked out for a constant (`realizeConst`) is worked out once, by whoever asks first, and a program's code can make
  another thing of it than the one before would have. So who compares has a table of his own of what's been worked out, in which the old commands ask first (`own_realizations`), and a command isn't given
  back where a program has worked out by now what it had asked for (`a_program_was_first`);
* and that two commands with one text, parsed to the same syntax, are the same command.

Nobody waits for the proofs of what ran: a command below one that's still at work runs, too, and is asked about later, in the file's order (`catches_up`). By then it's known what's otherwise above it. If it
had asked for nothing of that, it has done what it had done, whatever ran beside it, and nothing of it is compared (`early`). `Build` has the commands one behind the other: it says nothing of when each of
its steps is taken, and none goes by anything but what stands above it. What it can't say is that a command which read a reference found there what one below had written meanwhile: so such a one is
compared.

The linters of a command are such commands themselves: each has a record of its own, and what they put into reference cells are calls that go by nothing. So the same theorem says that one that said
nothing has nothing to say again. For that each has to find in a cell what it had found there. What that was is written down as it was: what the linter met as it used the cell first (`meets`), if nobody
else wrote it until the linter had ended (`used_cells`). A lock that it took it has found free, whoever had it before, since it waited for that; and if it freed it again, it has left it so (`has_only_held`).
One that needn't run has its turn, if it had used a cell (`runs_again`): the cells are asked, and either hold what it had found, and get what it had
left, in one step that nobody else comes into (`Asks::finds_the_same`, `cell_exchange`), or its command is elaborated after all (`speaks`). So it's as if it ran at that moment, whoever ran before it.

Which moment that is, no build says: Lean's linters run as they come. But most often they come in the commands' order, and a linter that gathers something from all commands says by that what it says. So in a
run that may give commands back they have that order (`lints`, `behind`), and it's no more than the order that a run from nothing most often has. A linter that ran at once, out of it, and uses a cell which
anybody writes ends the run (`begins_anew`). Where nobody goes on, somebody may wait for a linter that waits itself: then the first of these has its turn (`nobody_goes_on`), which is one of the orders that
Lean's may have, too. Who asks again and again for what nobody has changed counts as one that doesn't go on (`is_asked_for`; proofs/NobodyGoesOn.lean), and from which time on is a number that decides about no
answer: the last build's own (`is_in_vain`). If a linter came too early by that, one above it may have written later what it had read, so at the end each cell that anybody wrote has to have been used in the
commands' order, or the run ends (`is_in_order`, `are_in_order`). Who looks once, and late, or is a command that uses what
linters write, ends the run (`looks`, `is_watched`, `is_used`, `shares_with_linters`), for what he'd find in this order isn't what he most often finds in a run from nothing.

A stateful linter hands something on to that of the next command. That's a key of its own here, which only these linters ask for and change, one behind the other: each waits for the one above it. What a
command's were handed is written down as it was (`handed_to`), and they're asked as the cells are, in their turn. If they'd be handed that again, and nothing else is otherwise that they had asked for, they hand on
what they did; and what they see of the command, its messages and those of its other linters, is the same, or all of it runs (`Was::hands_on`). If not, the command runs and hands on what it leaves now, and
the next one is asked about that. So each is asked only once it's known what the one above it hands on.

And the run ends before anything of it changes something outside Lean, which nobody may do twice (`before_an_effect`). A run that may give a command back says so before its first command runs, and that it's through
as the last thing that it does (`may_give`, `is_through`): one that ends in between, by itself or by whatever ends its process, counts for nothing, and the module is built once more with no command given back
(`given_its_commands`). That a build ends isn't said here, only what it says.

The controls: a table that a program's function goes through and nobody noted (`Controls.by_what_is_there`), the kernel's recursor (`Controls.another_recursor`), a command above that has moved
(`Controls.moved_above`), the record of a run that asked for less (`Controls.the_old_record`), and a command that ran again and made the very call that it had made, by a function of the file that's another
now (`Controls.the_same_call`) each make a build that isn't clean. `lake build` had all five in the days before it landed, and landed with none.

| here | in the code | as read |
|---|---|---|
| `Step`: a call with what it was given | `ports/slean-lean/src/env/journal.rs` `Before::then` | `f2b557fa` |
| the same: a declaration, with what the kernel made of it | `ports/slean-lean/src/env/journal.rs` `Before::declared` | `673447e1` |
| `Way.told`: what that is | `ports/slean-lean/src/env/journal.rs` `made_of` | `2b04cb79` |
| the same: of which constants | `ports/slean-lean/src/env/journal.rs` `made_names` | `09bb47de` |
| `Way.byTable`, `Cmd.Notes`: who changes a table by a function has asked for all of it | `ports/slean-lean/src/reuse/kept.rs` `changed_by_a_function` | `7cabf5fd` |
| the same: in which tables an edit is told by names | `ports/slean-lean/src/reuse/kept.rs` `is_told_by_name` | `855190af` |
| `Way.own`: whether a call runs code of the file's own | `ports/slean-reuse/src/journal/plain.rs` `has_own_code` | `97940063` |
| the same: whether one of a command's calls does, those of its branches among them | `ports/slean-reuse/src/journal/again.rs` `run_own_code` | `6baabf96` |
| `Step.does`, `Step.compared`: the call, made again | `ports/slean-reuse/src/journal/again.rs` `Steps::one` | `07b00782` |
| `again`: the calls of an old command, and what the kernel makes otherwise | `ports/slean-reuse/src/journal/again.rs` `replay_and_tell` | `c876b065` |
| `spoilt`: by a table that was otherwise before (`at_once`) | `ports/slean-reuse/src/given.rs` `Was::otherwise_for` | `a073b435` |
| what the initializers asked outside Lean | `ports/slean-reuse/src/given.rs` `outside` | `e1265478` |
| what a run is given beside its commands: another one gives nothing back | `ports/slean-reuse/src/given.rs` `over` | `e23513ca` |
| whether a program's code has worked out first what an old command asked for | `ports/slean-reuse/src/journal/again.rs` `a_program_was_first` | `a31d65dd` |
| the same: that it's a program's | `ports/slean-lean/src/env/journal.rs` `a_program_realizes` | `b82f894c` |
| what runs again of a command, and which of its linters have a turn | `ports/slean-reuse/src/given.rs` `Was::runs_again` | `7d194840` |
| the same: a turn, asked for once those above are through | `ports/slean-reuse/src/given.rs` `Asks::finds_the_same` | `b9f1444d` |
| the same: what's behind what | `ports/slean-reuse/src/given.rs` `beside` | `cabb1696` |
| the same: those of a command that's elaborated | `ports/slean-reuse/src/given.rs` `lints` | `f83e7d6a` |
| the same: the wait for those above, in a run that has the order | `ports/slean-reuse/src/given.rs` `behind` | `bcc13f2b` |
| the same: the order gives way where nobody goes on | `ports/slean-reuse/src/given.rs` `nobody_goes_on` | `731f0968` |
| the same: who asks again for what nobody has changed doesn't go on | `engines/slean-record/src/cells.rs` `is_asked_for` | `c2741f01` |
| the same: from which time on | `engines/slean-record/src/cells.rs` `is_in_vain` | `8150e4d1` |
| the same: who came before one above it was through, and one of them wrote | `ports/slean-reuse/src/given.rs` `is_in_order` | `8b9d0f62` |
| the same: by the times of their uses | `ports/slean-reuse/src/given.rs` `are_in_order` | `24157f77` |
| the same: whoever goes through the file waits for a proof no longer than somebody goes on | `ports/slean-reuse/src/given.rs` `waits_while_somebody_goes_on` | `9b16f9f1` |
| what a linter found in a cell: as it used it first | `ports/slean-reuse/src/given.rs` `meets` | `87ca0e24` |
| the same: and nobody else wrote it until its end | `ports/slean-reuse/src/given.rs` `used_cells` | `afab37b6` |
| the same: a lock that it took and freed again it has found free, and left so | `engines/slean-record/src/cells.rs` `has_only_held` | `1a06fa34` |
| the same: when it used and wrote which cells | `engines/slean-record/src/cells.rs` `times_of` | `696d3ec3` |
| the same: that it's the first use, and whether a task of the linter's used one later | `engines/slean-record/src/cells.rs` `is_met` | `c3b0c3ee` |
| the same: cells are asked and get what was left in one step | `ports/slean-reuse/src/cells.rs` `Cells::exchange` | `3b9c1c29` |
| the same: of one cell | `engines/slean-rt-core/src/object.rs` `cell_exchange` | `c5d1174a` |
| who looks once, and late, for what a linter further down does ends the run: he sleeps, or asks for what's otherwise in a moment | `ports/slean-reuse/src/given.rs` `looks` | `3e4982a4` |
| the same: which cells are watched | `ports/slean-reuse/src/given.rs` `Was::is_watched` | `0e543e5c` |
| the same: a command that uses one of these | `engines/slean-record/src/cells.rs` `is_used` | `c2fb6cc4` |
| the same: a command and a linter that have used one cell | `ports/slean-reuse/src/given.rs` `Stash::shares_with_linters` | `80d66304` |
| the same: what stateful linters hand on: what they did, or what's known once those above are through | `ports/slean-reuse/src/given.rs` `Was::hands_on` | `9da9280c` |
| the same: whether they'd be handed what they were | `ports/slean-reuse/src/given.rs` `is_handed` | `5b5cdccd` |
| the same: what they were, as a file has it | `ports/slean-reuse/src/given.rs` `handed_to` | `f655ed51` |
| the same: some that ran alone speak, or a cell holds something else | `ports/slean-reuse/src/given.rs` `speaks` | `f32e7ec6` |
| nothing outside Lean is changed twice | `ports/slean-reuse/src/given.rs` `before_an_effect` | `6462af73` |
| the same: one that had used none, and does now; and a command that ran again read what one below it wrote | `ports/slean-reuse/src/given.rs` `begins_anew` | `4c989e3c` |
| a run counts once it's through: it says that it may give something back | `ports/slean-reuse/src/given.rs` `may_give` | `f80d0bcc` |
| the same: that it's through | `ports/slean-reuse/src/given.rs` `is_through` | `a0604c03` |
| the same: who has started it goes by that | `ports/slean-lake/src/build/actions.rs` `given_its_commands` | `a4538852` |
| the same: the last word counts | `engines/slean-base/src/imported.rs` `Asked::goes_by` | `3096ddf5` |
| `Build.given`: which old command it is, and where it stands (`moved`) | `ports/slean-reuse/src/given.rs` `Was::given` | `b590ed19` |
| the same: that it asked for nothing that's otherwise (`fine`, `line`) | `ports/slean-reuse/src/given.rs` `Was::why_not` | `e1d4b92d` |
| the same: of the modules that are used | `ports/slean-reuse/src/given.rs` `Was::is_noted` | `9bf5e8dc` |
| the same: what conflicts with a question | `ports/slean-reuse/src/fast.rs` `conflicts` | `917b6938` |
| the same: its calls on the state as it is now, or an error (`SameCame`) | `ports/slean-reuse/src/given.rs` `Was::again` | `cd99e039` |
| `Build.ran`: what ran, in the place of which old ones | `ports/slean-reuse/src/given.rs` `Was::ran` | `4f516e07` |
| the same, `Build.early` and `Build.same`: which it is of all that ran, one after the other | `ports/slean-reuse/src/given.rs` `Was::is_known` | `6f73e12f` |
| the same: when that's asked | `ports/slean-reuse/src/given.rs` `Was::catches_up` | `7a2a250c` |
| `Build.early`: that it asked for nothing that's otherwise (`fine`, `line`), and `untold` | `ports/slean-reuse/src/given.rs` `Was::would_be_given` | `cdff6f96` |
| the same: whether the kernel had to say what comes of a declaration | `ports/slean-reuse/src/journal/again.rs` `goes_by_the_kernel` | `368ff836` |
| the same: what's otherwise then (`more`) | `ports/slean-reuse/src/given.rs` `Was::compare` | `bbcea6a7` |
| the same: beside what ran | `ports/slean-reuse/src/lean.rs` `changes` | `3981310c` |
| the same: an old command that spoils other answers now than it did | `ports/slean-reuse/src/given.rs` `Was::spoils_others` | `022c3b67` |
| the same: the answers that are kept of type class questions, and whether they still hold | `ports/slean-reuse/src/answers.rs` `answers_changed` | `37fd9b66` |
| `changed` only grows: a constant counts as a branch's alone only while it was that each time | `ports/slean-reuse/src/fast.rs` `Changed::add` | `34a91d55` |
| `Build.same`, `Free`: whether an old command's calls do what they did | `ports/slean-reuse/src/given.rs` `Was::would_do_the_same` | `60bc851b` |
| the same: whether what ran made the very calls (`calls`) | `ports/slean-reuse/src/given.rs` `Was::did_the_same` | `9524a438` |
| `Rec.of`: what's kept of each command, of one that ran what it asked this time | `ports/slean-reuse/src/given.rs` `commands` | `ac64770f` |
| the same: of each of its linters what that one did as it ran last, by its frame, for two can have one name | `ports/slean-reuse/src/given.rs` `Stash::ran_last` | `ba85905e` |
-/

namespace CommandsGivenBack

abbrev Key := Nat
abbrev Val := Nat
abbrev State := Key → Val

/-- What's known of the keys: of which table each is, and whether it says on which line something stands. -/
structure Keys where
  table : Key → Nat
  isLine : Key → Prop

/-- By what a call goes, beside what's there of the very key that it changes. -/
inductive Way where
  /-- By nothing. -/
  | alone
  /-- By all that's in its table. -/
  | byTable
  /-- By anything, and the record has what came of it. -/
  | told
  /-- By code of the file's own, which the call has by its name alone, and by whatever that goes by. -/
  | own
deriving DecidableEq

/-- A call of a function that changes the environment, with all that it was given: what it makes of a state, for a command that begins on that line. -/
structure Step where
  way : Way
  table : Nat
  does : Nat → State → State

structure Step.Right (ks : Keys) (a : Step) : Prop where
  /-- It changes nothing but its table. -/
  other : ∀ p s k, ks.table k ≠ a.table → a.does p s k = s k
  alone : a.way = .alone → ∀ p s s' k, s k = s' k → a.does p s k = a.does p s' k
  byTable : a.way = .byTable → ∀ p s s', (∀ j, ks.table j = a.table → s j = s' j) → ∀ k, s k = s' k → a.does p s k = a.does p s' k
  /-- What has no lines doesn't go by the line. -/
  place : ∀ p p' s k, ¬ ks.isLine k → a.does p s k = a.does p' s k

structure Out where
  steps : List Step
  said : Nat

structure Cmd where
  run : Nat → State → Out
  asked : Nat → State → Key → Prop
  asksLine : Nat → State → Prop

/-- The run is another one only if something is that it asked for. -/
def Cmd.Tells (c : Cmd) : Prop :=
  ∀ p p' s s', (∀ k, c.asked p s k → s k = s' k) → (c.asksLine p s → p = p') →
    c.run p s = c.run p' s' ∧ c.asked p s = c.asked p' s' ∧ c.asksLine p s = c.asksLine p' s'

def doAll (p : Nat) (s : State) (as : List Step) : State := as.foldl (fun s a => a.does p s) s

/-- Code of the file's own makes the same of its table in the calls `as`, made on `s` for a command on the line `p`, and on `s'` for one on the line `q`, of each key where they have the same. -/
def OwnSame (ks : Keys) (p q : Nat) : State → State → List Step → Prop
  | _, _, [] => True
  | s, s', a :: as => (a.way = .own → ∀ k, ks.table k = a.table → s k = s' k → (p = q ∨ ¬ ks.isLine k) → a.does p s k = a.does q s' k) ∧ OwnSame ks p q (a.does p s) (a.does q s') as

/-- A program's function that changes a table counts as a question for all of it (`changed_by_a_function`), and code that a command runs goes by nothing that it hasn't asked for: the code itself, what
that calls, and what these look at. -/
structure Cmd.Notes (ks : Keys) (c : Cmd) : Prop where
  right : ∀ p s, ∀ a ∈ (c.run p s).steps, a.Right ks
  byTable : ∀ p s, ∀ a ∈ (c.run p s).steps, a.way = .byTable → ∀ j, ks.table j = a.table → c.asked p s j
  own : ∀ p q s s', (∀ k, c.asked p s k → s k = s' k) → (c.asksLine p s → p = q) → OwnSame ks p q s s' (c.run p s).steps

/-- What the module's file keeps of a command: which one it was, its line, what it did and said, what came of each call, what it asked. -/
structure Rec where
  cmd : Cmd
  line : Nat
  steps : List Step
  said : Nat
  came : List State
  asked : Key → Prop
  asksLine : Prop

/-- What each of these leaves, one after the other. -/
def states (p : Nat) : State → List Step → List State
  | _, [] => []
  | s, a :: as => a.does p s :: states p (a.does p s) as

def Rec.of (c : Cmd) (p : Nat) (s : State) : Rec :=
  { cmd := c, line := p, steps := (c.run p s).steps, said := (c.run p s).said, came := states p s (c.run p s).steps, asked := c.asked p s, asksLine := c.asksLine p s }

/-- A build from nothing: what it keeps of each command, and the state in the end. -/
def clean : State → List (Cmd × Nat) → List Rec × State
  | s, [] => ([], s)
  | s, (c, p) :: cs =>
    let r := Rec.of c p s
    let (rs, last) := clean (doAll p s r.steps) cs
    (r :: rs, last)

/-! ## The build that gives commands back -/

/-- What an old command's call makes of the state as it is now, for who compares: code of the file's own isn't run for that. It's the code of before the edit, and what it calls may take other things by now. -/
def Step.compared (a : Step) (p : Nat) (s : State) : State := if a.way = .own then s else a.does p s

/-- What's otherwise behind a call that an old command made, made again here: `came` is what it had left then, and `now` what it leaves on the state as it is now. -/
def spoilt (ks : Keys) (changed : Key → Prop) (a : Step) (came now : State) : Key → Prop := fun k =>
  changed k ∨ (a.way = .byTable ∧ (∃ j, ks.table j = a.table ∧ changed j) ∧ ks.table k = a.table) ∨ (a.way = .told ∧ ks.table k = a.table ∧ came k ≠ now k) ∨ (a.way = .own ∧ ks.table k = a.table)

/-- The calls of an old command made again on `now`, on the line where they were made, with what's otherwise behind them. -/
def again (ks : Keys) (p : Nat) : (Key → Prop) → State → List Step → List State → (Key → Prop) × State
  | ch, s, a :: as, came :: more => again ks p (spoilt ks ch a came (a.compared p s)) (a.compared p s) as more
  | ch, s, _, _ => (ch, s)

/-- The same of several commands. -/
def allAgain (ks : Keys) : (Key → Prop) → State → List Rec → (Key → Prop) × State
  | ch, s, [] => (ch, s)
  | ch, s, r :: rs => let (ch, s) := again ks r.line ch s r.steps r.came; allAgain ks ch s rs

/-- What the calls of several old commands make of a state, all of them, each on the line where it was made. -/
def allDone : State → List Rec → State
  | s, [] => s
  | s, r :: rs => allDone (doAll r.line s r.steps) rs

/-- The calls of an old command do what they did, where `changed` is otherwise: none goes by a table with something of that in it, and code of the file's own goes by none of it. -/
def Free (ks : Keys) (changed : Key → Prop) (r : Rec) : Prop :=
  (∀ a ∈ r.steps, a.way = .byTable → ∀ j, ks.table j = a.table → ¬ changed j) ∧ ((∀ a ∈ r.steps, a.way ≠ .own) ∨ ((∀ k, r.asked k → ¬ changed k)))

/-- A command that stood on the line `p` stands on the line `q`. -/
def moved (ks : Keys) (changed : Key → Prop) (p q : Nat) : Key → Prop := fun k => changed k ∨ (p ≠ q ∧ ks.isLine k)

/-- The kernel makes of a given-back command's declarations what it had made, or the command isn't given back. -/
def SameCame (ks : Keys) (p : Nat) : State → List Step → List State → Prop
  | s, a :: as, came :: more => (a.way = .told → ∀ k, ks.table k = a.table → came k = a.does p s k) ∧ SameCame ks p (a.does p s) as more
  | _, _, _ => True

def AllSameCame (ks : Keys) : State → List Rec → Prop
  | _, [] => True
  | s, r :: rs => SameCame ks r.line s r.steps r.came ∧ AllSameCame ks (doAll r.line s r.steps) rs

/-- A build at the state `now`, with the old commands `old` still to come, which had begun with the state `was`, and `changed` otherwise since; it goes through the new commands, keeps `rs` and ends
with `last`. -/
inductive Build (ks : Keys) : List Rec → (Key → Prop) → State → List (Cmd × Nat) → List Rec → State → Prop where
  | done {old changed now} : Build ks old changed now [] [] now
  /-- The next old command is there again and asked for nothing that's otherwise: its calls are made on the line where it stands now. -/
  | given {r old changed now p new rs last} (fine : ∀ k, r.asked k → ¬ moved ks changed r.line p k) (line : r.asksLine → r.line = p) (came : SameCame ks p now r.steps r.came)
      (rest : Build ks old (moved ks changed r.line p) (doAll p now r.steps) new rs last) :
      Build ks (r :: old) changed now ((r.cmd, p) :: new) ({ r with line := p, came := states p now r.steps } :: rs) last
  /-- The next old command is there again and has run, before anybody knew what's otherwise above it, whose proofs were still at work. By now that's known, and it had asked for nothing of it. So nobody
  compares what it left, whatever ran beside it. (One of which the kernel had to say what comes of a declaration is compared all the same: `untold`.) -/
  | early {r old changed now p new rs last} (fine : ∀ k, r.asked k → ¬ moved ks changed r.line p k) (line : r.asksLine → r.line = p) (untold : ∀ a ∈ r.steps, a.way ≠ .told)
      (rest : Build ks old (moved ks changed r.line p) (clean now [(r.cmd, p)]).2 new rs last) :
      Build ks (r :: old) changed now ((r.cmd, p) :: new) ((clean now [(r.cmd, p)]).1 ++ rs) last
  /-- The commands `ran` are elaborated in the place of the old ones `gone`, as many of either as there are. -/
  | ran {gone old changed now ran new rs last} (changed' : Key → Prop)
      (more : ∀ k, (allAgain ks changed now gone).1 k ∨ (allAgain ks changed now gone).2 k ≠ (clean now ran).2 k → changed' k)
      (rest : Build ks old changed' (clean now ran).2 new rs last) :
      Build ks (gone ++ old) changed now (ran ++ new) ((clean now ran).1 ++ rs) last
  /-- What's elaborated in the place of the old commands `gone` makes the very calls that they made (`calls`), and these do what they did: for that nothing's otherwise. (Where one of them stands on another
  line now, whatever keeps lines is in `changed` already.) -/
  | same {gone old changed now ran new rs last} (free : ∀ r ∈ gone, Free ks changed r) (came : AllSameCame ks now gone) (calls : ∀ k, ¬ changed k → allDone now gone k = (clean now ran).2 k)
      (rest : Build ks old changed (clean now ran).2 new rs last) :
      Build ks (gone ++ old) changed now (ran ++ new) ((clean now ran).1 ++ rs) last

/-! ## The proof -/


variable {ks : Keys}

/-- These are what a build kept that began with `was`. -/
def Kept (ks : Keys) : State → List Rec → Prop
  | _, [] => True
  | s, r :: rs => r = Rec.of r.cmd r.line s ∧ r.cmd.Tells ∧ r.cmd.Notes ks ∧ Kept ks (doAll r.line s r.steps) rs

theorem same_step {a : Step} (ha : a.Right ks) {ch : Key → Prop} {p : Nat} {s s' : State} (h : ∀ k, ¬ ch k → s k = s' k) {k : Key} (hk : ¬ spoilt ks ch a (a.does p s) (a.compared p s') k) :
    a.does p s k = a.compared p s' k := by
  simp only [spoilt, not_or, not_and] at hk
  obtain ⟨h0, h1, h2, h3⟩ := hk
  by_cases hown : a.way = .own
  · have ht : ks.table k ≠ a.table := h3 hown
    simp only [Step.compared, hown, ite_true]
    rw [ha.other p s k ht, h k h0]
  simp only [Step.compared, hown, ite_false] at h2 ⊢
  by_cases ht : ks.table k = a.table
  · cases hw : a.way with
    | own => exact absurd hw hown
    | alone => exact ha.alone hw p s s' k (h k h0)
    | byTable =>
      refine ha.byTable hw p s s' (fun j hj => h j fun hc => ?_) k (h k h0)
      exact h1 hw ⟨j, hj, hc⟩ ht
    | told => exact Classical.not_not.1 (h2 hw ht)
  · rw [ha.other p s k ht, ha.other p s' k ht, h k h0]

theorem again_right {p : Nat} : ∀ {as : List Step} {ch : Key → Prop} {s s' : State}, (∀ a ∈ as, a.Right ks) → (∀ k, ¬ ch k → s k = s' k) →
    ∀ k, ¬ (again ks p ch s' as (states p s as)).1 k → doAll p s as k = (again ks p ch s' as (states p s as)).2 k
  | [], _, _, _, _, h, k, hk => h k hk
  | a :: as, ch, s, s', all, h, k, hk => by
    simp only [states, again] at hk ⊢
    exact again_right (as := as) (fun b hb => all b (List.mem_cons_of_mem _ hb)) (fun j hj => same_step (all a (List.mem_cons_self ..)) h hj) k hk

theorem grows {p : Nat} : ∀ {as : List Step} {came : List State} {ch : Key → Prop} {s : State} {k : Key}, ch k → (again ks p ch s as came).1 k
  | [], _, _, _, _, h => by simpa [again] using h
  | _ :: _, [], _, _, _, h => by simpa [again] using h
  | a :: as, came :: more, ch, s, k, h => by
    simp only [again]
    exact grows (as := as) (.inl h)

/-- What the old commands `gone` had left and what they leave now is the same but where it's said to be otherwise. -/
theorem all_again_right : ∀ {gone old : List Rec} {ch : Key → Prop} {was now : State}, Kept ks was (gone ++ old) → (∀ k, ¬ ch k → was k = now k) →
    ∃ was', Kept ks was' old ∧ ∀ k, ¬ (allAgain ks ch now gone).1 k → was' k = (allAgain ks ch now gone).2 k
  | [], _, _, was, _, kept, h => ⟨was, kept, h⟩
  | r :: gone, old, ch, was, now, kept, h => by
    obtain ⟨hr, _, notes, rest⟩ := kept
    have right : ∀ a ∈ r.steps, a.Right ks := by
      rw [hr]; exact notes.right _ _
    have hs : r.steps = (r.cmd.run r.line was).steps := congrArg Rec.steps hr
    have came : r.came = states r.line was r.steps := by
      rw [hs]
      exact congrArg Rec.came hr
    have next := again_right (p := r.line) right h
    rw [← came] at next
    exact all_again_right (gone := gone) rest next

theorem moved_right {p q : Nat} : ∀ {as : List Step} {ch : Key → Prop} {came : List State} {s s' : State}, came = states p s as → (∀ a ∈ as, a.Right ks) →
    (∀ a ∈ as, a.way = .byTable → ∀ j, ks.table j = a.table → ¬ moved ks ch p q j) → OwnSame ks p q s s' as → SameCame ks q s' as came → (∀ k, ¬ moved ks ch p q k → s k = s' k) →
    ∀ k, ¬ moved ks ch p q k → doAll p s as k = doAll q s' as k
  | [], _, _, _, _, _, _, _, _, _, h, k, hk => h k hk
  | a :: as, ch, came, s, s', hc, all, asks, own, same, h, k, hk => by
    subst hc
    have ha := all a (List.mem_cons_self ..)
    obtain ⟨told, same⟩ := same
    have step : ∀ k, ¬ moved ks ch p q k → a.does p s k = a.does q s' k := by
      intro k hk
      have line : a.does p s' k = a.does q s' k := by
        by_cases e : p = q
        · rw [e]
        · exact ha.place p q s' k fun hl => hk (.inr ⟨e, hl⟩)
      by_cases ht : ks.table k = a.table
      · cases hw : a.way with
        | alone => rw [ha.alone hw p s s' k (h k hk), line]
        | byTable => rw [ha.byTable hw p s s' (fun j hj => h j (asks a (List.mem_cons_self ..) hw j hj)) k (h k hk), line]
        | told => exact told hw k ht
        | own =>
          refine own.1 hw k ht (h k hk) ?_
          by_cases e : p = q
          · exact .inl e
          · exact .inr fun hl => hk (.inr ⟨e, hl⟩)
      · rw [ha.other p s k ht, ha.other q s' k ht, h k hk]
    exact moved_right (as := as) (s := a.does p s) (s' := a.does q s') rfl (fun b hb => all b (List.mem_cons_of_mem _ hb)) (fun b hb => asks b (List.mem_cons_of_mem _ hb)) own.2 same step k hk

theorem none_told {p : Nat} : ∀ {as : List Step} {s : State} {came : List State}, (∀ a ∈ as, a.way ≠ .told) → SameCame ks p s as came
  | [], _, _, _ => trivial
  | _ :: _, _, [], _ => trivial
  | _ :: as, _, _ :: _, h => ⟨fun hw => absurd hw (h _ (List.mem_cons_self ..)), none_told (as := as) fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem none_own {p q : Nat} : ∀ {as : List Step} {s s' : State}, (∀ a ∈ as, a.way ≠ .own) → OwnSame ks p q s s' as
  | [], _, _, _ => trivial
  | _ :: as, _, _, h => ⟨fun hw => absurd hw (h _ (List.mem_cons_self ..)), none_own (as := as) fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- What the old commands `gone` had left, and what the same calls leave now, is the same where nothing's otherwise. -/
theorem all_the_same : ∀ {gone old : List Rec} {ch : Key → Prop} {was now : State}, Kept ks was (gone ++ old) → (∀ k, ¬ ch k → was k = now k) → (∀ r ∈ gone, Free ks ch r) → AllSameCame ks now gone →
    ∃ was', Kept ks was' old ∧ ∀ k, ¬ ch k → was' k = allDone now gone k
  | [], _, _, was, _, kept, h, _, _ => ⟨was, kept, h⟩
  | r :: gone, old, ch, was, now, kept, h, free, same => by
    obtain ⟨hr, _, notes, rest⟩ := kept
    obtain ⟨table, own⟩ := free r (List.mem_cons_self ..)
    obtain ⟨same, sames⟩ := same
    have right : ∀ a ∈ r.steps, a.Right ks := by
      rw [hr]; exact notes.right _ _
    have hs : r.steps = (r.cmd.run r.line was).steps := congrArg Rec.steps hr
    have ask : r.asked = r.cmd.asked r.line was := congrArg Rec.asked hr
    have came : r.came = states r.line was r.steps := by
      rw [hs]
      exact congrArg Rec.came hr
    have stays : ∀ {k}, ¬ ch k → ¬ moved ks ch r.line r.line k := fun hk => by
      rintro (h | ⟨h, _⟩)
      · exact hk h
      · exact h rfl
    have own : OwnSame ks r.line r.line was now r.steps := by
      rcases own with none | asks
      · exact none_own none
      · rw [hs]
        exact notes.own _ _ _ _ (fun k hk => h k (asks k (by rw [ask]; exact hk))) fun _ => rfl
    have next := moved_right (p := r.line) (q := r.line) (ch := ch) came right (fun a ha hw j hj => stays (table a ha hw j hj)) own same fun k hk => h k fun hc => hk (.inl hc)
    exact all_the_same (gone := gone) rest (fun k hk => next k (stays hk)) (fun r hr => free r (List.mem_cons_of_mem _ hr)) sames

theorem clean_append : ∀ {one two : List (Cmd × Nat)} {s : State}, clean s (one ++ two) = ((clean s one).1 ++ (clean (clean s one).2 two).1, (clean (clean s one).2 two).2)
  | [], _, _ => rfl
  | (c, p) :: one, two, s => by
    simp only [List.cons_append, clean]
    rw [clean_append (one := one)]

/-- **A build that gives commands back keeps what a build from nothing keeps, of each command what it did, what it said and what it asked, and ends with the same environment.** -/
theorem is_clean {old : List Rec} {changed : Key → Prop} {now : State} {new : List (Cmd × Nat)} {rs : List Rec} {last : State} (b : Build ks old changed now new rs last) :
    ∀ {was : State}, Kept ks was old → (∀ k, ¬ changed k → was k = now k) → (rs, last) = clean now new := by
  induction b with
  | done => intros; rfl
  | @early r old changed now p new rs last fine line untold _ ih =>
    intro was kept h
    obtain ⟨hr, tells, notes, rest⟩ := kept
    have sub : ∀ k, ¬ moved ks changed r.line p k → was k = now k := fun k hk => h k fun hc => hk (.inl hc)
    have ask : r.asked = r.cmd.asked r.line was := congrArg Rec.asked hr
    have lin : r.asksLine = r.cmd.asksLine r.line was := congrArg Rec.asksLine hr
    have hs : r.steps = (r.cmd.run r.line was).steps := congrArg Rec.steps hr
    have hc : r.came = states r.line was r.steps := by
      rw [hs]
      exact congrArg Rec.came hr
    have known : ∀ k, r.cmd.asked r.line was k → was k = now k := fun k hk => sub k (fine k (by rw [ask]; exact hk))
    have at_it : r.cmd.asksLine r.line was → r.line = p := fun hl => line (by rw [lin]; exact hl)
    obtain ⟨run, -, -⟩ := tells r.line p was now known at_it
    have next := moved_right (q := p) (ch := changed) (s' := now) hc (fun a ha => notes.right _ _ a (by rw [← hs]; exact ha))
      (fun a ha hw j hj => fine j (by rw [ask]; exact notes.byTable _ _ a (by rw [← hs]; exact ha) hw j hj)) (by rw [hs]; exact notes.own _ _ _ _ known at_it) (none_told untold) sub
    have left : (clean now [(r.cmd, p)]).2 = doAll p now r.steps := by simp only [clean, Rec.of, ← run, ← hs]
    have ih := ih rest fun k hk => by rw [left, next k hk]
    rw [show ((r.cmd, p) :: new) = [(r.cmd, p)] ++ new from rfl, clean_append, ← ih]
  | @given r old changed now p new rs last fine line came _ ih =>
    intro was kept h
    obtain ⟨hr, tells, notes, rest⟩ := kept
    have sub : ∀ k, ¬ moved ks changed r.line p k → was k = now k := fun k hk => h k fun hc => hk (.inl hc)
    have ask : r.asked = r.cmd.asked r.line was := congrArg Rec.asked hr
    have lin : r.asksLine = r.cmd.asksLine r.line was := congrArg Rec.asksLine hr
    have hs : r.steps = (r.cmd.run r.line was).steps := congrArg Rec.steps hr
    have hd : r.said = (r.cmd.run r.line was).said := congrArg Rec.said hr
    have hc : r.came = states r.line was r.steps := by
      rw [hs]
      exact congrArg Rec.came hr
    have known : ∀ k, r.cmd.asked r.line was k → was k = now k := fun k hk => sub k (fine k (by rw [ask]; exact hk))
    have at_it : r.cmd.asksLine r.line was → r.line = p := fun hl => line (by rw [lin]; exact hl)
    obtain ⟨run, asked, asksLine⟩ := tells r.line p was now known at_it
    have next := moved_right (q := p) (ch := changed) (s' := now) hc (fun a ha => notes.right _ _ a (by rw [← hs]; exact ha))
      (fun a ha hw j hj => fine j (by rw [ask]; exact notes.byTable _ _ a (by rw [← hs]; exact ha) hw j hj)) (by rw [hs]; exact notes.own _ _ _ _ known at_it) came sub
    have ih := ih rest next
    have kept : ({ r with line := p, came := states p now r.steps } : Rec) = Rec.of r.cmd p now := by
      simp only [Rec.of, ← run, ← asked, ← asksLine, ← hs, ← hd, ← ask, ← lin]
    simp only [clean]
    have steps : (Rec.of r.cmd p now).steps = r.steps := by rw [← kept]
    rw [steps, ← ih, kept]
  | @ran gone old changed now ran new rs last changed' more _ ih =>
    intro was kept h
    obtain ⟨was', kept', h'⟩ := all_again_right kept h
    have ih := ih kept' fun k hk => by
      have := mt (more k) hk
      simp only [not_or, Classical.not_not] at this
      rw [h' k this.1, this.2]
    rw [clean_append, ← ih]
  | @same gone old changed now ran new rs last free came calls _ ih =>
    intro was kept h
    obtain ⟨was', kept', h'⟩ := all_the_same kept h free came
    have ih := ih kept' fun k hk => by rw [h' k hk, calls k hk]
    rw [clean_append, ← ih]

/-- What a build from nothing keeps is what the next one can go by. -/
theorem clean_kept : ∀ {new : List (Cmd × Nat)} {s : State}, (∀ c ∈ new, c.1.Tells ∧ c.1.Notes ks) → Kept ks s (clean s new).1
  | [], _, _ => trivial
  | (c, p) :: new, s, all => by
    obtain ⟨tells, notes⟩ := all _ (List.mem_cons_self ..)
    simp only [clean, Kept]
    exact ⟨rfl, tells, notes, clean_kept (new := new) fun d hd => all d (List.mem_cons_of_mem _ hd)⟩

/-- The versions of a module, one built after the other, each with what the one before has kept. -/
inductive Builds (ks : Keys) (start : State) : List Rec → List (Cmd × Nat) → List Rec → State → Prop where
  | first {new} : Builds ks start [] new (clean start new).1 (clean start new).2
  | next {old text rs last new rs' last'} (before : Builds ks start old text rs last) (b : Build ks rs (fun _ => False) start new rs' last') : Builds ks start rs new rs' last'

/-- **However often a module is edited and built, each build is what one from nothing would be.** -/
theorem after_any_edits {start : State} (all : ∀ c : Cmd, c.Tells ∧ c.Notes ks) {old : List Rec} {new : List (Cmd × Nat)} {rs : List Rec} {last : State} (b : Builds ks start old new rs last) :
    (rs, last) = clean start new := by
  induction b with
  | first => rfl
  | @next old text rs last new rs' last' _ b ih =>
    have kept : Kept ks start rs := by
      have : rs = (clean start text).1 := by rw [← ih]
      rw [this]
      exact clean_kept fun c _ => all c.1
    exact is_clean b kept fun _ _ => rfl

/-! ## What the code does at once

The code doesn't go from call to call: of each old command it asks once whether a table that it changes by a function has any key in `changed` as that was before (`otherwise_for`). That's as much, for a call
changes nothing but the table that it goes by. -/

/-- **A table that's otherwise behind some of these calls is one that was otherwise before them, or one that code of the file's own changes.** -/
theorem at_once {p : Nat} : ∀ {as : List Step} {came : List State} {ch : Key → Prop} {s : State}, (∀ a ∈ as, a.way ≠ .told) → ∀ k, (again ks p ch s as came).1 k →
    ch k ∨ (∃ a ∈ as, a.way = .byTable ∧ (∃ j, ks.table j = a.table ∧ ch j) ∧ ks.table k = a.table) ∨ ∃ a ∈ as, a.way = .own ∧ ks.table k = a.table
  | [], _, _, _, _, k, hk => .inl (by simpa [again] using hk)
  | _ :: _, [], _, _, _, k, hk => .inl (by simpa [again] using hk)
  | a :: as, came :: more, ch, s, untold, k, hk => by
    simp only [again] at hk
    have table : ∀ j, spoilt ks ch a came (a.compared p s) j → ch j ∨ (a.way = .byTable ∧ (∃ i, ks.table i = a.table ∧ ch i) ∧ ks.table j = a.table) ∨ a.way = .own ∧ ks.table j = a.table := by
      intro j hj
      rcases hj with hj | hj | ⟨hw, _⟩ | hj
      · exact .inl hj
      · exact .inr (.inl hj)
      · exact absurd hw (untold a (List.mem_cons_self ..))
      · exact .inr (.inr hj)
    rcases at_once (as := as) (fun b hb => untold b (List.mem_cons_of_mem _ hb)) k hk with h | ⟨b, hb, hw, ⟨j, hj, hc⟩, hk⟩ | ⟨b, hb, h⟩
    · rcases table k h with h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨a, List.mem_cons_self .., h⟩)
      · exact .inr (.inr ⟨a, List.mem_cons_self .., h⟩)
    · rcases table j hc with h | ⟨_, ⟨i, hi, hc⟩, hja⟩ | ⟨hw, hja⟩
      · exact .inr (.inl ⟨b, List.mem_cons_of_mem _ hb, hw, ⟨j, hj, h⟩, hk⟩)
      · exact .inr (.inl ⟨b, List.mem_cons_of_mem _ hb, hw, ⟨i, by rw [hi, ← hja, hj], hc⟩, hk⟩)
      · exact .inr (.inr ⟨a, List.mem_cons_self .., hw, by rw [hk, ← hj, hja]⟩)
    · exact .inr (.inr ⟨b, List.mem_cons_of_mem _ hb, h⟩)

/-! ## Controls

Two keys: 0 is of the table 0, and 1 of the table 1; 2 is one more of the table 0. The line of a declaration is the key 3, and the code of a function the key 4. -/

namespace Controls

def keys : Keys := ⟨fun k => if k = 1 then 1 else if k = 3 then 3 else if k = 4 then 4 else 0, fun k => k = 3⟩

def put (t k v : Nat) : Step := ⟨.alone, t, fun _ s j => if j = k then v else s j⟩

/-- An edited command, which leaves `v` in the key 0. -/
def edited (v : Nat) : Cmd := ⟨fun _ _ => ⟨[put 0 0 v], 0⟩, fun _ _ _ => False, fun _ _ => False⟩

/-- Asks for the key `k`, and says what's there. -/
def shows (k : Nat) : Cmd := ⟨fun _ s => ⟨[], s k⟩, fun _ _ j => j = k, fun _ _ => False⟩

/-- A program's function: the key 2 gets what's in the key 0. Nobody has noted that it goes by that. -/
def copies (way : Way) : Cmd := ⟨fun _ _ => ⟨[⟨way, 0, fun _ s j => if j = 2 then s 0 else s j⟩], 0⟩, fun _ _ _ => False, fun _ _ => False⟩

def zero : State := fun _ => 0

/-- What `shows 2` had said, and what it says in a build from nothing. Its question is for the key 2, which no call has touched but the one that changed it: the key 0 is the only one that the edited command left
otherwise. Were the calls of `copies` taken for `alone`, the build would give `shows 2` back, and say 1. -/
theorem by_what_is_there :
    ((clean zero [(edited 1, 0), (copies .alone, 1), (shows 2, 2)]).1.map (·.said)) = [0, 0, 1] ∧ ((clean zero [(edited 5, 0), (copies .alone, 1), (shows 2, 2)]).1.map (·.said)) = [0, 0, 5] ∧
    ¬ (copies .alone).Notes keys := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have right := h.right 0 zero _ (List.mem_cons_self ..)
  have := right.alone rfl 0 zero (fun j => if j = 0 then 7 else 0) 2 rfl
  simp [zero] at this

/-- The same declaration, of which the kernel makes something else: with `told` the record has what came of it, and the key 2 is otherwise. -/
theorem another_recursor :
    let r := Rec.of (copies .told) 1 (doAll 0 zero [put 0 0 1])
    (again keys 1 (fun k => k = 0) (doAll 0 zero [put 0 0 5]) r.steps r.came).1 2 :=
  .inr (.inr (.inl ⟨rfl, rfl, by decide⟩))

/-- An edited function, whose code is `v`. -/
def coded (v : Nat) : Cmd := ⟨fun _ _ => ⟨[put 4 4 v], 0⟩, fun _ _ _ => False, fun _ _ => False⟩

/-- A command that has the function change the key 0. -/
def calls : Cmd := ⟨fun _ _ => ⟨[⟨.own, 0, fun _ s j => if j = 0 then s 4 else s j⟩], 0⟩, fun _ _ k => k = 4, fun _ _ => False⟩

/-- It notes all that's to be noted, and makes the same call whatever the function is. Whoever took that for "it did the same" would give `shows 0` back, and say 1: the function's code is otherwise, for
which the command had asked. -/
theorem the_same_call :
    calls.Notes keys ∧ (∀ p s s', (calls.run p s).steps = (calls.run p s').steps) ∧ ((clean zero [(coded 1, 0), (calls, 1), (shows 0, 2)]).1.map (·.said)) = [0, 0, 1] ∧
      ((clean zero [(coded 5, 0), (calls, 1), (shows 0, 2)]).1.map (·.said)) = [0, 0, 5] ∧ ∀ s, ¬ Free keys (fun k => k = 4) (Rec.of calls 1 s) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun _ _ _ => rfl, by decide, by decide, ?_⟩
  · intro p s a ha
    obtain rfl : a = _ := List.mem_singleton.1 ha
    refine ⟨?_, by simp, by simp, fun _ _ _ _ _ => rfl⟩
    intro p s k hk
    have : k ≠ 0 := by rintro rfl; exact hk rfl
    simp [this]
  · intro p s a ha hw
    obtain rfl : a = _ := List.mem_singleton.1 ha
    simp at hw
  · intro p q s s' h _
    refine ⟨fun _ k _ hk _ => ?_, trivial⟩
    simp only [h 4 rfl, hk]
  · rintro s ⟨_, none | asks⟩
    · exact none _ (List.mem_cons_self ..) rfl
    · exact asks 4 rfl rfl

/-- A command that notes where it stands in the key 3. -/
def stands : Cmd := ⟨fun _ _ => ⟨[⟨.alone, 3, fun p s j => if j = 3 then p else s j⟩], 0⟩, fun _ _ _ => False, fun _ _ => False⟩

/-- One further down that shows it stands where it stood. By its own line alone it would be given back, and say 1; the key is otherwise since the one above has moved. -/
theorem moved_above :
    ((clean zero [(stands, 1), (shows 3, 9)]).1.map (·.said)) = [0, 1] ∧ ((clean zero [(stands, 2), (shows 3, 9)]).1.map (·.said)) = [0, 2] ∧ moved keys (fun _ => False) 1 2 3 ∧ ¬ moved keys (fun _ => False) 9 9 3 :=
  ⟨by decide, by decide, .inr ⟨by decide, rfl⟩, by simp [moved]⟩

/-- Asks for the key 0, and for the key 1 if there's something in 0; it says something if both have it. -/
def both : Cmd := ⟨fun _ s => ⟨[], if s 0 = 0 then 0 else if s 1 = 0 then 0 else 1⟩, fun _ s j => j = 0 ∨ (s 0 ≠ 0 ∧ j = 1), fun _ _ => False⟩

/-- It asked for less in the first build than in the second, and did the same. By the first one's record an edit of the key 1 would be nothing to it. -/
theorem the_old_record :
    (Rec.of both 0 zero).said = (Rec.of both 0 fun j => if j = 0 then 1 else 0).said ∧ ¬ (Rec.of both 0 zero).asked 1 ∧ (Rec.of both 0 fun j => if j = 0 then 1 else 0).asked 1 ∧
      (Rec.of both 0 fun _ => 1).said = 1 := by
  refine ⟨by decide, ?_, ?_, by decide⟩ <;> simp [Rec.of, both, zero]

/-- The code's own case: an edited command that leaves something else, one that asks for nothing of that and is given back, and one that asks for it and runs. -/
theorem given_and_ran : ∃ rs last, Build keys (clean zero [(edited 1, 0), (shows 1, 1), (shows 0, 2)]).1 (fun _ => False) zero [(edited 5, 0), (shows 1, 1), (shows 0, 2)] rs last ∧ rs.map (·.said) = [0, 0, 5] := by
  refine ⟨_, _, .ran (gone := [Rec.of (edited 1) 0 zero]) (ran := [(edited 5, 0)]) (fun k => k = 0) ?_ (.given (r := Rec.of (shows 1) 1 (doAll 0 zero [put 0 0 1])) ?_ ?_ ?_
    (.ran (gone := [_]) (ran := [(shows 0, 2)]) (fun _ => True) (fun _ _ => trivial) .done)), by decide⟩
  · intro k hk
    by_cases h : k = 0
    · exact h
    · simp [allAgain, again, Step.compared, Rec.of, edited, put, states, spoilt, clean, doAll, h] at hk
  · intro k hk
    simp [Rec.of, shows] at hk
    simp [hk, moved, keys]
  · intro h
    exact h.elim
  · trivial

end Controls

#print axioms is_clean
#print axioms after_any_edits
#print axioms at_once
#print axioms Controls.by_what_is_there
#print axioms Controls.another_recursor
#print axioms Controls.the_same_call
#print axioms Controls.moved_above
#print axioms Controls.the_old_record
#print axioms Controls.given_and_ran

end CommandsGivenBack
