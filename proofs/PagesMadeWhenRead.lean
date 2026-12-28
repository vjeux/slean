/-!
# Pages of a pack's objects that are made when they're first read (spec 017 FR83)

An import makes everything as before, but its constants' terms: their types, their values, the right sides of recursors' rules. Each of these points into
a range of addresses where nothing is yet. Whoever reads
there first gets that page made, of the pack's rows. This file proves that no program can tell, in two halves that meet at one sentence: *the range
is memory whose bytes are what they have to be from the opening of the pack on, and never change.*

**The pages** (`Step`, `Run`). Any number of threads and processes, in any order of their steps, and somebody who writes into the packs' files
meanwhile. A page is any bytes at all here.
* `same_as_made_at_once`: whatever can be seen of a run can be seen as well where every page was there from the start (`AtOnce`).
* `Good.whole`, `Good.texts`: a page that anybody may read is whole and right, made of the bytes that were compared; and the texts that it points
  to can be read, too, so that the system finds them where it reads by itself. `never_changes`: it holds that for good.
* `goes_on`, `comes_through`, `back`, `stays`: a thread that was stopped at a page always has a next step, whatever the others do and wherever they
  stopped; it's back after so many steps of its own at most; then it can read that page, for good. (Or the process ends: where the file holds
  something else, or changes all the time.)
* `Controls`: without any one of the thirteen rules (`Rule`) there's a run that goes wrong: for each the run is here.

**Where the objects lie** (`Layout`). `apart`: no two of them have a byte in common. `object_is_whole`: each is whole, over however many pages it
goes, whoever made which of them and when. `block_one`, `finish_has_all`: which pages are made together, and that all of them come to be made where
nobody may be left waiting for one.

**What a program does with them** (`Objects`). Any program that loads, stores, counts, marks, frees, compares and imports.
* `counts`: what the runtime does with a count, on 32 bits: nothing, if it's 0.
* `stores_elsewhere`: no step stores into an imported object, or frees one.
* `one_maker`: two imports that make each row's object by one function make the same objects, but for which is which.
* `same_as_today`: whatever a program does where these terms lie in the range, it can do with an import as well that makes everything at once. One
  thing is asked for: there `ptrEq` may say of one imported object that it's two. (A name in a constant's type and the constant's own name are two in
  the range's import, and so are a type and the same term in an extension's entry.)

**Who asks whether two things are one object, and what a "no" costs.** Gone through on Dec 25, 2026: the 437 places of `ptr_eq` in slean's code, those
that compare or keep an address, and Lean's own `ptrEq` and `isSameExpr`. A "no" leads
* to a closer look, which gives the answer by what's in the two: equality, order, a term that's looked for (84);
* to a new object that's equal to the one there was, where a term is put together again (56; for `Level.updateMax!` and `updateIMax!`, which also
  simplify, compared on 880 levels);
* to working something out again that was kept for this object (71, and most of the 37 others);
* nowhere, since both were made one before, whatever they had been: `grind`, `Sym` and `bv_decide` ask only of terms that went through
  `shareCommon` (134), and the compiler only of the code that it makes itself (55).

What shows how much is shared can say another number: `Expr.numObjs` of a constant's type and a term out of an extension's entry together, and an unsafe
program of the user's own.

**What's worked out once and kept** (`Known`, `State.table`): whoever finds the bit beside a hash word finds the right word there; and what was worked
out from one version of the file isn't asked while it has another one.

## What a step is

One instruction of the processor's, or one call of the system. `pwrite` is a step for each byte, in any order; `mprotect` one for each page, in any
order, so somebody else can read one page of a range while another one is still closed (`written`, `opens`). The versions of files only go up.

| here | in the code |
|---|---|
| `Step.opensPack` | the pack's bytes are compared, its range is reserved and entered; only then does anybody get an address there |
| `Step.faults`, `asks` | SIGSEGV: the handler, on that thread, for the page |
| `isThere`, `begins`, `isMade`, `looks`, `sees`, `givesUp` | the page's word: taken, looked at so many times, and made all the same |
| `begins` with others (`World.wider`) | once pages were opened often, or near the limit of mappings, the pages around it are made with it |
| `makes` | the page's bytes, and where the texts lie that it points to, in memory of the thread's own |
| `checks` | `fstat`: still the version from before it began, one that's known |
| `compares`, `enters` | nobody knows that version: the file is compared with its content id, and still has it then |
| `again`, `fails` | it has another one by now: from the start; or the process ends and names the file |
| `asks` with a text's pages (`TextsOf`) | the texts' pages are made and opened, and then the page itself (`goesOn`) |
| `writes`, `written`, `opens`, `opened`, `says` | `pwrite` through the second way to the memory; `mprotect`; the word |
| `Step.fork` | the child has the open pages, a copy of the words and of the tables, and the same memory below |

## What it takes for granted, and who sees to that

* **The system.** `mprotect` opens a page for all threads of the process, and what was written before it is seen by whoever reads there after
  (`mprotect` and a page fault take the same lock in the kernel; the kernel's own page tables rest on that). The memory below the range (a `memfd`)
  keeps what was written: nobody shortens it, or punches a hole into it. (Whether its descriptor is still that memory's is asked before each write: a
  library may have closed it by its number, and `pwrite` would go into whatever file has that by now.) A page that can't be read raises SIGSEGV at
  every load and store, but for the
  system's own (`Step.system`), which finds a "bad address": so the texts come first. A child of `fork` has the memory as it was at one moment, for
  all
  other threads' writes wait meanwhile: so where a table's bit is in its copy, the word is, too.
* **The file's version changes no later than its bytes** (`Step.changes`), and never comes back. That's so on Linux's ext4, XFS and btrfs with a read
  lease granted, `Told::All` of `slean-olean`'s `told_of` (FR74), once the clock's step is past the last change: a version is gone by only when that
  was so, since two writes in one step of the clock have one. Everywhere else everything is made at once: other file systems, an overlay, a
  network disk, another user's file, macOS, Windows, and Linux on ARM. A version can change without the bytes (a link that's made, a file that's
  replaced while this one is open): then the file is compared again (`compares`).
* **Our handler is still the first one that's called, and SIGSEGV isn't blocked** where an object of the range can be touched. It's so only in
  slean's own programs, unless whoever started it has the signal blocked or ignored there (`is_ours_in_place` asks both); in one that a user
  compiled everything is made at once. A library in whose table of names is one of a function by which
  handlers are set or signals blocked (`late.rs`, `HANDLERS`, the C library's older ones among them), or that doesn't say its names, makes all pages
  be made before it's opened (`finish_has_all`), and everything at once from then on; so does a program that asks for SIGSEGV itself
  (`Std.Async.Signal`). After it's opened, and after its initializer, slean asks the system whether the handler is still its own; if not, it puts
  its own in front, which hands on what isn't in a range. What's left: a library that it needs, or one that's named without a directory, puts a
  handler there while it's being opened, and another thread touches a page in that moment; or one finds such a function by its name long after it
  was opened (`dlsym`), or asks the kernel by a number. There's room on the stack for the handler's frame (it took 23,456 bytes at most of the
  65,536 of a thread's signal stack, in a build without optimisation, where the file was compared again), and it leaves `errno` as it was.
* **The handler** takes no lock, allocates nothing by the program's allocator, and touches no address of any range: the signal is blocked then. It
  has a place to work before anybody has an address (`Rooms`), never asks for a second one, and waits for one only so long.
* **What's made for a page is a function** (`World.make`, and `World.needs` for its texts) of the pack's bytes and of what's there before the range is
  entered and never changes: where the range lies; the addresses of numbers past 64 bits and of metadata, of which none points into the range; the
  levels' hash words. (The file is asked after these were read of it, too: `Region::open`.) A pack refers to no other pack's rows. In place of a row
  that no object can be made of (a bound variable past Lean's limit), and of one that has such a row below it, lies a metavariable whose name's
  address is on a page that never opens: whoever really reads it ends the process, which says which file it is.
* **And it's the function by which the import makes its objects** (`Objects.Fits`, by `Objects.one_maker`): which constructor a row is, its fields in
  their order, its word and its byte are said by one Rust function for both, `slean_term::objects`, which can't look into a field. What's
  written twice is how that's put down in memory: a constructor (`Out::object` beside `Obj::of_ctor`), a text, a number from 2^63 on, which cell
  of a list comes next. That the two agree there isn't proved: `every_kind_of_term_is_leans` compares both with the file that official Lean
  writes, on every kind of row and at its edges. (One thing differs: a text's header says the size 1 on a page, as in a file, and 0 in the heap.
  Nobody reads that of a text, whose size is worked out from its length.)
* **Only what's reached from a constant's `type`, its `value` or a rule's `rhs` has an address in the range**, and a text's leaves in no other way than
  on a page (or by `Op.text`).
* **Nothing goes over all objects without a reason to read these.** The constant that has such a term is marked as never counted without a look at the
  term (`Obj::mark_persistent_over_late`), and whoever marks later what holds it stops there. A walk that comes to the term all the same makes its
  pages, and finds what the import would have made: that costs time and changes nothing.
* **A place in the range is an address of nobody else's**: the range is part of one reservation, wherever the system gives it, and `is_late` goes by
  where that is.
* **A range is never given back**: `Environment.freeRegions` leaves a pack's alone.
* **Of the objects:** what else is done with one is a load. Nothing asks for the address of an object but `ptrEq`; an answer that hangs on the address
  itself (`ptrAddrUnsafe`) can be another in each run of today's import, too. No object of the range is a cell (`IO.Ref`, a thunk, a task), and
  no text there has the mark `STRING_MAY_BE_NO_TEXT`, the one thing that's stored into an object that others have, too (`string_is_text`).

## The code that it's about, as it was when it was last read against it (spec 003 FR35)

| here | in the code | as read |
|---|---|---|
| `Step.opensPack` | `engines/slean-pages/src/region.rs` `Region::open` | `084d4b65` |
| `Step.faults`, `fails` | `engines/slean-rt-core/src/stack_overflow.rs` `made_now` | `47382a93` |
| `isThere`, `begins`, `isMade`, `sees`, `goesOn`; `TextsOf` | `engines/slean-pages/src/region.rs` `Region::fill` | `f0bdc694` |
| `World.wider` | `engines/slean-pages/src/region.rs` `Region::together` | `94617cb5` |
| `checks`, `compares`, `enters`, `again` | `engines/slean-pages/src/version.rs` `Compared::while_same` | `90735d84` |
| `State.known` | `engines/slean-pages/src/version.rs` `Compared::known` | `37e99ff6` |
| `enters`, `State.table` | `engines/slean-pages/src/version.rs` `Compared::enter` | `5945bf40` |
| `compares` | `engines/slean-pack/src/raw.rs` `Pack::is_still_what_it_says` | `e1e44e33` |
| `Step.changes`: which version may be gone by | `engines/slean-pages/src/version.rs` `Compared::settled` | `96c6cf6a` |
| `Step.changes` | `engines/slean-olean/src/file.rs` `told_of` | `3f61f05a` |
| `State.version` | `engines/slean-olean/src/file.rs` `Opened::id_now` | `be39f91c` |
| `State.version` | `engines/slean-base/src/file.rs` `FileId::of` | `24e94514` |
| `Said` | `engines/slean-pages/src/words.rs` `Words::is_open` | `9d9c2f58` |
| `looks`, `givesUp` | `engines/slean-pages/src/words.rs` `Words::wait` | `8f972fbf` |
| `says` | `engines/slean-pages/src/words.rs` `Words::open` | `1368da2d` |
| `writes`, `opens` | `engines/slean-pages/src/region.rs` `Region::open_pages` | `cc6934ea` |
| `says` of each of them | `engines/slean-pages/src/region.rs` `opened` | `2d41fd90` |
| `Start.may`: nobody can read there at first | `engines/slean-pages/src/memory.rs` `Memory::new` | `e7498453` |
| `makes`: in memory of the thread's own | `engines/slean-pages/src/memory.rs` `Rooms::take` | `e9da0db6` |
| `writes` | `engines/slean-pages/src/memory.rs` `Memory::write` | `40adf8dd` |
| `opens` | `engines/slean-pages/src/memory.rs` `Memory::let_read` | `a1f14549` |
| `makes`: `World.make`, `Layout.page` | `engines/slean-pages/src/make.rs` `Making::make` | `2de64ffb` |
| `makes`: `World.needs` | `engines/slean-pages/src/make.rs` `Rows::texts` | `546422dd` |
| `makes`: what it leaves in the table | `engines/slean-pages/src/make.rs` `Making::word` | `9bee626e` |
| `Known.Step`: `right` | `engines/slean-pages/src/make.rs` `Making::name_hash` | `2c07efe6` |
| `Known.Step.puts`, `Known.Step.says` | `engines/slean-pages/src/known.rs` `Known::put` | `64a71287` |
| `Known.Good` | `engines/slean-pages/src/known.rs` `Known::get` | `64176f6b` |
| `World.make`: a row that no object can be made of | `engines/slean-pages/src/make.rs` `Making::put_expr` | `940baded` |
| `Objects.late`, `Objects.today`: `made` | `engines/slean-term/src/objects.rs` `name` | `7a4b428d` |
| `Objects.late`, `Objects.today`: `made` | `engines/slean-term/src/objects.rs` `level` | `d7faf805` |
| `Objects.late`, `Objects.today`: `made`; `Known.Step`: `right` | `engines/slean-term/src/objects.rs` `expr` | `24098633` |
| `Objects.late`: how a constructor is put down | `engines/slean-pages/src/make.rs` `Out::object` | `de4e4d1e` |
| `Objects.today`: how a constructor is put down | `engines/lean-obj/src/obj.rs` `Obj::of_ctor` | `989e5c12` |
| `Layout.fixed`, `Layout.rounded`, `Layout.start` | `engines/slean-pages/src/plan.rs` `Plan::of` | `23a82d55` |
| `Layout.strings` | `engines/slean-pages/src/plan.rs` `string_at` | `5d7abb0c` |
| `Layout.strings`: `h` | `engines/slean-pages/src/cuts.rs` `Cuts::new` | `80c14dc1` |
| `Layout.written`: `rows` | `engines/slean-pages/src/plan.rs` `Plan::strings_in` | `20d1d4e0` |
| `Layout.written` | `engines/slean-pages/src/make.rs` `Out::put` | `c1438fb5` |
| `Layout.written` | `engines/slean-pages/src/make.rs` `Out::text` | `4f6ee536` |
| what has an address: a `type`, a `value`, a `rhs` | `engines/slean-pages/src/region.rs` `Region::term` | `6cca2ea4` |
| our handler is the first one: `Layout.finish_has_all` | `engines/slean-pages/src/region.rs` `Region::finish` | `8f3fb29c` |
| our handler is the first one: a page that nothing lies on | `engines/slean-pages/src/make.rs` `Rows::has_any` | `96c862dd` |
| our handler is the first one | `engines/slean-os/src/late.rs` `no_more` | `b82d3708` |
| our handler is the first one: which libraries | `engines/slean-os/src/late.rs` `has_one` | `9751c28a` |
| our handler is the first one | `engines/slean-os/src/late.rs` `loaded` | `c2973cae` |
| our handler is the first one | `engines/slean-os/src/late.rs` `look` | `2adaa1bd` |
| our handler is the first one | `engines/slean-os/src/late.rs` `may_begin` | `fa22f60b` |
| `Objects.counts` `inc` | `engines/slean-rt-core/src/lean_inline.rs` `lean_inc_ref_n` | `b126958a` |
| `Objects.counts` `inc` | `engines/slean-rt-core/src/object.rs` `lean_inc_ref_huge_n` | `305338a2` |
| `Objects.counts` `inc` | `engines/slean-ir/src/jit/mod.rs` `emit_inc` | `aead4f33` |
| `Objects.counts` `dec` | `engines/slean-rt-core/src/lean_inline.rs` `lean_dec_ref` | `bf34eb21` |
| `Objects.counts` `dec`, `Counts.does` | `engines/slean-rt-core/src/object.rs` `lean_dec_ref_cold` | `18dc366b` |
| `Objects.counts` `dec`, `Counts.does` | `engines/slean-rt-core/src/object.rs` `dec_todo` | `a6786184` |
| `Objects.counts` `dec` | `engines/slean-ir/src/jit/mod.rs` `emit_dec` | `5b851bfc` |
| `Objects.unstuck` | `engines/slean-rt-core/src/lean_inline.rs` `lean_is_unstuck_mt` | `3c201712` |
| `Objects.unshared` | `engines/slean-rt-core/src/object.rs` `is_unshared` | `fb817f99` |
| `Objects.counts` `persistent`, `Counts.does` | `engines/slean-rt-core/src/object.rs` `mark_kept` | `81a5dd56` |
| `Objects.counts` `persistent` | `engines/slean-rt-core/src/object.rs` `freeze_count` | `72001217` |
| `Objects.counts` `persistent` | `engines/slean-rt-core/src/object.rs` `lean_mark_persistent_node` | `8cb46963` |
| `Objects.counts` `shared`, `Counts.does` | `engines/slean-rt-core/src/object.rs` `lean_mark_mt` | `6a8e9c98` |
| `Counts.does`: what comes on the list | `engines/slean-rt-core/src/object.rs` `push_children` | `e2aaaca9` |
| `Step.own`, `Step.write` | `engines/lean-obj/src/obj.rs` `Obj::make_mut` | `f9d87f6c` |
| a constant's count is 0 from the start: no mark goes on to its terms | `engines/lean-obj/src/obj.rs` `Obj::mark_persistent_over_late` | `214a2f2b` |
-/

namespace PagesMadeWhenRead

/-- `f`, but `b` at `a`. -/
def set [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x
@[simp] theorem set_same [DecidableEq α] (f : α → β) (a : α) (b : β) : set f a b a = b := by simp [set]
theorem set_other [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) : set f a b x = f x := by simp [set, h]
theorem set_cases [DecidableEq α] (f : α → β) (a : α) (b : β) (x : α) :
    (x = a ∧ set f a b x = b) ∨ (x ≠ a ∧ set f a b x = f x) := by
  by_cases h : x = a
  · exact .inl ⟨h, by simp [set, h]⟩
  · exact .inr ⟨h, by simp [set, h]⟩

/-! ## The machine -/

/-- What the code sees to. Each rule can be broken (`World.broken`), and without any one of them it's false (`Controls`). -/
inductive Rule where
  /-- Before a page's bytes go where others can read them, the file is asked which version it is. -/
  | version
  /-- That's asked after all that was read of the file, not before. -/
  | after
  /-- It has to be the version that the file had before the thread began to read there, not just one that's known. -/
  | before
  /-- A version of which nobody knows that it holds what was compared is compared first. -/
  | compared
  /-- The file has one version from before the page is made until after it was compared. -/
  | one
  /-- What was worked out from one version of the file isn't asked while it has another one. -/
  | table
  /-- A page can be read only when it has all of its bytes. -/
  | whole
  /-- A page's word says that it can be read only when it can. -/
  | word
  /-- The texts that a page points to can be read before the page can. -/
  | texts
  /-- Where these lie is read of the file along with the page, not after it was asked which version it has. -/
  | places
  /-- What's made is a function of the pack: nothing of who makes it, or when, goes in. -/
  | same
  /-- No page can be written. -/
  | closed
  /-- Whoever waits for another thread to make a page waits only so long. -/
  | ends
deriving DecidableEq

/-- What stays as it is through a run. `Pack` is an opening of a pack: a range of addresses, and the file as it was compared
then. -/
structure World (T P Pack Page F B : Type) (size : Nat) where
  /-- The process that a thread belongs to. -/
  proc : T → P
  packOf : Page → Pack
  /-- What is made for a page, of what is in the pack's file. -/
  make : F → Page → Fin size → B
  /-- What was compared with the content id when the pack was opened. -/
  contents : Pack → F
  /-- The pages of the texts that a page's objects point to, by what is in the pack's file. -/
  needs : F → Page → List Page
  /-- How often a thread looks whether somebody else has made a page, before it makes the page itself. -/
  looks : Nat
  /-- How often a thread makes some pages again, because the file has changed meanwhile, before the process ends. -/
  times : Nat
  /-- How many pages are made together at most, and how many pages of texts these refer to. -/
  large : Nat
  refs : Nat
  /-- The rule that the code breaks, if it breaks one. -/
  broken : Option Rule := none

/-- What a page has to hold, and the pages of the texts that it points to then. -/
def World.right (w : World T P Pack Page F B size) (p : Page) : Fin size → B := w.make (w.contents (w.packOf p)) p
def World.texts (w : World T P Pack Page F B size) (p : Page) : List Page := w.needs (w.contents (w.packOf p)) p

/-- What holds of every pack, whatever is in its file. -/
structure World.Fits (w : World T P Pack Page F B size) : Prop where
  one : 1 ≤ w.large
  few : ∀ p, (w.texts p).length ≤ w.refs
  /-- A page's texts are in the same pack. -/
  pack : ∀ p, ∀ p' ∈ w.texts p, w.packOf p' = w.packOf p
  /-- Texts point to nothing. -/
  last : ∀ p, ∀ p' ∈ w.texts p, ∀ x, w.needs x p' = []

/-- A page's word: each process has its own. -/
inductive Word where
  | empty | making | opened
deriving DecidableEq

inductive Life where
  | unborn | runs
  /-- It stored into a page. -/
  | stored
  /-- A page couldn't be made: the pack wasn't any more what had been compared, or was damaged, or the system gave no memory.
  The process has said so, and ended. (Where it runs several sessions only the one that read there ends: its thread stays in the handler
  for good, which is a run where it makes no more steps, and the others go on.) -/
  | gaveUp
deriving DecidableEq

/-- What a thread still has to see to in the handler. -/
inductive Job (Page B : Type) (size : Nat) where
  /-- The pages `b` have to be there. `main`: the page that the thread was stopped at. Otherwise they're a text's, and refer to nothing. -/
  | make (main : Bool) (b : List Page)
  /-- The pages `b` are made, in memory of the thread's own. They have to go where others can read them. -/
  | ready (b : List Page) (bytes : Page → Fin size → B)

/-- Whether the pages are made, and which these are. -/
def Job.what : Job Page B size → Bool × List Page
  | .make _ b => (false, b)
  | .ready b _ => (true, b)

/-- Where a thread is. In the handler `f` is the page that it was stopped at. It makes pages in blocks: a page alone, or, where
the process has nearly as many mappings as it may, a whole range (`b`). The jobs at `rest` come after that. -/
inductive At (Pack Page B : Type) (size : Nat) where
  | program
  | asks (f : Page) (todo : List (Job Page B size))
  /-- It waits for somebody else to make `b`, and looks `k` times more at most. -/
  | waits (f : Page) (b : List Page) (k : Nat) (rest : List (Job Page B size))
  /-- It makes `b`. When it began, the packs' files had the versions `since`. If they have others by the end, it begins again, `k` times at
  most. -/
  | makes (f : Page) (b : List Page) (since : Pack → Nat) (k : Nat) (rest : List (Job Page B size))
  /-- `b` is made, in memory of the thread's own, and `refs` are the pages of the texts that each of them points to. -/
  | made (f : Page) (b : List Page) (since : Pack → Nat) (bytes : Page → Fin size → B) (refs : Page → List Page) (k : Nat)
      (rest : List (Job Page B size))
  /-- And the file was compared with its content id again, for nobody knew it by the version `since`. -/
  | compared (f : Page) (b : List Page) (since : Pack → Nat) (bytes : Page → Fin size → B) (refs : Page → List Page) (k : Nat)
      (rest : List (Job Page B size))
  /-- The bytes go to where everybody reads; those at `left` aren't there yet. -/
  | writes (f : Page) (b : List Page) (bytes : Page → Fin size → B) (left : List (Page × Fin size)) (rest : List (Job Page B size))
  /-- `mprotect`: the pages at `left` can't be read yet. -/
  | opens (f : Page) (b left : List Page) (rest : List (Job Page B size))
  /-- `b` can be read. The words of the pages at `left` don't say so yet. -/
  | says (f : Page) (b left : List Page) (rest : List (Job Page B size))

/-- What a thread sees to: which pages, and whether they're made. -/
def At.todo : At Pack Page B size → List (Bool × List Page)
  | .program => []
  | .asks _ l => l.map Job.what
  | .waits _ b _ l | .makes _ b _ _ l | .made _ b _ _ _ _ l | .compared _ b _ _ _ _ l => (false, b) :: l.map Job.what
  | .writes _ b _ _ l | .opens _ b _ l | .says _ b _ l => (true, b) :: l.map Job.what

/-- The jobs that come after what a thread does now. -/
def At.jobs : At Pack Page B size → List (Job Page B size)
  | .program => []
  | .asks _ l | .waits _ _ _ l | .makes _ _ _ _ l | .made _ _ _ _ _ _ l | .compared _ _ _ _ _ _ l | .writes _ _ _ _ l | .opens _ _ _ l
  | .says _ _ _ l => l

/-- The page that a thread was stopped at. -/
def At.for? : At Pack Page B size → Option Page
  | .program => none
  | .asks f _ | .waits f _ _ _ | .makes f _ _ _ _ | .made f _ _ _ _ _ _ | .compared f _ _ _ _ _ _ | .writes f _ _ _ _ | .opens f _ _ _
  | .says f _ _ _ => some f

structure State (T P Pack Page F B G : Type) (size : Nat) where
  /-- All that the program has: every thread's registers, and all memory but the pages. -/
  prog : G
  life : P → Life
  /-- Whether the process has opened the pack: only then does anybody in it have an address on its pages. -/
  has : P → Pack → Bool
  /-- The memory of the pages. A child of `fork` has the same. -/
  mem : Page → Fin size → B
  /-- Whether the process may read a page (`mprotect`). -/
  may : P → Page → Bool
  word : P → Page → Word
  at_ : T → At Pack Page B size
  /-- What is in a pack's file now, and which version of the file that is. -/
  file : Pack → F
  version : Pack → Nat
  /-- The versions with which the process has found that the file holds what the content id says. -/
  known : P → Pack → Nat → Bool
  /-- Whether all is right in the table of what was worked out while the file had that version (`Known`: an expression's hash word). -/
  table : P → Pack → Nat → Bool

/-- What a thread of the program does next. -/
inductive Op (P Pack Page B G : Type) (size : Nat) where
  /-- Anything that has nothing to do with the pages. -/
  | other (g : G)
  /-- It loads a byte of a page, and goes on with what it gets. (More than one byte: one after the other. So nothing is taken for
  granted of loads that take several at once.) -/
  | load (p : Page) (i : Fin size) (next : B → G)
  /-- It stores into a page. -/
  | store (p : Page) (i : Fin size)
  /-- It gives the system the address of a text (`write`, `open`), and the system reads there: a byte, or "bad address". -/
  | system (p : Page) (i : Fin size) (next : Option B → G)
  /-- It asks for a text's address by the text's number, and is given it when the text's pages are there. -/
  | text (p : Page) (g : G)
  | opens (d : Pack) (g : G)
  | fork (child : P) (g : G)

/-- The page whose memory it needs for that. -/
def Op.page : Op P Pack Page B G size → Option Page
  | .load p _ _ | .store p _ | .text p _ => some p
  | _ => none

/-- Any program at all: what a thread may do next, by all that the program has. -/
abbrev Program (T P Pack Page B G : Type) (size : Nat) := T → G → Op P Pack Page B G size → Prop

/-- Of what's to be seen to, one after the other: the pages that are made have their texts where `there` says so, or in what comes before. -/
def InOrder (w : World T P Pack Page F B size) : (Page → Prop) → List (Bool × List Page) → Prop
  | _, [] => True
  | there, (made, b) :: l => (made = true → ∀ p ∈ b, ∀ p' ∈ w.texts p, there p') ∧ InOrder w (fun x => there x ∨ x ∈ b) l

variable {T P Pack Page F B G : Type} [DecidableEq T] [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] {size : Nat}

/-- Whether all pages of `b` can be read, by the words. -/
def Said (w : World T P Pack Page F B size) (s : State T P Pack Page F B G size) (t : T) (b : List Page) : Prop :=
  ∀ p ∈ b, s.word (w.proc t) p = .opened

/-- `b'` can be made in place of `b`: with other pages of the same pack around it, where many are made together. -/
def World.wider (w : World T P Pack Page F B size) (main : Bool) (b b' : List Page) : Prop :=
  (∀ p ∈ b, p ∈ b') ∧ (∀ p' ∈ b', ∃ p ∈ b, w.packOf p' = w.packOf p) ∧ b'.length ≤ w.large ∧ (b'.flatMap w.texts).length ≤ w.refs ∧
    (main = false → ∀ p ∈ b', ∀ x, w.needs x p = [])

/-- The jobs that make the texts of `b`, of which `refs` says where they lie: pages of its pack, which point to nothing. (Those that can be read
already may be missing.) -/
structure TextsOf (w : World T P Pack Page F B size) (may : Page → Bool) (b : List Page) (refs : Page → List Page) (more : List (List Page)) :
    Prop where
  all : w.broken ≠ some .texts → ∃ refs' : Page → List Page, (w.broken ≠ some .places → refs' = refs) ∧
    ∀ p ∈ b, ∀ p' ∈ refs' p, may p' = true ∨ ∃ b' ∈ more, p' ∈ b'
  packs : ∀ b' ∈ more, ∀ p' ∈ b', ∃ p ∈ b, w.packOf p' = w.packOf p
  few : more.length ≤ (b.flatMap refs).length
  large : ∀ b' ∈ more, b'.length ≤ w.large
  last : ∀ b' ∈ more, ∀ p ∈ b', ∀ x, w.needs x p = []

/-- The version of a file whose table a thread asks that began when it had the version `v`. -/
def World.asked (w : World T P Pack Page F B size) (v : Nat) : Nat := if w.broken = some .table then 0 else v

/-- One step, and whose it is: a thread's, or (`none`) that of somebody who writes into a pack's file. -/
inductive Step (w : World T P Pack Page F B size) (prog : Program T P Pack Page B G size) (s : State T P Pack Page F B G size) :
    Option T → State T P Pack Page F B G size → Prop where
  | other {t g} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog (.other g) →
      Step w prog s (some t) { s with prog := g }
  /-- The pack's bytes were compared, its range is reserved, and only now does the program get addresses there. (Somebody may have
  written into the file since the comparison.) -/
  | opensPack {t d g v} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog (.opens d g) →
      v ≤ s.version d → (s.version d = v → s.file d = w.contents d) →
      Step w prog s (some t) { s with
        prog := g, has := set s.has (w.proc t) (set (s.has (w.proc t)) d true)
        known := set s.known (w.proc t) (set (s.known (w.proc t)) d (set (s.known (w.proc t) d) v true)) }
  /-- The child has the packs, the open pages and the memory of the one that forked. Its words are a copy, too: whichever it got,
  none says that a page is open that isn't. -/
  | fork {t c g words} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog (.fork c g) → s.life c = .unborn →
      (w.broken ≠ some .word → ∀ p, words p = .opened → s.may (w.proc t) p = true) →
      Step w prog s (some t) { s with
        prog := g, life := set s.life c .runs, has := set s.has c (s.has (w.proc t))
        may := set s.may c (s.may (w.proc t)), word := set s.word c words
        known := set s.known c (s.known (w.proc t)), table := set s.table c (s.table (w.proc t)) }
  | load {t p i next} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog (.load p i next) →
      s.may (w.proc t) p = true → Step w prog s (some t) { s with prog := next (s.mem p i) }
  /-- The program has a text's address from a page that it could read (`p₀`), or from who made the text's pages for it first. -/
  | system {t p p₀ i next} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog (.system p i next) →
      p ∈ p₀ :: w.texts p₀ → s.may (w.proc t) p₀ = true →
      Step w prog s (some t) { s with prog := next (if s.may (w.proc t) p = true then some (s.mem p i) else none) }
  | text {t p g} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog (.text p g) →
      s.may (w.proc t) p = true → Step w prog s (some t) { s with prog := g }
  /-- The page can't be read: the system calls the handler. (A store may be taken for a load here. It comes again, and then the page can
  be read.) -/
  | faults {t p op} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog op → op.page = some p →
      s.has (w.proc t) (w.packOf p) = true → s.may (w.proc t) p = false →
      Step w prog s (some t) { s with at_ := set s.at_ t (.asks p [.make true [p]]) }
  /-- No page can be written, and the handler doesn't help. -/
  | store {t p i} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog (.store p i) →
      Step w prog s (some t) { s with life := set s.life (w.proc t) .stored }
  | writesThere {t p i x} : w.broken = some .closed → s.at_ t = .program → s.life (w.proc t) = .runs →
      prog t s.prog (.store p i) → s.may (w.proc t) p = true →
      Step w prog s (some t) { s with mem := set s.mem p (set (s.mem p) i x) }
  | returns {t f} : s.at_ t = .asks f [] → s.life (w.proc t) = .runs → Step w prog s (some t) { s with at_ := set s.at_ t .program }
  | isThere {t f m b rest} : s.at_ t = .asks f (.make m b :: rest) → s.life (w.proc t) = .runs → Said w s t b →
      Step w prog s (some t) { s with at_ := set s.at_ t (.asks f rest) }
  /-- It says that it makes a page, where nobody has said that yet (of a text's it says nothing), and asks which versions the files have.
  (The code takes the word first. In between the others can only wait, or make the page, too: nobody goes by a word that says "making".) -/
  | begins {t f m b b' rest words} : s.at_ t = .asks f (.make m b :: rest) → s.life (w.proc t) = .runs → ¬ Said w s t b → w.wider m b b' →
      (∀ p, words p = .opened → s.word (w.proc t) p = .opened) →
      Step w prog s (some t) { s with word := set s.word (w.proc t) words, at_ := set s.at_ t (.makes f b' s.version w.times rest) }
  /-- Somebody else makes one of them. -/
  | isMade {t f b rest} : s.at_ t = .asks f (.make true b :: rest) → s.life (w.proc t) = .runs → ¬ Said w s t b →
      Step w prog s (some t) { s with at_ := set s.at_ t (.waits f b w.looks rest) }
  | looks {t f b k rest} : s.at_ t = .waits f b (k + 1) rest → s.life (w.proc t) = .runs → ¬ Said w s t b →
      Step w prog s (some t) { s with at_ := set s.at_ t (.waits f b k rest) }
  | sees {t f b k rest} : s.at_ t = .waits f b k rest → s.life (w.proc t) = .runs → Said w s t b →
      Step w prog s (some t) { s with at_ := set s.at_ t (.asks f rest) }
  | givesUp {t f b b' rest} : w.broken ≠ some .ends → s.at_ t = .waits f b 0 rest → s.life (w.proc t) = .runs → ¬ Said w s t b →
      w.wider true b b' → Step w prog s (some t) { s with at_ := set s.at_ t (.makes f b' s.version w.times rest) }
  | waitsOn {t f b rest} : w.broken = some .ends → s.at_ t = .waits f b 0 rest → s.life (w.proc t) = .runs → ¬ Said w s t b →
      Step w prog s (some t) s
  /-- What it makes is right if nobody wrote into the file meanwhile, and nothing wrong was in the table that it asked. Otherwise it can be
  anything, and so can what it leaves in that table (`right`: whether that's right). -/
  | makes {t f b since bytes refs k rest} {right : Pack → Bool} : s.at_ t = .makes f b since k rest → s.life (w.proc t) = .runs →
      (∀ p ∈ b, s.version (w.packOf p) = since (w.packOf p) → refs p = w.needs (s.file (w.packOf p)) p ∧
        (w.broken ≠ some .same → s.table (w.proc t) (w.packOf p) (w.asked (since (w.packOf p))) = true →
          bytes p = w.make (s.file (w.packOf p)) p)) →
      (∀ d, s.version d = since d → right d = s.table (w.proc t) d (w.asked (since d))) →
      Step w prog s (some t) { s with
        at_ := set s.at_ t (.made f b since bytes refs k rest)
        table := set s.table (w.proc t) fun d => set (s.table (w.proc t) d) (w.asked (since d)) (right d) }
  /-- It asks which version of the file that is: still the one that it was before it began, and that one is known. Before the pages go to
  where others read, it sees to the texts that they point to. -/
  | checks {t f b since bytes refs k rest more} : s.at_ t = .made f b since bytes refs k rest → s.life (w.proc t) = .runs →
      (w.broken ≠ some .version → w.broken ≠ some .after → w.broken ≠ some .before → ∀ p ∈ b, s.version (w.packOf p) = since (w.packOf p)) →
      (w.broken ≠ some .version → w.broken ≠ some .compared → ∀ p ∈ b, s.known (w.proc t) (w.packOf p)
        (if w.broken = some .before then s.version (w.packOf p) else since (w.packOf p)) = true) →
      TextsOf w (s.may (w.proc t)) b refs more →
      Step w prog s (some t) { s with at_ := set s.at_ t (.asks f (more.map (.make false) ++ .ready b bytes :: rest)) }
  /-- Nobody knows that version yet. It reads all of the file, and finds what the content id says: that's so if nobody wrote there. -/
  | compares {t f b since bytes refs k rest} : s.at_ t = .made f b since bytes refs k rest → s.life (w.proc t) = .runs →
      (∀ p ∈ b, s.version (w.packOf p) = since (w.packOf p) ∨ w.broken = some .one → s.file (w.packOf p) = w.contents (w.packOf p)) →
      Step w prog s (some t) { s with
        at_ := set s.at_ t (.compared f b (if w.broken = some .one then s.version else since) bytes refs k rest) }
  /-- And it still has that version, which is known from now on. -/
  | enters {t f b since bytes refs k rest more known} : s.at_ t = .compared f b since bytes refs k rest → s.life (w.proc t) = .runs →
      (∀ p ∈ b, s.version (w.packOf p) = since (w.packOf p)) →
      (∀ d v, known d v = true → s.known (w.proc t) d v = true ∨ ∃ p ∈ b, d = w.packOf p ∧ v = since d) →
      TextsOf w (s.may (w.proc t)) b refs more →
      Step w prog s (some t) { s with
        known := set s.known (w.proc t) known, at_ := set s.at_ t (.asks f (more.map (.make false) ++ .ready b bytes :: rest)) }
  /-- The file has another version by now: it begins again. -/
  | again {t f b since bytes refs k rest} :
      s.at_ t = .made f b since bytes refs (k + 1) rest ∨ s.at_ t = .compared f b since bytes refs (k + 1) rest →
      s.life (w.proc t) = .runs → Step w prog s (some t) { s with at_ := set s.at_ t (.makes f b s.version k rest) }
  /-- The texts are there. (The system may write the bytes in any order.) -/
  | goesOn {t f b bytes left rest} : s.at_ t = .asks f (.ready b bytes :: rest) → s.life (w.proc t) = .runs →
      (∀ p ∈ b, ∀ i, (p, i) ∈ left) → (∀ x ∈ left, x.1 ∈ b) → left.length = b.length * size →
      Step w prog s (some t) { s with at_ := set s.at_ t (.writes f b bytes left rest) }
  | writes {t f b bytes p i left rest} : s.at_ t = .writes f b bytes ((p, i) :: left) rest → s.life (w.proc t) = .runs →
      Step w prog s (some t) { s with
        mem := set s.mem p (set (s.mem p) i (bytes p i)), at_ := set s.at_ t (.writes f b bytes left rest) }
  /-- The bytes are all there. The system opens the pages one after the other, in any order. -/
  | written {t f b bytes left rest} : s.at_ t = .writes f b bytes [] rest → s.life (w.proc t) = .runs →
      (∀ p, p ∈ left ↔ p ∈ b) → left.length = b.length →
      Step w prog s (some t) { s with at_ := set s.at_ t (.opens f b left rest) }
  | opens {t f b p left rest} : s.at_ t = .opens f b (p :: left) rest → s.life (w.proc t) = .runs →
      Step w prog s (some t) { s with
        may := set s.may (w.proc t) (set (s.may (w.proc t)) p true), at_ := set s.at_ t (.opens f b left rest) }
  | opensSooner {t f b bytes p left rest} : w.broken = some .whole → s.at_ t = .writes f b bytes left rest →
      s.life (w.proc t) = .runs → p ∈ b →
      Step w prog s (some t) { s with may := set s.may (w.proc t) (set (s.may (w.proc t)) p true) }
  | opened {t f b left rest} : s.at_ t = .opens f b [] rest → s.life (w.proc t) = .runs →
      (∀ p, p ∈ left ↔ p ∈ b) → left.length = b.length →
      Step w prog s (some t) { s with at_ := set s.at_ t (.says f b left rest) }
  | says {t f b p left rest} : s.at_ t = .says f b (p :: left) rest → s.life (w.proc t) = .runs →
      Step w prog s (some t) { s with
        word := set s.word (w.proc t) (set (s.word (w.proc t)) p .opened), at_ := set s.at_ t (.says f b left rest) }
  | saysSooner {t f b bytes p left rest} : w.broken = some .word → s.at_ t = .writes f b bytes left rest →
      s.life (w.proc t) = .runs → p ∈ b →
      Step w prog s (some t) { s with word := set s.word (w.proc t) (set (s.word (w.proc t)) p .opened) }
  | said {t f b rest} : s.at_ t = .says f b [] rest → s.life (w.proc t) = .runs →
      Step w prog s (some t) { s with at_ := set s.at_ t (.asks f rest) }
  /-- Another file than what was compared, one that changes all the time, a damaged row, no memory: the process ends, and says why. -/
  | fails {t} : s.at_ t ≠ .program → s.life (w.proc t) = .runs →
      Step w prog s (some t) { s with life := set s.life (w.proc t) .gaveUp }
  /-- Somebody writes into a pack's file. That gives it a version that it never had before. -/
  | changes {d v x} : s.version d < v → Step w prog s none { s with file := set s.file d x, version := set s.version d v }

/-- Any number of steps, of anybody, in any order. -/
inductive Run (w : World T P Pack Page F B size) (prog : Program T P Pack Page B G size) :
    State T P Pack Page F B G size → State T P Pack Page F B G size → Prop where
  | refl {s} : Run w prog s s
  | step {s s' s'' who} : Run w prog s s' → Step w prog s' who s'' → Run w prog s s''

/-! ## The machine where every page was there from the start -/

/-- What can be seen of a run from outside of the pages: all that the program has, which processes run, and what they opened. -/
structure Seen (P Pack G : Type) where
  prog : G
  life : P → Life
  has : P → Pack → Bool

/-- One step where every page holds what it has to from the opening of its pack on, for good, and everybody can read it. -/
inductive AtOnce.Step (w : World T P Pack Page F B size) (prog : Program T P Pack Page B G size) (s : Seen P Pack G) :
    Seen P Pack G → Prop where
  | other {t g} : s.life (w.proc t) = .runs → prog t s.prog (.other g) → AtOnce.Step w prog s { s with prog := g }
  | opensPack {t d g} : s.life (w.proc t) = .runs → prog t s.prog (.opens d g) →
      AtOnce.Step w prog s { s with prog := g, has := set s.has (w.proc t) (set (s.has (w.proc t)) d true) }
  | fork {t c g} : s.life (w.proc t) = .runs → prog t s.prog (.fork c g) → s.life c = .unborn →
      AtOnce.Step w prog s { prog := g, life := set s.life c .runs, has := set s.has c (s.has (w.proc t)) }
  | load {t p i next} : s.life (w.proc t) = .runs → prog t s.prog (.load p i next) → s.has (w.proc t) (w.packOf p) = true →
      AtOnce.Step w prog s { s with prog := next (w.right p i) }
  | system {t p i next} : s.life (w.proc t) = .runs → prog t s.prog (.system p i next) →
      s.has (w.proc t) (w.packOf p) = true → AtOnce.Step w prog s { s with prog := next (some (w.right p i)) }
  | text {t p g} : s.life (w.proc t) = .runs → prog t s.prog (.text p g) → s.has (w.proc t) (w.packOf p) = true →
      AtOnce.Step w prog s { s with prog := g }
  | store {t p i} : s.life (w.proc t) = .runs → prog t s.prog (.store p i) →
      AtOnce.Step w prog s { s with life := set s.life (w.proc t) .stored }

inductive AtOnce.Run (w : World T P Pack Page F B size) (prog : Program T P Pack Page B G size) :
    Seen P Pack G → Seen P Pack G → Prop where
  | refl {s} : AtOnce.Run w prog s s
  | step {s s' s''} : AtOnce.Run w prog s s' → AtOnce.Step w prog s' s'' → AtOnce.Run w prog s s''

/-- A process that ended because a page couldn't be made is seen as one that doesn't go on. -/
def Life.seen : Life → Life
  | .gaveUp => .runs
  | l => l
def State.seen (s : State T P Pack Page F B G size) : Seen P Pack G :=
  { prog := s.prog, life := fun q => (s.life q).seen, has := s.has }

/-! ## What always holds -/

/-- What holds of a thread of the process `q`, wherever it is. -/
def Fine (w : World T P Pack Page F B size) (s : State T P Pack Page F B G size) (q : P) : At Pack Page B size → Prop
  | .waits _ b _ _ => w.wider true b b
  | .makes _ _ since _ _ => ∀ d, since d ≤ s.version d
  | .made _ b since bytes refs _ _ => (∀ d, since d ≤ s.version d) ∧ ∀ p ∈ b, s.version (w.packOf p) = since (w.packOf p) →
    bytes p = w.make (s.file (w.packOf p)) p ∧ refs p = w.needs (s.file (w.packOf p)) p
  | .compared _ b since bytes refs _ _ => (∀ d, since d ≤ s.version d) ∧ ∀ p ∈ b, s.version (w.packOf p) = since (w.packOf p) →
    bytes p = w.right p ∧ refs p = w.texts p ∧ s.file (w.packOf p) = w.contents (w.packOf p)
  | .writes _ b bytes left _ => (∀ p ∈ b, bytes p = w.right p) ∧ (∀ x ∈ left, x.1 ∈ b) ∧
    ∀ p ∈ b, ∀ i, (p, i) ∈ left ∨ s.mem p i = w.right p i
  | .opens _ b left _ => (∀ p ∈ b, ∀ i, s.mem p i = w.right p i) ∧ (∀ p ∈ left, p ∈ b) ∧ ∀ p ∈ b, p ∈ left ∨ s.may q p = true
  | .says _ b left _ => (∀ p ∈ left, p ∈ b) ∧ ∀ p ∈ b, s.may q p = true
  | _ => True

/-- What holds of what a thread still has to see to. -/
def Job.fine (w : World T P Pack Page F B size) : Job Page B size → Prop
  | .make m b => w.wider m b b
  | .ready b bytes => ∀ p ∈ b, bytes p = w.right p

/-- What holds from the start on, whatever happens. -/
structure Good (w : World T P Pack Page F B size) (s : State T P Pack Page F B G size) : Prop where
  /-- The code breaks no rule. -/
  rules : w.broken = none
  fits : w.Fits
  /-- As long as a file has a version that's known, it holds what was compared. -/
  file : ∀ q d v, s.known q d v = true → v ≤ s.version d ∧ (s.version d = v → s.file d = w.contents d)
  /-- What was worked out while a file had the version that it has now is right. (And nothing was, of those that it can still get.) -/
  table : ∀ q d v, s.version d ≤ v → s.table q d v = true
  /-- **A page that anybody may read is whole and right.** -/
  whole : ∀ q p, s.may q p = true → ∀ i, s.mem p i = w.right p i
  /-- Only an open pack's pages can be read. -/
  opened : ∀ q p, s.may q p = true → s.has q (w.packOf p) = true
  /-- A page that can be read has its texts beside it. -/
  texts : ∀ q p, s.may q p = true → ∀ p' ∈ w.texts p, s.may q p' = true
  word : ∀ q p, s.word q p = .opened → s.may q p = true
  fine : ∀ t, Fine w s (w.proc t) (s.at_ t)
  order : ∀ t, InOrder w (fun p => s.may (w.proc t) p = true) (s.at_ t).todo
  jobs : ∀ t, ∀ j ∈ (s.at_ t).jobs, j.fine w
  packs : ∀ t, ∀ b ∈ (s.at_ t).todo, ∀ p ∈ b.2, s.has (w.proc t) (w.packOf p) = true
  /-- Whoever was stopped at a page still has it before it, or can read it now. -/
  comes : ∀ t f, (s.at_ t).for? = some f → (∃ b ∈ (s.at_ t).todo, f ∈ b.2) ∨ s.may (w.proc t) f = true
  unborn : ∀ t, s.life (w.proc t) = .unborn → s.at_ t = .program

section
variable {w : World T P Pack Page F B size} {prog : Program T P Pack Page B G size} {s s' : State T P Pack Page F B G size}

omit [DecidableEq T] [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
theorem InOrder.mono {there there' : Page → Prop} (h : ∀ p, there p → there' p) : {l : List (Bool × List Page)} →
    InOrder w there l → InOrder w there' l
  | [], _ => trivial
  | _ :: _, ⟨a, b⟩ => ⟨fun m p hp p' hp' => h _ (a m p hp p' hp'), b.mono fun _ hx => hx.imp (h _) id⟩

omit [DecidableEq T] [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
/-- Once the first block is there, the others are in order without it. -/
theorem InOrder.tail {there there' : Page → Prop} {b : Bool × List Page} {l : List (Bool × List Page)} (hb : ∀ p ∈ b.2, there' p)
    (h : ∀ x, there x → there' x) (o : InOrder w there (b :: l)) : InOrder w there' l :=
  o.2.mono fun x hx => hx.elim (h x) (hb x)

omit [DecidableEq T] [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
/-- What's still to be made may come before anything that asks for it. -/
theorem InOrder.before {l : List (Bool × List Page)} : ∀ {more : List (List Page)} {there : Page → Prop},
    InOrder w (fun x => there x ∨ ∃ b ∈ more, x ∈ b) l → InOrder w there (more.map (fun b => (false, b)) ++ l)
  | [], _, h => h.mono fun x hx => hx.resolve_right (by simp)
  | b :: more, there, h => by
    refine ⟨by simp, before (h.mono fun x hx => ?_)⟩
    rcases hx with hx | ⟨b', hb, hx⟩
    · exact .inl (.inl hx)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact .inl (.inr hx)
      · exact .inr ⟨b', hb, hx⟩

omit [DecidableEq T] [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
/-- What holds of a thread stays so where pages are only opened, and only right bytes are written, and versions only go up. -/
theorem Fine.mono {q : P} {a : At Pack Page B size} (may : ∀ p, s.may q p = true → s'.may q p = true)
    (mem : ∀ p i, s'.mem p i = s.mem p i ∨ s'.mem p i = w.right p i) (version : ∀ d, s.version d ≤ s'.version d)
    (file : ∀ d, s'.version d = s.version d → s'.file d = s.file d) : Fine w s q a → Fine w s' q a := by
  have keeps {p i} (h : s.mem p i = w.right p i) : s'.mem p i = w.right p i := (mem p i).elim (·.trans h) id
  -- (whoever finds the version that it began with finds that nothing has changed in between)
  have same {since : Pack → Nat} (h : ∀ d, since d ≤ s.version d) {d} (e : s'.version d = since d) :
      s.version d = since d ∧ s'.file d = s.file d := by
    have := Nat.le_antisymm (e ▸ version d) (h d)
    exact ⟨this, file _ (e.trans this.symm)⟩
  cases a with
  | makes f b since k rest => exact fun h d => Nat.le_trans (h d) (version d)
  | made f b since bytes refs k rest =>
    refine fun h => ⟨fun d => Nat.le_trans (h.1 d) (version d), fun p hp e => ?_⟩
    obtain ⟨e', f'⟩ := same h.1 e
    rw [f']; exact h.2 p hp e'
  | compared f b since bytes refs k rest =>
    refine fun h => ⟨fun d => Nat.le_trans (h.1 d) (version d), fun p hp e => ?_⟩
    obtain ⟨e', f'⟩ := same h.1 e
    rw [f']; exact h.2 p hp e'
  | writes f b bytes left rest => exact fun h => ⟨h.1, h.2.1, fun p hp i => (h.2.2 p hp i).imp id keeps⟩
  | opens f b left rest => exact fun h => ⟨fun p hp i => keeps (h.1 p hp i), h.2.1, fun p hp => (h.2.2 p hp).imp id (may p)⟩
  | says f b left rest => exact fun h => ⟨h.1, fun p hp => may p (h.2 p hp)⟩
  | _ => exact fun h => h

omit [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
/-- `Good` where one thread moves, and nothing else changes but the words, the versions that are known, and the tables. -/
theorem Good.moves (g : Good w s) (t : T) (a : At Pack Page B size) (alive : s.life (w.proc t) = .runs)
    (word : P → Page → Word) (hw : ∀ q p, word q p = .opened → s.may q p = true) (known : P → Pack → Nat → Bool)
    (hk : ∀ q d v, known q d v = true → v ≤ s.version d ∧ (s.version d = v → s.file d = w.contents d))
    (table : P → Pack → Nat → Bool) (ht : ∀ q d v, s.version d ≤ v → table q d v = true)
    (fine : Fine w s (w.proc t) a) (order : InOrder w (fun p => s.may (w.proc t) p = true) a.todo) (jobs : ∀ j ∈ a.jobs, j.fine w)
    (packs : ∀ b ∈ a.todo, ∀ p ∈ b.2, s.has (w.proc t) (w.packOf p) = true)
    (comes : ∀ f, a.for? = some f → (∃ b ∈ a.todo, f ∈ b.2) ∨ s.may (w.proc t) f = true) :
    Good w { s with word := word, known := known, table := table, at_ := set s.at_ t a } := by
  have at_ (t') : (t' = t ∧ set s.at_ t a t' = a) ∨ (t' ≠ t ∧ set s.at_ t a t' = s.at_ t') := set_cases ..
  refine { rules := g.rules, fits := g.fits, file := hk, table := ht, whole := g.whole, opened := g.opened, texts := g.texts, word := hw
           fine := fun t' => ?_, order := fun t' => ?_, jobs := fun t' => ?_, packs := fun t' => ?_, comes := fun t' => ?_
           unborn := fun t' h => ?_ }
  all_goals rcases at_ t' with ⟨rfl, e⟩ | ⟨ne, e⟩ <;> simp only [e]
  · exact Fine.mono (s := s) (fun _ h => h) (fun _ _ => .inl rfl) (fun _ => Nat.le_refl _) (fun _ _ => rfl) fine
  · exact Fine.mono (s := s) (fun _ h => h) (fun _ _ => .inl rfl) (fun _ => Nat.le_refl _) (fun _ _ => rfl) (g.fine t')
  · exact order
  · exact g.order t'
  · exact jobs
  · exact g.jobs t'
  · exact packs
  · exact g.packs t'
  · exact comes
  · exact g.comes t'
  · exact absurd h (by simp [alive])
  · exact g.unborn t' h

omit [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
/-- The first block of a thread's is there, and it goes on with the others. -/
theorem Good.next (g : Good w s) (t : T) {f : Page} {b : Bool × List Page} {rest : List (Job Page B size)}
    (alive : s.life (w.proc t) = .runs) (todo : (s.at_ t).todo = b :: rest.map Job.what) (hf : (s.at_ t).for? = some f)
    (jobs : ∀ j ∈ rest, j.fine w) (there : ∀ p ∈ b.2, s.may (w.proc t) p = true) :
    Good w { s with at_ := set s.at_ t (.asks f rest) } := by
  have od := g.order t; have pk := g.packs t; have cm := g.comes t f hf
  rw [todo] at od pk cm
  refine g.moves t (.asks f rest) alive s.word g.word s.known g.file s.table g.table trivial (od.tail there fun _ h => h) jobs
    (fun b' hb => pk b' (List.mem_cons_of_mem _ hb)) fun x hx => ?_
  cases hx
  rcases cm with ⟨b', hb, h⟩ | h
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact .inr (there _ h)
    · exact .inl ⟨b', hb, h⟩
  · exact .inr h

omit [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
/-- It makes `b'` in place of the first block `b`, and begins now. -/
theorem Good.wider (g : Good w s) (t : T) {f : Page} {m : Bool} {b b' : List Page} {rest : List (Job Page B size)}
    (alive : s.life (w.proc t) = .runs) (todo : (s.at_ t).todo = (false, b) :: rest.map Job.what) (hf : (s.at_ t).for? = some f)
    (jobs : ∀ j ∈ rest, j.fine w) (wi : w.wider m b b') (word : P → Page → Word) (hw : ∀ q p, word q p = .opened → s.may q p = true)
    (k : Nat) : Good w { s with word := word, at_ := set s.at_ t (.makes f b' s.version k rest) } := by
  have od := g.order t; have pk := g.packs t; have cm := g.comes t f hf
  rw [todo] at od pk cm
  refine g.moves t (.makes f b' s.version k rest) alive word hw s.known g.file s.table g.table (fun _ => Nat.le_refl _)
    ⟨by simp, od.2.mono fun x hx => hx.imp id (wi.1 x)⟩ jobs (fun b₀ hb p hp => ?_) fun x hx => ?_
  · rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨p', hp', e⟩ := wi.2.1 p hp
      rw [e]; exact pk (false, b) (by simp) p' hp'
    · exact pk b₀ (List.mem_cons_of_mem _ hb) p hp
  · cases hx
    rcases cm with ⟨b₀, hb, h⟩ | h
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact .inl ⟨(false, b'), by simp [At.todo], wi.1 _ h⟩
      · exact .inl ⟨b₀, by simp only [At.todo]; exact List.mem_cons_of_mem _ hb, h⟩
    · exact .inr h

omit [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
/-- What it has made of `b` is right. It sees to the texts, and then the pages go to where others read. -/
theorem Good.ready (g : Good w s) (t : T) {f : Page} {b : List Page} {bytes : Page → Fin size → B} {refs : Page → List Page}
    {rest : List (Job Page B size)} {more : List (List Page)} (alive : s.life (w.proc t) = .runs)
    (todo : (s.at_ t).todo = (false, b) :: rest.map Job.what) (hf : (s.at_ t).for? = some f) (jobs : ∀ j ∈ rest, j.fine w)
    (right : ∀ p ∈ b, bytes p = w.right p ∧ refs p = w.texts p) (tx : TextsOf w (s.may (w.proc t)) b refs more)
    (known : P → Pack → Nat → Bool)
    (hk : ∀ q d v, known q d v = true → v ≤ s.version d ∧ (s.version d = v → s.file d = w.contents d)) :
    Good w { s with known := known, at_ := set s.at_ t (.asks f (more.map (.make false) ++ .ready b bytes :: rest)) } := by
  have od := g.order t; have pk := g.packs t; have cm := g.comes t f hf
  rw [todo] at od pk cm
  have e : (At.asks f (more.map (.make false) ++ .ready b bytes :: rest) : At Pack Page B size).todo =
      more.map (fun b => (false, b)) ++ (true, b) :: rest.map Job.what := by
    simp [At.todo, Job.what, Function.comp_def]
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  refine g.moves t _ alive s.word g.word known hk s.table g.table trivial (e ▸ InOrder.before ⟨fun _ p hp p' hp' => ?_, ?_⟩) (fun j hj => ?_)
    (fun b₀ hb p hp => ?_) fun x hx => ?_
  · obtain ⟨refs', e', all⟩ := tx.all (rules _)
    cases e' (rules _)
    exact all p hp p' ((right p hp).2 ▸ hp')
  · exact od.2.mono fun x hx => hx.imp .inl id
  · rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨b₀, hb, rfl⟩ := List.mem_map.mp hj
      have none : ∀ p ∈ b₀, w.texts p = [] := fun p hp => tx.last b₀ hb p hp _
      refine ⟨fun p hp => hp, fun p hp => ⟨p, hp, rfl⟩, tx.large b₀ hb, ?_, fun _ => tx.last b₀ hb⟩
      rw [List.flatMap_eq_nil_iff.mpr none]; exact Nat.zero_le _
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact fun p hp => (right p hp).1
      · exact jobs j hj
  · rw [e] at hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨b₁, h₁, rfl⟩ := List.mem_map.mp hb
      obtain ⟨p', hp', e'⟩ := tx.packs b₁ h₁ p hp
      rw [e']; exact pk (false, b) (by simp) p' hp'
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact pk (false, b) (by simp) p hp
      · exact pk b₀ (List.mem_cons_of_mem _ hb) p hp
  · cases hx
    rw [e]
    rcases cm with ⟨b₀, hb, h⟩ | h
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact .inl ⟨(true, b), by simp, h⟩
      · exact .inl ⟨b₀, by simp only [List.mem_append, List.mem_cons]; exact .inr (.inr hb), h⟩
    · exact .inr h

theorem Good.step (g : Good w s) (st : Step w prog s who s') : Good w s' := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r => exact absurd r (rules _)
  | text a l h m => exact { g with }
  | other a l h => exact { g with }
  | system a l h n m => exact { g with }
  | load a l h m => exact { g with }
  | @opensPack t d g' v a l h hv f =>
    have has (q d') (h : s.has q d' = true) : set s.has (w.proc t) (set (s.has (w.proc t)) d true) q d' = true := by
      rcases set_cases s.has (w.proc t) (set (s.has (w.proc t)) d true) q with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
      · rcases set_cases (s.has (w.proc t)) d true d' with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
        exact h
      · exact h
    refine { g with file := fun q d' v' h => ?_, opened := fun q p h => has _ _ (g.opened q p h)
                    packs := fun t' b hb p hp => has _ _ (g.packs t' b hb p hp) }
    show v' ≤ s.version d' ∧ (s.version d' = v' → s.file d' = _)
    replace h : set s.known (w.proc t) (set (s.known (w.proc t)) d (set (s.known (w.proc t) d) v true)) q d' v' = true := h
    rcases set_cases s.known (w.proc t) (set (s.known (w.proc t)) d (set (s.known (w.proc t) d) v true)) q with ⟨rfl, e⟩ | ⟨_, e⟩ <;>
      rw [e] at h
    · rcases set_cases (s.known (w.proc t)) d (set (s.known (w.proc t) d) v true) d' with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e] at h
      · rcases set_cases (s.known (w.proc t) d') v true v' with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e] at h
        · exact ⟨hv, f⟩
        · exact g.file _ _ _ h
      · exact g.file _ _ _ h
    · exact g.file _ _ _ h
  | @fork t c g' words a l h n ws =>
    have life (t') : set s.life c Life.runs (w.proc t') = .unborn → s.life (w.proc t') = .unborn := by
      rcases set_cases s.life c .runs (w.proc t') with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp
    -- (a process that isn't there yet has no thread in the handler)
    have rest (t') : w.proc t' = c → s.at_ t' = .program := fun h => g.unborn t' (h ▸ n)
    refine { rules := g.rules, fits := g.fits, file := fun q d => ?_, table := fun q d => ?_, whole := fun q p => ?_, opened := fun q p => ?_
             texts := fun q p => ?_, word := fun q p => ?_, fine := fun t' => ?_, order := fun t' => ?_, jobs := g.jobs
             packs := fun t' => ?_, comes := fun t' => ?_, unborn := fun t' h => g.unborn t' (life t' h) }
    · rcases set_cases s.known c (s.known (w.proc t)) q with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [e] <;> exact g.file _ d
    · rcases set_cases s.table c (s.table (w.proc t)) q with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [e] <;> exact g.table _ d
    · rcases set_cases s.may c (s.may (w.proc t)) q with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [e] <;> exact g.whole _ p
    · rcases set_cases s.may c (s.may (w.proc t)) q with ⟨rfl, e⟩ | ⟨ne, e⟩ <;> simp only [e]
      · simpa using g.opened _ p
      · rw [set_other _ _ ne]; exact g.opened q p
    · rcases set_cases s.may c (s.may (w.proc t)) q with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [e] <;> exact g.texts _ p
    · rcases set_cases s.may c (s.may (w.proc t)) q with ⟨rfl, e⟩ | ⟨ne, e⟩ <;> simp only [e]
      · simpa using ws (rules _) p
      · rw [set_other _ _ ne]; exact g.word q p
    all_goals
      by_cases hc : w.proc t' = c
      · simp [rest t' hc, Fine, At.todo, InOrder, At.for?]
      · simp only [set_other _ _ hc]
        first
          | exact Fine.mono (s := s) (fun _ h => by simpa only [set_other _ _ hc] using h) (fun _ _ => .inl rfl) (fun _ => Nat.le_refl _)
              (fun _ _ => rfl) (g.fine t')
          | exact g.order t'
          | exact g.packs t'
          | exact g.comes t'
  | @faults t p op a l h o hp m =>
    refine g.moves t _ l s.word g.word s.known g.file s.table g.table trivial ⟨by simp, trivial⟩ (fun j hj => ?_)
      (fun b hb p' hp' => ?_) fun f hf => .inl ?_
    · rw [List.mem_singleton.mp hj]
      exact ⟨fun _ h => h, fun x hx => ⟨x, hx, rfl⟩, g.fits.one, by simpa using g.fits.few p, by simp⟩
    · simp only [At.todo, List.map_cons, List.map_nil, Job.what, List.mem_singleton] at hb; subst hb
      rw [List.mem_singleton.mp hp']; exact hp
    · cases hf; exact ⟨(false, [p]), by simp [At.todo, Job.what], by simp⟩
  | @store t p i a l h =>
    refine { g with unborn := fun t' h => g.unborn t' ?_ }
    rcases set_cases s.life (w.proc t) .stored (w.proc t') with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [e] at h
    · cases h
    · exact h
  | @fails t a l =>
    refine { g with unborn := fun t' h => g.unborn t' ?_ }
    rcases set_cases s.life (w.proc t) .gaveUp (w.proc t') with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [e] at h
    · cases h
    · exact h
  | returns a l => exact g.moves _ _ l s.word g.word s.known g.file s.table g.table trivial trivial (by simp [At.jobs]) (by simp [At.todo]) (by simp
      [At.for?])
  | @isThere t f m b rest a l o =>
    have jb := g.jobs t
    rw [a] at jb
    exact g.next _ l (by rw [a]; rfl) (by rw [a]; rfl) (fun j hj => jb j (List.mem_cons_of_mem _ hj)) fun p hp => g.word _ _ (o p hp)
  | @sees t f b k rest a l o =>
    have jb := g.jobs t
    rw [a] at jb
    exact g.next _ l (by rw [a]; rfl) (by rw [a]; rfl) jb fun p hp => g.word _ _ (o p hp)
  | @said t f b rest a l =>
    have fn := g.fine t; have jb := g.jobs t
    rw [a] at fn jb
    exact g.next _ l (by rw [a]; rfl) (by rw [a]; rfl) jb fn.2
  | @begins t f m b b' rest words a l o wi ws =>
    have jb := g.jobs t
    rw [a] at jb
    refine g.wider t l (by rw [a]; rfl) (by rw [a]; rfl) (fun j hj => jb j (List.mem_cons_of_mem _ hj)) wi _ (fun q p h => ?_) _
    rcases set_cases s.word (w.proc t) words q with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e] at h
    · exact g.word _ _ (ws p h)
    · exact g.word _ _ h
  | @givesUp t f b b' rest _ a l o wi =>
    have jb := g.jobs t
    rw [a] at jb
    exact g.wider t l (by rw [a]; rfl) (by rw [a]; rfl) jb wi s.word g.word _
  | @again t f b since bytes refs k rest a l =>
    have jb := g.jobs t
    have wi : w.wider true b b → Good w _ := fun wi =>
      g.wider t (f := f) (rest := rest) l (by rcases a with a | a <;> rw [a] <;> rfl) (by rcases a with a | a <;> rw [a] <;> rfl)
        (by rcases a with a | a <;> rw [a] at jb <;> exact jb) wi s.word g.word k
    have od := g.order t; have pk := g.packs t; have cm := g.comes t
    rcases a with a | a <;> simp only [a, At.todo, At.for?, At.jobs] at od pk cm jb <;>
      exact g.moves t _ l s.word g.word s.known g.file s.table g.table (fun _ => Nat.le_refl _) od jb pk cm
  | @isMade t f b rest a l o =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have jb := g.jobs t
    simp only [a, At.todo, At.for?, At.jobs] at od pk cm jb
    exact g.moves t _ l s.word g.word s.known g.file s.table g.table (jb (.make true b) (by simp)) od (fun j hj => jb j
        (List.mem_cons_of_mem _ hj)) pk cm
  | @looks t f b k rest a l o =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have jb := g.jobs t; have fn := g.fine t
    simp only [a, At.todo, At.for?, At.jobs, Fine] at od pk cm jb fn
    exact g.moves t _ l s.word g.word s.known g.file s.table g.table fn od jb pk cm
  | @makes t f b since bytes refs k rest right a l m r =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have jb := g.jobs t; have fn := g.fine t
    simp only [a, At.todo, At.for?, At.jobs, Fine] at od pk cm jb fn
    have asked (v) : w.asked v = v := by simp [World.asked, g.rules]
    simp only [asked] at m r ⊢
    refine g.moves t _ l s.word g.word s.known g.file _ (fun q d v h => ?_) ⟨fn, fun p hp e => ?_⟩ od jb pk cm
    · rcases set_cases s.table (w.proc t) (fun d => set (s.table (w.proc t) d) (since d) (right d)) q with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
      · rcases set_cases (s.table (w.proc t) d) (since d) (right d) v with ⟨rfl, e⟩ | ⟨_, e⟩ <;> simp only [e]
        · rw [r d (Nat.le_antisymm h (fn d))]; exact g.table _ _ _ h
        · exact g.table _ _ _ h
      · exact g.table _ _ _ h
    · obtain ⟨m1, m2⟩ := m p hp e
      exact ⟨m2 (rules _) (g.table _ _ _ (Nat.le_of_eq e)), m1⟩
  | @checks t f b since bytes refs k rest more a l v kn tx =>
    have jb := g.jobs t; have fn := g.fine t
    simp only [a, At.jobs, Fine] at jb fn
    refine g.ready t l (by rw [a]; rfl) (by rw [a]; rfl) jb (fun p hp => ?_) tx s.known g.file
    simp only [g.rules, reduceCtorEq, ite_false] at kn
    have e := v (rules _) (rules _) (rules _) p hp
    have c := (g.file _ _ _ (kn (by simp) (by simp) p hp)).2 e
    have := fn.2 p hp e
    rw [c] at this; exact this
  | @compares t f b since bytes refs k rest a l c =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have jb := g.jobs t; have fn := g.fine t
    simp only [a, At.todo, At.for?, At.jobs, Fine] at od pk cm jb fn
    simp only [g.rules, reduceCtorEq, ite_false]
    refine g.moves t _ l s.word g.word s.known g.file s.table g.table ⟨fn.1, fun p hp e => ?_⟩ od jb pk cm
    have c := c p hp (.inl e)
    have := fn.2 p hp e
    rw [c] at this; exact ⟨this.1, this.2, c⟩
  | @enters t f b since bytes refs k rest more known a l v kn tx =>
    have jb := g.jobs t; have fn := g.fine t
    simp only [a, At.jobs, Fine] at jb fn
    refine g.ready t l (by rw [a]; rfl) (by rw [a]; rfl) jb (fun p hp => ⟨(fn.2 p hp (v p hp)).1, (fn.2 p hp (v p hp)).2.1⟩) tx _ fun q d v' h => ?_
    rcases set_cases s.known (w.proc t) known q with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e] at h
    · rcases kn d v' h with h | ⟨p, hp, rfl, rfl⟩
      · exact g.file _ _ _ h
      · exact ⟨fn.1 _, fun e => (fn.2 p hp e).2.2⟩
    · exact g.file _ _ _ h
  | @goesOn t f b bytes left rest a l all in_ len =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have jb := g.jobs t
    simp only [a, At.todo, At.for?, At.jobs] at od pk cm jb
    exact g.moves t _ l s.word g.word s.known g.file s.table g.table
      ⟨jb (.ready b bytes) (by simp), in_, fun p hp i => .inl (all p hp i)⟩ od (fun j hj => jb j (List.mem_cons_of_mem _ hj)) pk cm
  | @writes t f b bytes p i left rest a l =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have fn := g.fine t; have jb := g.jobs t
    simp only [a, At.todo, At.for?, At.jobs, Fine] at od pk cm fn jb
    have pb : p ∈ b := fn.2.1 (p, i) (by simp)
    -- each byte that it writes is right, so none that is right changes
    have mem (p' j) : set s.mem p (set (s.mem p) i (bytes p i)) p' j = s.mem p' j ∨
        set s.mem p (set (s.mem p) i (bytes p i)) p' j = w.right p' j := by
      rcases set_cases s.mem p (set (s.mem p) i (bytes p i)) p' with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
      · rcases set_cases (s.mem p') i (bytes p' i) j with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
        · exact .inr (by rw [fn.1 _ pb])
        · exact .inl rfl
      · exact .inl rfl
    have at_ (t') := set_cases s.at_ t (.writes f b bytes left rest) t'
    refine { rules := g.rules, fits := g.fits, file := g.file, table := g.table
             whole := fun q p' m j => (mem p' j).elim (·.trans (g.whole q p' m j)) id
             opened := g.opened, texts := g.texts, word := g.word, fine := fun t' => ?_, order := fun t' => ?_, jobs := fun t' => ?_
             packs := fun t' => ?_, comes := fun t' => ?_, unborn := fun t' h => ?_ }
    all_goals rcases at_ t' with ⟨rfl, e⟩ | ⟨ne, e⟩ <;> simp only [e]
    · refine ⟨fn.1, fun x hx => fn.2.1 x (by simp [hx]), fun p' hp' j => ?_⟩
      by_cases hj : p' = p ∧ j = i
      · obtain ⟨rfl, rfl⟩ := hj; right; simp [fn.1 _ pb]
      · rcases fn.2.2 p' hp' j with h | h
        · refine .inl ((List.mem_cons.mp h).resolve_left fun h => hj ?_)
          cases h; exact ⟨rfl, rfl⟩
        · exact .inr ((mem p' j).elim (·.trans h) id)
    · exact Fine.mono (s := s) (fun _ h => h) mem (fun _ => Nat.le_refl _) (fun _ _ => rfl) (g.fine t')
    · exact od
    · exact g.order t'
    · exact jb
    · exact g.jobs t'
    · exact pk
    · exact g.packs t'
    · exact cm
    · exact g.comes t'
    · exact absurd h (by simp [l])
    · exact g.unborn t' h
  | @written t f b bytes left rest a l lb len =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have fn := g.fine t; have jb := g.jobs t
    simp only [a, At.todo, At.for?, At.jobs, Fine] at od pk cm fn jb
    exact g.moves t _ l s.word g.word s.known g.file s.table g.table
      ⟨fun p hp i => (fn.2.2 p hp i).resolve_left (by simp), fun p hp => (lb p).mp hp, fun p hp => .inl ((lb p).mpr hp)⟩ od jb pk cm
  | @opens t f b p left rest a l =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have fn := g.fine t; have jb := g.jobs t
    simp only [a, At.todo, At.for?, At.jobs, Fine] at od pk cm fn jb
    have pb : p ∈ b := fn.2.1 p (by simp)
    have more (q x) (h : s.may q x = true) : set s.may (w.proc t) (set (s.may (w.proc t)) p true) q x = true := by
      rcases set_cases s.may (w.proc t) (set (s.may (w.proc t)) p true) q with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
      · rcases set_cases (s.may (w.proc t)) p true x with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
        exact h
      · exact h
    have new (q x) (h : set s.may (w.proc t) (set (s.may (w.proc t)) p true) q x = true) :
        s.may q x = true ∨ (q = w.proc t ∧ x = p) := by
      rcases set_cases s.may (w.proc t) (set (s.may (w.proc t)) p true) q with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e] at h
      · rcases set_cases (s.may (w.proc t)) p true x with ⟨rfl, e⟩ | ⟨_, e⟩
        · exact .inr ⟨rfl, rfl⟩
        · rw [e] at h; exact .inl h
      · exact .inl h
    have at_ (t') := set_cases s.at_ t (.opens f b left rest) t'
    refine { rules := g.rules, fits := g.fits, file := g.file, table := g.table, whole := fun q x h i => ?_, opened := fun q x h => ?_
             texts := fun q x h x' hx => ?_, word := fun q x h => more q x (g.word q x h), fine := fun t' => ?_
             order := fun t' => ?_, jobs := fun t' => ?_, packs := fun t' => ?_, comes := fun t' => ?_, unborn := fun t' h => ?_ }
    · rcases new q x h with h | ⟨rfl, rfl⟩
      · exact g.whole q x h i
      · exact fn.1 _ pb i
    · rcases new q x h with h | ⟨rfl, rfl⟩
      · exact g.opened q x h
      · exact pk (true, b) (by simp) _ pb
    · rcases new q x h with h | ⟨rfl, rfl⟩
      · exact more _ _ (g.texts q x h x' hx)
      · exact more _ _ (od.1 rfl _ pb x' hx)
    all_goals rcases at_ t' with ⟨rfl, e⟩ | ⟨ne, e⟩ <;> simp only [e]
    · refine ⟨fn.1, fun x hx => fn.2.1 x (by simp [hx]), fun x hx => ?_⟩
      rcases fn.2.2 x hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · right; show set s.may (w.proc _) _ (w.proc _) x = true; simp
        · exact .inl h
      · exact .inr (more _ _ h)
    · exact Fine.mono (s := s) (more _) (fun _ _ => .inl rfl) (fun _ => Nat.le_refl _) (fun _ _ => rfl) (g.fine t')
    · exact InOrder.mono (l := (true, b) :: rest.map Job.what) (more _) od
    · exact (g.order t').mono (more _)
    · exact jb
    · exact g.jobs t'
    · exact pk
    · exact g.packs t'
    · exact fun x hx => (cm x hx).imp id (more _ x)
    · exact fun x hx => (g.comes t' x hx).imp id (more _ x)
    · exact absurd h (by simp [l])
    · exact g.unborn t' h
  | @opened t f b left rest a l lb len =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have fn := g.fine t; have jb := g.jobs t
    simp only [a, At.todo, At.for?, At.jobs, Fine] at od pk cm fn jb
    exact g.moves t _ l s.word g.word s.known g.file s.table g.table
      ⟨fun p hp => (lb p).mp hp, fun p hp => (fn.2.2 p hp).resolve_left (by simp)⟩ od jb pk cm
  | @says t f b p left rest a l =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have fn := g.fine t; have jb := g.jobs t
    simp only [a, At.todo, At.for?, At.jobs, Fine] at od pk cm fn jb
    refine g.moves t _ l _ (fun q p' h => ?_) s.known g.file s.table g.table ⟨fun x hx => fn.1 x (by simp [hx]), fn.2⟩ od jb pk cm
    rcases set_cases s.word (w.proc t) (set (s.word (w.proc t)) p .opened) q with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e] at h
    · rcases set_cases (s.word (w.proc t)) p .opened p' with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e] at h
      · exact fn.2 _ (fn.1 _ (by simp))
      · exact g.word _ _ h
    · exact g.word _ _ h
  | @changes d v f h =>
    have up (d') : s.version d' ≤ set s.version d v d' := by
      rcases set_cases s.version d v d' with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
      · exact Nat.le_of_lt h
      · exact Nat.le_refl _
    refine { g with file := fun q d' v' hd => ?_, table := fun q d' v' h' => g.table q d' v' (Nat.le_trans (up d') h'), fine := fun t' => ?_ }
    · have := g.file q d' v' hd
      refine ⟨Nat.le_trans this.1 (up d'), fun (e : set s.version d v d' = _) => ?_⟩
      show set s.file d f d' = _
      rcases set_cases s.version d v d' with ⟨rfl, e'⟩ | ⟨ne, e'⟩ <;> rw [e'] at e
      · exact absurd (e ▸ h) (Nat.not_lt.mpr this.1)
      · rw [set_other _ _ ne]; exact this.2 e
    · refine Fine.mono (s := s) (fun _ h => h) (fun _ _ => .inl rfl) up (fun d' (e : set s.version d v d' = _) => ?_) (g.fine t')
      show set s.file d f d' = _
      rcases set_cases s.version d v d' with ⟨rfl, e'⟩ | ⟨ne, e'⟩ <;> rw [e'] at e
      · exact absurd h (by omega)
      · exact set_other _ _ ne

theorem Good.run (g : Good w s) (r : Run w prog s s') : Good w s' := by
  induction r with
  | refl => exact g
  | step _ st ih => exact ih.step st

end

section
variable {w : World T P Pack Page F B size} {prog : Program T P Pack Page B G size} {s s' : State T P Pack Page F B G size}

/-- How it begins: no pack is open, and nothing can be read. What's in the memory is anything. (That nothing is in a table yet counts as
right: `known.rs` says of each word whether it's there.) -/
structure Start (w : World T P Pack Page F B size) (s : State T P Pack Page F B G size) : Prop where
  rules : w.broken = none
  fits : w.Fits
  at_ : ∀ t, s.at_ t = .program
  has : ∀ q d, s.has q d = false
  may : ∀ q p, s.may q p = false
  word : ∀ q p, s.word q p = .empty
  known : ∀ q d v, s.known q d v = false
  table : ∀ q d v, s.table q d v = true

omit [DecidableEq T] [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
theorem Start.good (h : Start w s) : Good w s where
  rules := h.rules
  fits := h.fits
  file q d v := by simp [h.known]
  table q d v _ := h.table q d v
  whole q p := by simp [h.may]
  opened q p := by simp [h.may]
  texts q p := by simp [h.may]
  word q p := by simp [h.word]
  fine t := by simp [h.at_, Fine]
  order t := by simp [h.at_, At.todo, InOrder]
  jobs t := by simp [h.at_, At.jobs]
  packs t := by simp [h.at_, At.todo]
  comes t := by simp [h.at_, At.for?]
  unborn t _ := h.at_ t

/-! ## What a program sees -/

theorem Step.seen (g : Good w s) (st : Step w prog s who s') : s'.seen = s.seen ∨ AtOnce.Step w prog s.seen s'.seen := by
  have runs {q} (h : s.life q = .runs) : s.seen.life q = .runs := by simp [State.seen, h, Life.seen]
  have life (q l) : (fun x => (set s.life q l x).seen) = set s.seen.life q l.seen := by
    funext x; rcases set_cases s.life q l x with ⟨rfl, e⟩ | ⟨ne, e⟩ <;> simp only [e]
    · simp
    · simp [set_other _ _ ne, State.seen]
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r => exact absurd r (rules _)
  | text a l h m => exact .inr (.text (runs l) h (g.opened _ _ m))
  | other a l h => exact .inr (.other (runs l) h)
  | opensPack a l h _ _ => exact .inr (.opensPack (runs l) h)
  | fork a l h n _ =>
    refine .inr ?_
    show AtOnce.Step w prog _ ⟨_, _, _⟩
    rw [life]
    exact .fork (runs l) h (by simp [State.seen, n, Life.seen])
  | load a l h m =>
    refine .inr ?_
    show AtOnce.Step w prog _ ⟨_, _, _⟩
    rw [g.whole _ _ m]
    exact .load (runs l) h (g.opened _ _ m)
  | @system t p p₀ i next a l h n m =>
    -- the text's page is there, for the page that points to it is
    have m' : s.may (w.proc t) p = true := (List.mem_cons.mp n).elim (· ▸ m) (g.texts _ _ m p)
    refine .inr ?_
    show AtOnce.Step w prog _ ⟨_, _, _⟩
    rw [ite_eq_left m', g.whole _ _ m']
    exact .system (runs l) h (g.opened _ _ m')
  | store a l h =>
    refine .inr ?_
    show AtOnce.Step w prog _ ⟨_, _, _⟩
    rw [life]
    exact .store (runs l) h
  | @fails t a l =>
    refine .inl ?_
    show (⟨_, _, _⟩ : Seen P Pack G) = ⟨_, _, _⟩
    rw [life]
    congr 1
    funext x; rcases set_cases s.seen.life (w.proc t) Life.gaveUp.seen x with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact (runs l).symm
    · rfl
  | _ => exact .inl rfl

/-- **Whatever can be seen of a program where pages are made at their first read can be seen of it as well where every page was
there from the start, with what it has to hold**: for any program, any number of threads and processes, in any order of their
steps, whoever writes into the packs' files meanwhile. -/
theorem same_as_made_at_once (g : Good w s) (r : Run w prog s s') : AtOnce.Run w prog s.seen s'.seen := by
  induction r with
  | refl => exact .refl
  | step r st ih => exact (st.seen (g.run r)).elim (fun e => e ▸ ih) (.step ih)

/-! ## Whoever reads gets through -/

/-- The most steps that a thread makes for `n` pages that are made, until all others can read them, -/
def World.opening (_w : World T P Pack Page F B size) (n : Nat) : Nat := n * (size + 2) + 6
/-- and to make some and see to it that the file was still what was compared, -/
def World.making (w : World T P Pack Page F B size) : Nat := 3 * w.times + w.opening w.large + 4
/-- and for a page that somebody wants: it, and the texts that it points to, or those of all that are made with it. -/
def World.whole (w : World T P Pack Page F B size) : Nat := w.looks + w.making + w.refs * (w.making + 1) + 2

def World.job (w : World T P Pack Page F B size) : Job Page B size → Nat
  | .make true _ => w.whole
  | .make false _ => w.making + 1
  | .ready b _ => w.opening b.length

def World.jobs (w : World T P Pack Page F B size) (l : List (Job Page B size)) : Nat := (l.map w.job).sum

/-- What the texts of `b` take. -/
def World.after (w : World T P Pack Page F B size) (b : List Page) : Nat := (b.flatMap w.texts).length * (w.making + 1)

/-- The most steps that a thread makes before it is back in the program. (While it makes `b`, the texts that it finds are those that `b`
has, or it begins again.) -/
def At.left (w : World T P Pack Page F B size) : At Pack Page B size → Nat
  | .program => 0
  | .asks _ l => w.jobs l + 1
  | .waits _ _ k l => w.jobs l + k + w.making + w.refs * (w.making + 1) + 2
  | .makes _ b _ k l => w.jobs l + 3 * k + w.opening w.large + w.after b + 4
  | .made _ b _ _ _ k l => w.jobs l + 3 * k + w.opening w.large + w.after b + 3
  | .compared _ b _ _ _ k l => w.jobs l + 3 * k + w.opening w.large + w.after b + 2
  | .writes _ b _ left l => w.jobs l + left.length + b.length * 2 + 5
  | .opens _ b left l => w.jobs l + left.length + b.length + 4
  | .says _ _ left l => w.jobs l + left.length + 3

omit [DecidableEq T] [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
theorem World.after_le {w : World T P Pack Page F B size} {m : Bool} {b b' : List Page} (h : w.wider m b b') :
    w.after b' ≤ w.refs * (w.making + 1) ∧ (m = false → w.after b' = 0) := by
  refine ⟨Nat.mul_le_mul_right _ h.2.2.2.1, fun e => ?_⟩
  have : b'.flatMap w.texts = [] := List.flatMap_eq_nil_iff.mpr fun p hp => h.2.2.2.2 e p hp _
  simp [World.after, this]

theorem flatMap_congr {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

omit [DecidableEq T] [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
/-- What a thread still has to do once a block is made is what was counted for it. -/
theorem World.jobs_ready {w : World T P Pack Page F B size} {b : List Page} {bytes : Page → Fin size → B} {refs : Page → List Page}
    {may : Page → Bool} {more : List (List Page)} {rest : List (Job Page B size)} (tx : TextsOf w may b refs more)
    (h : ∀ p ∈ b, refs p = w.texts p) (len : b.length ≤ w.large) :
    w.jobs (more.map (.make false) ++ .ready b bytes :: rest) ≤ w.jobs rest + w.opening w.large + w.after b := by
  have e : b.flatMap refs = b.flatMap w.texts := flatMap_congr h
  have m : ∀ l : List (List Page), ((l.map (Job.make (B := B) (size := size) false)).map w.job).sum = l.length * (w.making + 1) := by
    intro l; induction l with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.sum_cons, ih, World.job, List.length_cons, Nat.add_mul]; omega
  have a : more.length * (w.making + 1) ≤ w.after b := by
    have := tx.few; rw [e] at this; exact Nat.mul_le_mul_right _ this
  have o : w.opening b.length ≤ w.opening w.large := by
    have := Nat.mul_le_mul_right (size + 2) len; simp only [World.opening]; omega
  simp only [World.jobs, List.map_append, List.sum_append, List.map_cons, List.sum_cons, m, World.job]
  omega

/-- What's made is at most as much as is made together. -/
def At.few (w : World T P Pack Page F B size) : At Pack Page B size → Prop
  | .makes _ b _ _ _ | .made _ b _ _ _ _ _ | .compared _ b _ _ _ _ _ => b.length ≤ w.large
  | _ => True

/-- The packs' files hold what was compared: what a thread finds of a block's texts is right then. -/
def At.right (w : World T P Pack Page F B size) (s : State T P Pack Page F B G size) : At Pack Page B size → Prop
  | .made _ b since _ _ _ _ | .compared _ b since _ _ _ _ => ∀ p ∈ b, s.version (w.packOf p) = since (w.packOf p)
  | _ => True

/-- Each step that a thread makes in the handler brings it nearer to the program, -/
theorem nearer (g : Good w s) (few : (s.at_ t).few w) (st : Step w prog s (some t) s') (h : s.at_ t ≠ .program)
    (l : s'.life (w.proc t) = .runs) : (s'.at_ t).left w < (s.at_ t).left w ∧ (s'.at_ t).few w := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  have fn := g.fine t; have jb := g.jobs t
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r => exact absurd r (rules _)
  | fails => simp at l
  | other a | opensPack a | fork a | load a | system a | text a | faults a | store a => exact absurd a h
  | returns a | sees a | looks a | writes a | opens a | says a | said a =>
    simp only [a, set_same, At.left, At.few, List.length_cons, World.jobs, List.map_nil, List.sum_nil, and_true]
    omega
  | @isThere t f m b rest a l o =>
    simp only [a, set_same, At.left, At.few, World.jobs, List.map_cons, List.sum_cons, and_true]
    cases m <;> simp only [World.job, World.whole] <;> omega
  | isMade a =>
    simp only [a, set_same, At.left, At.few, World.jobs, List.map_cons, List.sum_cons, World.job, World.whole, and_true]; omega
  | @begins t f m b b' rest words a l o wi ws =>
    have := w.after_le wi
    simp only [a, set_same, At.left, At.few, World.jobs, List.map_cons, List.sum_cons]
    refine ⟨?_, wi.2.2.1⟩
    cases m
    · simp only [World.job, World.making, this.2 rfl]; omega
    · simp only [World.job, World.whole, World.making] at this ⊢; omega
  | @givesUp t f b b' rest _ a l o wi =>
    have := w.after_le wi
    simp only [a, set_same, At.left, At.few, World.making] at this ⊢
    exact ⟨by omega, wi.2.2.1⟩
  | again a =>
    rcases a with a | a <;> simp only [a, set_same, At.left, At.few] at few ⊢ <;> exact ⟨by omega, few⟩
  | makes a => simp only [a, set_same, At.left, At.few] at few ⊢; exact ⟨by omega, few⟩
  | compares a => simp only [a, set_same, At.left, At.few] at few ⊢; exact ⟨by omega, few⟩
  | @checks t f b since bytes refs k rest more a l v kn tx =>
    simp only [a, set_same, At.left, At.few, Fine] at few fn ⊢
    refine ⟨?_, trivial⟩
    simp only [g.rules, reduceCtorEq, ite_false] at kn
    have e p (hp : p ∈ b) : refs p = w.texts p := by
      have e := v (rules _) (rules _) (rules _) p hp
      have := (fn.2 p hp e).2
      rw [(g.file _ _ _ (kn (by simp) (by simp) p hp)).2 e] at this; exact this
    have := w.jobs_ready (bytes := bytes) (rest := rest) tx e few
    omega
  | @enters t f b since bytes refs k rest more known a l v kn tx =>
    simp only [a, set_same, At.left, At.few, Fine] at few fn ⊢
    refine ⟨?_, trivial⟩
    have := w.jobs_ready (bytes := bytes) (rest := rest) tx (fun p hp => (fn.2 p hp (v p hp)).2.1) few
    omega
  | goesOn a _ _ _ n =>
    simp only [a, set_same, At.left, At.few, World.jobs, List.map_cons, List.sum_cons, World.job, World.opening, n, Nat.mul_add, and_true]; omega
  | written a _ _ n | opened a _ _ n => simp only [a, set_same, At.left, At.few, n, List.length_nil, and_true]; omega

/-- and what the others do doesn't take it further away. -/
theorem others (st : Step w prog s who s') (h : who ≠ some t) : s'.at_ t = s.at_ t := by
  cases st <;> first | rfl | exact set_other _ _ fun e => h (e ▸ rfl)

omit [DecidableEq T] [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
theorem places (b : List Page) : ∃ l : List (Page × Fin size),
    (∀ p ∈ b, ∀ i, (p, i) ∈ l) ∧ (∀ x ∈ l, x.1 ∈ b) ∧ l.length = b.length * size := by
  induction b with
  | nil => exact ⟨[], by simp⟩
  | cons p b ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih
    refine ⟨(List.finRange size).map (p, ·) ++ l, fun p' hp i => ?_, fun x hx => ?_, by simp [h3, Nat.add_mul, Nat.add_comm]⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · simp [h1 p' hp i]
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; simp
      · simp [h2 x hx]

/-- It always has a step to make, whatever the others do and wherever they stopped: one that doesn't end the process, if the
packs' files hold what was compared, and don't change just now or it hasn't tried as often as it may (`still`). -/
theorem goes_on (g : Good w s) (h : s.at_ t ≠ .program) (l : s.life (w.proc t) = .runs)
    (still : match s.at_ t with
      | .made _ _ since _ _ k _ => k ≠ 0 ∨ since = s.version ∧ s.file = w.contents
      | .compared _ _ since _ _ k _ => k ≠ 0 ∨ since = s.version
      | _ => True) :
    ∃ s', Step w prog s (some t) s' ∧ s'.life (w.proc t) = .runs := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  have fn := g.fine t; have jb := g.jobs t
  -- (a page alone for each text that isn't there)
  have texts (b : List Page) (refs : Page → List Page) (h : ∀ p ∈ b, refs p = w.texts p) :
      TextsOf w (s.may (w.proc t)) b refs ((b.flatMap refs).map fun p => [p]) := by
    have e : b.flatMap refs = b.flatMap w.texts := flatMap_congr h
    refine ⟨fun _ => ⟨refs, fun _ => rfl, fun p hp p' hp' => .inr ⟨[p'], ?_, by simp⟩⟩, ?_, by simp, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨p', List.mem_flatMap.mpr ⟨p, hp, hp'⟩, rfl⟩
    all_goals
      intro b' hb'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb'
      rw [e] at hx
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
    · exact fun p' hp' => ⟨p, hp, by rw [List.mem_singleton.mp hp']; exact g.fits.pack p x hx⟩
    · exact g.fits.one
    · exact fun p' hp' y => by rw [List.mem_singleton.mp hp']; exact g.fits.last p x hx y
  cases a : s.at_ t with
  | program => exact absurd a h
  | asks f todo =>
    cases todo with
    | nil => exact ⟨_, .returns a l, l⟩
    | cons j rest =>
      cases j with
      | ready b bytes =>
        obtain ⟨left, h1, h2, h3⟩ := places (size := size) b
        exact ⟨_, .goesOn a l h1 h2 h3, l⟩
      | make m b =>
        rw [a] at jb
        by_cases o : Said w s t b
        · exact ⟨_, .isThere a l o, l⟩
        · exact ⟨_, .begins a l o (jb (.make m b) (by simp [At.jobs])) fun _ h => h, l⟩
  | waits f b k rest =>
    simp only [a, Fine] at fn
    by_cases o : Said w s t b
    · exact ⟨_, .sees a l o, l⟩
    · cases k with
      | zero => exact ⟨_, .givesUp (rules _) a l o fn, l⟩
      | succ k => exact ⟨_, .looks a l o, l⟩
  | makes f b since k rest =>
    refine ⟨_, .makes (bytes := fun p => w.make (s.file (w.packOf p)) p) (refs := fun p => w.needs (s.file (w.packOf p)) p)
      (right := fun d => s.table (w.proc t) d (w.asked (since d))) a l (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl), l⟩
  | made f b since bytes refs k rest =>
    simp only [a] at still
    cases k with
    | succ k => exact ⟨_, .again (.inl a) l, l⟩
    | zero =>
      obtain ⟨e, c⟩ := still.resolve_left (by simp)
      exact ⟨_, .compares a l fun p _ _ => congrFun c _, l⟩
  | compared f b since bytes refs k rest =>
    simp only [a, Fine] at still fn
    cases k with
    | succ k => exact ⟨_, .again (.inr a) l, l⟩
    | zero =>
      have e := still.resolve_left (by simp)
      exact ⟨_, .enters (known := s.known (w.proc t)) a l (fun p _ => (congrFun e _).symm) (fun _ _ h => .inl h)
        (texts b refs fun p hp => (fn.2 p hp (congrFun e _).symm).2.1), l⟩
  | writes f b bytes left rest =>
    cases left with
    | nil => exact ⟨_, .written a l (fun _ => .rfl) rfl, l⟩
    | cons x left => exact ⟨_, .writes a l, l⟩
  | opens f b left rest =>
    cases left with
    | nil => exact ⟨_, .opened a l (fun _ => .rfl) rfl, l⟩
    | cons p left => exact ⟨_, .opens a l, l⟩
  | says f b left rest =>
    cases left with
    | nil => exact ⟨_, .said a l, l⟩
    | cons p left => exact ⟨_, .says a l, l⟩

/-- And when it's back, it can read the page that it was stopped at. -/
theorem back (g : Good w s) (st : Step w prog s (some t) s') (f : (s.at_ t).for? = some p) (h : s'.at_ t = .program) :
    s'.may (w.proc t) p = true := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r => exact absurd r (rules _)
  | returns a l =>
    have := g.comes t p f
    rw [a] at this
    exact this.resolve_left (by simp [At.todo])
  | fails a => exact absurd h a
  | other a | opensPack a | fork a | load a | system a | text a | faults a | store a => simp [a, At.for?] at f
  | isThere a | begins a | isMade a | looks a | sees a | givesUp _ a | makes a | checks a | compares a | enters a | again a | goesOn a
  | writes a | written a | opens a | opened a | says a | said a => simp at h

/-- What can be read once can be read for good. -/
theorem stays (g : Good w s) (st : Step w prog s who s') (h : s.may (w.proc t) p = true) (l : s.life (w.proc t) ≠ .unborn) :
    s'.may (w.proc t) p = true := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r => exact absurd r (rules _)
  | @fork t' c g words a l' h' n ws =>
    rcases set_cases s.may c (s.may (w.proc t')) (w.proc t) with ⟨e, _⟩ | ⟨_, e⟩
    · exact absurd (e ▸ n) l
    · simp only [e]; exact h
  | @opens t' f b p' left rest a l' =>
    show set s.may _ _ _ _ = true
    rcases set_cases s.may (w.proc t') (set (s.may (w.proc t')) p' true) (w.proc t) with ⟨e, e'⟩ | ⟨_, e⟩
    · rw [e']; rcases set_cases (s.may (w.proc t')) p' true p with ⟨_, e''⟩ | ⟨_, e''⟩ <;> rw [e'']
      exact e ▸ h
    · rw [e]; exact h
  | _ => exact h

/-- Steps of anybody, in which the process of `t` goes on: `n` of them `t`'s, all in the handler. -/
inductive Handles (w : World T P Pack Page F B size) (prog : Program T P Pack Page B G size) (t : T) :
    Nat → State T P Pack Page F B G size → State T P Pack Page F B G size → Prop where
  | refl {a} : Handles w prog t 0 a a
  | own {n a b c} : Handles w prog t n a b → b.at_ t ≠ .program → Step w prog b (some t) c → c.life (w.proc t) = .runs →
      Handles w prog t (n + 1) a c
  | other {n a b c who} : Handles w prog t n a b → who ≠ some t → Step w prog b who c → Handles w prog t n a c

/-- **A thread that was stopped at a page makes at most so many steps of its own before it's back, whatever the others do:** as many as it looks for
others, three for each time that it may begin again, two for each page that's made and one for each of its bytes, and the same for the
texts that these point to. -/
theorem comes_through (g : Good w s) (h : Handles w prog t n s s') (a : s.at_ t = .asks p [.make true [p]]) :
    n ≤ w.looks + (w.refs + 1) * (3 * w.times + w.large * (size + 2) + 11) + 3 := by
  have : Good w s' ∧ (s'.at_ t).few w ∧ n + (s'.at_ t).left w ≤ (s.at_ t).left w := by
    have few : (s.at_ t).few w := by simp [a, At.few]
    clear a
    induction h with
    | refl => exact ⟨g, few, by simp⟩
    | own _ q st l ih => obtain ⟨g', few', ih⟩ := ih g few; have := nearer g' few' st q l; exact ⟨g'.step st, this.2, by omega⟩
    | other _ q st ih => obtain ⟨g', few', ih⟩ := ih g few; rw [others st q]; exact ⟨g'.step st, few', ih⟩
  have := this.2.2
  rw [a] at this
  simp only [At.left, World.jobs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, World.job, World.whole, World.making,
    World.opening] at this
  rw [Nat.add_mul (w.refs)]
  have e : 3 * w.times + (w.large * (size + 2) + 6) + 4 + 1 = 3 * w.times + w.large * (size + 2) + 11 := by omega
  rw [e] at this
  omega

end

/-! ## Without any one of the rules it's false -/

namespace Controls

inductive Thread where
  | one | two
  /-- That of the second process, which the first one makes. -/
  | child
deriving DecidableEq

/-- The page (`false`) points to a text on another one (`true`). -/
def found : Bool → List Bool := fun p => if p then [] else [true]

/-- A pack with these two pages. A page is one byte, and has to be `false`. -/
def world (r : Option Rule) : World Thread Bool Unit Bool Bool Bool 1 where
  proc t := t = .child
  packOf _ := ()
  make f _ _ := f
  contents _ := false
  needs _ := found
  looks := 0
  times := 1
  large := 1
  refs := 1
  broken := r

/-- A program that has the last byte that it got: from the page, or from the system, which read the text. (`true`: another byte
than there has to be, or none.) -/
def prog : Program Thread Bool Unit Bool Bool (Option Bool) 1 := fun _ g => fun
  | .opens _ g' => g' = g
  | .load p _ next => p = false ∧ next = some
  | .system p _ next => p = true ∧ next = fun b => some (b.getD true)
  | .store p _ => p = false
  | .fork c g' => c = true ∧ g' = g
  | _ => False

abbrev States := State Thread Bool Unit Bool Bool Bool (Option Bool) 1

/-- The second process isn't there yet. Where the pages will be is something else than what they have to hold. -/
def start : States where
  prog := none
  life q := if q then .unborn else .runs
  has _ _ := false
  mem _ _ := true
  may _ _ := false
  word _ _ := .empty
  at_ _ := .program
  file _ := false
  version _ := 0
  known _ _ _ := false
  table _ _ _ := true

/-- Where every page was there from the start the program never gets `true`. -/
theorem at_once {s s' : Seen Bool Unit (Option Bool)} (h : AtOnce.Run (world r) prog s s') (b : s.prog ≠ some true) : s'.prog ≠ some true := by
  induction h with
  | refl => exact b
  | step _ st ih => cases st with
    | other _ h | text _ h _ => exact h.elim
    | opensPack _ h => exact (show _ = _ from h) ▸ ih
    | fork _ h _ => exact (show _ ∧ _ from h).2 ▸ ih
    | load _ h _ | system _ h _ => obtain ⟨_, rfl⟩ := (show _ ∧ _ from h); simp [World.right, world]
    | store _ _ => exact ih

abbrev R (r : Option Rule) := Run (world r) prog start

/-- What there is of a state: the last byte, each thread, what the page and the text hold, whether the first process can read them, and
their words. -/
structure S where
  last : Option Bool := none
  one : At Unit Bool Bool 1 := .program
  two : At Unit Bool Bool 1 := .program
  child : At Unit Bool Bool 1 := .program
  born : Bool := false
  page : Bool := true
  text : Bool := true
  pageMay : Bool := false
  textMay : Bool := false
  pageWord : Word := .empty
  textWord : Word := .empty
  /-- The page's in the second process. -/
  childWord : Word := .empty
  file : Bool := false
  version : Nat := 0
  known : Nat → Bool := set (fun _ => false) 0 true
  table : Nat → Bool := fun _ => true

def S.state (x : S) : States where
  prog := x.last
  life q := if q then if x.born then .runs else .unborn else .runs
  has q _ := !q || x.born
  mem p _ := if p then x.text else x.page
  may q p := !q && if p then x.textMay else x.pageMay
  word q p := if q then if p then .empty else x.childWord else if p then x.textWord else x.pageWord
  at_ | .one => x.one | .two => x.two | .child => x.child
  file _ := x.file
  version _ := x.version
  known q _ := if q && !x.born then fun _ => false else x.known
  table q _ := if q then fun _ => true else x.table

theorem ext {a b : States} (prog : a.prog = b.prog) (life : ∀ q, a.life q = b.life q) (has : ∀ q d, a.has q d = b.has q d)
    (mem : ∀ p i, a.mem p i = b.mem p i) (may : ∀ q p, a.may q p = b.may q p) (word : ∀ q p, a.word q p = b.word q p)
    (at_ : ∀ t, a.at_ t = b.at_ t) (file : ∀ d, a.file d = b.file d) (version : ∀ d, a.version d = b.version d)
    (known : ∀ q d, a.known q d = b.known q d) (table : ∀ q d v, a.table q d v = b.table q d v) : a = b := by
  cases a; cases b
  simp only [State.mk.injEq]
  exact ⟨prog, funext life, funext fun q => funext (has q), funext fun p => funext (mem p), funext fun q => funext (may q),
    funext fun q => funext (word q), funext at_, funext file, funext version, funext fun q => funext (known q),
    funext fun q => funext fun d => funext (table q d)⟩

/-- A step from a state to another one. -/
theorem _root_.PagesMadeWhenRead.Run.to {r} {x : States} (h : R r x) (y : S) {who s'} (st : Step (world r) prog x who s')
    (e : s' = y.state) : R r y.state :=
  e ▸ .step h st

macro "same" : tactic => `(tactic|
  apply ext <;> (try simp only [S.state, start, set, world, Bool.forall_bool, forall_const]) <;> first
    | rfl
    | (intro t; cases t <;> rfl)
    | simp [set, World.asked])

/-- The first process opens the pack. -/
theorem opened (r) : R r (S.state {}) :=
  (.refl : R r start).to {} (.opensPack (t := .one) (d := ()) (g := none) (v := 0) rfl rfl rfl (Nat.le_refl 0) fun _ => rfl) (by same)

/-- Nobody else is there in the child, so nobody changes what its thread waits for. -/
theorem stays_there {s s' : States} (h : Run (world (some .ends)) prog s s') : s.at_ .child = .waits false [false] 0 [] →
    s.word true false = .making → s.life true ≠ .unborn →
    s'.at_ .child = .waits false [false] 0 [] ∧ s'.word true false = .making ∧ s'.life true ≠ .unborn := by
  induction h with
  | refl => exact fun a m o => ⟨a, m, o⟩
  | @step b c who _ st ih =>
    intro a m o
    obtain ⟨a, m, o⟩ := ih a m o
    cases who with
    | none => cases st; exact ⟨a, m, o⟩
    | some t =>
      by_cases ht : t = .child
      · subst ht
        cases st <;> simp_all [world, Said]
      · have p : true ≠ (world (some .ends)).proc t := by cases t <;> simp_all [world]
        cases st
        case fork =>
          rename_i c _ _ n _ _ h _
          have : c = true := (show _ ∧ _ from h).1
          exact absurd (this ▸ n) o
        all_goals first
          | exact ⟨a, m, o⟩
          | (simp only [set_other _ _ p, set_other _ _ (Ne.symm ht)]; exact ⟨a, m, o⟩)

theorem alone {r} (m p : Bool) (h : m = false → p = true) : (world r).wider m [p] [p] :=
  ⟨fun _ h => h, fun x hx => ⟨x, hx, rfl⟩, Nat.le_refl 1, by cases p <;> simp [World.texts, world, found], fun e q hq x => by simp
      [List.mem_singleton.mp hq, h e, world, found]⟩

/-- The page's text, -/
theorem page_s {r may} : TextsOf (world r) may [false] found [[true]] :=
  ⟨fun _ => ⟨found, fun _ => rfl, by simp [found]⟩, by simp [world], by simp [found], by simp [world], by simp [world, found]⟩
/-- and the text's. -/
theorem text_s {r may} : TextsOf (world r) may [true] found [] :=
  ⟨fun _ => ⟨found, fun _ => rfl, by simp [found]⟩, by simp, by simp, by simp, by simp⟩
theorem not_asked {may} : TextsOf (world (some .texts)) may [false] found [] :=
  ⟨fun h => absurd rfl h, by simp, by simp, by simp, by simp⟩
theorem lost {may} : TextsOf (world (some .places)) may [false] found [] :=
  ⟨fun _ => ⟨fun _ => [], fun h => absurd rfl h, by simp⟩, by simp, by simp, by simp, by simp⟩

theorem learns {k : Nat → Bool} {n : Nat} {b : List Bool} {p : Bool} (h : p ∈ b) (d : Unit) (v : Nat) (e : set k n true v = true) :
    k v = true ∨ ∃ p ∈ b, d = () ∧ v = n := by
  rcases set_cases k n true v with ⟨rfl, _⟩ | ⟨_, q⟩
  · exact .inr ⟨p, h, rfl, rfl⟩
  · exact .inl (q ▸ e)

/-- Nobody asks which version of the file that is, and somebody has written into it. -/
theorem without_version : ∃ s, R (some .version) s ∧ s.prog = some true := by
  have h := opened (some .version)
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.make true [false]], file := true, version := 1 }
    (.changes (d := ()) (v := 1) (x := true) (by decide)) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 1) 1 [], pageWord := .making, file := true, version := 1 }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 1) (fun _ _ => true) found 1 [], pageWord := .making, file := true,
      version := 1 }
    (.makes (t := .one) (bytes := fun _ _ => true) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.make false [true], .ready [false] (fun _ _ => true)], pageWord := .making, file := true,
      version := 1 }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) page_s) (by same)
  have h := h.to
    { one := .makes false [true] (fun _ => 1) 1 [.ready [false] (fun _ _ => true)], pageWord := .making,
      file := true, version := 1 }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone false true (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [true] (fun _ => 1) (fun _ _ => true) found 1 [.ready [false] (fun _ _ => true)],
      pageWord := .making, file := true, version := 1 }
    (.makes (t := .one) (bytes := fun _ _ => true) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.ready [true] (fun _ _ => true), .ready [false] (fun _ _ => true)], pageWord := .making,
      file := true, version := 1 }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) text_s) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => true) [(true, 0)] [.ready [false] (fun _ _ => true)],
      pageWord := .making, file := true, version := 1 }
    (.goesOn (t := .one) (left := [(true, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => true) [] [.ready [false] (fun _ _ => true)], pageWord := .making,
      file := true, version := 1 }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [true] [true] [.ready [false] (fun _ _ => true)], pageWord := .making, file := true,
      version := 1 }
    (.written (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [true] [] [.ready [false] (fun _ _ => true)], textMay := true, pageWord := .making,
      file := true, version := 1 }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [true] [true] [.ready [false] (fun _ _ => true)], textMay := true, pageWord := .making,
      file := true, version := 1 }
    (.opened (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [true] [] [.ready [false] (fun _ _ => true)], textMay := true, pageWord := .making,
      textWord := .opened, file := true, version := 1 }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.ready [false] (fun _ _ => true)], textMay := true, pageWord := .making,
      textWord := .opened, file := true, version := 1 }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [(false, 0)] [], textMay := true, pageWord := .making,
      textWord := .opened, file := true, version := 1 }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [] [], textMay := true, pageWord := .making,
      textWord := .opened, file := true, version := 1 }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [false] [false] [], textMay := true, pageWord := .making, textWord := .opened,
      file := true, version := 1 }
    (.written (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [false] [] [], pageMay := true, textMay := true, pageWord := .making,
      textWord := .opened, file := true, version := 1 }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [false] [false] [], pageMay := true, textMay := true, pageWord := .making,
      textWord := .opened, file := true, version := 1 }
    (.opened (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [false] [] [], pageMay := true, textMay := true, pageWord := .opened, textWord := .opened,
      file := true, version := 1 }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [], pageMay := true, textMay := true, pageWord := .opened, textWord := .opened,
      file := true, version := 1 }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { pageMay := true, textMay := true, pageWord := .opened, textWord := .opened, file := true, version := 1 }
    (.returns (t := .one) rfl rfl) (by same)
  have h := h.to
    { last := some true, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened, file := true,
      version := 1 }
    (.load (t := .one) (p := false) (i := 0) (next := some) rfl rfl ⟨rfl, rfl⟩ rfl) (by same)
  exact ⟨_, h, rfl⟩

/-- It asks before it reads there, and somebody writes into the file while it does. -/
theorem without_after : ∃ s, R (some .after) s ∧ s.prog = some true := by
  have h := opened (some .after)
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making, file := true, version := 1 }
    (.changes (d := ()) (v := 1) (x := true) (by decide)) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => true) found 1 [], pageWord := .making, file := true,
      version := 1 }
    (.makes (t := .one) (bytes := fun _ _ => true) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ e => absurd e (by simp [S.state])) (fun _ e => absurd e (by simp [S.state]))) (by same)
  have h := h.to
    { one := .asks false [.make false [true], .ready [false] (fun _ _ => true)], pageWord := .making, file := true,
      version := 1 }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) page_s) (by same)
  have h := h.to
    { one := .asks false [.make false [true], .ready [false] (fun _ _ => true)], pageWord := .making, version := 2 }
    (.changes (d := ()) (v := 2) (x := false) (by decide)) (by same)
  have h := h.to
    { one := .makes false [true] (fun _ => 2) 1 [.ready [false] (fun _ _ => true)], pageWord := .making,
      version := 2 }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone false true (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [true] (fun _ => 2) (fun _ _ => false) found 1 [.ready [false] (fun _ _ => true)],
      pageWord := .making, version := 2 }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .compared false [true] (fun _ => 2) (fun _ _ => false) found 1 [.ready [false] (fun _ _ => true)],
      pageWord := .making, version := 2 }
    (.compares (t := .one) rfl rfl (fun _ _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.ready [true] (fun _ _ => false), .ready [false] (fun _ _ => true)], pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.enters (t := .one) (known := fun _ => set (set (fun _ => false) 0 true) 2 true) rfl rfl (fun _ _ => rfl)
      (learns (p := true) (by simp)) text_s) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [(true, 0)] [.ready [false] (fun _ _ => true)],
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.goesOn (t := .one) (left := [(true, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [] [.ready [false] (fun _ _ => true)], text := false,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [true] [true] [.ready [false] (fun _ _ => true)], text := false, pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.written (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [true] [] [.ready [false] (fun _ _ => true)], text := false, textMay := true,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [true] [true] [.ready [false] (fun _ _ => true)], text := false, textMay := true,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.opened (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [true] [] [.ready [false] (fun _ _ => true)], text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.ready [false] (fun _ _ => true)], text := false, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [(false, 0)] [], text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [] [], text := false, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [false] [false] [], text := false, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.written (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [false] [] [], text := false, pageMay := true, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [false] [false] [], text := false, pageMay := true, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.opened (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [false] [] [], text := false, pageMay := true, textMay := true, pageWord := .opened,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [], text := false, pageMay := true, textMay := true, pageWord := .opened,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened, version := 2,
      known := set (set (fun _ => false) 0 true) 2 true }
    (.returns (t := .one) rfl rfl) (by same)
  have h := h.to
    { last := some true, text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.load (t := .one) (p := false) (i := 0) (next := some) rfl rfl ⟨rfl, rfl⟩ rfl) (by same)
  exact ⟨_, h, rfl⟩

/-- Somebody writes into the file, and puts back what was there. The one that has read what was there in between asks only after another thread
has compared the file again: now it has a version that's known. -/
theorem without_before : ∃ s, R (some .before) s ∧ s.prog = some true := by
  have h := opened (some .before)
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making, file := true, version := 1 }
    (.changes (d := ()) (v := 1) (x := true) (by decide)) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => true) found 1 [], pageWord := .making, file := true,
      version := 1 }
    (.makes (t := .one) (bytes := fun _ _ => true) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ e => absurd e (by simp [S.state])) (fun _ e => absurd e (by simp [S.state]))) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => true) found 1 [], pageWord := .making, version := 2 }
    (.changes (d := ()) (v := 2) (x := false) (by decide)) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => true) found 1 [],
      two := .asks false [.make true [false]], pageWord := .making, version := 2 }
    (.faults (t := .two) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => true) found 1 [],
      two := .makes false [false] (fun _ => 2) 1 [], pageWord := .making, version := 2 }
    (.begins (t := .two) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => true) found 1 [],
      two := .made false [false] (fun _ => 2) (fun _ _ => false) found 1 [], pageWord := .making, version := 2 }
    (.makes (t := .two) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => true) found 1 [],
      two := .compared false [false] (fun _ => 2) (fun _ _ => false) found 1 [], pageWord := .making, version := 2 }
    (.compares (t := .two) rfl rfl (fun _ _ _ => rfl)) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => true) found 1 [],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.enters (t := .two) (known := fun _ => set (set (fun _ => false) 0 true) 2 true) rfl rfl (fun _ _ => rfl)
      (learns (p := false) (by simp)) page_s) (by same)
  have h := h.to
    { one := .asks false [.make false [true], .ready [false] (fun _ _ => true)],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) page_s) (by same)
  have h := h.to
    { one := .makes false [true] (fun _ => 2) 1 [.ready [false] (fun _ _ => true)],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone false true (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [true] (fun _ => 2) (fun _ _ => false) found 1 [.ready [false] (fun _ _ => true)],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.ready [true] (fun _ _ => false), .ready [false] (fun _ _ => true)],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) text_s) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [(true, 0)] [.ready [false] (fun _ _ => true)],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.goesOn (t := .one) (left := [(true, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [] [.ready [false] (fun _ _ => true)],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], text := false,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [true] [true] [.ready [false] (fun _ _ => true)],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], text := false,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.written (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [true] [] [.ready [false] (fun _ _ => true)],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [true] [true] [.ready [false] (fun _ _ => true)],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.opened (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [true] [] [.ready [false] (fun _ _ => true)],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.ready [false] (fun _ _ => true)],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [(false, 0)] [],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [] [],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [false] [false] [],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.written (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [false] [] [],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], text := false, pageMay := true,
      textMay := true, pageWord := .making, textWord := .opened, version := 2,
      known := set (set (fun _ => false) 0 true) 2 true }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [false] [false] [],
      two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], text := false, pageMay := true,
      textMay := true, pageWord := .making, textWord := .opened, version := 2,
      known := set (set (fun _ => false) 0 true) 2 true }
    (.opened (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [false] [] [], two := .asks false [.make false [true], .ready [false] (fun _ _ => false)],
      text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened, version := 2,
      known := set (set (fun _ => false) 0 true) 2 true }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [], two := .asks false [.make false [true], .ready [false] (fun _ _ => false)],
      text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened, version := 2,
      known := set (set (fun _ => false) 0 true) 2 true }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], text := false, pageMay := true,
      textMay := true, pageWord := .opened, textWord := .opened, version := 2,
      known := set (set (fun _ => false) 0 true) 2 true }
    (.returns (t := .one) rfl rfl) (by same)
  have h := h.to
    { last := some true, two := .asks false [.make false [true], .ready [false] (fun _ _ => false)], text := false,
      pageMay := true, textMay := true, pageWord := .opened, textWord := .opened, version := 2,
      known := set (set (fun _ => false) 0 true) 2 true }
    (.load (t := .one) (p := false) (i := 0) (next := some) rfl rfl ⟨rfl, rfl⟩ rfl) (by same)
  exact ⟨_, h, rfl⟩

/-- Nobody knows the version that it has, and it goes by it all the same. -/
theorem without_compared : ∃ s, R (some .compared) s ∧ s.prog = some true := by
  have h := opened (some .compared)
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.make true [false]], file := true, version := 1 }
    (.changes (d := ()) (v := 1) (x := true) (by decide)) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 1) 1 [], pageWord := .making, file := true, version := 1 }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 1) (fun _ _ => true) found 1 [], pageWord := .making, file := true,
      version := 1 }
    (.makes (t := .one) (bytes := fun _ _ => true) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.make false [true], .ready [false] (fun _ _ => true)], pageWord := .making, file := true,
      version := 1 }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) page_s) (by same)
  have h := h.to
    { one := .makes false [true] (fun _ => 1) 1 [.ready [false] (fun _ _ => true)], pageWord := .making,
      file := true, version := 1 }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone false true (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [true] (fun _ => 1) (fun _ _ => true) found 1 [.ready [false] (fun _ _ => true)],
      pageWord := .making, file := true, version := 1 }
    (.makes (t := .one) (bytes := fun _ _ => true) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.ready [true] (fun _ _ => true), .ready [false] (fun _ _ => true)], pageWord := .making,
      file := true, version := 1 }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) text_s) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => true) [(true, 0)] [.ready [false] (fun _ _ => true)],
      pageWord := .making, file := true, version := 1 }
    (.goesOn (t := .one) (left := [(true, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => true) [] [.ready [false] (fun _ _ => true)], pageWord := .making,
      file := true, version := 1 }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [true] [true] [.ready [false] (fun _ _ => true)], pageWord := .making, file := true,
      version := 1 }
    (.written (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [true] [] [.ready [false] (fun _ _ => true)], textMay := true, pageWord := .making,
      file := true, version := 1 }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [true] [true] [.ready [false] (fun _ _ => true)], textMay := true, pageWord := .making,
      file := true, version := 1 }
    (.opened (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [true] [] [.ready [false] (fun _ _ => true)], textMay := true, pageWord := .making,
      textWord := .opened, file := true, version := 1 }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.ready [false] (fun _ _ => true)], textMay := true, pageWord := .making,
      textWord := .opened, file := true, version := 1 }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [(false, 0)] [], textMay := true, pageWord := .making,
      textWord := .opened, file := true, version := 1 }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [] [], textMay := true, pageWord := .making,
      textWord := .opened, file := true, version := 1 }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [false] [false] [], textMay := true, pageWord := .making, textWord := .opened,
      file := true, version := 1 }
    (.written (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [false] [] [], pageMay := true, textMay := true, pageWord := .making,
      textWord := .opened, file := true, version := 1 }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [false] [false] [], pageMay := true, textMay := true, pageWord := .making,
      textWord := .opened, file := true, version := 1 }
    (.opened (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [false] [] [], pageMay := true, textMay := true, pageWord := .opened, textWord := .opened,
      file := true, version := 1 }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [], pageMay := true, textMay := true, pageWord := .opened, textWord := .opened,
      file := true, version := 1 }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { pageMay := true, textMay := true, pageWord := .opened, textWord := .opened, file := true, version := 1 }
    (.returns (t := .one) rfl rfl) (by same)
  have h := h.to
    { last := some true, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened, file := true,
      version := 1 }
    (.load (t := .one) (p := false) (i := 0) (next := some) rfl rfl ⟨rfl, rfl⟩ rfl) (by same)
  exact ⟨_, h, rfl⟩

/-- It makes the page of what somebody has written there, that one puts back what was there, and only then it compares the file. -/
theorem without_one : ∃ s, R (some .one) s ∧ s.prog = some true := by
  have h := opened (some .one)
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.make true [false]], file := true, version := 1 }
    (.changes (d := ()) (v := 1) (x := true) (by decide)) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 1) 1 [], pageWord := .making, file := true, version := 1 }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 1) (fun _ _ => true) found 1 [], pageWord := .making, file := true,
      version := 1 }
    (.makes (t := .one) (bytes := fun _ _ => true) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 1) (fun _ _ => true) found 1 [], pageWord := .making, version := 2 }
    (.changes (d := ()) (v := 2) (x := false) (by decide)) (by same)
  have h := h.to
    { one := .compared false [false] (fun _ => 2) (fun _ _ => true) found 1 [], pageWord := .making, version := 2 }
    (.compares (t := .one) rfl rfl (fun _ _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.make false [true], .ready [false] (fun _ _ => true)], pageWord := .making, version := 2,
      known := set (set (fun _ => false) 0 true) 2 true }
    (.enters (t := .one) (known := fun _ => set (set (fun _ => false) 0 true) 2 true) rfl rfl (fun _ _ => rfl)
      (learns (p := false) (by simp)) page_s) (by same)
  have h := h.to
    { one := .makes false [true] (fun _ => 2) 1 [.ready [false] (fun _ _ => true)], pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone false true (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [true] (fun _ => 2) (fun _ _ => false) found 1 [.ready [false] (fun _ _ => true)],
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.ready [true] (fun _ _ => false), .ready [false] (fun _ _ => true)], pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) text_s) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [(true, 0)] [.ready [false] (fun _ _ => true)],
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.goesOn (t := .one) (left := [(true, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [] [.ready [false] (fun _ _ => true)], text := false,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [true] [true] [.ready [false] (fun _ _ => true)], text := false, pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.written (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [true] [] [.ready [false] (fun _ _ => true)], text := false, textMay := true,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [true] [true] [.ready [false] (fun _ _ => true)], text := false, textMay := true,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.opened (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [true] [] [.ready [false] (fun _ _ => true)], text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.ready [false] (fun _ _ => true)], text := false, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [(false, 0)] [], text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [] [], text := false, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [false] [false] [], text := false, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.written (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [false] [] [], text := false, pageMay := true, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [false] [false] [], text := false, pageMay := true, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.opened (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [false] [] [], text := false, pageMay := true, textMay := true, pageWord := .opened,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [], text := false, pageMay := true, textMay := true, pageWord := .opened,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened, version := 2,
      known := set (set (fun _ => false) 0 true) 2 true }
    (.returns (t := .one) rfl rfl) (by same)
  have h := h.to
    { last := some true, text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true }
    (.load (t := .one) (p := false) (i := 0) (next := some) rfl rfl ⟨rfl, rfl⟩ rfl) (by same)
  exact ⟨_, h, rfl⟩

/-- What it works out while the file holds something else stays in the one table that there is. The page isn't used, but the next one, which it makes
of
the right rows, goes by that table. -/
theorem without_table : ∃ s, R (some .table) s ∧ s.prog = some true := by
  have h := opened (some .table)
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making, file := true, version := 1 }
    (.changes (d := ()) (v := 1) (x := true) (by decide)) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => true) found 1 [], pageWord := .making, file := true,
      version := 1, table := set (fun _ => true) 0 false }
    (.makes (t := .one) (bytes := fun _ _ => true) (refs := found) (right := fun _ => false) rfl rfl
      (fun _ _ e => absurd e (by simp [S.state])) (fun _ e => absurd e (by simp [S.state]))) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => true) found 1 [], pageWord := .making, version := 2,
      table := set (fun _ => true) 0 false }
    (.changes (d := ()) (v := 2) (x := false) (by decide)) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 2) 0 [], pageWord := .making, version := 2,
      table := set (fun _ => true) 0 false }
    (.again (t := .one) (.inl rfl) rfl) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 2) (fun _ _ => true) found 0 [], pageWord := .making, version := 2,
      table := set (set (fun _ => true) 0 false) 0 false }
    (.makes (t := .one) (bytes := fun _ _ => true) (refs := found) (right := fun _ => false) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ h => absurd h (by simp [S.state, World.asked, world, set])⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .compared false [false] (fun _ => 2) (fun _ _ => true) found 0 [], pageWord := .making, version := 2,
      table := set (set (fun _ => true) 0 false) 0 false }
    (.compares (t := .one) rfl rfl (fun _ _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.make false [true], .ready [false] (fun _ _ => true)], pageWord := .making, version := 2,
      known := set (set (fun _ => false) 0 true) 2 true, table := set (set (fun _ => true) 0 false) 0 false }
    (.enters (t := .one) (known := fun _ => set (set (fun _ => false) 0 true) 2 true) rfl rfl (fun _ _ => rfl)
      (learns (p := false) (by simp)) page_s) (by same)
  have h := h.to
    { one := .makes false [true] (fun _ => 2) 1 [.ready [false] (fun _ _ => true)], pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (fun _ => true) 0 false) 0 false }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone false true (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [true] (fun _ => 2) (fun _ _ => false) found 1 [.ready [false] (fun _ _ => true)],
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => false) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ h => absurd h (by simp [S.state, World.asked, world, set])⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.ready [true] (fun _ _ => false), .ready [false] (fun _ _ => true)], pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) text_s) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [(true, 0)] [.ready [false] (fun _ _ => true)],
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.goesOn (t := .one) (left := [(true, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [] [.ready [false] (fun _ _ => true)], text := false,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [true] [true] [.ready [false] (fun _ _ => true)], text := false, pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.written (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [true] [] [.ready [false] (fun _ _ => true)], text := false, textMay := true,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [true] [true] [.ready [false] (fun _ _ => true)], text := false, textMay := true,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.opened (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [true] [] [.ready [false] (fun _ _ => true)], text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.ready [false] (fun _ _ => true)], text := false, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [(false, 0)] [], text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [] [], text := false, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [false] [false] [], text := false, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.written (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [false] [] [], text := false, pageMay := true, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [false] [false] [], text := false, pageMay := true, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.opened (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [false] [] [], text := false, pageMay := true, textMay := true, pageWord := .opened,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [], text := false, pageMay := true, textMay := true, pageWord := .opened,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened, version := 2,
      known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.returns (t := .one) rfl rfl) (by same)
  have h := h.to
    { last := some true, text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 0 false) 0 false }
    (.load (t := .one) (p := false) (i := 0) (next := some) rfl rfl ⟨rfl, rfl⟩ rfl) (by same)
  exact ⟨_, h, rfl⟩

/-- The page can be read before it has its bytes: another thread reads what was there. -/
theorem without_whole : ∃ s, R (some .whole) s ∧ s.prog = some true := by
  have h := opened (some .whole)
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => false) found 1 [], pageWord := .making }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.make false [true], .ready [false] (fun _ _ => false)], pageWord := .making }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) page_s) (by same)
  have h := h.to
    { one := .makes false [true] (fun _ => 0) 1 [.ready [false] (fun _ _ => false)], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone false true (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [true] (fun _ => 0) (fun _ _ => false) found 1 [.ready [false] (fun _ _ => false)],
      pageWord := .making }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.ready [true] (fun _ _ => false), .ready [false] (fun _ _ => false)],
      pageWord := .making }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) text_s) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [(true, 0)] [.ready [false] (fun _ _ => false)],
      pageWord := .making }
    (.goesOn (t := .one) (left := [(true, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [] [.ready [false] (fun _ _ => false)], text := false,
      pageWord := .making }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [true] [true] [.ready [false] (fun _ _ => false)], text := false, pageWord := .making }
    (.written (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [true] [] [.ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [true] [true] [.ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making }
    (.opened (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [true] [] [.ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making, textWord := .opened }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.ready [false] (fun _ _ => false)], text := false, textMay := true, pageWord := .making,
      textWord := .opened }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], text := false, textMay := true,
      pageWord := .making, textWord := .opened }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], text := false, pageMay := true,
      textMay := true, pageWord := .making, textWord := .opened }
    (.opensSooner rfl (t := .one) (p := false) rfl rfl (by simp)) (by same)
  have h := h.to
    { last := some true, one := .writes false [false] (fun _ _ => false) [(false, 0)] [], text := false,
      pageMay := true, textMay := true, pageWord := .making, textWord := .opened }
    (.load (t := .two) (p := false) (i := 0) (next := some) rfl rfl ⟨rfl, rfl⟩ rfl) (by same)
  exact ⟨_, h, rfl⟩

/-- The text is not made before the page that points to it: the system finds a bad address. -/
theorem without_texts : ∃ s, R (some .texts) s ∧ s.prog = some true := by
  have h := opened (some .texts)
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => false) found 1 [], pageWord := .making }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.ready [false] (fun _ _ => false)], pageWord := .making }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) not_asked) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], pageWord := .making }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [] [], page := false, pageWord := .making }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [false] [false] [], page := false, pageWord := .making }
    (.written (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [false] [] [], page := false, pageMay := true, pageWord := .making }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [false] [false] [], page := false, pageMay := true, pageWord := .making }
    (.opened (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [false] [] [], page := false, pageMay := true, pageWord := .opened }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [], page := false, pageMay := true, pageWord := .opened }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to { page := false, pageMay := true, pageWord := .opened } (.returns (t := .one) rfl rfl) (by same)
  have h := h.to
    { last := some true, page := false, pageMay := true, pageWord := .opened }
    (.system (t := .one) (p := true) (p₀ := false) (i := 0) (next := fun b => some (b.getD true)) rfl rfl ⟨rfl, rfl⟩
      (by decide) rfl) (by same)
  exact ⟨_, h, rfl⟩

/-- Where the text lies is read once more, after the file was asked for its version, and somebody has written there: another page is made
in the text's place. -/
theorem without_places : ∃ s, R (some .places) s ∧ s.prog = some true := by
  have h := opened (some .places)
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => false) found 1 [], pageWord := .making }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.ready [false] (fun _ _ => false)], pageWord := .making }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) lost) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], pageWord := .making }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [] [], page := false, pageWord := .making }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [false] [false] [], page := false, pageWord := .making }
    (.written (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [false] [] [], page := false, pageMay := true, pageWord := .making }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [false] [false] [], page := false, pageMay := true, pageWord := .making }
    (.opened (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [false] [] [], page := false, pageMay := true, pageWord := .opened }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [], page := false, pageMay := true, pageWord := .opened }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to { page := false, pageMay := true, pageWord := .opened } (.returns (t := .one) rfl rfl) (by same)
  have h := h.to
    { last := some true, page := false, pageMay := true, pageWord := .opened }
    (.system (t := .one) (p := true) (p₀ := false) (i := 0) (next := fun b => some (b.getD true)) rfl rfl ⟨rfl, rfl⟩
      (by decide) rfl) (by same)
  exact ⟨_, h, rfl⟩

/-- Something of the one that makes it goes into the page. -/
theorem without_same : ∃ s, R (some .same) s ∧ s.prog = some true := by
  have h := opened (some .same)
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => true) found 1 [], pageWord := .making }
    (.makes (t := .one) (bytes := fun _ _ => true) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun h => absurd rfl h⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.make false [true], .ready [false] (fun _ _ => true)], pageWord := .making }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) page_s) (by same)
  have h := h.to
    { one := .makes false [true] (fun _ => 0) 1 [.ready [false] (fun _ _ => true)], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone false true (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [true] (fun _ => 0) (fun _ _ => false) found 1 [.ready [false] (fun _ _ => true)],
      pageWord := .making }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun h => absurd rfl h⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.ready [true] (fun _ _ => false), .ready [false] (fun _ _ => true)], pageWord := .making }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) text_s) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [(true, 0)] [.ready [false] (fun _ _ => true)],
      pageWord := .making }
    (.goesOn (t := .one) (left := [(true, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [] [.ready [false] (fun _ _ => true)], text := false,
      pageWord := .making }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [true] [true] [.ready [false] (fun _ _ => true)], text := false, pageWord := .making }
    (.written (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [true] [] [.ready [false] (fun _ _ => true)], text := false, textMay := true,
      pageWord := .making }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [true] [true] [.ready [false] (fun _ _ => true)], text := false, textMay := true,
      pageWord := .making }
    (.opened (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [true] [] [.ready [false] (fun _ _ => true)], text := false, textMay := true,
      pageWord := .making, textWord := .opened }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.ready [false] (fun _ _ => true)], text := false, textMay := true, pageWord := .making,
      textWord := .opened }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [(false, 0)] [], text := false, textMay := true,
      pageWord := .making, textWord := .opened }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => true) [] [], text := false, textMay := true, pageWord := .making,
      textWord := .opened }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [false] [false] [], text := false, textMay := true, pageWord := .making,
      textWord := .opened }
    (.written (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [false] [] [], text := false, pageMay := true, textMay := true, pageWord := .making,
      textWord := .opened }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [false] [false] [], text := false, pageMay := true, textMay := true, pageWord := .making,
      textWord := .opened }
    (.opened (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [false] [] [], text := false, pageMay := true, textMay := true, pageWord := .opened,
      textWord := .opened }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [], text := false, pageMay := true, textMay := true, pageWord := .opened,
      textWord := .opened }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened }
    (.returns (t := .one) rfl rfl) (by same)
  have h := h.to
    { last := some true, text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened }
    (.load (t := .one) (p := false) (i := 0) (next := some) rfl rfl ⟨rfl, rfl⟩ rfl) (by same)
  exact ⟨_, h, rfl⟩

/-- A page can be written. -/
theorem without_closed : ∃ s, R (some .closed) s ∧ s.prog = some true := by
  have h := opened (some .closed)
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => false) found 1 [], pageWord := .making }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.make false [true], .ready [false] (fun _ _ => false)], pageWord := .making }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) page_s) (by same)
  have h := h.to
    { one := .makes false [true] (fun _ => 0) 1 [.ready [false] (fun _ _ => false)], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone false true (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [true] (fun _ => 0) (fun _ _ => false) found 1 [.ready [false] (fun _ _ => false)],
      pageWord := .making }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.ready [true] (fun _ _ => false), .ready [false] (fun _ _ => false)],
      pageWord := .making }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) text_s) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [(true, 0)] [.ready [false] (fun _ _ => false)],
      pageWord := .making }
    (.goesOn (t := .one) (left := [(true, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [] [.ready [false] (fun _ _ => false)], text := false,
      pageWord := .making }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [true] [true] [.ready [false] (fun _ _ => false)], text := false, pageWord := .making }
    (.written (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [true] [] [.ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [true] [true] [.ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making }
    (.opened (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [true] [] [.ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making, textWord := .opened }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.ready [false] (fun _ _ => false)], text := false, textMay := true, pageWord := .making,
      textWord := .opened }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], text := false, textMay := true,
      pageWord := .making, textWord := .opened }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [] [], page := false, text := false, textMay := true,
      pageWord := .making, textWord := .opened }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [false] [false] [], page := false, text := false, textMay := true, pageWord := .making,
      textWord := .opened }
    (.written (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [false] [] [], page := false, text := false, pageMay := true, textMay := true,
      pageWord := .making, textWord := .opened }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [false] [false] [], page := false, text := false, pageMay := true, textMay := true,
      pageWord := .making, textWord := .opened }
    (.opened (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [false] [] [], page := false, text := false, pageMay := true, textMay := true,
      pageWord := .opened, textWord := .opened }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [], page := false, text := false, pageMay := true, textMay := true, pageWord := .opened,
      textWord := .opened }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { page := false, text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened }
    (.returns (t := .one) rfl rfl) (by same)
  have h := h.to
    { text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened }
    (.writesThere rfl (t := .two) (p := false) (i := 0) (x := true) rfl rfl rfl rfl) (by same)
  have h := h.to
    { last := some true, text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened }
    (.load (t := .one) (p := false) (i := 0) (next := some) rfl rfl ⟨rfl, rfl⟩ rfl) (by same)
  exact ⟨_, h, rfl⟩

/-- The word says that the page can be read before it can: another thread goes back to where it was stopped, and is stopped there
again. -/
theorem without_word : ∃ s s' : States, R (some .word) s ∧ (s.at_ .two).for? = some false ∧ Step (world (some .word)) prog s (some .two) s' ∧
    s'.at_ .two = .program ∧ s'.may false false = false := by
  have h := opened (some .word)
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => false) found 1 [], pageWord := .making }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.make false [true], .ready [false] (fun _ _ => false)], pageWord := .making }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) page_s) (by same)
  have h := h.to
    { one := .makes false [true] (fun _ => 0) 1 [.ready [false] (fun _ _ => false)], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone false true (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [true] (fun _ => 0) (fun _ _ => false) found 1 [.ready [false] (fun _ _ => false)],
      pageWord := .making }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.ready [true] (fun _ _ => false), .ready [false] (fun _ _ => false)],
      pageWord := .making }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) text_s) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [(true, 0)] [.ready [false] (fun _ _ => false)],
      pageWord := .making }
    (.goesOn (t := .one) (left := [(true, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [] [.ready [false] (fun _ _ => false)], text := false,
      pageWord := .making }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [true] [true] [.ready [false] (fun _ _ => false)], text := false, pageWord := .making }
    (.written (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [true] [] [.ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [true] [true] [.ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making }
    (.opened (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [true] [] [.ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making, textWord := .opened }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.ready [false] (fun _ _ => false)], text := false, textMay := true, pageWord := .making,
      textWord := .opened }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], text := false, textMay := true,
      pageWord := .making, textWord := .opened }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], text := false, textMay := true,
      pageWord := .opened, textWord := .opened }
    (.saysSooner rfl (t := .one) (p := false) rfl rfl (by simp)) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], two := .asks false [.make true [false]],
      text := false, textMay := true, pageWord := .opened, textWord := .opened }
    (.faults (t := .two) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], two := .asks false [], text := false,
      textMay := true, pageWord := .opened, textWord := .opened }
    (.isThere (t := .two) rfl rfl (by simp [Said, S.state, world])) (by same)
  exact ⟨_, _, h, rfl, .returns (t := Thread.two) (f := false) rfl rfl, by simp [set], rfl⟩

/-- Whoever finds that somebody makes a page waits until it's there. A child of `fork` has the word, but nobody who makes the page:
its thread waits for good, whatever anybody does. -/
theorem without_ends : ∃ s, R (some .ends) s ∧ ∀ s', Run (world (some .ends)) prog s s' → s'.at_ .child = .waits false [false] 0 [] := by
  have h := opened (some .ends)
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], born := true, pageWord := .making, childWord := .making }
    (.fork (t := .two) (c := true) (g := none) (words := fun p => if p then .empty else .making) rfl rfl ⟨rfl, rfl⟩
      rfl (by simp)) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], child := .asks false [.make true [false]], born := true,
      pageWord := .making, childWord := .making }
    (.faults (t := .child) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], child := .waits false [false] 0 [], born := true,
      pageWord := .making, childWord := .making }
    (.isMade (t := .child) rfl rfl (by simp [Said, S.state, world])) (by same)
  exact ⟨_, h, fun s' r => (stays_there r rfl rfl (by simp [S.state])).1⟩

/-- With all rules, though the file has other bytes for a while, and what was worked out of these stays in a table: the page is right. -/
theorem with_all : ∃ s, R none s ∧ s.prog = some false := by
  have h := opened none
  have h := h.to
    { one := .asks false [.make true [false]] }
    (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone true false (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 0) 1 [], pageWord := .making, file := true, version := 1 }
    (.changes (d := ()) (v := 1) (x := true) (by decide)) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => true) found 1 [], pageWord := .making, file := true,
      version := 1, table := set (fun _ => true) 0 false }
    (.makes (t := .one) (bytes := fun _ _ => true) (refs := found) (right := fun _ => false) rfl rfl
      (fun _ _ e => absurd e (by simp [S.state])) (fun _ e => absurd e (by simp [S.state]))) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 0) (fun _ _ => true) found 1 [], pageWord := .making, version := 2,
      table := set (fun _ => true) 0 false }
    (.changes (d := ()) (v := 2) (x := false) (by decide)) (by same)
  have h := h.to
    { one := .makes false [false] (fun _ => 2) 0 [], pageWord := .making, version := 2,
      table := set (fun _ => true) 0 false }
    (.again (t := .one) (.inl rfl) rfl) (by same)
  have h := h.to
    { one := .made false [false] (fun _ => 2) (fun _ _ => false) found 0 [], pageWord := .making, version := 2,
      table := set (set (fun _ => true) 0 false) 2 true }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .compared false [false] (fun _ => 2) (fun _ _ => false) found 0 [], pageWord := .making, version := 2,
      table := set (set (fun _ => true) 0 false) 2 true }
    (.compares (t := .one) rfl rfl (fun _ _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.make false [true], .ready [false] (fun _ _ => false)], pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (fun _ => true) 0 false) 2 true }
    (.enters (t := .one) (known := fun _ => set (set (fun _ => false) 0 true) 2 true) rfl rfl (fun _ _ => rfl)
      (learns (p := false) (by simp)) page_s) (by same)
  have h := h.to
    { one := .makes false [true] (fun _ => 2) 1 [.ready [false] (fun _ _ => false)], pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (fun _ => true) 0 false) 2 true }
    (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
      (alone false true (by simp)) (by simp [S.state, world])) (by same)
  have h := h.to
    { one := .made false [true] (fun _ => 2) (fun _ _ => false) found 1 [.ready [false] (fun _ _ => false)],
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.makes (t := .one) (bytes := fun _ _ => false) (refs := found) (right := fun _ => true) rfl rfl
      (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)) (by same)
  have h := h.to
    { one := .asks false [.ready [true] (fun _ _ => false), .ready [false] (fun _ _ => false)],
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.checks (t := .one) rfl rfl (by simp [S.state, world]) (by simp [S.state, world, set]) text_s) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [(true, 0)] [.ready [false] (fun _ _ => false)],
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.goesOn (t := .one) (left := [(true, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [true] (fun _ _ => false) [] [.ready [false] (fun _ _ => false)], text := false,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [true] [true] [.ready [false] (fun _ _ => false)], text := false, pageWord := .making,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.written (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [true] [] [.ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [true] [true] [.ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.opened (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [true] [] [.ready [false] (fun _ _ => false)], text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [.ready [false] (fun _ _ => false)], text := false, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [] [], page := false, text := false, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.writes (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .opens false [false] [false] [], page := false, text := false, textMay := true, pageWord := .making,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.written (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .opens false [false] [] [], page := false, text := false, pageMay := true, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.opens (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .says false [false] [false] [], page := false, text := false, pageMay := true, textMay := true,
      pageWord := .making, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.opened (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
  have h := h.to
    { one := .says false [false] [] [], page := false, text := false, pageMay := true, textMay := true,
      pageWord := .opened, textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.says (t := .one) rfl rfl) (by same)
  have h := h.to
    { one := .asks false [], page := false, text := false, pageMay := true, textMay := true, pageWord := .opened,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.said (t := .one) rfl rfl) (by same)
  have h := h.to
    { page := false, text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened,
      version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.returns (t := .one) rfl rfl) (by same)
  have h := h.to
    { last := some false, page := false, text := false, pageMay := true, textMay := true, pageWord := .opened,
      textWord := .opened, version := 2, known := set (set (fun _ => false) 0 true) 2 true,
      table := set (set (set (fun _ => true) 0 false) 2 true) 2 true }
    (.load (t := .one) (p := false) (i := 0) (next := some) rfl rfl ⟨rfl, rfl⟩ rfl) (by same)
  exact ⟨_, h, rfl⟩

/-- All that the theorems ask for at the start can be so at once: it is in this very world, with all rules. -/
example : Start (world none) start where
  rules := rfl
  fits := ⟨by decide, fun p => by cases p <;> decide, fun _ _ _ => rfl, fun p p' h x => by cases p <;> simp_all [World.texts, world, found]⟩
  at_ _ := rfl
  has _ _ := rfl
  may _ _ := rfl
  word _ _ := rfl
  known _ _ _ := rfl
  table _ _ _ := rfl

end Controls

section
variable {w : World T P Pack Page F B size} {prog : Program T P Pack Page B G size} {s s' : State T P Pack Page F B G size}

/-- A byte that's right stays so: whoever still writes there writes that byte. -/
theorem Good.keeps (g : Good w s) (st : Step w prog s who s') (h : s.mem p i = w.right p i) : s'.mem p i = w.right p i := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r => exact absurd r (rules _)
  | @writes t f b bytes p' i' left rest a l =>
    have fn := g.fine t
    simp only [a, Fine] at fn
    show set s.mem p' _ p i = _
    rcases set_cases s.mem p' (set (s.mem p') i' (bytes p' i')) p with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
    · rcases set_cases (s.mem p) i' (bytes p i') i with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
      · rw [fn.1 p (fn.2.1 (p, i) (by simp))]
      · exact h
    · exact h
  | _ => exact h

/-- **What somebody can read never changes again,** in no process. -/
theorem never_changes (g : Good w s) (r : Run w prog s s') (h : s.may q p = true) (i : Fin size) : s'.mem p i = s.mem p i := by
  suffices s'.mem p i = w.right p i from this.trans (g.whole q p h i).symm
  induction r with
  | refl => exact g.whole q p h i
  | step r st ih => exact (g.run r).keeps st ih

end

/-! ## What's worked out once and kept -/

namespace Known

/-- What one table has (`State.table` says for which version of the file): the hash words of a pack's expressions, or of its names, by their
number, and a bit beside each that says that it's there. -/
structure Words (E W : Type) where
  word : E → W
  there : E → Bool

variable {E W : Type} [DecidableEq E]

/-- `right`: the word that an expression has. Whoever writes one has worked it out, of the expression's row and of its parts' words. The bit is set
after the word (`Release`), and whoever finds it set sees the word (`Acquire`). -/
inductive Step (right : E → W) (s : Words E W) : Words E W → Prop where
  | puts {e} : Step right s { s with word := set s.word e (right e) }
  | says {e} : s.word e = right e → Step right s { s with there := set s.there e true }

def Good (right : E → W) (s : Words E W) : Prop := ∀ e, s.there e = true → s.word e = right e

omit [DecidableEq E] in
/-- Nothing is there at the start, whatever the memory holds. -/
theorem Good.start {right : E → W} {s : Words E W} (h : ∀ e, s.there e = false) : Good right s := fun e t => by simp [h e] at t

/-- **Whoever finds the bit has the right word,** whoever writes there at the same time. (Whoever doesn't works it out.) -/
theorem Good.step {right : E → W} {s s' : Words E W} (g : Good right s) (st : Step right s s') : Good right s' := by
  intro x h
  cases st with
  | @puts e =>
    rcases set_cases s.word e (right e) x with ⟨rfl, q⟩ | ⟨_, q⟩ <;> simp only [q]
    exact g x h
  | @says e w =>
    rcases set_cases s.there e true x with ⟨rfl, q⟩ | ⟨_, q⟩
    · exact w
    · simp only [q] at h; exact g x h

end Known

/-! ## Where the objects lie -/

namespace Layout

/-- A stretch of the range: things of one kind, one after the other. The `i`-th of `n` begins `at_ i` bytes after the stretch does and is
`len i` long, and the stretch is `long`. -/
structure Stretch where
  n : Nat
  at_ : Nat → Nat
  len : Nat → Nat
  long : Nat
  next : ∀ i, i + 1 < n → at_ i + len i ≤ at_ (i + 1)
  last : ∀ i, i < n → at_ i + len i ≤ long

theorem Stretch.before (s : Stretch) (ij : i < j) (jn : j < s.n) : s.at_ i + s.len i ≤ s.at_ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := s.next j jn
    rcases Nat.lt_or_ge i j with l | l
    · have := ih l (by omega); omega
    · have : i = j := by omega
      subst this; exact s.next i jn

/-- `each` bytes for each: names, levels, expressions (with the literal and the number that one is), the digits of a number that needs
more room, the cells of lists. -/
def fixed (each n : Nat) (len : Nat → Nat) (h : ∀ i, len i ≤ each) : Stretch where
  n := n
  at_ i := each * i
  len := len
  long := each * n
  next i _ := by have := h i; show each * i + _ ≤ each * (i + 1); rw [Nat.mul_succ]; omega
  last i hi := by
    have := h i; have := Nat.mul_le_mul_left each (show i + 1 ≤ n from hi); rw [Nat.mul_succ] at this; omega

/-- `words` of `plan.rs`: whole words of `x` bytes. -/
def words (x : Nat) : Nat := x / 8 * 8

/-- The strings: 48 bytes for each, and their texts, which lie one after the other in the pack: `begins i` is where the `i`-th one begins there,
and `begins n` where the last one ends (`Cuts::new` has seen to it that each begins at or after the one before). A string takes a header of 32
bytes, its text and a NUL. -/
def strings (n : Nat) (begins : Nat → Nat) (h : ∀ i, begins i ≤ begins (i + 1)) : Stretch where
  n := n
  at_ i := 48 * i + words (begins i)
  len i := 32 + (begins (i + 1) - begins i) + 1
  long := 48 * n + words (begins n) + 8
  next i _ := by have := h i; simp only [words]; omega
  last i hi := by
    have := h i
    have up : ∀ j, i + 1 ≤ j → begins (i + 1) ≤ begins j := fun j hj => by
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.lt_or_ge i j with l | l
        · exact Nat.le_trans (ih l) (h j)
        · have : i = j := by omega
          subst this; exact Nat.le_refl _
    have := up n hi
    simp only [words]; omega

/-- With 32 bytes for a string instead of 48 two of them would overlap. -/
example : ¬ 32 * 0 + words 0 + (32 + 8 + 1) ≤ 32 * 1 + words 8 := by decide

/-- `next_multiple_of(LARGEST_PAGE)`: no page has things of two stretches, however large a processor's pages are. -/
def rounded (x : Nat) : Nat := (x + 65535) / 65536 * 65536
theorem le_rounded (x : Nat) : x ≤ rounded x := by simp only [rounded]; omega

/-- Where the `k`-th stretch begins: each after the one before it. -/
def start : List Stretch → Nat → Nat
  | s :: l, k + 1 => rounded s.long + start l k
  | _, _ => 0

/-- A thing of the range: its stretch, and its number there. -/
abbrev Thing (l : List Stretch) := { r : Nat × Nat // ∃ s, l[r.1]? = some s ∧ r.2 < s.n }

def Thing.stretch {l : List Stretch} (r : Thing l) : Option Stretch := l[r.1.1]?
/-- Where it lies, and how long it is. -/
def Thing.place {l : List Stretch} (r : Thing l) : Nat := start l r.1.1 + (r.stretch.elim 0 fun s => s.at_ r.1.2)
def Thing.long {l : List Stretch} (r : Thing l) : Nat := r.stretch.elim 0 fun s => s.len r.1.2

theorem after : ∀ {l : List Stretch} {k k' : Nat} {s : Stretch}, l[k]? = some s → k < k' → k' < l.length → start l k + s.long ≤ start l k'
  | s' :: l, 0, k' + 1, s, h, _, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    have := le_rounded s'.long; simp only [start]; omega
  | s' :: l, k + 1, k' + 1, s, h, kk, hk' => by
    simp only [List.getElem?_cons_succ] at h
    have := after h (Nat.lt_of_succ_lt_succ kk) (Nat.lt_of_succ_lt_succ hk')
    simp only [start]; omega

/-- **No two things of the range have a byte in common.** -/
theorem apart {l : List Stretch} (r r' : Thing l) (ne : r ≠ r') : r.place + r.long ≤ r'.place ∨ r'.place + r'.long ≤ r.place := by
  obtain ⟨⟨k, i⟩, s, hk, hi⟩ := r
  obtain ⟨⟨k', i'⟩, s', hk', hi'⟩ := r'
  simp only at hk hk' hi hi'
  simp only [Thing.place, Thing.long, Thing.stretch, hk, hk', Option.elim]
  rcases Nat.lt_trichotomy k k' with lt | rfl | lt
  · have := after hk lt (List.getElem?_eq_some_iff.mp hk').1; have := s.last i hi; left; omega
  · rw [hk] at hk'; cases hk'
    have ne : i ≠ i' := fun e => ne (by subst e; rfl)
    rcases Nat.lt_or_ge i i' with lt | ge
    · have := s.before lt hi'; left; omega
    · have := s.before (show i' < i by omega) hi; right; omega
  · have := after hk' lt (List.getElem?_eq_some_iff.mp hk).1; have := s'.last i' hi'; right; omega

/-! ### The pages that are made together -/

/-- `Region::together` with the pages around `p`: `k` of them, from the multiple of `k` on that's at `p` or before it, as far as they're in the
stretch
from page `a` up to `b`. (One page alone: `k = 1`. How many it is may be another number each time: a page whose word says that somebody makes it,
and that nobody opens, is made by whoever waits for it. The code leaves out those at both ends that can be read by then.) -/
def block (a b k p : Nat) : Nat × Nat := (max (p / k * k) a, min (p / k * k + k) b)

theorem block_has (h : 0 < k) (ha : a ≤ p) (hb : p < b) : (block a b k p).1 ≤ p ∧ p < (block a b k p).2 := by
  have := Nat.div_mul_le_self p k; have := Nat.lt_div_mul_add h (a := p)
  simp only [block]; omega
/-- No page of another stretch is in it, and there are `k` at most. -/
theorem block_in : a ≤ (block a b k p).1 ∧ (block a b k p).2 ≤ b ∧ (block a b k p).2 ≤ (block a b k p).1 + k := by
  simp only [block]; omega
/-- **Each page is in one alone:** whoever comes for another page of it makes the same ones. -/
theorem block_one (l : (block a b k p).1 ≤ q) (u : q < (block a b k p).2) : block a b k q = block a b k p := by
  have e : q / k = p / k := by
    simp only [block] at l u
    refine Nat.div_eq_of_lt_le (by omega) ?_
    rw [Nat.succ_mul]; omega
  simp only [block, e]

/-- **`Region::finish` comes to every page of a stretch:** its threads take the numbers from `a / k` up to `b / k` rounded up, each once, and with the
number `r` the pages from `r * k` to `(r + 1) * k`, as far as they're in the stretch. -/
theorem finish_has_all (h : 0 < k) (ha : a ≤ p) (hb : p < b) :
    ∃ r, a / k ≤ r ∧ r < (b + k - 1) / k ∧ max (r * k) a ≤ p ∧ p < min ((r + 1) * k) b := by
  have l := Nat.div_mul_le_self p k; have u := Nat.lt_div_mul_add h (a := p)
  refine ⟨p / k, Nat.div_le_div_right ha, ?_, by omega, ?_⟩
  · refine (Nat.lt_div_iff_mul_lt h).mpr ?_
    omega
  · rw [Nat.succ_mul]; omega

/-- What's on the byte `x` of the range when the things `rows` have been written into zeros, one after the other, as far as they're on the page
that's made (`Out::put`, `Out::bytes`). -/
def written {l : List Stretch} (bytes : Thing l → Nat → B) (zero : B) (rows : List (Thing l)) (x : Nat) : B :=
  rows.foldl (fun b r => if r.place ≤ x ∧ x < r.place + r.long then bytes r (x - r.place) else b) zero

theorem written_there {l : List Stretch} {bytes : Thing l → Nat → B} {r : Thing l} (k : Nat) (hk : k < r.long) :
    ∀ {rows : List (Thing l)} {zero : B}, (r ∈ rows ∨ zero = bytes r k) → written bytes zero rows (r.place + k) = bytes r k
  | [], _, h => h.resolve_left (by simp)
  | r' :: rows, zero, h => by
    show written bytes _ rows _ = _
    refine written_there k hk ?_
    by_cases e : r' = r
    · subst e; right; simp [hk]
    · have := apart r' r e
      have no : ¬ (r'.place ≤ r.place + k ∧ r.place + k < r'.place + r'.long) := by omega
      rcases h with h | h
      · exact .inl ((List.mem_cons.mp h).resolve_left fun h => e h.symm)
      · right; show (if _ then _ else zero) = _; rw [ite_eq_right no]; exact h

/-- What a page is made of, on its own: of any list that has all things that reach into it, in any order, with any others. -/
def page {l : List Stretch} (bytes : Thing l → Nat → B) (zero : B) (each : Nat) (rows : Nat → List (Thing l)) (p : Nat) (i : Fin each) : B :=
  written bytes zero (rows p) (p * each + i)

/-- **Every object is whole, over however many pages it goes:** its byte `k` is on the page that has that address, whoever made that page and
when, and whatever else is on it. -/
theorem object_is_whole {l : List Stretch} (bytes : Thing l → Nat → B) (zero : B) (each : Nat) (h : 0 < each)
    (rows : Nat → List (Thing l)) (all : ∀ p r, (∃ x, r.place ≤ x ∧ x < r.place + r.long ∧ x / each = p) → r ∈ rows p) (r : Thing l)
    (k : Nat) (hk : k < r.long) :
    page bytes zero each rows ((r.place + k) / each) ⟨(r.place + k) % each, Nat.mod_lt _ h⟩ = bytes r k := by
  show written _ _ _ (_ * each + (r.place + k) % each) = _
  rw [Nat.mul_comm, Nat.div_add_mod]
  exact written_there k hk (.inl (all _ r ⟨r.place + k, by omega, by omega, rfl⟩))

end Layout

/-! ## What a program does with the objects -/

namespace Objects

/-- A value: a number, or an object's address. -/
inductive V (A : Type) where
  | num (n : Nat)
  | at_ (a : A)

structure Cell (A : Type) where
  count : Int
  /-- The kind of object; a constructor's is its number and one more (`Expr.bvar` is number 0, and 0 is what a cell has: `cell`). -/
  kind : Nat
  fields : List (V A)
  /-- What else is in it: numbers, a text's characters. -/
  nums : List Nat

def V.map (f : A → B) : V A → V B
  | .num n => .num n
  | .at_ a => .at_ (f a)

def Cell.map (f : A → B) (c : Cell A) : Cell B := ⟨c.count, c.kind, c.fields.map (V.map f), c.nums⟩

/-- What of a value or an object says nothing of where anything lies. -/
inductive View where
  | num (n : Nat)
  | object (kind fields : Nat) (nums : List Nat)

/-- What a reference that's given up does with an object's count. -/
inductive Drop where
  | leaves
  | stores (count : Int)
  | frees
deriving DecidableEq

/-- What the runtime does with a count; `none`: it stores nothing. -/
structure Counts where
  /-- `lean_inc_n`. -/
  inc : Int → Nat → Option Int
  /-- `lean_dec`. -/
  dec : Int → Drop
  /-- `lean_mark_persistent`, of each object that it comes to. If it stores, it goes on to what that one has. -/
  persistent : Int → Option Int
  /-- `lean_mark_mt`, likewise. -/
  shared : Int → Option Int
  /-- **An object with the count 0 is only read.** -/
  zero : (∀ n, inc 0 n = none) ∧ dec 0 = .leaves ∧ persistent 0 = none ∧ shared 0 = none

/-! ### The runtime's own arithmetic (`lean.h`'s, on 32 bits) -/

/-- `rc as u32`. -/
def u32 (rc : Int) : Int := rc % 2 ^ 32
/-- What an `i32` holds of `x`. -/
def i32 (x : Int) : Int := (x + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

/-- `LEAN_RC_STICKY`, `LEAN_RC_STICKY_DROP`, `LEAN_RC_STUCK_ST`, `LEAN_RC_INC_MAX`. -/
def STICKY : Int := -2 ^ 31 + 0x10000000
def STICKY_DROP : Int := -2 ^ 31 + 0x20000000
def STUCK_ST : Int := -2 ^ 31 + 0x10000
def INC_MAX : Nat := 0x10000

/-- `lean_is_unstuck_mt`. -/
def unstuck (rc : Int) : Bool := u32 rc > u32 STICKY
/-- `is_unshared`. -/
def unshared (rc : Int) : Bool := rc > 0 || rc ≤ STUCK_ST

/-- The counts as `lean_inc_ref_n`, `lean_inc_ref_huge_n`, `lean_dec_ref`, `lean_dec_ref_cold`, `mark_kept`, `freeze_count` and
`lean_mark_mt` have them. (An object that other threads have, too, is counted by one atomic step, which isn't told from others here.) -/
def counts : Counts where
  inc rc n :=
    if n > INC_MAX then
      if rc > 0 then some (if n > 2 ^ 31 - 1 - rc then STUCK_ST else rc + n)
      else if unstuck rc then some (i32 (rc - n)) else none
    else if rc > 0 then some (i32 (rc + n))
    else if unstuck rc then some (i32 (rc - n)) else none
  dec rc :=
    if rc > 1 then .stores (rc - 1)
    else if rc ≠ 0 then
      if rc = 1 then .frees else if u32 rc ≤ u32 STICKY_DROP then .leaves else if rc = -1 then .frees else .stores (rc + 1)
    else .leaves
  persistent rc := if unshared rc then some 0 else if rc < 0 ∧ unstuck rc then some STICKY else none
  shared rc := if unshared rc then some (if rc < 0 ∨ -rc ≤ STICKY_DROP then STICKY else -rc) else none
  zero := by
    refine ⟨fun n => ?_, by decide, by decide, by decide⟩
    have a : unstuck 0 = false := by decide
    simp [a]

/-- Without the question whether a count is 0 there's a store: a decrement that asks only for the last reference. -/
example : (if (0 : Int) = 1 then Drop.frees else .stores (0 - 1)) ≠ .leaves := by simp

inductive Job where
  | drop | persistent | shared

/-- What's in an object that's written in place: `new` says for each field which one of those that were there it is, or out of which register
it comes. -/
def Cell.written (o : Cell A) (regs : Nat → V A) (new : View → Nat × List (Nat ⊕ Nat) × List Nat) : Cell A :=
  let (kind, fields, nums) := new (.object o.kind o.fields.length o.nums)
  { o with kind, nums, fields := fields.map fun
    | .inl i => o.fields[i]?.getD (.num 0)
    | .inr r => regs r }

/-- What a program does next. It has registers, and goes on in a state of its own that says nothing of where anything lies. -/
inductive Ins (D C : Type) where
  | move (dst src : Nat) (next : C)
  /-- A field is loaded. -/
  | field (dst src i : Nat) (next : C)
  /-- All of a value or an object is looked at that's no address. -/
  | look (src : Nat) (next : View → C)
  /-- An object's count is: `lean_is_exclusive`, and whoever else asks for it. -/
  | count (src : Nat) (next : Int → C)
  /-- A new object, with the count 1; or -1 (a task), or 0 (one in a function's frame, a constant that's computed once). -/
  | make (dst kind : Nat) (count : Int) (srcs : List Nat) (nums : List Nat) (next : C)
  /-- Other threads had the object too, and only this one has it now: it's counted as its own again (`Obj::make_mut`). -/
  | own (obj : Nat) (next : C)
  /-- An object is written in place: any kind, any fields out of registers and any numbers go into it, from what it has. (A field, a
  scalar, a text's end; an array that gets an element more or loses one; a constructor's cell that's used again.) -/
  | write (obj : Nat) (next : C) (new : View → Nat × List (Nat ⊕ Nat) × List Nat)
  /-- What's in a cell (`IO.Ref`, a thunk, a task) is exchanged for what's in a register. Its count doesn't matter. -/
  | swap (obj src : Nat) (next : C)
  | inc (src n : Nat) (next : C)
  /-- `lean_dec`, `lean_mark_persistent`, `lean_mark_mt`. -/
  | begins (job : Job) (src : Nat) (next : C)
  /-- Whether two values are one object (`ptrEq`). -/
  | same (a b : Nat) (next : Bool → C)
  | imports (d : D) (dst : Nat) (next : C)

structure Thread (A C : Type) where
  code : C
  regs : Nat → V A
  /-- What the runtime has still to do before the program goes on (`del`'s list, `mark_kept`'s). -/
  todo : List (Job × V A)

def Thread.map (f : A → B) (t : Thread A C) : Thread B C := ⟨t.code, fun r => (t.regs r).map f, t.todo.map fun (j, v) => (j, v.map f)⟩

/-- `A`: the objects. (One that's freed, and one that's made later where it lay, are two.) -/
structure World (T A C : Type) where
  heap : A → Option (Cell A)
  thr : T → Thread A C

/-- What imports make: whose an object is, the object, and what the program gets. -/
structure Imports (D A : Type) where
  of : A → Option D
  obj : A → Cell A
  root : D → V A

/-- The kind of the cells. -/
def cell : Nat := 0

variable {T D A A₀ C : Type} [DecidableEq T] [DecidableEq D] [DecidableEq A] [DecidableEq A₀]

/-- What the runtime does with an object that's the next on its list: what it makes of the object, if it stores anything, and what comes on the
list for it. -/
def Counts.does (k : Counts) (j : Job) (c : Cell A) : Option (Option (Cell A)) × List (Job × V A) :=
  let to (n : Int) : Option (Cell A) := some { c with count := n }
  match j with
  | .drop => match k.dec c.count with
    | .leaves => (none, [])
    | .stores n => (some (to n), [])
    | .frees => (some none, c.fields.map (j, ·))
  | .persistent => match k.persistent c.count with
    | none => (none, [])
    | some n => (some (to n), c.fields.map (j, ·))
  | .shared => match k.shared c.count with
    | none => (none, [])
    | some n => (some (to n), c.fields.map (j, ·))

/-- One step of the thread `t`, and which object it stores into. `either`: of one object that's never counted the program may be told that
it's two (`Ins.same`). -/
inductive Step (k : Counts) (im : Imports D A) (either : Bool) (prog : T → C → Ins D C → Prop) (t : T) (w : World T A C) :
    Option A → World T A C → Prop where
  | move : (w.thr t).todo = [] → prog t (w.thr t).code (.move d s c) →
      Step k im either prog t w none { w with thr := set w.thr t ⟨c, set (w.thr t).regs d ((w.thr t).regs s), []⟩ }
  | field {d s i : Nat} {c : C} {a : A} {o : Cell A} {v : V A} : (w.thr t).todo = [] → prog t (w.thr t).code (.field d s i c) → (w.thr
      t).regs s = .at_ a → w.heap a = some o →
      o.fields[i]? = some v →
      Step k im either prog t w none { w with thr := set w.thr t ⟨c, set (w.thr t).regs d v, []⟩ }
  | lookNum : (w.thr t).todo = [] → prog t (w.thr t).code (.look s c) → (w.thr t).regs s = .num n →
      Step k im either prog t w none { w with thr := set w.thr t ⟨c (.num n), (w.thr t).regs, []⟩ }
  | look : (w.thr t).todo = [] → prog t (w.thr t).code (.look s c) → (w.thr t).regs s = .at_ a → w.heap a = some o →
      Step k im either prog t w none { w with thr := set w.thr t ⟨c (.object o.kind o.fields.length o.nums), (w.thr t).regs, []⟩ }
  | count : (w.thr t).todo = [] → prog t (w.thr t).code (.count s c) → (w.thr t).regs s = .at_ a → w.heap a = some o →
      Step k im either prog t w none { w with thr := set w.thr t ⟨c o.count, (w.thr t).regs, []⟩ }
  | make {d kind : Nat} {n : Int} {srcs nums : List Nat} {c : C} {a : A} : (w.thr t).todo = [] →
      prog t (w.thr t).code (.make d kind n srcs nums c) → w.heap a = none → im.of a = none →
      Step k im either prog t w (some a)
        ⟨set w.heap a (some ⟨n, kind, srcs.map (w.thr t).regs, nums⟩), set w.thr t ⟨c, set (w.thr t).regs d (.at_ a), []⟩⟩
  | own : (w.thr t).todo = [] → prog t (w.thr t).code (.own x c) → (w.thr t).regs x = .at_ a → w.heap a = some o → o.count = -1 →
      Step k im either prog t w (some a) ⟨set w.heap a (some { o with count := 1 }), set w.thr t ⟨c, (w.thr t).regs, []⟩⟩
  /-- Only what nobody else has is written in place: its count is 1, or -1. (The code asks for it, or the compiler has proved it:
  spec 048.) -/
  | write {x : Nat} {c : C} {new : View → Nat × List (Nat ⊕ Nat) × List Nat} {a : A} {o : Cell A} :
      (w.thr t).todo = [] → prog t (w.thr t).code (.write x c new) → (w.thr t).regs x = .at_ a → w.heap a = some o →
      o.count = 1 ∨ o.count = -1 →
      Step k im either prog t w (some a) ⟨set w.heap a (some (o.written (w.thr t).regs new)), set w.thr t ⟨c, (w.thr t).regs, []⟩⟩
  | swap {x s : Nat} {c : C} {a : A} {o : Cell A} {v : V A} : (w.thr t).todo = [] → prog t (w.thr t).code (.swap x s c) → (w.thr
      t).regs x = .at_ a → w.heap a = some o → o.kind = cell →
      o.fields = [v] →
      Step k im either prog t w (some a)
        ⟨set w.heap a (some { o with fields := [(w.thr t).regs s] }), set w.thr t ⟨c, set (w.thr t).regs s v, []⟩⟩
  | incNum : (w.thr t).todo = [] → prog t (w.thr t).code (.inc s n c) → (w.thr t).regs s = .num m →
      Step k im either prog t w none { w with thr := set w.thr t ⟨c, (w.thr t).regs, []⟩ }
  | incLeaves : (w.thr t).todo = [] → prog t (w.thr t).code (.inc s n c) → (w.thr t).regs s = .at_ a → w.heap a = some o →
      k.inc o.count n = none →
      Step k im either prog t w none { w with thr := set w.thr t ⟨c, (w.thr t).regs, []⟩ }
  | inc : (w.thr t).todo = [] → prog t (w.thr t).code (.inc s n c) → (w.thr t).regs s = .at_ a → w.heap a = some o →
      k.inc o.count n = some m →
      Step k im either prog t w (some a) ⟨set w.heap a (some { o with count := m }), set w.thr t ⟨c, (w.thr t).regs, []⟩⟩
  | begins : (w.thr t).todo = [] → prog t (w.thr t).code (.begins j s c) →
      Step k im either prog t w none { w with thr := set w.thr t ⟨c, (w.thr t).regs, [(j, (w.thr t).regs s)]⟩ }
  | doesNum : (w.thr t).todo = (j, .num n) :: rest →
      Step k im either prog t w none { w with thr := set w.thr t ⟨(w.thr t).code, (w.thr t).regs, rest⟩ }
  | leaves : (w.thr t).todo = (j, .at_ a) :: rest → w.heap a = some o → (k.does j o).1 = none →
      Step k im either prog t w none { w with thr := set w.thr t ⟨(w.thr t).code, (w.thr t).regs, (k.does j o).2 ++ rest⟩ }
  | does {j : Job} {a : A} {rest : List (Job × V A)} {o : Cell A} {o' : Option (Cell A)} : (w.thr t).todo = (j, .at_
      a) :: rest → w.heap a = some o → (k.does j o).1 = some o' →
      Step k im either prog t w (some a) ⟨set w.heap a o', set w.thr t ⟨(w.thr t).code, (w.thr t).regs, (k.does j o).2 ++ rest⟩⟩
  | sameNum {x y n : Nat} {c : Bool → C} {b : Bool} : (w.thr t).todo = [] → prog t (w.thr t).code (.same x y c) → (w.thr t).regs x = .num n ∨ (w.thr
      t).regs y = .num n →
      (b = true ↔ (w.thr t).regs x = (w.thr t).regs y) →
      Step k im either prog t w none { w with thr := set w.thr t ⟨c b, (w.thr t).regs, []⟩ }
  | same {x y : Nat} {c : Bool → C} {b : Bool} {a a' : A} {o : Cell A} : (w.thr t).todo = [] → prog t (w.thr t).code (.same x y c) → (w.thr
      t).regs x = .at_ a → (w.thr t).regs y = .at_ a' →
      w.heap a = some o → (b = true → a = a') → (b = false → a = a' → either = true ∧ o.count = 0) →
      Step k im either prog t w none { w with thr := set w.thr t ⟨c b, (w.thr t).regs, []⟩ }
  | imports {d : D} {x : Nat} {c : C} : (w.thr t).todo = [] → prog t (w.thr t).code (.imports d x c) →
      Step k im either prog t w none
        ⟨fun a => if im.of a = some d then some (im.obj a) else w.heap a, set w.thr t ⟨c, set (w.thr t).regs x (im.root d), []⟩⟩

inductive Run (k : Counts) (im : Imports D A) (either : Bool) (prog : T → C → Ins D C → Prop) : World T A C → World T A C → Prop where
  | refl {w} : Run k im either prog w w
  | step {w w' w'' t a} : Run k im either prog w w' → Step k im either prog t w' a w'' → Run k im either prog w w''

/-- What an import makes with its constants' terms in the range (`im`), beside what one makes that leaves nothing (`im₀`): the same objects, `f` says
which is which. Two of `im` may be one of `im₀`: a name in a constant's type, and the constant's own. -/
structure Fits (f : A → A₀) (im : Imports D A) (im₀ : Imports D A₀) : Prop where
  of : ∀ a, im₀.of (f a) = im.of a
  obj : ∀ a, im.of a ≠ none → im₀.obj (f a) = (im.obj a).map f
  root : ∀ d, im₀.root d = (im.root d).map f
  /-- Only of what was imported can two be one. -/
  alone : ∀ a a', f a = f a' → a = a' ∨ im.of a ≠ none
  /-- What's imported isn't counted, and is no cell. -/
  zero : ∀ a, im.of a ≠ none → (im.obj a).count = 0 ∧ (im.obj a).kind ≠ cell

/-- The same but for which object is which. -/
structure Same (f : A → A₀) (im : Imports D A) (w : World T A C) (w₀ : World T A₀ C) : Prop where
  heap : ∀ a, w₀.heap (f a) = (w.heap a).map (Cell.map f)
  thr : ∀ t, w₀.thr t = (w.thr t).map f
  /-- What was imported is there as it was made. -/
  stays : ∀ a, im.of a ≠ none → w.heap a = none ∨ w.heap a = some (im.obj a)

section
variable {k : Counts} {im : Imports D A} {im₀ : Imports D A₀} {f : A → A₀} {prog : T → C → Ins D C → Prop} {w w' : World T A C} {w₀ : World T A₀ C}

omit [DecidableEq A] [DecidableEq A₀] in
theorem does_map (k : Counts) (j : Job) (o : Cell A) (f : A → A₀) :
    k.does j (o.map f) = ((k.does j o).1.map (Option.map (Cell.map f)), (k.does j o).2.map fun x => (x.1, x.2.map f)) := by
  cases j <;> simp only [Counts.does, Cell.map] <;> split <;> simp_all [Function.comp_def, Cell.map]

omit [DecidableEq A] [DecidableEq A₀] in
theorem written_map (o : Cell A) (regs : Nat → V A) (new : View → Nat × List (Nat ⊕ Nat) × List Nat) (f : A → A₀) :
    (o.map f).written (fun r => (regs r).map f) new = (o.written regs new).map f := by
  simp only [Cell.written, Cell.map, List.length_map, List.map_map, Cell.mk.injEq, true_and, and_true]
  refine List.map_congr_left fun x _ => ?_
  cases x with
  | inr r => rfl
  | inl i => simp only [Function.comp_apply, List.getElem?_map]; cases o.fields[i]? <;> rfl

omit [DecidableEq T] [DecidableEq D] [DecidableEq A] in
/-- What an import made, and nobody stored into: its count is 0, and it's no cell. -/
theorem imported (z : ∀ a, im.of a ≠ none → (im.obj a).count = 0 ∧ (im.obj a).kind ≠ cell)
    (stays : ∀ a, im.of a ≠ none → w.heap a = none ∨ w.heap a = some (im.obj a)) {a : A} {o : Cell A} (h : w.heap a = some o)
    (i : im.of a ≠ none) : o.count = 0 ∧ o.kind ≠ cell := by
  rcases stays a i with e | e <;> rw [h] at e <;> cases e
  exact z a i

/-- **Whatever a program does, nothing stores into an imported object**: not its own writes, nor a reference taken or given up, nor a mark; and
none frees one. -/
theorem stores_elsewhere (z : ∀ a, im.of a ≠ none → (im.obj a).count = 0 ∧ (im.obj a).kind ≠ cell)
    (stays : ∀ a, im.of a ≠ none → w.heap a = none ∨ w.heap a = some (im.obj a)) {either : Bool} {t : T} {a : A}
    (st : Step k im either prog t w (some a) w') : im.of a = none := by
  refine Classical.byContradiction fun i => ?_
  have old {o} (h : w.heap a = some o) := imported z stays h i
  obtain ⟨z1, z2, z3, z4⟩ := k.zero
  cases st with
  | make _ _ _ n => exact i n
  | own _ _ _ h c | write _ _ _ h c => simp [(old h).1] at c
  | swap _ _ _ h c => exact (old h).2 c
  | inc _ _ _ h c => simp [(old h).1, z1] at c
  | @does j _ _ _ _ _ h c => cases j <;> simp [Counts.does, (old h).1, z2, z3, z4] at c

omit [DecidableEq D] [DecidableEq A] [DecidableEq A₀] in
theorem Same.thread (s : Same f im w w₀) (t : T) (x : Thread A C) {x₀ : Thread A₀ C} (e : x₀ = x.map f) :
    Same f im { w with thr := set w.thr t x } { w₀ with thr := set w₀.thr t x₀ } where
  heap := s.heap
  stays := s.stays
  thr t' := by
    rcases set_cases w.thr t x t' with ⟨rfl, h⟩ | ⟨ne, h⟩ <;> simp only [h]
    · simp [e]
    · simp only [set_other _ _ ne]; exact s.thr t'

omit [DecidableEq D] in
theorem Same.store (fit : Fits f im im₀) (s : Same f im w w₀) {a : A} (n : im.of a = none) (o : Option (Cell A)) {o₀ : Option (Cell A₀)}
    (eo : o₀ = o.map (Cell.map f)) (t : T) (x : Thread A C) {x₀ : Thread A₀ C} (e : x₀ = x.map f) :
    Same f im ⟨set w.heap a o, set w.thr t x⟩ ⟨set w₀.heap (f a) o₀, set w₀.thr t x₀⟩ where
  heap b := by
    rcases set_cases w.heap a o b with ⟨rfl, h⟩ | ⟨ne, h⟩ <;> simp only [h]
    · simp [eo]
    · have : f b ≠ f a := fun e => (fit.alone b a e).elim ne fun i => i (by rw [← fit.of b, e, fit.of a, n])
      simp only [set_other _ _ this]; exact s.heap b
  stays b i := by
    have : b ≠ a := fun e => i (e ▸ n)
    simp only [set_other _ _ this]; exact s.stays b i
  thr := (s.thread t x e).thr

omit [DecidableEq A] [DecidableEq A₀] in
theorem map_set (f : A → A₀) (r : Nat → V A) (d : Nat) (v : V A) :
    (fun x => (set r d v x).map f) = set (fun x => (r x).map f) d (v.map f) := by
  funext x; rcases set_cases r d v x with ⟨rfl, h⟩ | ⟨ne, h⟩ <;> rw [h]
  · simp
  · rw [set_other _ _ ne]

/-- Each step of a program where the terms lie in the range is one of an import that leaves nothing, too, if there `ptrEq` may say of one imported
object that it's two. -/
theorem simulates (fit : Fits f im im₀) (s : Same f im w w₀) {t : T} {a : Option A} (st : Step k im false prog t w a w') :
    ∃ a₀ w₀', Step k im₀ true prog t w₀ a₀ w₀' ∧ Same f im w' w₀' := by
  have todo : (w₀.thr t).todo = (w.thr t).todo.map fun x => (x.1, x.2.map f) := by rw [s.thr]; rfl
  have code : (w₀.thr t).code = (w.thr t).code := by rw [s.thr]; rfl
  have regs : (w₀.thr t).regs = fun r => ((w.thr t).regs r).map f := by rw [s.thr]; rfl
  have none {l} (h : (w.thr t).todo = l) : (w₀.thr t).todo = l.map fun x => (x.1, x.2.map f) := h ▸ todo
  have at_ {r a} (h : (w.thr t).regs r = .at_ a) : (w₀.thr t).regs r = .at_ (f a) := by rw [regs]; simp only [h]; rfl
  have num {r n} (h : (w.thr t).regs r = .num n) : (w₀.thr t).regs r = .num n := by rw [regs]; simp only [h]; rfl
  have heap {a o} (h : w.heap a = some o) : w₀.heap (f a) = some (o.map f) := by rw [s.heap, h]; rfl
  cases st with
  | move e p => exact ⟨_, _, .move (none e) (code ▸ p), s.thread t _ (by simp [Thread.map, map_set, regs])⟩
  | @field d x i c a o v e p r h l =>
    exact ⟨_, _, .field (none e) (code ▸ p) (at_ r) (heap h) (v := v.map f) (by simp [Cell.map, l]),
      s.thread t _ (by simp [Thread.map, map_set, regs])⟩
  | lookNum e p r => exact ⟨_, _, .lookNum (none e) (code ▸ p) (num r), s.thread t _ (by simp [Thread.map, regs])⟩
  | look e p r h => exact ⟨_, _, .look (none e) (code ▸ p) (at_ r) (heap h), s.thread t _ (by simp [Thread.map, regs, Cell.map])⟩
  | count e p r h => exact ⟨_, _, .count (none e) (code ▸ p) (at_ r) (heap h), s.thread t _ (by simp [Thread.map, regs, Cell.map])⟩
  | @make d kind _ srcs nums c a e p n i =>
    refine ⟨_, _, .make (a := f a) (none e) (code ▸ p) (by rw [s.heap, n]; rfl) (by rw [fit.of, i]), s.store fit i _ ?_ t _ ?_⟩
    · simp [Cell.map, regs, Function.comp_def]
    · simp only [Thread.map, map_set, regs]; rfl
  | own e p r h c =>
    have st' := stores_elsewhere fit.zero s.stays (Step.own (k := k) (either := false) e p r h c)
    exact ⟨_, _, .own (none e) (code ▸ p) (at_ r) (heap h) c, s.store fit st' _ (by simp [Cell.map]) t _ (by simp [Thread.map, regs])⟩
  | write e p r h c =>
    have st' := stores_elsewhere fit.zero s.stays (Step.write (k := k) (either := false) e p r h c)
    exact ⟨_, _, .write (none e) (code ▸ p) (at_ r) (heap h) c, s.store fit st' _ (by rw [regs, written_map]; rfl) t _ (by simp [Thread.map, regs])⟩
  | @swap x y _ a o v e p r h c l =>
    have st' := stores_elsewhere fit.zero s.stays (Step.swap (k := k) (either := false) e p r h c l)
    refine ⟨_, _, .swap (none e) (code ▸ p) (at_ r) (heap h) c (v := v.map f) (by simp [Cell.map, l]), s.store fit st' _ ?_ t _ ?_⟩
    · simp [Cell.map, regs]
    · simp [Thread.map, map_set, regs]
  | incNum e p r => exact ⟨_, _, .incNum (none e) (code ▸ p) (num r), s.thread t _ (by simp [Thread.map, regs])⟩
  | incLeaves e p r h c => exact ⟨_, _, .incLeaves (none e) (code ▸ p) (at_ r) (heap h) c, s.thread t _ (by simp [Thread.map, regs])⟩
  | inc e p r h c =>
    have st' := stores_elsewhere fit.zero s.stays (Step.inc (k := k) (either := false) e p r h c)
    exact ⟨_, _, .inc (none e) (code ▸ p) (at_ r) (heap h) c, s.store fit st' _ (by simp [Cell.map]) t _ (by simp [Thread.map, regs])⟩
  | begins e p => exact ⟨_, _, .begins (none e) (code ▸ p), s.thread t _ (by simp [Thread.map, regs])⟩
  | doesNum e => exact ⟨_, _, .doesNum (none e), s.thread t _ (by simp [Thread.map, regs, code])⟩
  | leaves e h c =>
    refine ⟨_, _, .leaves (none e) (heap h) (by rw [does_map, c]; rfl), s.thread t _ ?_⟩
    simp [Thread.map, regs, code, does_map]
  | does e h c =>
    have st' := stores_elsewhere fit.zero s.stays (Step.does (k := k) (im := im) (either := false) (prog := prog) e h c)
    refine ⟨_, _, .does (none e) (heap h) (by rw [does_map, c]; rfl), s.store fit st' _ rfl t _ ?_⟩
    simp [Thread.map, regs, code, does_map]
  | @sameNum x y n c b e p r h =>
    refine ⟨_, _, .sameNum (b := b) (none e) (code ▸ p) (r.imp num num) ?_, s.thread t _ (by simp [Thread.map, regs])⟩
    rw [h, regs]
    rcases r with r | r <;> simp only [r]
    · cases (w.thr t).regs y <;> simp [V.map]
    · cases (w.thr t).regs x <;> simp [V.map]
  | @same x y c b a a' o e p r r' h ht hf =>
    refine ⟨_, _, .same (b := b) (none e) (code ▸ p) (at_ r) (at_ r') (heap h) (fun hb => ht hb ▸ rfl) (fun hb ha => ⟨rfl, ?_⟩),
      s.thread t _ (by simp [Thread.map, regs])⟩
    rcases fit.alone a a' ha with rfl | i
    · exact absurd (hf hb rfl).1 (by simp)
    · exact (imported fit.zero s.stays h i).1
  | @imports d x c e p =>
    refine ⟨_, _, .imports (none e) (code ▸ p), { heap := fun a => ?_, thr := ?_, stays := fun a i => ?_ }⟩
    · simp only [fit.of]; split
      · rename_i h; simp [fit.obj a (by simp [h])]
      · exact s.heap a
    · exact (s.thread t _ (by simp [Thread.map, map_set, regs, fit.root])).thr
    · dsimp only; split
      · exact .inr rfl
      · exact s.stays a i

/-- **Whatever a program does where the terms lie in the range, it can do with an import as well that leaves nothing**: every thread has the same code
before it, the same numbers, the same objects behind its registers. The one thing that's asked for: there `ptrEq` may say of one object that was
imported, and so isn't counted, that it's two. -/
theorem same_as_today (fit : Fits f im im₀) (s : Same f im w w₀) (r : Run k im false prog w w') :
    ∃ w₀', Run k im₀ true prog w₀ w₀' ∧ Same f im w' w₀' := by
  induction r with
  | refl => exact ⟨_, .refl, s⟩
  | step _ st ih => obtain ⟨_, r, s⟩ := ih; obtain ⟨_, _, st, s⟩ := simulates fit s st; exact ⟨_, .step r st, s⟩

end

end Objects

namespace Objects

/-! ### One maker for both (`slean_term::objects`)

A row of a pack is a name, a level, an expression, a text, a number, a cell of a list of levels or a constant. One function says for each kind of row
which object it is, and it's generic in what a field is: so what it makes with the fields of one kind is what it makes with those of the other. That's
`same`, and it's all that's needed for `Fits`. -/

theorem V.map_map (f : A → B) (g : B → C) (v : V A) : (v.map f).map g = v.map (g ∘ f) := by cases v <;> rfl
theorem Cell.map_map (f : A → B) (g : B → C) (c : Cell A) : (c.map f).map g = c.map (g ∘ f) := by
  simp only [Cell.map, List.map_map, Cell.mk.injEq, true_and, and_true]
  exact List.map_congr_left fun v _ => V.map_map f g v

section
variable {R X B D : Type}

/-- Today's import: an object for each row `r`, made of the rows that `made r` names. `B`: every other address. -/
def today (pack : R → D) (made : R → Cell R) (root : D → V R) : Imports D (R ⊕ B) where
  of := Sum.elim (fun r => some (pack r)) fun _ => none
  obj := Sum.elim (fun r => (made r).map .inl) fun _ => ⟨0, 0, [], []⟩
  root d := (root d).map .inl

/-- This one: it makes the things `X`, `x` of the row `row x`. (A row is two things: one that the import makes, and one on a page.) -/
def late (pack : R → D) (row : X → R) (made : X → Cell X) (root : D → V X) : Imports D (X ⊕ B) where
  of := Sum.elim (fun x => some (pack (row x))) fun _ => none
  obj := Sum.elim (fun x => (made x).map .inl) fun _ => ⟨0, 0, [], []⟩
  root d := (root d).map .inl

/-- **What one maker makes of the same rows is the same objects.** -/
theorem one_maker {pack : R → D} {row : X → R} {made₀ : R → Cell R} {made : X → Cell X} {root₀ : D → V R} {root : D → V X}
    (same : ∀ x, (made x).map row = made₀ (row x)) (roots : ∀ d, (root d).map row = root₀ d)
    (zero : ∀ x, (made x).count = 0 ∧ (made x).kind ≠ cell) :
    Fits (Sum.map row (id : B → B)) (late pack row made root) (today pack made₀ root₀) where
  of a := by cases a <;> rfl
  obj a h := by
    cases a with
    | inr b => exact absurd rfl h
    | inl x =>
      show (made₀ (row x)).map Sum.inl = ((made x).map Sum.inl).map (Sum.map row id)
      rw [← same x, Cell.map_map, Cell.map_map]; rfl
  root d := by
    show (root₀ d).map Sum.inl = ((root d).map Sum.inl).map (Sum.map row id)
    rw [← roots d, V.map_map, V.map_map]; rfl
  alone a a' e := by
    cases a with
    | inl x => exact .inr nofun
    | inr b =>
      cases a' with
      | inl x => cases e
      | inr b' => cases e; exact .inl rfl
  zero a h := by
    cases a with
    | inr b => exact absurd rfl h
    | inl x => exact zero x

/-- All that `Fits` asks for can be so at once, two things for one row among them: a pack with a name (row 0) and a constant of that name (row 1),
and the name's second object, on a page (2). -/
example : ∃ (made : Fin 3 → Cell (Fin 3)) (made₀ : Fin 2 → Cell (Fin 2)) (row : Fin 3 → Fin 2),
    Fits (Sum.map row (id : Unit → Unit)) (late (fun _ => ()) row made fun _ => .at_ 1) (today (fun _ => ()) made₀ fun _ => .at_ 1) ∧
      row 0 = row 2 := by
  refine ⟨fun | 1 => ⟨0, 5, [.at_ 2, .num 1], [7]⟩ | _ => ⟨0, 2, [.num 1, .num 3], [9]⟩,
    fun | 1 => ⟨0, 5, [.at_ 0, .num 1], [7]⟩ | _ => ⟨0, 2, [.num 1, .num 3], [9]⟩, fun | 1 => 1 | _ => 0, one_maker ?_ (fun _ => rfl) ?_, rfl⟩
  · intro x; match x with | 0 => rfl | 1 => rfl | 2 => rfl
  · intro x; match x with | 0 => exact ⟨rfl, by decide⟩ | 1 => exact ⟨rfl, by decide⟩ | 2 => exact ⟨rfl, by decide⟩

/-- And `Same` at the start, where nothing is anywhere yet. -/
example {T C : Type} (f : A → A₀) (im : Imports D A) (c : C) :
    Same f im (⟨fun _ => none, fun _ => ⟨c, fun _ => .num 0, []⟩⟩ : World T A C) ⟨fun _ => none, fun _ => ⟨c, fun _ => .num 0, []⟩⟩ :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => .inl rfl⟩

end

end Objects

end PagesMadeWhenRead

#print axioms PagesMadeWhenRead.Start.good
#print axioms PagesMadeWhenRead.Good.run
#print axioms PagesMadeWhenRead.same_as_made_at_once
#print axioms PagesMadeWhenRead.never_changes
#print axioms PagesMadeWhenRead.goes_on
#print axioms PagesMadeWhenRead.comes_through
#print axioms PagesMadeWhenRead.back
#print axioms PagesMadeWhenRead.stays
#print axioms PagesMadeWhenRead.Controls.at_once
#print axioms PagesMadeWhenRead.Controls.with_all
#print axioms PagesMadeWhenRead.Controls.without_version
#print axioms PagesMadeWhenRead.Controls.without_after
#print axioms PagesMadeWhenRead.Controls.without_before
#print axioms PagesMadeWhenRead.Controls.without_compared
#print axioms PagesMadeWhenRead.Controls.without_one
#print axioms PagesMadeWhenRead.Controls.without_table
#print axioms PagesMadeWhenRead.Controls.without_whole
#print axioms PagesMadeWhenRead.Controls.without_word
#print axioms PagesMadeWhenRead.Controls.without_texts
#print axioms PagesMadeWhenRead.Controls.without_places
#print axioms PagesMadeWhenRead.Controls.without_same
#print axioms PagesMadeWhenRead.Controls.without_closed
#print axioms PagesMadeWhenRead.Controls.without_ends
#print axioms PagesMadeWhenRead.Known.Good.start
#print axioms PagesMadeWhenRead.Known.Good.step
#print axioms PagesMadeWhenRead.Layout.apart
#print axioms PagesMadeWhenRead.Layout.block_one
#print axioms PagesMadeWhenRead.Layout.finish_has_all
#print axioms PagesMadeWhenRead.Layout.object_is_whole
#print axioms PagesMadeWhenRead.Objects.counts
#print axioms PagesMadeWhenRead.Objects.stores_elsewhere
#print axioms PagesMadeWhenRead.Objects.same_as_today
#print axioms PagesMadeWhenRead.Objects.one_maker
