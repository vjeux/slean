/-!
# Pages of a pack's objects that are made when they're first read (spec 017 FR83)

An import makes everything as before, but its constants' terms: their types, their values, the right sides of recursors' rules, or some of these, whichever it likes (a constant that somebody asks for by its name has all of them but a theorem's proof and an opaque constant's value, `slean-pages/src/left.rs`). Each of those that it leaves points into
a range of addresses where nothing is yet: a library's, or a module's own, for each of thousands of modules. Whoever reads
there first gets that page made, of the pack's rows. In a process with native code, which reads objects without telling anybody (spec 017 FR72), what the modules' extensions have lies there, too: constructors, arrays and
numbers, which the pack has as values. This file proves that no program can tell, in two halves that meet at one sentence: *the range
is memory whose bytes are what they have to be from the opening of the pack on, and never change.*

**The pages** (`Step`, `Run`). Any number of threads and processes, in any order of their steps. A page is any bytes at all here.
* `same_as_made_at_once`: whatever can be seen of a run can be seen as well where every page was there from the start (`AtOnce`).
* `Good.whole`, `Good.texts`: a page that anybody may read is whole and right; and the texts and numbers that it points
  to can be read, too, so that the system finds them where it reads by itself, and nobody ever asks for them. `never_changes`: it holds that for good.
* `goes_on`, `comes_through`, `back`, `stays`: a thread that was stopped at a page always has a next step, whatever the others do and wherever they
  stopped; it's back after so many steps of its own at most; then it can read that page, for good. (Or the process ends: where the file, or the system's memory, doesn't
  give what it needs.)
* `a_reader_is_answered`, `only_a_writer_is_refused`: whoever reads on a page on which he can have an address (`Given`) is never refused, though nobody says to the handler whether it was a read, and
  though it answers for pages of objects alone. `a_writer_is_refused`: whoever
  stores there, or runs what's there as code, is, the second time at the latest.
* `Controls`: without any one of the eight rules (`Rule`) there's a run that goes wrong: for each the run is here.

**Where the objects lie** (`Layout`).
* `apart`: no two of a region's have a byte in common. `numbers_lie_there`: nor do any two of the numbers in its mirror. `objects_apart`: nor any two of the process, of whichever
  regions. `texts_alone`: no page has texts and anything else.
* `one_pack`: whichever processes have a region at an address, it's one region, of one pack: what one of them writes there the other one would have written, too.
* `region_at_right`: each address that somebody has leads to its own region and its own page, and one that nobody was given to none, whatever regions there are.
* `object_is_whole`: each object is whole, over however many pages it goes, whoever made which of them and when.
* `block_one`, `finish_has_all`: which pages are made together, and that all of them come to be made where nobody may be left waiting for one.

**What a program does with them** (`Objects`). Any program that loads, stores, counts, marks, frees, compares and imports.
* `counts`: what the runtime does with a count, on 32 bits: nothing, if it's 0.
* `stores_elsewhere`: no step stores into an imported object, or frees one.
* `one_maker`: two imports that make each row's object by one function make the same objects, but for which is which.
* `same_as_today`: whatever a program does where these terms lie in the range, it can do with an import as well that makes everything at once. One
  thing is asked for: there `ptrEq` may say of one imported object that it's two. (A name in a constant's type and the constant's own name are two in
  the range's import, and so are a type and the same term in an extension's entry, or a term that was made with one constant and is left for later in another one.)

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

**What's worked out once and kept** (`Known`): whoever finds the bit beside a hash word finds the right word there. A region has three such tables: of its
names, its levels and its expressions.

## What a step is

One instruction of the processor's, or one call of the system. What's written to a page's second place is a step for each byte, in any order; `mprotect` one for each page, in any
order, so somebody else can read one page of a range while another one is still closed (`written`, `opens`). (On Windows the call that opens pages puts a view of the same section there, `MapViewOfFile3`, one for each run of pages
that are closed still, and "page" means 64 KiB everywhere here: the least that it opens.)

| here | in the code |
|---|---|
| `Step.opensPack` | the front is compared with the file's identity, the pack's range is taken from the process's one memory and entered; only then does anybody get an address there |
| `Step.faults`, `asks` | SIGSEGV, SIGBUS on macOS, an access violation on Windows: the handler, on that thread, for the page, one of objects |
| `isThere`, `begins`, `isMade`, `looks`, `sees`, `givesUp` | the page's word: taken, looked at so many times, and made all the same |
| `begins` with others (`World.wider`) | the pages around it, where more than half of a block can be read with it, or near the limit of mappings |
| `makes` | the page's bytes, and where the texts and the numbers lie that it points to (`TextsOf`), in memory of the thread's own |
| `fails` | a piece isn't what the front says, or the system gives no memory: the process ends and names the file |
| `asks` with their pages | these are made and opened, and then the page itself (`goesOn`) |
| `writes`, `written`, `opens`, `opened`, `says` | the bytes at the second place of the same memory, which is there to be written alone; `mprotect`; the word |
| `returns`, `State.told` | the handler notes on which page the thread can read now, and the thread does what it was about to do once more |
| `refused`, `strays` | it's stopped at that very page; it's stopped where no region is, or no objects are: the process ends as at any other address |
| `Step.fork` | the child has the open pages, a copy of the words and of the tables, and the same memory below; and its thread is a copy, what it was told last with it |

## What it takes for granted, and who sees to that

* **The system.** `mprotect` opens a page for all threads of the process, and what was written before it is seen by whoever reads there after
  (`mprotect` and a page fault take the same lock in the kernel; the kernel's own page tables rest on that. Windows' documentation says as much of a view: it's there for all threads once the call is back). The memory below the range is in files in memory (a `memfd`; `shm_open` on macOS; a section on Windows), each mapped twice: in the range, and
  at a place where it's written and that nobody else knows of. Each is closed once it's mapped: so nobody can shorten it, punch a hole into it, or close it by a descriptor's number. It
  keeps what was written, also while the process has given up the pages at the second place (`Mapped::rests`: what's written to a file's mapping is the file's). A page that can't be read raises SIGSEGV at
  every load and store, but for the
  system's own (`Step.system`), which finds a "bad address": so the texts come first. A child of `fork` has the memory as it was at one moment, for
  all
  other threads' writes wait meanwhile: so where a table's bit is in its copy, the word is, too.
* **What's read of a file is what the pack says, whatever becomes of the file.** Each piece is compared with the checksum that the front says of it as it's read, the front was
  compared with the file's identity when the file was opened, and both are kept: so nobody asks whether the file has changed, and it's so on every file system. Nor does anybody ask whether the file's descriptor
  is still its own, which a library can have closed by its number: where a piece isn't what the front says it's read once more of the file that has the path now, and compared as the first one was (`read_piece`). If that isn't
  it either the process ends (`fails`). A module's own file is read at once, all that its terms need, and isn't open from then on (`Pack::hold`): there may be
  thousands. That a piece is kept whole and never changes is `proofs/RoomForBytes.lean`; that each row is the one that was written, and where a text or a list of levels
  begins, `proofs/rows-of-a-file`.
* **Only the process that made the memory opens packs in it** (`Memory::is_own`, what `one_pack` goes by). One that comes out of it by a `fork`, and goes on, reads what's in the regions that both have,
  and has the terms of every other pack made at the import. That a process can tell which of the two it is is the system's word (`slean_os::fork::Mark`): a page that Linux wipes in each new process
  (`MADV_WIPEONFORK`), a function that macOS calls in it, tested by `a_mark_is_not_there_in_a_process_that_came_out_of_this_one`.
* **Whether somebody read or wrote follows from the page** (`region.rs`, `read`): one that can be read stays so for good. So a thread that's stopped at the page of which it was
  told that last hasn't read there, and isn't answered: whoever reads always is, whoever writes is refused the second time at the latest. No processor has to say it.
* **Our handler is still the first one that's called, and the signal isn't blocked** where an object of the range can be touched. It's so in
  slean's own programs, and in one that a user compiled which has slean's library as one of its own (`look_around`), unless whoever started it has the signal blocked or ignored there or has an exception port that's asked before a signal comes (`is_ours_in_place` asks all three), or something is in the process that may be in
  the way: the user's program, what that's linked with besides, or a library that somebody has put there (`beside_sleans`: on Linux and macOS all but slean's own library, what that needs, and the system's; on Windows the program and what it's linked with, by itself and through others, but for slean's libraries, what these need, and the system's). Of a user's
  program it's asked besides whether it can set a handler by a system call's number, or limit its own addresses, or say how large a thread's stack is (`AT_ANY_MOMENT`). Nobody asks any of it of a
  program that slean's code is linked into: it's all one file. There, and where somebody watches a user's program (`is_watched`), everything is made at once. Who asks the loader for a function by which
  handlers are set or signals blocked (`late.rs`, `HANDLERS`, the C library's older ones among them, each by its whole name), or by which one gets at such a function, or at a library that has one, without its name there
  (`dlsym`, `dlopen`), or doesn't say what he asks for, is in the way. A library that's loaded later and is, makes all pages
  be made before it's opened (`finish_has_all`), and everything at once from then on; so does a program that asks for the signal itself
  (`Std.Async.Signal`). After it's opened, and after its initializer, slean asks the system whether the handler is still its own; if not, it puts
  its own in front, which hands on what isn't in a range. What's left: a library that it needs, or one that's named without a directory, puts a
  handler there while it's being opened, and another thread touches a page in that moment; or one asks the kernel by a number long after it
  was opened. (Windows asks the handlers one after the other, and whoever comes first of them by his own wish is asked before slean from then on. Nobody can see that. So whoever can become one counts there by his names, `GetProcAddress` among
  them: not the system's own libraries, which have all of them and are no such one.) There's room on the stack for the handler's frame (of the 65,536 bytes
  of a thread's signal stack it took 28,336 at most, in a build without optimisation, where a piece was read for it; 7,808 with it, on ARM; `a_handler_has_room_for_it`), and it leaves `errno` as it was, and Windows' last error. (On Windows it runs on the
  thread's own stack: where that has less than 40,000 bytes left above what the system keeps for its own word about a stack's end, the thread has run over its stack, as it would have a moment later: `has_room_for_a_handler`. How much it keeps the thread is asked: in slean's own it's 64 KiB, and nothing in one that C code has started.)
* **The handler** takes no lock, allocates nothing by the program's allocator, and touches no address of any range. It
  has a place to work before anybody has an address (`Rooms`), never asks for a second one, and waits for one only so long. (Of the numbers that say what's still to be worked out it has room for so many at first, and asks the
  system for more of its own addresses where a term needs them, `Room::grows`. What was worked out by then is known, and it makes the page from its beginning. Where the system gives none the process ends, as for a page's own memory: `fails`.)
* **What's made for a page is a function** (`World.right`, and `World.texts` for its texts) of the pack's bytes and of what's there before the range is
  entered and never changes: where the range lies, and the addresses of numbers past 64 bits and of metadata, of which none points into the range.
  A pack refers to no other pack's rows. In place of a row
  that no object can be made of (a bound variable past Lean's limit), and of one that has such a row below it, lies a metavariable whose name's
  address is on a page that never opens: whoever really reads it ends the process, which says which file it is.
* **And it's the function by which the import makes its objects** (`Objects.Fits`, by `Objects.one_maker`): which constructor a row is, its fields in
  their order, its word and its byte are said by one Rust function for both, `slean_term::objects`, which can't look into a field. What's
  written twice is how that's put down in memory: a constructor (`Out::object` beside `Obj::of_ctor`), a text, a number from 2^63 on, which cell
  of a list comes next; and a value (`Making::put_value`), whose header and whose references in their order the row has. That the two agree there isn't proved: `every_kind_of_term_is_leans` compares both with the file that official Lean
  writes, on every kind of row and at its edges, and `what_extensions_have_is_leans_where_native_code_runs` what the extensions of Lean's own modules have. (One thing differs: a text's header says the size 1 on a page, as in a file, and 0 in the heap.
  Nobody reads that of a text, whose size is worked out from its length.)
* **Only what's reached from a constant's `type`, its `value` or a rule's `rhs` has an address in the range** (`Region::term`), and, in a process with native code, from an extension's array of entries, one entry or the name of
  a constant (`Region::reference`). Where the handler answers for texts nobody is given one's address by itself: a text, and a number that has an object of its own in the mirror, leave in no other way than on a page:
  that's `Given`.
* **Of a pack's values only these have a place in the range that are constructors' objects, arrays or numbers** (`Values::are_plain`). A pack that has any other one, a thunk or an array of bytes, has all of them made at the
  import: a cell would be written into, and an array of bytes be given to the system.
* **Nothing goes over all objects without a reason to read these.** The constant that has such a term is marked as never counted without a look at the
  term (`Obj::mark_persistent_over_late`), and whoever marks later what holds it stops there. Where the runtime comes to an address in the range as it marks or gives up what an object holds, it knows by the address alone
  that the count there is 0 (`is_late`), which `Counts.zero` says it leaves as it is: so it reads nothing. So it is with one more reference (`Obj::clone_unread`). A walk that comes to the term all the same makes its
  pages, and finds what the import would have made: that costs time and changes nothing.
* **A place in the range is an address of nobody else's**: all ranges are parts of one reservation, wherever the system gives it, each is taken once (`Memory::take`), and `is_late`
  goes by where that is. An address there that no region has is nobody's: whoever reads at it by mistake isn't answered.
* **A number from 2^63 to 2^64 is no scalar**, and hardly any name or literal has one. Its object lies in the mirror, the memory's second half, as far behind its name or its expression as
  the mirror is long, and takes no more room there than that one here (`Rows::make_numbers`).
* **A range is never given back**: `Environment.freeRegions` leaves a pack's alone.
* **Of the objects:** what else is done with one is a load. Nothing asks for the address of an object but `ptrEq`; an answer that hangs on the address
  itself (`ptrAddrUnsafe`) can be another in each run of today's import, too. No object of the range is a cell (`IO.Ref`, a thunk, a task), and
  no text there has the mark `STRING_MAY_BE_NO_TEXT`, the one thing that's stored into an object that others have, too (`string_is_text`).

## The code that it's about, as it was when it was last read against it (spec 003 FR35)

| here | in the code | as read |
|---|---|---|
| `Step.opensPack` | `engines/slean-pages/src/region.rs` `Region::open` | `fceb660f` |
| `Step.faults`, `fails` | `engines/slean-rt-core/src/stack_overflow.rs` `made_now` | `aaa7630f` |
| `Step.faults`, `refused`, `strays`, `returns`; `State.told` | `engines/slean-pages/src/region.rs` `read` | `c7663de9` |
| `isThere`, `begins`, `isMade`, `sees`, `goesOn`; `TextsOf` | `engines/slean-pages/src/region.rs` `Region::fill` | `51857a98` |
| `World.wider`, `Layout.block` | `engines/slean-pages/src/region.rs` `Region::together` | `67fc8059` |
| `Layout.block`: the parts, one of objects, one of texts (`texts_alone`), one in the mirror | `engines/slean-pages/src/region.rs` `Region::parts` | `8cd65d5e` |
| `Layout.Shared.opens`: only the process that made the memory | `engines/slean-pages/src/memory.rs` `Memory::is_own` | `e01fe2ff` |
| what's read of a module's own file | `engines/slean-pack/src/form/read.rs` `Form::hold` | `ec547b10` |
| the same pack, none of its pieces read | `engines/slean-pack/src/form/read.rs` `Form::again` | `1858844a` |
| `Said` | `engines/slean-pages/src/words.rs` `Words::is_open` | `4aebb942` |
| `looks`, `givesUp` | `engines/slean-pages/src/words.rs` `Words::wait` | `8f972fbf` |
| `says` | `engines/slean-pages/src/words.rs` `Words::open` | `1bb711d6` |
| `writes`, `opens` | `engines/slean-pages/src/region.rs` `Region::open_pages` | `859f3405` |
| `says` of each of them | `engines/slean-pages/src/region.rs` `opened` | `2d41fd90` |
| `Start.may`: nobody can read there at first | `engines/slean-pages/src/memory.rs` `Memory::new` | `769cbb34` |
| `Step.opensPack`: a range that nobody else has: `Layout.take` | `engines/slean-pages/src/memory.rs` `Memory::take` | `ab74c6d1` |
| the same: its tables, zeros | `engines/slean-pages/src/memory.rs` `Grows::take` | `daac7285` |
| the page that nobody can ever read: `Layout.Has.never` | `engines/slean-pages/src/memory.rs` `Memory::never` | `d782847d` |
| whose an address is: `Layout.regionAt` | `engines/slean-pages/src/memory.rs` `Memory::region_at` | `5fba5103` |
| the same: `Layout.has` | `engines/slean-pages/src/region.rs` `Region::has` | `07f66ac2` |
| `makes`: in memory of the thread's own | `engines/slean-pages/src/memory.rs` `Rooms::take` | `e9da0db6` |
| the same: a place for so many numbers | `engines/slean-pages/src/memory.rs` `Memory::rooms` | `a20547bd` |
| `writes` | `engines/slean-os/src/late/bytes.rs` `Bytes::write` | `053e212c` |
| the same | `engines/slean-os/src/late/bytes.rs` `Mapped::write` | `e2d5ed3d` |
| `opens` | `engines/slean-os/src/late/bytes.rs` `Bytes::let_read` | `4fab5355` |
| the same | `engines/slean-os/src/late/bytes.rs` `Mapped::let_read` | `e426fe65` |
| `Start.may`: both places are of one file, and nobody can read at the one | `engines/slean-os/src/late/bytes.rs` `mapped_twice` | `e738f851` |
| what of a range lies in which file | `engines/slean-os/src/late/bytes.rs` `in_pieces` | `9aaaf480` |
| no step: what was written stays | `engines/slean-os/src/late/bytes.rs` `Mapped::rests` | `20cfbedb` |
| `makes` | `engines/slean-pages/src/region.rs` `Region::make` | `4d69f23e` |
| `makes`: `World.right`, `Layout.page` | `engines/slean-pages/src/make.rs` `Making::make` | `b0ed0059` |
| the same, of one stretch | `engines/slean-pages/src/make.rs` `Making::make_of` | `e716654f` |
| the same: which rows lie there | `engines/slean-pages/src/make.rs` `Rows::rows_at` | `ec2f09da` |
| the mirror's numbers: `Layout.mirrored` | `engines/slean-pages/src/make.rs` `Rows::numbers` | `5b9e0bb6` |
| the same: their bytes | `engines/slean-pages/src/make.rs` `Rows::make_numbers` | `e70331cf` |
| `makes`: `World.texts`, each as its object is made | `engines/slean-pages/src/make.rs` `Needs::pages_of` | `3dffe22e` |
| the same: a text's, up to the NUL behind it | `engines/slean-pages/src/make.rs` `Needs::text` | `e88befc8` |
| the same: a number's in the mirror | `engines/slean-pages/src/make.rs` `Needs::number` | `fa394ede` |
| the same: where a text lies | `engines/slean-pages/src/plan.rs` `Plan::string` | `378d613b` |
| `makes`: what it leaves in the table | `engines/slean-pages/src/make.rs` `Making::word` | `9bee626e` |
| the same, of a level | `engines/slean-pages/src/make.rs` `Making::level_word` | `9abfac0a` |
| the same, of a list of levels | `engines/slean-pages/src/make.rs` `Making::levels_words` | `090588d4` |
| the same: a large number's lowest digits | `engines/slean-pack/src/terms.rs` `TermTables::lowest_digit` | `de4fda60` |
| `Known.Step`: `right` | `engines/slean-pages/src/make.rs` `Making::name_hash` | `a9af47f9` |
| the same, for whoever asks for a word without a page | `engines/slean-pages/src/region.rs` `Region::worked_out` | `a9ddac72` |
| the same: an expression's | `engines/slean-pages/src/region.rs` `Region::expr_hash` | `2899473c` |
| the same: a name's | `engines/slean-pages/src/region.rs` `Region::name_hash` | `5250f793` |
| `Known.Step.puts`, `Known.Step.says` | `engines/slean-pages/src/known.rs` `Known::put` | `93d4e94f` |
| the same, by whoever has made the row's object: its word is made by the same function (`slean_term::objects`), of the same parts' words | `engines/slean-pages/src/known.rs` `Known::is` | `7e61e1b2` |
| `Known.Good` | `engines/slean-pages/src/known.rs` `Known::get` | `10963628` |
| `World.right`: a row that no object can be made of | `engines/slean-pages/src/make.rs` `Making::put_expr` | `6c29e9d2` |
| `Objects.late`, `Objects.today`: `made` | `engines/slean-term/src/objects.rs` `name` | `7a4b428d` |
| `Objects.late`, `Objects.today`: `made` | `engines/slean-term/src/objects.rs` `level` | `d7faf805` |
| `Objects.late`, `Objects.today`: `made`; `Known.Step`: `right` | `engines/slean-term/src/objects.rs` `expr` | `d42ef357` |
| `Objects.late`: how a constructor is put down | `engines/slean-pages/src/make.rs` `Out::object` | `de4e4d1e` |
| `Objects.today`: how a constructor is put down | `engines/lean-obj/src/obj.rs` `Obj::of_ctor` | `989e5c12` |
| `Layout.fixed`, `Layout.up`, `Layout.start` | `engines/slean-pages/src/plan.rs` `Plan::of` | `8cbff213` |
| `Layout.strings` | `engines/slean-pages/src/plan.rs` `string_at` | `5d7abb0c` |
| `Layout.strings`: `h` | `engines/slean-pages/src/cuts.rs` `Cuts::new` | `5c4262d6` |
| the same, whatever is in the file: `begins_go_up` and `row_is_between` of `proofs/rows-of-a-file` | `engines/slean-pack/src/terms.rs` `TermTables::string_begins` | `c062f428` |
| the same of the lists of levels | `engines/slean-pack/src/terms.rs` `TermTables::level_list_begins` | `c9e516b3` |
| `Layout.values` | `engines/slean-pages/src/plan.rs` `Plan::value` | `1c627dba` |
| the same, whatever is in the file: `begins_go_up` and `row_is_between` of `proofs/rows-of-a-file` | `engines/slean-pack/src/raw.rs` `Values::begins` | `49041c2c` |
| which packs' values lie there | `engines/slean-pack/src/raw.rs` `Values::are_plain` | `230f937d` |
| `Layout.written`: `rows` | `engines/slean-pages/src/plan.rs` `Plan::strings_in` | `dcead3dc` |
| the same of the values | `engines/slean-pages/src/make.rs` `Rows::values_at` | `0c364b0e` |
| the same: the last one that begins at a place or before it | `engines/slean-pages/src/cuts.rs` `Cuts::holding` | `96a93a72` |
| the same | `engines/slean-pages/src/cuts.rs` `last_but` | `9d2e1917` |
| `Layout.written` | `engines/slean-pages/src/make.rs` `Out::put` | `c1438fb5` |
| `Layout.written` | `engines/slean-pages/src/make.rs` `Out::text` | `4f6ee536` |
| `Objects.late`, of a value | `engines/slean-pages/src/make.rs` `Making::put_value` | `025aef5e` |
| the same: its references that lie there | `engines/slean-pages/src/make.rs` `references_in` | `049e958c` |
| the same: whose addresses these are | `engines/slean-pages/src/make.rs` `Rows::reference` | `4cc30814` |
| what has an address: a `type`, a `value`, a `rhs` | `engines/slean-pages/src/region.rs` `Region::term` | `4dd5a0fe` |
| what has an address: what a value refers to, where native code runs | `engines/slean-pages/src/region.rs` `Region::reference` | `72361a81` |
| which row an address is, without a page: for a snapshot, which says what it refers to by the pack's rows | `engines/slean-pages/src/region.rs` `Region::row_at` | `1e33f192` |
| one region for each pack, whoever asks first: `Step.opensPack` once | `engines/slean-pages/src/opened.rs` `the_one_of` | `5061bd6b` |
| our handler is the first one: `Layout.finish_has_all` | `engines/slean-pages/src/region.rs` `Region::finish` | `b870a4f5` |
| our handler is the first one | `engines/slean-os/src/late.rs` `no_more` | `b82d3708` |
| our handler is the first one: which libraries | `engines/slean-os/src/late.rs` `has_one` | `bb3a6b8d` |
| the same: whoever is there from the start | `engines/slean-os/src/late.rs` `look_around` | `dcb5b85b` |
| the same, in a program that a user compiled | `engines/slean-os/src/late.rs` `look_around_in_a_users_program` | `402f9556` |
| the same: who that is | `engines/slean-os/src/objects.rs` `beside_sleans` | `cd7f153d` |
| the same, on Windows: what each is linked with | `engines/slean-os/src/objects.rs` `pe::says` | `55e5ec8c` |
| nobody hears of a read before our handler does | `engines/slean-os/src/fault.rs` `is_watched` | `ac3850cf` |
| our handler is the first one | `engines/slean-os/src/late.rs` `loaded` | `a10900b2` |
| our handler is the first one | `engines/slean-os/src/late.rs` `look` | `2adaa1bd` |
| our handler is the first one | `engines/slean-os/src/late.rs` `may_begin` | `fa22f60b` |
| `Objects.counts` `inc` | `engines/slean-rt-core/src/lean_inline.rs` `lean_inc_ref_n` | `b126958a` |
| `Objects.counts` `inc` | `engines/slean-rt-core/src/object.rs` `lean_inc_ref_huge_n` | `305338a2` |
| `Objects.counts` `inc` | `engines/slean-ir/src/jit/mod.rs` `emit_inc` | `cc7263fe` |
| `Objects.counts` `inc`, `dec`: nothing, if it's 0 | `engines/slean-ir/src/jit/mod.rs` `count_of` | `6291f1f9` |
| `Objects.counts` `dec` | `engines/slean-rt-core/src/lean_inline.rs` `lean_dec_ref` | `bf34eb21` |
| `Objects.counts` `dec`, `Counts.does` | `engines/slean-rt-core/src/object.rs` `lean_dec_ref_cold` | `18dc366b` |
| `Objects.counts` `dec`, `Counts.does` | `engines/slean-rt-core/src/object.rs` `dec_todo` | `c943ea10` |
| `Objects.counts` `dec` | `engines/slean-ir/src/jit/mod.rs` `emit_one_less` | `592b679d` |
| `Objects.counts` `dec` | `engines/slean-ir/src/jit/mod.rs` `emit_dec` | `6259c8f1` |
| `Objects.unstuck` | `engines/slean-rt-core/src/lean_inline.rs` `lean_is_unstuck_mt` | `3c201712` |
| `Objects.unshared` | `engines/slean-rt-core/src/object.rs` `is_unshared` | `fb817f99` |
| `Objects.counts` `persistent`, `Counts.does` | `engines/slean-rt-core/src/object.rs` `mark_kept` | `9ef91da1` |
| `Objects.counts` `persistent` | `engines/slean-rt-core/src/object.rs` `freeze_count` | `72001217` |
| `Objects.counts` `persistent` | `engines/slean-rt-core/src/object.rs` `lean_mark_persistent_node` | `9298977a` |
| `Objects.counts` `shared`, `Counts.does` | `engines/slean-rt-core/src/object.rs` `lean_mark_mt` | `cff0e8bd` |
| `Counts.does`: what comes on the list | `engines/slean-rt-core/src/object.rs` `push_children` | `ccf4e6ce` |
| `Counts.zero`: one more reference, of which nothing is read | `engines/lean-obj/src/obj.rs` `Obj::clone_unread` | `37d29114` |
| the same: that it's never freed | `engines/lean-obj/src/threads.rs` `Persistent::of` | `c5ed94eb` |
| `Step.own`, `Step.write` | `engines/lean-obj/src/obj.rs` `Obj::make_mut` | `f9d87f6c` |
| a constant's count is 0 from the start: no mark goes on to its terms | `engines/lean-obj/src/obj.rs` `Obj::mark_persistent_over_late` | `214a2f2b` |
-/

namespace PagesMadeWhenRead

/-- Lean's library has these two under these names from v4.36 on. -/
theorem ite_eq_left {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := if_neg h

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
  /-- A page can be read only when it has all of its bytes. -/
  | whole
  /-- A page's word says that it can be read only when it can. -/
  | word
  /-- The texts and the numbers that a page points to can be read before the page can. -/
  | texts
  /-- What's made is a function of the pack: nothing of who makes it, or when, goes in. -/
  | same
  /-- No page can be written. -/
  | closed
  /-- Whoever waits for another thread to make a page waits only so long. -/
  | ends
  /-- A thread is told that it can read a page now only where it can. -/
  | told
  /-- A thread that's stopped at the page of which it was told that last isn't answered. -/
  | once
deriving DecidableEq

/-- What stays as it is through a run. `Pack` is an opening of a pack: its range of addresses, and its rows, as the front of its file says them. -/
structure World (T P Pack Page B : Type) (size : Nat) where
  /-- The process that a thread belongs to. -/
  proc : T → P
  /-- One for all processes: `Layout.one_pack`. -/
  packOf : Page → Pack
  /-- What a page has to hold: what is made for it of the pack's rows. (A piece of the file that isn't what the front says ends the process, `Step.fails`.) -/
  right : Page → Fin size → B
  /-- Whether it's one of a region's pages of objects, on which a constant's term can lie. The others have texts, and the few numbers that need an object of their own: where one of these is, only a page
  of objects says. -/
  objects : Page → Bool
  /-- The pages of the texts, and of the numbers, that a page's objects point to. -/
  texts : Page → List Page
  /-- How often a thread looks whether somebody else has made a page, before it makes the page itself. -/
  looks : Nat
  /-- How many pages are made together at most, and how many pages of texts these refer to. -/
  large : Nat
  refs : Nat
  /-- The rule that the code breaks, if it breaks one. -/
  broken : Option Rule := none

/-- What holds of every pack, whatever is in its file. -/
structure World.Fits (w : World T P Pack Page B size) : Prop where
  one : 1 ≤ w.large
  few : ∀ p, (w.texts p).length ≤ w.refs
  /-- What a page points to is in the same pack. -/
  pack : ∀ p, ∀ p' ∈ w.texts p, w.packOf p' = w.packOf p
  /-- Texts and numbers point to nothing. -/
  last : ∀ p, ∀ p' ∈ w.texts p, w.texts p' = []

/-- A page's word: each process has its own. -/
inductive Word where
  | empty | making | opened
deriving DecidableEq

inductive Life where
  | unborn | runs
  /-- It stored into a page, or ran what's there as code: it ended as at any other address where it may not do that. -/
  | stored
  /-- A page couldn't be made: a piece of the file wasn't what the front says, or a row is damaged, or the system gave no memory.
  The process has said so, and ended. (Where it runs several sessions only the one that read there ends. What its thread does after that counts as another thread's
  here: this one stays in the handler for good, which is a run where it makes no more steps. And the other one hasn't been told of any page, `Start.told`.) -/
  | gaveUp
deriving DecidableEq

/-- What a thread still has to see to in the handler. -/
inductive Job (Page B : Type) (size : Nat) where
  /-- The pages `b` have to be there. `main`: the page that the thread was stopped at. Otherwise they're a text's or a number's, and refer to nothing. -/
  | make (main : Bool) (b : List Page)
  /-- The pages `b` are made, in memory of the thread's own. They have to go where others can read them. -/
  | ready (b : List Page) (bytes : Page → Fin size → B)

/-- Whether the pages are made, and which these are. -/
def Job.what : Job Page B size → Bool × List Page
  | .make _ b => (false, b)
  | .ready b _ => (true, b)

/-- Where a thread is. In the handler `f` is the page that it was stopped at. It makes pages in blocks: a page alone, or some that lie beside each other, where much of
them is read or the process has nearly as many mappings as it may (`b`). The jobs at `rest` come after that. -/
inductive At (Page B : Type) (size : Nat) where
  | program
  | asks (f : Page) (todo : List (Job Page B size))
  /-- It waits for somebody else to make `b`, and looks `k` times more at most. -/
  | waits (f : Page) (b : List Page) (k : Nat) (rest : List (Job Page B size))
  /-- It makes `b`, and finds which texts these pages point to. -/
  | makes (f : Page) (b : List Page) (rest : List (Job Page B size))
  /-- The bytes go to where everybody reads; those at `left` aren't there yet. -/
  | writes (f : Page) (b : List Page) (bytes : Page → Fin size → B) (left : List (Page × Fin size)) (rest : List (Job Page B size))
  /-- `mprotect`: the pages at `left` can't be read yet. -/
  | opens (f : Page) (b left : List Page) (rest : List (Job Page B size))
  /-- `b` can be read. The words of the pages at `left` don't say so yet. -/
  | says (f : Page) (b left : List Page) (rest : List (Job Page B size))

/-- What a thread sees to: which pages, and whether they're made. -/
def At.todo : At Page B size → List (Bool × List Page)
  | .program => []
  | .asks _ l => l.map Job.what
  | .waits _ b _ l | .makes _ b l => (false, b) :: l.map Job.what
  | .writes _ b _ _ l | .opens _ b _ l | .says _ b _ l => (true, b) :: l.map Job.what

/-- The jobs that come after what a thread does now. -/
def At.jobs : At Page B size → List (Job Page B size)
  | .program => []
  | .asks _ l | .waits _ _ _ l | .makes _ _ l | .writes _ _ _ _ l | .opens _ _ _ l | .says _ _ _ l => l

/-- The page that a thread was stopped at. -/
def At.for? : At Page B size → Option Page
  | .program => none
  | .asks f _ | .waits f _ _ _ | .makes f _ _ | .writes f _ _ _ _ | .opens f _ _ _ | .says f _ _ _ => some f

structure State (T P Pack Page B G : Type) (size : Nat) where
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
  at_ : T → At Page B size
  /-- The page of which a thread was told last that it can be read now. -/
  told : T → Option Page

/-- What a thread of the program does next. -/
inductive Op (P Pack Page B G : Type) (size : Nat) where
  /-- Anything that has nothing to do with the pages. -/
  | other (g : G)
  /-- It loads a byte of a page, and goes on with what it gets. (More than one byte: one after the other. So nothing is taken for
  granted of loads that take several at once.) -/
  | load (p : Page) (i : Fin size) (next : B → G)
  /-- It stores into a page, or runs what's there as code. -/
  | store (p : Page) (i : Fin size)
  /-- It gives the system the address of a text (`write`, `open`), and the system reads there: a byte, or "bad address". -/
  | system (p : Page) (i : Fin size) (next : Option B → G)
  | opens (d : Pack) (g : G)
  | fork (child : P) (g : G)

/-- The page whose memory it needs for that. -/
def Op.page : Op P Pack Page B G size → Option Page
  | .load p _ _ | .store p _ => some p
  | _ => none

/-- Whether that's more than a page is ever good for. -/
def Op.stores : Op P Pack Page B G size → Bool
  | .store _ _ => true
  | _ => false

/-- Any program at all: what a thread may do next, by all that the program has. -/
abbrev Program (T P Pack Page B G : Type) (size : Nat) := T → G → Op P Pack Page B G size → Prop

/-- Of what's to be seen to, one after the other: the pages that are made have their texts where `there` says so, or in what comes before. -/
def InOrder (w : World T P Pack Page B size) : (Page → Prop) → List (Bool × List Page) → Prop
  | _, [] => True
  | there, (made, b) :: l => (made = true → ∀ p ∈ b, ∀ p' ∈ w.texts p, there p') ∧ InOrder w (fun x => there x ∨ x ∈ b) l

section Machine
variable {T P Pack Page B G : Type} [DecidableEq T] [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] {size : Nat}

/-- Whether all pages of `b` can be read, by the words. -/
def Said (w : World T P Pack Page B size) (s : State T P Pack Page B G size) (t : T) (b : List Page) : Prop :=
  ∀ p ∈ b, s.word (w.proc t) p = .opened

/-- Whether the thread can have an address on the page `p`: on one of objects since the region is open, on any other one if it has found it on a page that it could read. -/
def Given (w : World T P Pack Page B size) (s : State T P Pack Page B G size) (t : T) (p : Page) : Prop :=
  s.has (w.proc t) (w.packOf p) = true ∧ (w.objects p = true ∨ ∃ p₀, s.may (w.proc t) p₀ = true ∧ p ∈ w.texts p₀)

/-- `b'` can be made in place of `b`: with other pages of the same pack around it, where many are made together. -/
def World.wider (w : World T P Pack Page B size) (main : Bool) (b b' : List Page) : Prop :=
  (∀ p ∈ b, p ∈ b') ∧ (∀ p' ∈ b', ∃ p ∈ b, w.packOf p' = w.packOf p) ∧ b'.length ≤ w.large ∧ (b'.flatMap w.texts).length ≤ w.refs ∧
    (main = false → ∀ p ∈ b', w.texts p = [])

/-- The jobs that make the texts of `b`: pages of its pack, which point to nothing. (Those that can be read already may be missing.) -/
structure TextsOf (w : World T P Pack Page B size) (may : Page → Bool) (b : List Page) (more : List (List Page)) : Prop where
  all : w.broken ≠ some .texts → ∀ p ∈ b, ∀ p' ∈ w.texts p, may p' = true ∨ ∃ b' ∈ more, p' ∈ b'
  packs : ∀ b' ∈ more, ∀ p' ∈ b', ∃ p ∈ b, w.packOf p' = w.packOf p
  few : more.length ≤ (b.flatMap w.texts).length
  large : ∀ b' ∈ more, b'.length ≤ w.large
  last : ∀ b' ∈ more, ∀ p ∈ b', w.texts p = []

/-- One step of the thread `t`. -/
inductive Step (w : World T P Pack Page B size) (prog : Program T P Pack Page B G size) (s : State T P Pack Page B G size) (t : T) :
    State T P Pack Page B G size → Prop where
  | other {g} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog (.other g) →
      Step w prog s t { s with prog := g }
  /-- The pack's range is reserved, and only now does the program get addresses there. -/
  | opensPack {d g} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog (.opens d g) →
      Step w prog s t { s with prog := g, has := set s.has (w.proc t) (set (s.has (w.proc t)) d true) }
  /-- The child has the packs, the open pages and the memory of the one that forked. Its words are a copy, too: whichever it got,
  none says that a page is open that isn't. And its thread is a copy of the one that forked. -/
  | fork {c g words told} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog (.fork c g) → s.life c = .unborn →
      (w.broken ≠ some .word → ∀ p, words p = .opened → s.may (w.proc t) p = true) →
      (∀ t', if w.proc t' = c then told t' = none ∨ told t' = s.told t else told t' = s.told t') →
      Step w prog s t { s with
        prog := g, life := set s.life c .runs, has := set s.has c (s.has (w.proc t))
        may := set s.may c (s.may (w.proc t)), word := set s.word c words, told := told }
  | load {p i next} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog (.load p i next) →
      s.may (w.proc t) p = true → Step w prog s t { s with prog := next (s.mem p i) }
  /-- The program has a text's address from a page that it could read (`p₀`). -/
  | system {p p₀ i next} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog (.system p i next) →
      p ∈ p₀ :: w.texts p₀ → s.may (w.proc t) p₀ = true →
      Step w prog s t { s with prog := next (if s.may (w.proc t) p = true then some (s.mem p i) else none) }
  /-- The page can't be read, or it stores there: the system calls the handler, which can't tell which of the two it is. It goes by the page of which the thread
  was told last. Only a page of objects is ever asked for. -/
  | faults {p op} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog op → op.page = some p →
      s.has (w.proc t) (w.packOf p) = true → w.objects p = true → s.may (w.proc t) p = false ∨ op.stores = true → s.told t ≠ some p ∨ w.broken = some .once →
      Step w prog s t { s with at_ := set s.at_ t (.asks p [.make true [p]]) }
  /-- It's this page: the handler doesn't answer, and the process ends as at any other address. -/
  | refused {p op} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog op → op.page = some p →
      s.has (w.proc t) (w.packOf p) = true → s.may (w.proc t) p = false ∨ op.stores = true → s.told t = some p → w.broken ≠ some .once →
      Step w prog s t { s with life := set s.life (w.proc t) .stored }
  /-- It stores where the handler answers nobody: no region of the process's has that address, or it's a page of texts or of numbers. -/
  | strays {p i} : s.at_ t = .program → s.life (w.proc t) = .runs → prog t s.prog (.store p i) →
      s.has (w.proc t) (w.packOf p) = false ∨ w.objects p = false →
      Step w prog s t { s with life := set s.life (w.proc t) .stored }
  | writesThere {p i x} : w.broken = some .closed → s.at_ t = .program → s.life (w.proc t) = .runs →
      prog t s.prog (.store p i) → s.may (w.proc t) p = true →
      Step w prog s t { s with mem := set s.mem p (set (s.mem p) i x) }
  /-- All is there. The thread is told so, and does what it was about to do once more. -/
  | returns {f} : s.at_ t = .asks f [] → s.life (w.proc t) = .runs →
      Step w prog s t { s with at_ := set s.at_ t .program, told := set s.told t (some f) }
  | returnsSooner {f todo} : w.broken = some .told → s.at_ t = .asks f todo → s.life (w.proc t) = .runs →
      Step w prog s t { s with at_ := set s.at_ t .program, told := set s.told t (some f) }
  | isThere {f m b rest} : s.at_ t = .asks f (.make m b :: rest) → s.life (w.proc t) = .runs → Said w s t b →
      Step w prog s t { s with at_ := set s.at_ t (.asks f rest) }
  /-- It says that it makes a page, where nobody has said that yet (of a text's it says nothing). -/
  | begins {f m b b' rest words} : s.at_ t = .asks f (.make m b :: rest) → s.life (w.proc t) = .runs → ¬ Said w s t b → w.wider m b b' →
      (∀ p, words p = .opened → s.word (w.proc t) p = .opened) →
      Step w prog s t { s with word := set s.word (w.proc t) words, at_ := set s.at_ t (.makes f b' rest) }
  /-- Somebody else makes one of them. -/
  | isMade {f b rest} : s.at_ t = .asks f (.make true b :: rest) → s.life (w.proc t) = .runs → ¬ Said w s t b →
      Step w prog s t { s with at_ := set s.at_ t (.waits f b w.looks rest) }
  | looks {f b k rest} : s.at_ t = .waits f b (k + 1) rest → s.life (w.proc t) = .runs → ¬ Said w s t b →
      Step w prog s t { s with at_ := set s.at_ t (.waits f b k rest) }
  | sees {f b k rest} : s.at_ t = .waits f b k rest → s.life (w.proc t) = .runs → Said w s t b →
      Step w prog s t { s with at_ := set s.at_ t (.asks f rest) }
  | givesUp {f b b' rest} : w.broken ≠ some .ends → s.at_ t = .waits f b 0 rest → s.life (w.proc t) = .runs → ¬ Said w s t b →
      w.wider true b b' → Step w prog s t { s with at_ := set s.at_ t (.makes f b' rest) }
  | waitsOn {f b rest} : w.broken = some .ends → s.at_ t = .waits f b 0 rest → s.life (w.proc t) = .runs → ¬ Said w s t b →
      Step w prog s t s
  /-- What it makes is what the pack says. (What others have worked out by then and what it leaves for them is right, too: `Known`.) Before the pages go to where others
  read, it sees to the texts that they point to. -/
  | makes {f b bytes rest more} : s.at_ t = .makes f b rest → s.life (w.proc t) = .runs → (w.broken ≠ some .same → ∀ p ∈ b, bytes p = w.right p) →
      TextsOf w (s.may (w.proc t)) b more →
      Step w prog s t { s with at_ := set s.at_ t (.asks f (more.map (.make false) ++ .ready b bytes :: rest)) }
  /-- The texts are there. (The system may write the bytes in any order.) -/
  | goesOn {f b bytes left rest} : s.at_ t = .asks f (.ready b bytes :: rest) → s.life (w.proc t) = .runs →
      (∀ p ∈ b, ∀ i, (p, i) ∈ left) → (∀ x ∈ left, x.1 ∈ b) → left.length = b.length * size →
      Step w prog s t { s with at_ := set s.at_ t (.writes f b bytes left rest) }
  | writes {f b bytes p i left rest} : s.at_ t = .writes f b bytes ((p, i) :: left) rest → s.life (w.proc t) = .runs →
      Step w prog s t { s with
        mem := set s.mem p (set (s.mem p) i (bytes p i)), at_ := set s.at_ t (.writes f b bytes left rest) }
  /-- The bytes are all there. The system opens the pages one after the other, in any order. -/
  | written {f b bytes left rest} : s.at_ t = .writes f b bytes [] rest → s.life (w.proc t) = .runs →
      (∀ p, p ∈ left ↔ p ∈ b) → left.length = b.length →
      Step w prog s t { s with at_ := set s.at_ t (.opens f b left rest) }
  | opens {f b p left rest} : s.at_ t = .opens f b (p :: left) rest → s.life (w.proc t) = .runs →
      Step w prog s t { s with
        may := set s.may (w.proc t) (set (s.may (w.proc t)) p true), at_ := set s.at_ t (.opens f b left rest) }
  | opensSooner {f b bytes p left rest} : w.broken = some .whole → s.at_ t = .writes f b bytes left rest →
      s.life (w.proc t) = .runs → p ∈ b →
      Step w prog s t { s with may := set s.may (w.proc t) (set (s.may (w.proc t)) p true) }
  | opened {f b left rest} : s.at_ t = .opens f b [] rest → s.life (w.proc t) = .runs →
      (∀ p, p ∈ left ↔ p ∈ b) → left.length = b.length →
      Step w prog s t { s with at_ := set s.at_ t (.says f b left rest) }
  | says {f b p left rest} : s.at_ t = .says f b (p :: left) rest → s.life (w.proc t) = .runs →
      Step w prog s t { s with
        word := set s.word (w.proc t) (set (s.word (w.proc t)) p .opened), at_ := set s.at_ t (.says f b left rest) }
  | saysSooner {f b bytes p left rest} : w.broken = some .word → s.at_ t = .writes f b bytes left rest →
      s.life (w.proc t) = .runs → p ∈ b →
      Step w prog s t { s with word := set s.word (w.proc t) (set (s.word (w.proc t)) p .opened) }
  | said {f b rest} : s.at_ t = .says f b [] rest → s.life (w.proc t) = .runs →
      Step w prog s t { s with at_ := set s.at_ t (.asks f rest) }
  /-- A piece that isn't what the front says, a damaged row, no memory: the process ends, and says why. -/
  | fails : s.at_ t ≠ .program → s.life (w.proc t) = .runs →
      Step w prog s t { s with life := set s.life (w.proc t) .gaveUp }

/-- Any number of steps, of any threads, in any order. -/
inductive Run (w : World T P Pack Page B size) (prog : Program T P Pack Page B G size) :
    State T P Pack Page B G size → State T P Pack Page B G size → Prop where
  | refl {s} : Run w prog s s
  | step {s s' s'' t} : Run w prog s s' → Step w prog s' t s'' → Run w prog s s''

/-! ## The machine where every page was there from the start -/

/-- What can be seen of a run from outside of the pages: all that the program has, which processes run, and what they opened. -/
structure Seen (P Pack G : Type) where
  prog : G
  life : P → Life
  has : P → Pack → Bool

/-- One step where every page holds what it has to from the opening of its pack on, for good, and everybody can read it. -/
inductive AtOnce.Step (w : World T P Pack Page B size) (prog : Program T P Pack Page B G size) (s : Seen P Pack G) :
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
  | store {t p i} : s.life (w.proc t) = .runs → prog t s.prog (.store p i) →
      AtOnce.Step w prog s { s with life := set s.life (w.proc t) .stored }

inductive AtOnce.Run (w : World T P Pack Page B size) (prog : Program T P Pack Page B G size) :
    Seen P Pack G → Seen P Pack G → Prop where
  | refl {s} : AtOnce.Run w prog s s
  | step {s s' s''} : AtOnce.Run w prog s s' → AtOnce.Step w prog s' s'' → AtOnce.Run w prog s s''

/-- A process that ended because a page couldn't be made is seen as one that doesn't go on. -/
def Life.seen : Life → Life
  | .gaveUp => .runs
  | l => l
def State.seen (s : State T P Pack Page B G size) : Seen P Pack G :=
  { prog := s.prog, life := fun q => (s.life q).seen, has := s.has }

/-! ## What always holds -/

/-- What holds of a thread of the process `q`, wherever it is. -/
def Fine (w : World T P Pack Page B size) (s : State T P Pack Page B G size) (q : P) : At Page B size → Prop
  | .waits _ b _ _ => w.wider true b b
  | .writes _ b bytes left _ => (∀ p ∈ b, bytes p = w.right p) ∧ (∀ x ∈ left, x.1 ∈ b) ∧
    ∀ p ∈ b, ∀ i, (p, i) ∈ left ∨ s.mem p i = w.right p i
  | .opens _ b left _ => (∀ p ∈ b, ∀ i, s.mem p i = w.right p i) ∧ (∀ p ∈ left, p ∈ b) ∧ ∀ p ∈ b, p ∈ left ∨ s.may q p = true
  | .says _ b left _ => (∀ p ∈ left, p ∈ b) ∧ ∀ p ∈ b, s.may q p = true
  | _ => True

/-- What holds of what a thread still has to see to. -/
def Job.fine (w : World T P Pack Page B size) : Job Page B size → Prop
  | .make m b => w.wider m b b
  | .ready b bytes => ∀ p ∈ b, bytes p = w.right p

/-- What holds from the start on, whatever happens. -/
structure Good (w : World T P Pack Page B size) (s : State T P Pack Page B G size) : Prop where
  /-- The code breaks no rule. -/
  rules : w.broken = none
  fits : w.Fits
  /-- **A page that anybody may read is whole and right.** -/
  whole : ∀ q p, s.may q p = true → ∀ i, s.mem p i = w.right p i
  /-- Only an open pack's pages can be read. -/
  opened : ∀ q p, s.may q p = true → s.has q (w.packOf p) = true
  /-- A page that can be read has its texts beside it. -/
  texts : ∀ q p, s.may q p = true → ∀ p' ∈ w.texts p, s.may q p' = true
  word : ∀ q p, s.word q p = .opened → s.may q p = true
  /-- The page of which a thread was told last can be read. -/
  told : ∀ t p, s.told t = some p → s.may (w.proc t) p = true
  fine : ∀ t, Fine w s (w.proc t) (s.at_ t)
  order : ∀ t, InOrder w (fun p => s.may (w.proc t) p = true) (s.at_ t).todo
  jobs : ∀ t, ∀ j ∈ (s.at_ t).jobs, j.fine w
  packs : ∀ t, ∀ b ∈ (s.at_ t).todo, ∀ p ∈ b.2, s.has (w.proc t) (w.packOf p) = true
  /-- Whoever was stopped at a page still has it before it, or can read it now. -/
  comes : ∀ t f, (s.at_ t).for? = some f → (∃ b ∈ (s.at_ t).todo, f ∈ b.2) ∨ s.may (w.proc t) f = true
  unborn : ∀ t, s.life (w.proc t) = .unborn → s.at_ t = .program

section
variable {w : World T P Pack Page B size} {prog : Program T P Pack Page B G size} {s s' : State T P Pack Page B G size}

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
/-- What holds of a thread stays so where pages are only opened, and only right bytes are written. -/
theorem Fine.mono {q : P} {a : At Page B size} (may : ∀ p, s.may q p = true → s'.may q p = true)
    (mem : ∀ p i, s'.mem p i = s.mem p i ∨ s'.mem p i = w.right p i) : Fine w s q a → Fine w s' q a := by
  have keeps {p i} (h : s.mem p i = w.right p i) : s'.mem p i = w.right p i := (mem p i).elim (·.trans h) id
  cases a with
  | writes f b bytes left rest => exact fun h => ⟨h.1, h.2.1, fun p hp i => (h.2.2 p hp i).imp id keeps⟩
  | opens f b left rest => exact fun h => ⟨fun p hp i => keeps (h.1 p hp i), h.2.1, fun p hp => (h.2.2 p hp).imp id (may p)⟩
  | says f b left rest => exact fun h => ⟨h.1, fun p hp => may p (h.2 p hp)⟩
  | _ => exact fun h => h

omit [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
/-- `Good` where one thread moves, and nothing else changes but the words, and the page of which that thread was told last. -/
theorem Good.moves (g : Good w s) (t : T) (a : At Page B size) (alive : s.life (w.proc t) = .runs)
    (word : P → Page → Word) (hw : ∀ q p, word q p = .opened → s.may q p = true)
    (told : T → Option Page) (ht : ∀ t p, told t = some p → s.may (w.proc t) p = true)
    (fine : Fine w s (w.proc t) a) (order : InOrder w (fun p => s.may (w.proc t) p = true) a.todo) (jobs : ∀ j ∈ a.jobs, j.fine w)
    (packs : ∀ b ∈ a.todo, ∀ p ∈ b.2, s.has (w.proc t) (w.packOf p) = true)
    (comes : ∀ f, a.for? = some f → (∃ b ∈ a.todo, f ∈ b.2) ∨ s.may (w.proc t) f = true) :
    Good w { s with word := word, told := told, at_ := set s.at_ t a } := by
  have at_ (t') : (t' = t ∧ set s.at_ t a t' = a) ∨ (t' ≠ t ∧ set s.at_ t a t' = s.at_ t') := set_cases ..
  refine { rules := g.rules, fits := g.fits, whole := g.whole, opened := g.opened, texts := g.texts, word := hw, told := ht
           fine := fun t' => ?_, order := fun t' => ?_, jobs := fun t' => ?_, packs := fun t' => ?_, comes := fun t' => ?_
           unborn := fun t' h => ?_ }
  all_goals rcases at_ t' with ⟨rfl, e⟩ | ⟨ne, e⟩ <;> simp only [e]
  · exact Fine.mono (s := s) (fun _ h => h) (fun _ _ => .inl rfl) fine
  · exact Fine.mono (s := s) (fun _ h => h) (fun _ _ => .inl rfl) (g.fine t')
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
  refine g.moves t (.asks f rest) alive s.word g.word s.told g.told trivial (od.tail there fun _ h => h) jobs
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
    (jobs : ∀ j ∈ rest, j.fine w) (wi : w.wider m b b') (word : P → Page → Word) (hw : ∀ q p, word q p = .opened → s.may q p = true) :
    Good w { s with word := word, at_ := set s.at_ t (.makes f b' rest) } := by
  have od := g.order t; have pk := g.packs t; have cm := g.comes t f hf
  rw [todo] at od pk cm
  refine g.moves t (.makes f b' rest) alive word hw s.told g.told trivial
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

theorem Good.step {t : T} (g : Good w s) (st : Step w prog s t s') : Good w s' := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r | returnsSooner r => exact absurd r (rules _)
  | other a l h => exact { g with }
  | system a l h n m => exact { g with }
  | load a l h m => exact { g with }
  | @opensPack d g' a l h =>
    have has (q d') (h : s.has q d' = true) : set s.has (w.proc t) (set (s.has (w.proc t)) d true) q d' = true := by
      rcases set_cases s.has (w.proc t) (set (s.has (w.proc t)) d true) q with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
      · rcases set_cases (s.has (w.proc t)) d true d' with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
        exact h
      · exact h
    exact { g with opened := fun q p h => has _ _ (g.opened q p h), packs := fun t' b hb p hp => has _ _ (g.packs t' b hb p hp) }
  | @fork c g' words told a l h n ws ts =>
    have life (t') : set s.life c Life.runs (w.proc t') = .unborn → s.life (w.proc t') = .unborn := by
      rcases set_cases s.life c .runs (w.proc t') with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp
    -- (a process that isn't there yet has no thread in the handler)
    have rest (t') : w.proc t' = c → s.at_ t' = .program := fun h => g.unborn t' (h ▸ n)
    refine { rules := g.rules, fits := g.fits, whole := fun q p => ?_, opened := fun q p => ?_
             texts := fun q p => ?_, word := fun q p => ?_, told := fun t' p h => ?_, fine := fun t' => ?_, order := fun t' => ?_, jobs := g.jobs
             packs := fun t' => ?_, comes := fun t' => ?_, unborn := fun t' h => g.unborn t' (life t' h) }
    · rcases set_cases s.may c (s.may (w.proc t)) q with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [e] <;> exact g.whole _ p
    · rcases set_cases s.may c (s.may (w.proc t)) q with ⟨rfl, e⟩ | ⟨ne, e⟩ <;> simp only [e]
      · simpa using g.opened _ p
      · rw [set_other _ _ ne]; exact g.opened q p
    · rcases set_cases s.may c (s.may (w.proc t)) q with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [e] <;> exact g.texts _ p
    · rcases set_cases s.may c (s.may (w.proc t)) q with ⟨rfl, e⟩ | ⟨ne, e⟩ <;> simp only [e]
      · simpa using ws (rules _) p
      · rw [set_other _ _ ne]; exact g.word q p
    · have ts := ts t'
      show set s.may c (s.may (w.proc t)) (w.proc t') p = true
      replace h : told t' = some p := h
      by_cases hc : w.proc t' = c
      · rw [ite_eq_left hc, h] at ts
        rw [hc, set_same]
        exact ts.elim nofun fun e => g.told t p e.symm
      · rw [ite_eq_right hc, h] at ts
        rw [set_other _ _ hc]; exact g.told t' p ts.symm
    all_goals
      by_cases hc : w.proc t' = c
      · simp [rest t' hc, Fine, At.todo, InOrder, At.for?]
      · simp only [set_other _ _ hc]
        first
          | exact Fine.mono (s := s) (fun _ h => by simpa only [set_other _ _ hc] using h) (fun _ _ => .inl rfl) (g.fine t')
          | exact g.order t'
          | exact g.packs t'
          | exact g.comes t'
  | @faults p op a l h o hp _ m n =>
    refine g.moves t _ l s.word g.word s.told g.told trivial ⟨by simp, trivial⟩ (fun j hj => ?_)
      (fun b hb p' hp' => ?_) fun f hf => .inl ?_
    · rw [List.mem_singleton.mp hj]
      exact ⟨fun _ h => h, fun x hx => ⟨x, hx, rfl⟩, g.fits.one, by simpa using g.fits.few p, by simp⟩
    · simp only [At.todo, List.map_cons, List.map_nil, Job.what, List.mem_singleton] at hb; subst hb
      rw [List.mem_singleton.mp hp']; exact hp
    · cases hf; exact ⟨(false, [p]), by simp [At.todo, Job.what], by simp⟩
  | refused a l | strays a l =>
    refine { g with unborn := fun t' h => g.unborn t' ?_ }
    rcases set_cases s.life (w.proc t) .stored (w.proc t') with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [e] at h
    · cases h
    · exact h
  | fails a l =>
    refine { g with unborn := fun t' h => g.unborn t' ?_ }
    rcases set_cases s.life (w.proc t) .gaveUp (w.proc t') with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [e] at h
    · cases h
    · exact h
  | @returns f a l =>
    refine g.moves t .program l s.word g.word _ (fun t' p h => ?_) trivial trivial (by simp [At.jobs]) (by simp [At.todo]) (by simp [At.for?])
    rcases set_cases s.told t (some f) t' with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e] at h
    · cases h
      have := g.comes t' f (by rw [a]; rfl)
      rw [a] at this
      exact this.resolve_left (by simp [At.todo])
    · exact g.told t' p h
  | @isThere f m b rest a l o =>
    have jb := g.jobs t
    rw [a] at jb
    exact g.next _ l (by rw [a]; rfl) (by rw [a]; rfl) (fun j hj => jb j (List.mem_cons_of_mem _ hj)) fun p hp => g.word _ _ (o p hp)
  | @sees f b k rest a l o =>
    have jb := g.jobs t
    rw [a] at jb
    exact g.next _ l (by rw [a]; rfl) (by rw [a]; rfl) jb fun p hp => g.word _ _ (o p hp)
  | @said f b rest a l =>
    have fn := g.fine t; have jb := g.jobs t
    rw [a] at fn jb
    exact g.next _ l (by rw [a]; rfl) (by rw [a]; rfl) jb fn.2
  | @begins f m b b' rest words a l o wi ws =>
    have jb := g.jobs t
    rw [a] at jb
    refine g.wider t l (by rw [a]; rfl) (by rw [a]; rfl) (fun j hj => jb j (List.mem_cons_of_mem _ hj)) wi _ (fun q p h => ?_)
    rcases set_cases s.word (w.proc t) words q with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e] at h
    · exact g.word _ _ (ws p h)
    · exact g.word _ _ h
  | @givesUp f b b' rest _ a l o wi =>
    have jb := g.jobs t
    rw [a] at jb
    exact g.wider t l (by rw [a]; rfl) (by rw [a]; rfl) jb wi s.word g.word
  | @isMade f b rest a l o =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have jb := g.jobs t
    simp only [a, At.todo, At.for?, At.jobs] at od pk cm jb
    exact g.moves t _ l s.word g.word s.told g.told (jb (.make true b) (by simp)) od (fun j hj => jb j (List.mem_cons_of_mem _ hj)) pk cm
  | @looks f b k rest a l o =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have jb := g.jobs t; have fn := g.fine t
    simp only [a, At.todo, At.for?, At.jobs, Fine] at od pk cm jb fn
    exact g.moves t _ l s.word g.word s.told g.told fn od jb pk cm
  | @makes f b bytes rest more a l right tx =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t f (by rw [a]; rfl); have jb := g.jobs t
    simp only [a, At.todo, At.jobs] at od pk cm jb
    have right := right (rules _)
    have e : (At.asks f (more.map (.make false) ++ .ready b bytes :: rest) : At Page B size).todo =
        more.map (fun b => (false, b)) ++ (true, b) :: rest.map Job.what := by
      simp [At.todo, Job.what, Function.comp_def]
    refine g.moves t _ l s.word g.word s.told g.told trivial (e ▸ InOrder.before ⟨fun _ => tx.all (rules _), ?_⟩) (fun j hj => ?_)
      (fun b₀ hb p hp => ?_) fun x hx => ?_
    · exact od.2.mono fun x hx => hx.imp .inl id
    · rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨b₀, hb, rfl⟩ := List.mem_map.mp hj
        refine ⟨fun p hp => hp, fun p hp => ⟨p, hp, rfl⟩, tx.large b₀ hb, ?_, fun _ => tx.last b₀ hb⟩
        rw [List.flatMap_eq_nil_iff.mpr (tx.last b₀ hb)]; exact Nat.zero_le _
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact right
        · exact jb j hj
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
  | @goesOn f b bytes left rest a l all in_ len =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have jb := g.jobs t
    simp only [a, At.todo, At.for?, At.jobs] at od pk cm jb
    exact g.moves t _ l s.word g.word s.told g.told
      ⟨jb (.ready b bytes) (by simp), in_, fun p hp i => .inl (all p hp i)⟩ od (fun j hj => jb j (List.mem_cons_of_mem _ hj)) pk cm
  | @writes f b bytes p i left rest a l =>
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
    refine { rules := g.rules, fits := g.fits
             whole := fun q p' m j => (mem p' j).elim (·.trans (g.whole q p' m j)) id
             opened := g.opened, texts := g.texts, word := g.word, told := g.told, fine := fun t' => ?_, order := fun t' => ?_, jobs := fun t' => ?_
             packs := fun t' => ?_, comes := fun t' => ?_, unborn := fun t' h => ?_ }
    all_goals rcases at_ t' with ⟨rfl, e⟩ | ⟨ne, e⟩ <;> simp only [e]
    · refine ⟨fn.1, fun x hx => fn.2.1 x (by simp [hx]), fun p' hp' j => ?_⟩
      by_cases hj : p' = p ∧ j = i
      · obtain ⟨rfl, rfl⟩ := hj; right; simp [fn.1 _ pb]
      · rcases fn.2.2 p' hp' j with h | h
        · refine .inl ((List.mem_cons.mp h).resolve_left fun h => hj ?_)
          cases h; exact ⟨rfl, rfl⟩
        · exact .inr ((mem p' j).elim (·.trans h) id)
    · exact Fine.mono (s := s) (fun _ h => h) mem (g.fine t')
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
  | @written f b bytes left rest a l lb len =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have fn := g.fine t; have jb := g.jobs t
    simp only [a, At.todo, At.for?, At.jobs, Fine] at od pk cm fn jb
    exact g.moves t _ l s.word g.word s.told g.told
      ⟨fun p hp i => (fn.2.2 p hp i).resolve_left (by simp), fun p hp => (lb p).mp hp, fun p hp => .inl ((lb p).mpr hp)⟩ od jb pk cm
  | @opens f b p left rest a l =>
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
    refine { rules := g.rules, fits := g.fits, whole := fun q x h i => ?_, opened := fun q x h => ?_
             texts := fun q x h x' hx => ?_, word := fun q x h => more q x (g.word q x h), told := fun t' x h => more _ x (g.told t' x h)
             fine := fun t' => ?_, order := fun t' => ?_, jobs := fun t' => ?_, packs := fun t' => ?_, comes := fun t' => ?_
             unborn := fun t' h => ?_ }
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
    · exact Fine.mono (s := s) (more _) (fun _ _ => .inl rfl) (g.fine t')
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
  | @opened f b left rest a l lb len =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have fn := g.fine t; have jb := g.jobs t
    simp only [a, At.todo, At.for?, At.jobs, Fine] at od pk cm fn jb
    exact g.moves t _ l s.word g.word s.told g.told
      ⟨fun p hp => (lb p).mp hp, fun p hp => (fn.2.2 p hp).resolve_left (by simp)⟩ od jb pk cm
  | @says f b p left rest a l =>
    have od := g.order t; have pk := g.packs t; have cm := g.comes t; have fn := g.fine t; have jb := g.jobs t
    simp only [a, At.todo, At.for?, At.jobs, Fine] at od pk cm fn jb
    refine g.moves t _ l _ (fun q p' h => ?_) s.told g.told ⟨fun x hx => fn.1 x (by simp [hx]), fn.2⟩ od jb pk cm
    rcases set_cases s.word (w.proc t) (set (s.word (w.proc t)) p .opened) q with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e] at h
    · rcases set_cases (s.word (w.proc t)) p .opened p' with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e] at h
      · exact fn.2 _ (fn.1 _ (by simp))
      · exact g.word _ _ h
    · exact g.word _ _ h

theorem Good.run (g : Good w s) (r : Run w prog s s') : Good w s' := by
  induction r with
  | refl => exact g
  | step _ st ih => exact ih.step st

end

section
variable {w : World T P Pack Page B size} {prog : Program T P Pack Page B G size} {s s' : State T P Pack Page B G size} {t : T} {p : Page}

/-- How it begins: no pack is open, nothing can be read, and no thread was told of anything. What's in the memory is anything. -/
structure Start (w : World T P Pack Page B size) (s : State T P Pack Page B G size) : Prop where
  rules : w.broken = none
  fits : w.Fits
  at_ : ∀ t, s.at_ t = .program
  has : ∀ q d, s.has q d = false
  may : ∀ q p, s.may q p = false
  word : ∀ q p, s.word q p = .empty
  told : ∀ t, s.told t = none

omit [DecidableEq T] [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
theorem Start.good (h : Start w s) : Good w s where
  rules := h.rules
  fits := h.fits
  whole q p := by simp [h.may]
  opened q p := by simp [h.may]
  texts q p := by simp [h.may]
  word q p := by simp [h.word]
  told t p := by simp [h.told]
  fine t := by simp [h.at_, Fine]
  order t := by simp [h.at_, At.todo, InOrder]
  jobs t := by simp [h.at_, At.jobs]
  packs t := by simp [h.at_, At.todo]
  comes t := by simp [h.at_, At.for?]
  unborn t _ := h.at_ t

/-! ## Who reads and who writes -/

/-- **Whoever reads is never refused,** wherever he can have an address: if he can't read there, objects lie there, for the texts and the numbers that a page points to can be read before that page can; and he
wasn't told of the page last. So the handler answers. -/
theorem a_reader_is_answered (g : Good w s) (a : s.at_ t = .program) (l : s.life (w.proc t) = .runs) (o : prog t s.prog (.load p i next)) (h : Given w s t p) :
    s.may (w.proc t) p = true ∨ Step w prog s t { s with at_ := set s.at_ t (.asks p [.make true [p]]) } := by
  cases m : s.may (w.proc t) p with
  | true => exact .inl rfl
  | false =>
    have there : w.objects p = true := h.2.resolve_right fun ⟨p₀, may, points⟩ => by rw [g.texts _ p₀ may p points] at m; cases m
    exact .inr (.faults a l o rfl h.1 there (.inl m) (.inl fun e => by rw [g.told t p e] at m; cases m))

/-- So a process ends in that way only if its thread stores into a page, or runs what's there. -/
theorem only_a_writer_is_refused (g : Good w s) (st : Step w prog s t s') (l : s'.life (w.proc t) = .stored) : ∃ p i, prog t s.prog (.store p i) := by
  have old (h : s.life (w.proc t) = .runs) (h' : s.life (w.proc t) = .stored) : False := by rw [h] at h'; cases h'
  cases st with
  | @refused p op a l' o hp h m n _ =>
    cases op with
    | store p' i => exact ⟨p', i, o⟩
    | load p' i next =>
      cases hp
      have := g.told t _ n
      simp [Op.stores, this] at m
    | other | system | opens | fork => cases hp
  | strays a l' o h => exact ⟨_, _, o⟩
  | fails a l' => simp at l
  | fork a l' o n =>
    replace l : set s.life _ Life.runs (w.proc t) = .stored := l
    rcases set_cases s.life _ Life.runs (w.proc t) with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at l
    · cases l
    · exact (old l' l).elim
  | other a l' | opensPack a l' | load a l' | system a l' | faults a l' | writesThere _ a l' | returns a l' | returnsSooner _ a l' | isThere a l'
  | begins a l' | isMade a l' | looks a l' | sees a l' | givesUp _ a l' | waitsOn _ a l' | makes a l' | goesOn a l' | writes a l' | written a l' | opens a l'
  | opensSooner _ a l' | opened a l' | says a l' | saysSooner _ a l' | said a l' => exact (old l' l).elim

/-- When a thread is back it was told of the page that it was stopped at, -/
theorem told_when_back (g : Good w s) (st : Step w prog s t s') (f : (s.at_ t).for? = some p) (h : s'.at_ t = .program) : s'.told t = some p := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r | returnsSooner r => exact absurd r (rules _)
  | @returns f' a l =>
    rw [a] at f; cases f; simp
  | fails a => exact absurd h a
  | other a | opensPack a | fork a | load a | system a | faults a | refused a | strays a => simp [a, At.for?] at f
  | isThere a | begins a | isMade a | looks a | sees a | givesUp _ a | makes a | goesOn a
  | writes a | written a | opens a | opened a | says a | said a => simp at h

/-- which stays so as long as it isn't stopped at another one, -/
theorem told_stays {who : T} (g : Good w s) (st : Step w prog s who s') (a : s.at_ t = .program) (l : s.life (w.proc t) ≠ .unborn) : s'.told t = s.told t := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r | returnsSooner r => exact absurd r (rules _)
  | @returns f' a' l' => exact set_other _ _ fun e => by rw [e, a'] at a; cases a
  | @fork c g' words told a' l' o n ws ts =>
    have ts := ts t
    rwa [ite_eq_right fun e : w.proc t = c => l (e ▸ n)] at ts
  | _ => rfl

/-- **and whoever stores there now is refused: the second time at the latest,** where nothing in between has read on another page (a signal's handler of the program's own). -/
theorem a_writer_is_refused (g : Good w s) (a : s.at_ t = .program) (told : s.told t = some p) (only : ∀ op, prog t s.prog op → ∃ i, op = .store p i)
    (st : Step w prog s t s') : s'.life (w.proc t) = .stored := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r | returnsSooner r => exact absurd r (rules _)
  | refused | strays => simp
  | @faults p' op _ _ o hp _ _ _ n =>
    obtain ⟨i, rfl⟩ := only _ o
    cases hp
    exact (n.resolve_right (rules _) told).elim
  | other _ _ o | opensPack _ _ o | fork _ _ o | load _ _ o | system _ _ o => obtain ⟨_, e⟩ := only _ o; cases e
  | fails a' => exact absurd a a'
  | returns a' | isThere a' | begins a' | isMade a' | looks a' | sees a' | givesUp _ a' | makes a' | goesOn a'
  | writes a' | written a' | opens a' | opened a' | says a' | said a' => rw [a] at a'; cases a'

/-! ## What a program sees -/

theorem Step.seen (g : Good w s) (st : Step w prog s t s') : s'.seen = s.seen ∨ AtOnce.Step w prog s.seen s'.seen := by
  have runs {q} (h : s.life q = .runs) : s.seen.life q = .runs := by simp [State.seen, h, Life.seen]
  have life (q l) : (fun x => (set s.life q l x).seen) = set s.seen.life q l.seen := by
    funext x; rcases set_cases s.life q l x with ⟨rfl, e⟩ | ⟨ne, e⟩ <;> simp only [e]
    · simp
    · simp [set_other _ _ ne, State.seen]
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  have ends (l : s.life (w.proc t) = .runs) (h : ∃ p i, prog t s.prog (.store p i)) :
      AtOnce.Step w prog s.seen (State.seen { s with life := set s.life (w.proc t) .stored }) := by
    obtain ⟨p, i, o⟩ := h
    show AtOnce.Step w prog _ ⟨_, _, _⟩
    rw [life]
    exact .store (runs l) o
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r | returnsSooner r => exact absurd r (rules _)
  | other a l h => exact .inr (.other (runs l) h)
  | opensPack a l h => exact .inr (.opensPack (runs l) h)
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
  | @system p p₀ i next a l h n m =>
    -- the text's page is there, for the page that points to it is
    have m' : s.may (w.proc t) p = true := (List.mem_cons.mp n).elim (· ▸ m) (g.texts _ _ m p)
    refine .inr ?_
    show AtOnce.Step w prog _ ⟨_, _, _⟩
    rw [if_pos m', g.whole _ _ m']
    exact .system (runs l) h (g.opened _ _ m')
  | refused a l h hp h' m n r => exact .inr (ends l (only_a_writer_is_refused g (.refused a l h hp h' m n r) (by simp)))
  | strays a l h h' => exact .inr (ends l ⟨_, _, h⟩)
  | fails a l =>
    refine .inl ?_
    show (⟨_, _, _⟩ : Seen P Pack G) = ⟨_, _, _⟩
    rw [life]
    congr 1
    funext x; rcases set_cases s.seen.life (w.proc t) Life.gaveUp.seen x with ⟨rfl, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact (runs l).symm
    · rfl
  | _ => exact .inl rfl

/-- **Whatever can be seen of a program where pages are made at their first read can be seen of it as well where every page was
there from the start, with what it has to hold**: for any program, any number of threads and processes, in any order of their steps. -/
theorem same_as_made_at_once (g : Good w s) (r : Run w prog s s') : AtOnce.Run w prog s.seen s'.seen := by
  induction r with
  | refl => exact .refl
  | step r st ih => exact (st.seen (g.run r)).elim (fun e => e ▸ ih) (.step ih)

/-! ## Whoever reads gets through -/

/-- The most steps that a thread makes for `n` pages that are made, until all others can read them, -/
def World.opening (_w : World T P Pack Page B size) (n : Nat) : Nat := n * (size + 2) + 6
/-- and to make some, -/
def World.making (w : World T P Pack Page B size) : Nat := w.opening w.large + 1
/-- and for a page that somebody wants: it, and the texts that it points to, or those of all that are made with it. -/
def World.whole (w : World T P Pack Page B size) : Nat := w.looks + w.making + w.refs * (w.making + 1) + 2

def World.job (w : World T P Pack Page B size) : Job Page B size → Nat
  | .make true _ => w.whole
  | .make false _ => w.making + 1
  | .ready b _ => w.opening b.length

def World.jobs (w : World T P Pack Page B size) (l : List (Job Page B size)) : Nat := (l.map w.job).sum

/-- What the texts of `b` take. -/
def World.after (w : World T P Pack Page B size) (b : List Page) : Nat := (b.flatMap w.texts).length * (w.making + 1)

/-- The most steps that a thread makes before it is back in the program. -/
def At.left (w : World T P Pack Page B size) : At Page B size → Nat
  | .program => 0
  | .asks _ l => w.jobs l + 1
  | .waits _ _ k l => w.jobs l + k + w.making + w.refs * (w.making + 1) + 2
  | .makes _ b l => w.jobs l + w.opening w.large + w.after b + 2
  | .writes _ b _ left l => w.jobs l + left.length + b.length * 2 + 5
  | .opens _ b left l => w.jobs l + left.length + b.length + 4
  | .says _ _ left l => w.jobs l + left.length + 3

omit [DecidableEq T] [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
theorem World.after_le {w : World T P Pack Page B size} {m : Bool} {b b' : List Page} (h : w.wider m b b') :
    w.after b' ≤ w.refs * (w.making + 1) ∧ (m = false → w.after b' = 0) := by
  refine ⟨Nat.mul_le_mul_right _ h.2.2.2.1, fun e => ?_⟩
  have : b'.flatMap w.texts = [] := List.flatMap_eq_nil_iff.mpr (h.2.2.2.2 e)
  simp [World.after, this]

omit [DecidableEq T] [DecidableEq P] [DecidableEq Pack] [DecidableEq Page] in
/-- What a thread still has to do once a block is made is what was counted for it. -/
theorem World.jobs_ready {w : World T P Pack Page B size} {b : List Page} {bytes : Page → Fin size → B}
    {may : Page → Bool} {more : List (List Page)} {rest : List (Job Page B size)} (tx : TextsOf w may b more) (len : b.length ≤ w.large) :
    w.jobs (more.map (.make false) ++ .ready b bytes :: rest) ≤ w.jobs rest + w.opening w.large + w.after b := by
  have m : ∀ l : List (List Page), ((l.map (Job.make (B := B) (size := size) false)).map w.job).sum = l.length * (w.making + 1) := by
    intro l; induction l with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.sum_cons, ih, World.job, List.length_cons, Nat.add_mul]; omega
  have a : more.length * (w.making + 1) ≤ w.after b := Nat.mul_le_mul_right _ tx.few
  have o : w.opening b.length ≤ w.opening w.large := by
    have := Nat.mul_le_mul_right (size + 2) len; simp only [World.opening]; omega
  simp only [World.jobs, List.map_append, List.sum_append, List.map_cons, List.sum_cons, m, World.job]
  omega

/-- What's made is at most as much as is made together. -/
def At.few (w : World T P Pack Page B size) : At Page B size → Prop
  | .makes _ b _ => b.length ≤ w.large
  | _ => True

/-- Each step that a thread makes in the handler brings it nearer to the program, -/
theorem nearer (g : Good w s) (few : (s.at_ t).few w) (st : Step w prog s t s') (h : s.at_ t ≠ .program)
    (l : s'.life (w.proc t) = .runs) : (s'.at_ t).left w < (s.at_ t).left w ∧ (s'.at_ t).few w := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r | returnsSooner r => exact absurd r (rules _)
  | fails => simp at l
  | other a | opensPack a | fork a | load a | system a | faults a | refused a | strays a => exact absurd a h
  | returns a | sees a | looks a | writes a | opens a | says a | said a =>
    simp only [a, set_same, At.left, At.few, List.length_cons, World.jobs, List.map_nil, List.sum_nil, and_true]
    omega
  | @isThere f m b rest a l o =>
    simp only [a, set_same, At.left, At.few, World.jobs, List.map_cons, List.sum_cons, and_true]
    cases m <;> simp only [World.job, World.whole] <;> omega
  | isMade a =>
    simp only [a, set_same, At.left, At.few, World.jobs, List.map_cons, List.sum_cons, World.job, World.whole, and_true]; omega
  | @begins f m b b' rest words a l o wi ws =>
    have := w.after_le wi
    simp only [a, set_same, At.left, At.few, World.jobs, List.map_cons, List.sum_cons]
    refine ⟨?_, wi.2.2.1⟩
    cases m
    · simp only [World.job, World.making, this.2 rfl]; omega
    · simp only [World.job, World.whole, World.making] at this ⊢; omega
  | @givesUp f b b' rest _ a l o wi =>
    have := w.after_le wi
    simp only [a, set_same, At.left, At.few, World.making] at this ⊢
    exact ⟨by omega, wi.2.2.1⟩
  | @makes f b bytes rest more a l _ tx =>
    simp only [a, set_same, At.left, At.few] at few ⊢
    have := w.jobs_ready (bytes := bytes) (rest := rest) tx few
    exact ⟨by omega, trivial⟩
  | goesOn a _ _ _ n =>
    simp only [a, set_same, At.left, At.few, World.jobs, List.map_cons, List.sum_cons, World.job, World.opening, n, Nat.mul_add, and_true]; omega
  | written a _ _ n | opened a _ _ n => simp only [a, set_same, At.left, At.few, n, List.length_nil, and_true]; omega

/-- and what the others do doesn't take it further away. -/
theorem others {who : T} (st : Step w prog s who s') (h : who ≠ t) : s'.at_ t = s.at_ t := by
  cases st <;> first | rfl | exact set_other _ _ (Ne.symm h)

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

/-- It always has a step to make, whatever the others do and wherever they stopped: one that doesn't end the process. -/
theorem goes_on (g : Good w s) (h : s.at_ t ≠ .program) (l : s.life (w.proc t) = .runs) : ∃ s', Step w prog s t s' ∧ s'.life (w.proc t) = .runs := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  have fn := g.fine t; have jb := g.jobs t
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
  | makes f b rest =>
    -- (a page alone for each text that isn't there)
    refine ⟨_, .makes (bytes := w.right) (more := (b.flatMap w.texts).map fun p => [p]) a l (fun _ _ _ => rfl)
      ⟨fun _ p hp p' hp' => .inr ⟨[p'], ?_, by simp⟩, ?_, by simp, ?_, ?_⟩, l⟩
    · exact List.mem_map.mpr ⟨p', List.mem_flatMap.mpr ⟨p, hp, hp'⟩, rfl⟩
    all_goals
      intro b' hb'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb'
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
    · exact fun p' hp' => ⟨p, hp, by rw [List.mem_singleton.mp hp']; exact g.fits.pack p x hx⟩
    · exact g.fits.one
    · exact fun p' hp' => by rw [List.mem_singleton.mp hp']; exact g.fits.last p x hx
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
theorem back (g : Good w s) (st : Step w prog s t s') (f : (s.at_ t).for? = some p) (h : s'.at_ t = .program) :
    s'.may (w.proc t) p = true := (g.step st).told t p (told_when_back g st f h)

/-- What can be read once can be read for good. -/
theorem stays {who : T} (g : Good w s) (st : Step w prog s who s') (h : s.may (w.proc t) p = true) (l : s.life (w.proc t) ≠ .unborn) :
    s'.may (w.proc t) p = true := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r | returnsSooner r => exact absurd r (rules _)
  | @fork c g words told a l' h' n ws =>
    rcases set_cases s.may c (s.may (w.proc who)) (w.proc t) with ⟨e, _⟩ | ⟨_, e⟩
    · exact absurd (e ▸ n) l
    · simp only [e]; exact h
  | @opens f b p' left rest a l' =>
    show set s.may _ _ _ _ = true
    rcases set_cases s.may (w.proc who) (set (s.may (w.proc who)) p' true) (w.proc t) with ⟨e, e'⟩ | ⟨_, e⟩
    · rw [e']; rcases set_cases (s.may (w.proc who)) p' true p with ⟨_, e''⟩ | ⟨_, e''⟩ <;> rw [e'']
      exact e ▸ h
    · rw [e]; exact h
  | _ => exact h

/-- Steps of anybody, in which the process of `t` goes on: `n` of them `t`'s, all in the handler. -/
inductive Handles (w : World T P Pack Page B size) (prog : Program T P Pack Page B G size) (t : T) :
    Nat → State T P Pack Page B G size → State T P Pack Page B G size → Prop where
  | refl {a} : Handles w prog t 0 a a
  | own {n a b c} : Handles w prog t n a b → b.at_ t ≠ .program → Step w prog b t c → c.life (w.proc t) = .runs →
      Handles w prog t (n + 1) a c
  | other {n a b c who} : Handles w prog t n a b → who ≠ t → Step w prog b who c → Handles w prog t n a c

/-- **A thread that was stopped at a page makes at most so many steps of its own before it's back, whatever the others do:** as many as it looks for
others, two for each page that's made and one for each of its bytes, and the same for the texts that these point to. -/
theorem comes_through (g : Good w s) (h : Handles w prog t n s s') (a : s.at_ t = .asks p [.make true [p]]) :
    n ≤ w.looks + (w.refs + 1) * (w.large * (size + 2) + 8) + 2 := by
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
  have e : w.large * (size + 2) + 6 + 1 + 1 = w.large * (size + 2) + 8 := by omega
  rw [e] at this
  omega

/-- A byte that's right stays so: whoever still writes there writes that byte. -/
theorem Good.keeps (g : Good w s) (st : Step w prog s t s') (h : s.mem p i = w.right p i) : s'.mem p i = w.right p i := by
  have rules (r : Rule) : w.broken ≠ some r := by simp [g.rules]
  cases st with
  | writesThere r | waitsOn r | opensSooner r | saysSooner r | returnsSooner r => exact absurd r (rules _)
  | @writes f b bytes p' i' left rest a l =>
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

end Machine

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
def world (r : Option Rule) : World Thread Bool Unit Bool Bool 1 where
  proc t := t = .child
  packOf _ := ()
  right _ _ := false
  objects p := !p
  texts := found
  looks := 0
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

abbrev States := State Thread Bool Unit Bool Bool (Option Bool) 1

/-- The second process isn't there yet. Where the pages will be is something else than what they have to hold. -/
def start : States where
  prog := none
  life q := if q then .unborn else .runs
  has _ _ := false
  mem _ _ := true
  may _ _ := false
  word _ _ := .empty
  at_ _ := .program
  told _ := none

/-- Where every page was there from the start the program never gets `true`. -/
theorem at_once {s s' : Seen Bool Unit (Option Bool)} (h : AtOnce.Run (world r) prog s s') (b : s.prog ≠ some true) : s'.prog ≠ some true := by
  induction h with
  | refl => exact b
  | step _ st ih => cases st with
    | other _ h => exact h.elim
    | opensPack _ h => exact (show _ = _ from h) ▸ ih
    | fork _ h _ => exact (show _ ∧ _ from h).2 ▸ ih
    | load _ h _ | system _ h _ => obtain ⟨_, rfl⟩ := (show _ ∧ _ from h); simp [world]
    | store _ _ => exact ih

abbrev R (r : Option Rule) := Run (world r) prog start

/-- What there is of a state: the last byte, each thread, what the page and the text hold, whether the first process can read them,
their words, and of which page the first two threads were told last. -/
structure S where
  last : Option Bool := none
  one : At Bool Bool 1 := .program
  two : At Bool Bool 1 := .program
  child : At Bool Bool 1 := .program
  born : Bool := false
  page : Bool := true
  text : Bool := true
  pageMay : Bool := false
  textMay : Bool := false
  pageWord : Word := .empty
  textWord : Word := .empty
  /-- The page's in the second process. -/
  childWord : Word := .empty
  toldOne : Option Bool := none
  toldTwo : Option Bool := none

def S.state (x : S) : States where
  prog := x.last
  life q := if q then if x.born then .runs else .unborn else .runs
  has q _ := !q || x.born
  mem p _ := if p then x.text else x.page
  may q p := !q && if p then x.textMay else x.pageMay
  word q p := if q then if p then .empty else x.childWord else if p then x.textWord else x.pageWord
  at_ | .one => x.one | .two => x.two | .child => x.child
  told | .one => x.toldOne | .two => x.toldTwo | .child => none

theorem ext {a b : States} (prog : a.prog = b.prog) (life : ∀ q, a.life q = b.life q) (has : ∀ q d, a.has q d = b.has q d)
    (mem : ∀ p i, a.mem p i = b.mem p i) (may : ∀ q p, a.may q p = b.may q p) (word : ∀ q p, a.word q p = b.word q p)
    (at_ : ∀ t, a.at_ t = b.at_ t) (told : ∀ t, a.told t = b.told t) : a = b := by
  cases a; cases b
  simp only [State.mk.injEq]
  exact ⟨prog, funext life, funext fun q => funext (has q), funext fun p => funext (mem p), funext fun q => funext (may q),
    funext fun q => funext (word q), funext at_, funext told⟩

/-- A step from a state to another one. -/
theorem _root_.PagesMadeWhenRead.Run.to {r} {x : States} (h : R r x) (y : S) {t s'} (st : Step (world r) prog x t s') (e : s' = y.state) : R r y.state :=
  e ▸ .step h st

macro "same" : tactic => `(tactic|
  apply ext <;> (try simp only [S.state, start, set, world, Bool.forall_bool, forall_const]) <;> first
    | rfl
    | (intro t; cases t <;> rfl)
    | simp [set])

/-- The first process opens the pack. -/
theorem opened (r) : R r (S.state {}) :=
  (.refl : R r start).to {} (.opensPack (t := .one) (d := ()) (g := none) rfl rfl rfl) (by same)

theorem alone {r} (m p : Bool) (h : m = false → p = true) : (world r).wider m [p] [p] :=
  ⟨fun _ h => h, fun x hx => ⟨x, hx, rfl⟩, Nat.le_refl 1, by cases p <;> simp [world, found], fun e q hq => by simp
      [List.mem_singleton.mp hq, h e, world, found]⟩

/-- The page's text, -/
theorem page_s {r may} : TextsOf (world r) may [false] [[true]] :=
  ⟨fun _ => by simp [world, found], by simp [world], by simp [world, found], by simp [world], by simp [world, found]⟩
/-- and the text's. -/
theorem text_s {r may} : TextsOf (world r) may [true] [] :=
  ⟨fun _ => by simp [world, found], by simp, by simp, by simp, by simp⟩
theorem not_asked {may} : TextsOf (world (some .texts)) may [false] [] :=
  ⟨fun h => absurd rfl h, by simp, by simp, by simp, by simp⟩

/-- A thread was stopped at the page. It has made it, with the byte `x`, and the text is there. -/
theorem nearly {r} (x : Bool) (h : r ≠ some .same → x = false) :
    R r (S.state { one := .asks false [.ready [false] fun _ _ => x], text := false, textMay := true, pageWord := .making, textWord := .opened }) := by
  have right : (world r).broken ≠ some .same → ∀ p ∈ [false], (fun (_ : Bool) (_ : Fin 1) => x) p = (world r).right p := fun n p _ => funext fun _ => h n
  exact (opened r)
    |>.to { one := .asks false [.make true [false]] }
      (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl (.inl rfl) (.inl nofun)) (by same)
    |>.to { one := .makes false [false] [], pageWord := .making }
      (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
        (alone true false (by simp)) (by simp [S.state, world])) (by same)
    |>.to { one := .asks false [.make false [true], .ready [false] fun _ _ => x], pageWord := .making }
      (.makes (t := .one) (bytes := fun _ _ => x) rfl rfl right page_s) (by same)
    |>.to { one := .makes false [true] [.ready [false] fun _ _ => x], pageWord := .making }
      (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
        (alone false true (by simp)) (by simp [S.state, world])) (by same)
    |>.to { one := .asks false [.ready [true] fun _ _ => false, .ready [false] fun _ _ => x], pageWord := .making }
      (.makes (t := .one) (bytes := fun _ _ => false) rfl rfl (fun _ _ _ => rfl) text_s) (by same)
    |>.to { one := .writes false [true] (fun _ _ => false) [(true, 0)] [.ready [false] fun _ _ => x], pageWord := .making }
      (.goesOn (t := .one) (left := [(true, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
    |>.to { one := .writes false [true] (fun _ _ => false) [] [.ready [false] fun _ _ => x], text := false, pageWord := .making }
      (.writes (t := .one) rfl rfl) (by same)
    |>.to { one := .opens false [true] [true] [.ready [false] fun _ _ => x], text := false, pageWord := .making }
      (.written (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
    |>.to { one := .opens false [true] [] [.ready [false] fun _ _ => x], text := false, textMay := true, pageWord := .making }
      (.opens (t := .one) rfl rfl) (by same)
    |>.to { one := .says false [true] [true] [.ready [false] fun _ _ => x], text := false, textMay := true, pageWord := .making }
      (.opened (t := .one) (left := [true]) rfl rfl (by simp) rfl) (by same)
    |>.to { one := .says false [true] [] [.ready [false] fun _ _ => x], text := false, textMay := true, pageWord := .making, textWord := .opened }
      (.says (t := .one) rfl rfl) (by same)
    |>.to _ (.said (t := .one) rfl rfl) (by same)

/-- And it's back: the page is there, too. -/
theorem there {r} (x : Bool) (h : r ≠ some .same → x = false) :
    R r (S.state { page := x, text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened, toldOne := some false }) :=
  (nearly x h)
    |>.to { one := .writes false [false] (fun _ _ => x) [(false, 0)] [], text := false, textMay := true, pageWord := .making, textWord := .opened }
      (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
    |>.to { one := .writes false [false] (fun _ _ => x) [] [], page := x, text := false, textMay := true, pageWord := .making, textWord := .opened }
      (.writes (t := .one) rfl rfl) (by same)
    |>.to { one := .opens false [false] [false] [], page := x, text := false, textMay := true, pageWord := .making, textWord := .opened }
      (.written (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
    |>.to { one := .opens false [false] [] [], page := x, text := false, pageMay := true, textMay := true, pageWord := .making, textWord := .opened }
      (.opens (t := .one) rfl rfl) (by same)
    |>.to { one := .says false [false] [false] [], page := x, text := false, pageMay := true, textMay := true, pageWord := .making, textWord := .opened }
      (.opened (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
    |>.to { one := .says false [false] [] [], page := x, text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened }
      (.says (t := .one) rfl rfl) (by same)
    |>.to { one := .asks false [], page := x, text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened }
      (.said (t := .one) rfl rfl) (by same)
    |>.to _ (.returns (t := .one) rfl rfl) (by same)

/-- What the first thread finds on the page then. -/
theorem reads {r} {y : Bool}
    (h : R r (S.state { page := y, text := false, pageMay := true, textMay := true, pageWord := .opened, textWord := .opened, toldOne := some false })) :
    ∃ s, R r s ∧ s.prog = some y :=
  ⟨_, .step h (.load (t := .one) (p := false) (i := 0) (next := some) rfl rfl ⟨rfl, rfl⟩ rfl), rfl⟩

/-- With all rules the page is right. -/
theorem with_all : ∃ s, R none s ∧ s.prog = some false := reads (there false fun _ => rfl)

/-- Something of the one that makes it goes into the page. -/
theorem without_same : ∃ s, R (some .same) s ∧ s.prog = some true := reads (there true fun h => absurd rfl h)

/-- A page can be written. -/
theorem without_closed : ∃ s, R (some .closed) s ∧ s.prog = some true :=
  reads (y := true) ((there (r := some .closed) false fun _ => rfl).to _
    (.writesThere rfl (t := .two) (p := false) (i := 0) (x := true) rfl rfl rfl rfl) (by same))

/-- The page can be read before it has its bytes: another thread reads what was there. -/
theorem without_whole : ∃ s, R (some .whole) s ∧ s.prog = some true := by
  have h := nearly (r := some .whole) false fun _ => rfl
  have h := h.to { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], text := false, textMay := true, pageWord := .making, textWord := .opened }
    (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
  have h := h.to
    { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], text := false, pageMay := true, textMay := true, pageWord := .making, textWord := .opened }
    (.opensSooner rfl (t := .one) (p := false) rfl rfl (by simp)) (by same)
  exact ⟨_, .step h (.load (t := .two) (p := false) (i := 0) (next := some) rfl rfl ⟨rfl, rfl⟩ rfl), rfl⟩

/-- The text is not made before the page that points to it: the system finds a bad address. -/
theorem without_texts : ∃ s, R (some .texts) s ∧ s.prog = some true := by
  have h := (opened (some .texts))
    |>.to { one := .asks false [.make true [false]] }
      (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl (.inl rfl) (.inl nofun)) (by same)
    |>.to { one := .makes false [false] [], pageWord := .making }
      (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
        (alone true false (by simp)) (by simp [S.state, world])) (by same)
    |>.to { one := .asks false [.ready [false] fun _ _ => false], pageWord := .making }
      (.makes (t := .one) (bytes := fun _ _ => false) rfl rfl (fun _ _ _ => rfl) not_asked) (by same)
    |>.to { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], pageWord := .making }
      (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
    |>.to { one := .writes false [false] (fun _ _ => false) [] [], page := false, pageWord := .making } (.writes (t := .one) rfl rfl) (by same)
    |>.to { one := .opens false [false] [false] [], page := false, pageWord := .making }
      (.written (t := .one) (left := [false]) rfl rfl (by simp) rfl) (by same)
    |>.to { one := .opens false [false] [] [], page := false, pageMay := true, pageWord := .making } (.opens (t := .one) rfl rfl) (by same)
  exact ⟨_, .step h (.system (t := .two) (p := true) (p₀ := false) (i := 0) (next := fun b => some (b.getD true)) rfl rfl ⟨rfl, rfl⟩ (by decide) rfl), rfl⟩

/-- The word says that the page can be read before it can: another thread goes back to where it was stopped, and can't read there. -/
theorem without_word : ∃ s s' : States, R (some .word) s ∧ (s.at_ .two).for? = some false ∧ Step (world (some .word)) prog s .two s' ∧
    s'.at_ .two = .program ∧ s'.may false false = false := by
  have h := (nearly (r := some .word) false fun _ => rfl)
    |>.to { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], text := false, textMay := true, pageWord := .making, textWord := .opened }
      (.goesOn (t := .one) (left := [(false, 0)]) rfl rfl (by simp) (by simp) rfl) (by same)
    |>.to { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], text := false, textMay := true, pageWord := .opened, textWord := .opened }
      (.saysSooner rfl (t := .one) (p := false) rfl rfl (by simp)) (by same)
    |>.to
      { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], two := .asks false [.make true [false]], text := false, textMay := true,
        pageWord := .opened, textWord := .opened }
      (.faults (t := .two) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl (.inl rfl) (.inl nofun)) (by same)
    |>.to
      { one := .writes false [false] (fun _ _ => false) [(false, 0)] [], two := .asks false [], text := false, textMay := true,
        pageWord := .opened, textWord := .opened }
      (.isThere (t := .two) rfl rfl (by simp [Said, S.state, world])) (by same)
  exact ⟨_, _, h, rfl, .returns (t := Thread.two) (f := false) rfl rfl, by simp [set], rfl⟩

/-- Nobody is there in the child, so nobody changes what its thread waits for. -/
theorem stays_there {s s' : States} (h : Run (world (some .ends)) prog s s') : s.at_ .child = .waits false [false] 0 [] →
    s.word true false = .making → s.life true ≠ .unborn →
    s'.at_ .child = .waits false [false] 0 [] ∧ s'.word true false = .making ∧ s'.life true ≠ .unborn := by
  induction h with
  | refl => exact fun a m o => ⟨a, m, o⟩
  | @step b c t _ st ih =>
    intro a m o
    obtain ⟨a, m, o⟩ := ih a m o
    by_cases ht : t = .child
    · subst ht
      cases st <;> simp_all [world, Said]
    · have p : true ≠ (world (some .ends)).proc t := by cases t <;> simp_all [world]
      cases st
      case fork =>
        rename_i c _ _ _ _ _ h n _ _
        have : c = true := (show _ ∧ _ from h).1
        exact absurd (this ▸ n) o
      all_goals first
        | exact ⟨a, m, o⟩
        | (simp only [set_other _ _ p, set_other _ _ (Ne.symm ht)]; exact ⟨a, m, o⟩)

/-- Whoever finds that somebody makes a page waits until it's there. A child of `fork` has the word, but nobody who makes the page:
its thread waits for good, whatever anybody does. -/
theorem without_ends : ∃ s, R (some .ends) s ∧ ∀ s', Run (world (some .ends)) prog s s' → s'.at_ .child = .waits false [false] 0 [] := by
  have h := (opened (some .ends))
    |>.to { one := .asks false [.make true [false]] }
      (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl (.inl rfl) (.inl nofun)) (by same)
    |>.to { one := .makes false [false] [], pageWord := .making }
      (.begins (t := .one) (words := fun p => if p then .empty else .making) rfl rfl (by simp [Said, S.state, world])
        (alone true false (by simp)) (by simp [S.state, world])) (by same)
    |>.to { one := .makes false [false] [], born := true, pageWord := .making, childWord := .making }
      (.fork (t := .two) (c := true) (g := none) (words := fun p => if p then .empty else .making) (told := fun _ => none) rfl rfl ⟨rfl, rfl⟩
        rfl (by simp) (fun t => by cases t <;> simp [world, S.state])) (by same)
    |>.to { one := .makes false [false] [], child := .asks false [.make true [false]], born := true, pageWord := .making, childWord := .making }
      (.faults (t := .child) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl (.inl rfl) (.inl nofun)) (by same)
    |>.to { one := .makes false [false] [], child := .waits false [false] 0 [], born := true, pageWord := .making, childWord := .making }
      (.isMade (t := .child) rfl rfl (by simp [Said, S.state, world])) (by same)
  exact ⟨_, h, fun s' r => (stays_there r rfl rfl (by simp [S.state])).1⟩

/-- A thread is told of the page before it's made. It comes back to it, and though it only reads there it's refused: the process ends. -/
theorem without_told : ∃ s s' : States, R (some .told) s ∧ s.prog = none ∧ prog .one s.prog (.load false 0 some) ∧
    Step (world (some .told)) prog s .one s' ∧ s'.life false = .stored := by
  have h := (opened (some .told))
    |>.to { one := .asks false [.make true [false]] }
      (.faults (t := .one) (p := false) (op := .load false 0 some) rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl (.inl rfl) (.inl nofun)) (by same)
    |>.to { toldOne := some false } (.returnsSooner rfl (t := .one) (f := false) rfl rfl) (by same)
  have st := Step.refused (w := world (some .told)) (prog := prog) (s := S.state { toldOne := some false }) (t := .one) (p := false) (op := .load false 0 some)
    rfl rfl ⟨rfl, rfl⟩ rfl rfl (.inl rfl) rfl (by simp [world])
  exact ⟨_, _, h, rfl, ⟨rfl, rfl⟩, st, by simp [set, world]⟩

/-- A thread is answered as often as it's stopped at a page. One that stores there is never refused, whatever anybody does and however often it tries. -/
theorem without_once : ∃ s, R (some .once) s ∧ ∀ s', Run (world (some .once)) prog s s' → ∀ q, s'.life q ≠ .stored := by
  refine ⟨_, opened _, fun s' r => ?_⟩
  suffices (∀ q, s'.life q ≠ .unborn → s'.has q () = true) ∧ ∀ q, s'.life q ≠ .stored from this.2
  induction r with
  | refl => exact ⟨fun q => by cases q <;> simp [S.state], fun q => by cases q <;> simp [S.state]⟩
  | @step b c t _ st ih =>
    obtain ⟨h, n⟩ := ih
    have mine (l : b.life ((world (some .once)).proc t) = .runs) : b.has ((world (some .once)).proc t) () = true := h _ (by simp [l])
    cases st with
    | refused _ _ _ _ _ _ _ r => exact absurd rfl r
    | strays _ l o h' =>
      have p : _ = false := o
      exact h'.elim (fun h' => absurd (mine l) (by simp [show b.has _ () = false from h'])) fun h' => by rw [p] at h'; cases h'
    | @opensPack d _ _ _ _ =>
      refine ⟨fun q u => ?_, n⟩
      show set b.has _ (set _ d true) q () = true
      by_cases e : q = (world (some .once)).proc t
      · rw [e, set_same]; exact set_same ..
      · rw [set_other _ _ e]; exact h q u
    | @fork c _ _ _ _ l _ _ _ _ =>
      refine ⟨fun q (u : set b.life c Life.runs q ≠ _) => ?_, fun q => ?_⟩
      · show set b.has c _ q () = true
        by_cases e : q = c
        · rw [e, set_same]; exact mine l
        · rw [set_other _ _ e] at u ⊢; exact h q u
      · show set b.life c Life.runs q ≠ _
        by_cases e : q = c
        · rw [e, set_same]; simp
        · rw [set_other _ _ e]; exact n q
    | fails _ l =>
      refine ⟨fun q (u : set b.life _ Life.gaveUp q ≠ _) => ?_, fun q => ?_⟩
      · by_cases e : q = (world (some .once)).proc t
        · rw [e]; exact mine l
        · rw [set_other _ _ e] at u; exact h q u
      · show set b.life _ Life.gaveUp q ≠ _
        by_cases e : q = (world (some .once)).proc t
        · rw [e, set_same]; simp
        · rw [set_other _ _ e]; exact n q
    | _ => exact ⟨h, n⟩

/-- All that the theorems ask for at the start can be so at once: it is in this very world, with all rules. -/
example : Start (world none) start where
  rules := rfl
  fits := ⟨by decide, fun p => by cases p <;> decide, fun _ _ _ => rfl, fun p p' h => by cases p <;> simp_all [world, found]⟩
  at_ _ := rfl
  has _ _ := rfl
  may _ _ := rfl
  word _ _ := rfl
  told _ := rfl

end Controls

/-! ## What's worked out once and kept -/

namespace Known

/-- What one table has, one of a region's three: the hashes of its names, or the words `data` of its levels or of its expressions, by their number, and a bit beside each
that says that it's there. -/
structure Words (E W : Type) where
  word : E → W
  there : E → Bool

variable {E W : Type} [DecidableEq E]

/-- `right`: the word that a row has. Whoever writes one has worked it out, of the row and of its parts' words. The bit is set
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

/-- `next_multiple_of`: `x` rounded up to a multiple of `r`. -/
def up (r x : Nat) : Nat := (x + r - 1) / r * r
theorem le_up (h : 0 < r) (x : Nat) : x ≤ up r x := by
  have := Nat.lt_div_mul_add h (a := x + r - 1); simp only [up]; omega
theorem up_mod (r x : Nat) : up r x % r = 0 := Nat.mul_mod_left ..

/-- A stretch of a region: things of one kind, one after the other. It begins at a multiple of `begin`. The `i`-th of `n` begins `at_ i` bytes after the stretch does and
is `len i` long, and the stretch is `long`. -/
structure Stretch where
  begin : Nat
  n : Nat
  at_ : Nat → Nat
  len : Nat → Nat
  long : Nat
  pos : 0 < begin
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

/-- `each` bytes for each: names, levels, the cells of lists, and expressions (with the literal that one is). -/
def fixed (each n : Nat) (len : Nat → Nat) (h : ∀ i, len i ≤ each) : Stretch where
  begin := 8
  n := n
  at_ i := each * i
  len := len
  long := each * n
  pos := by decide
  next i _ := by have := h i; show each * i + _ ≤ each * (i + 1); rw [Nat.mul_succ]; omega
  last i hi := by
    have := h i; have := Nat.mul_le_mul_left each (show i + 1 ≤ n from hi); rw [Nat.mul_succ] at this; omega

/-- Whole words of `x` bytes (`string_at`). -/
def words (x : Nat) : Nat := x / 8 * 8

/-- The strings, from a page's start on: 48 bytes for each, and their texts, which lie one after the other in the pack: `begins i` is where the `i`-th one begins there,
and `begins n` where the last one ends (`Cuts::new` has seen to it that each begins at or after the one before, or `proofs/rows-of-a-file` says so: `begins_go_up`). A
string takes a header of 32 bytes, its text and a NUL. -/
def strings (page : Nat) (hp : 0 < page) (n : Nat) (begins : Nat → Nat) (h : ∀ i, begins i ≤ begins (i + 1)) : Stretch where
  begin := page
  n := n
  at_ i := 48 * i + words (begins i)
  len i := 32 + (begins (i + 1) - begins i) + 1
  long := 48 * n + words (begins n) + 8
  pos := hp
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

/-- The values, one right behind the other, each as long as its object is: so many words of 8 bytes do all before the `i`-th one take (`Values::begins`; `proofs/rows-of-a-file` says that they only go up, `begins_go_up`, and that each has as
many as its object takes, `row_is_between`). -/
def values (n : Nat) (begins : Nat → Nat) (h : ∀ i, begins i ≤ begins (i + 1)) : Stretch where
  begin := 8
  n := n
  at_ i := 8 * begins i
  len i := 8 * (begins (i + 1) - begins i)
  long := 8 * begins n
  pos := by decide
  next i _ := by have := h i; omega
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
    omega

/-- With 32 bytes for a string instead of 48 two of them would overlap. -/
example : ¬ 32 * 0 + words 0 + (32 + 8 + 1) ≤ 32 * 1 + words 8 := by decide

/-- Where the `k`-th stretch begins, the first one at `x` or behind it: each right behind the one before it, at a multiple of what it begins at. Behind the last one:
where the region ends. -/
def start : List Stretch → Nat → Nat → Nat
  | s :: _, x, 0 => up s.begin x
  | s :: l, x, k + 1 => start l (up 8 (up s.begin x + s.long)) k
  | [], x, _ => x

theorem le_start : ∀ (l : List Stretch) (x k : Nat), x ≤ start l x k
  | [], _, _ => Nat.le_refl _
  | s :: _, x, 0 => le_up s.pos x
  | s :: l, x, k + 1 => by
    have := le_start l (up 8 (up s.begin x + s.long)) k; have := le_up (r := 8) (by decide) (up s.begin x + s.long); have := le_up s.pos x
    simp only [start]; omega

/-- A thing of the region: its stretch, and its number there. -/
abbrev Thing (l : List Stretch) := { r : Nat × Nat // ∃ s, l[r.1]? = some s ∧ r.2 < s.n }

def Thing.stretch {l : List Stretch} (r : Thing l) : Option Stretch := l[r.1.1]?
/-- Where it lies in the region, and how long it is. -/
def Thing.place {l : List Stretch} (r : Thing l) : Nat := start l 0 r.1.1 + (r.stretch.elim 0 fun s => s.at_ r.1.2)
def Thing.long {l : List Stretch} (r : Thing l) : Nat := r.stretch.elim 0 fun s => s.len r.1.2

theorem after : ∀ {l : List Stretch} {x k k' : Nat} {s : Stretch}, l[k]? = some s → k < k' → start l x k + s.long ≤ start l x k'
  | s' :: l, x, 0, k' + 1, s, h, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    have := le_start l (up 8 (up s'.begin x + s'.long)) k'; have := le_up (r := 8) (by decide) (up s'.begin x + s'.long)
    simp only [start]; omega
  | s' :: l, x, k + 1, k' + 1, s, h, kk => by
    simp only [List.getElem?_cons_succ] at h
    simp only [start]
    exact after h (Nat.lt_of_succ_lt_succ kk)

/-- **No two things of a region have a byte in common,** -/
theorem apart {l : List Stretch} (r r' : Thing l) (ne : r ≠ r') : r.place + r.long ≤ r'.place ∨ r'.place + r'.long ≤ r.place := by
  obtain ⟨⟨k, i⟩, s, hk, hi⟩ := r
  obtain ⟨⟨k', i'⟩, s', hk', hi'⟩ := r'
  simp only at hk hk' hi hi'
  simp only [Thing.place, Thing.long, Thing.stretch, hk, hk', Option.elim]
  rcases Nat.lt_trichotomy k k' with lt | rfl | lt
  · have := after (x := 0) hk lt; have := s.last i hi; left; omega
  · rw [hk] at hk'; cases hk'
    have ne : i ≠ i' := fun e => ne (by subst e; rfl)
    rcases Nat.lt_or_ge i i' with lt | ge
    · have := s.before lt hi'; left; omega
    · have := s.before (show i' < i by omega) hi; right; omega
  · have := after (x := 0) hk' lt; have := s'.last i' hi'; right; omega

/-- and all of them end before the region does. -/
theorem ends {l : List Stretch} (r : Thing l) : r.place + r.long ≤ start l 0 l.length := by
  obtain ⟨⟨k, i⟩, s, hk, hi⟩ := r
  simp only at hk hi
  simp only [Thing.place, Thing.long, Thing.stretch, hk, Option.elim]
  have := after (x := 0) hk (List.getElem?_eq_some_iff.mp hk).1; have := s.last i hi; omega

/-- **A page has texts or other things, and never both:** nothing that lies before the stretch `k` is on a page with anything of it, if that begins a page. So whoever finds
which texts a page points to finds none for a page of texts (`World.Fits.last`). -/
theorem texts_alone : ∀ {l : List Stretch} {z k : Nat} {s : Stretch}, l[k]? = some s → x < start l z k → start l z k ≤ y → x / s.begin < y / s.begin
  | s' :: l, z, 0, s, h, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [start] at hx hy
    exact (Nat.div_lt_iff_lt_mul s'.pos).mpr (Nat.lt_of_lt_of_le hx (Nat.le_trans (by simp only [up]; exact Nat.le_refl _)
      (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le s'.pos).mpr hy))))
  | s' :: l, z, k + 1, s, h, hx, hy => texts_alone (l := l) (by simpa using h) hx hy

/-! ### The numbers from 2^63 to 2^64

A name can end with one, and a literal can be one. It's no scalar, and lies as far into the region's mirror (`Memory`) as the name or the expression lies into the region:
32 bytes, no more than those take. -/

/-- The stretch `s`, but of each thing something else, no longer than `each`. -/
def Stretch.with (s : Stretch) (len : Nat → Nat) (h : ∀ i, len i ≤ s.len i) : Stretch :=
  { s with len, next := fun i hi => by have := s.next i hi; have := h i; omega, last := fun i hi => by have := s.last i hi; have := h i; omega }

/-- What lies in the mirror: of each thing `r` of a region what's `len r` long, no longer than the thing. -/
def mirrored : List Stretch → (Nat → Nat → Nat) → List Stretch
  | [], _ => []
  | s :: l, len => s.with (fun i => min (len 0 i) (s.len i)) (fun _ => Nat.min_le_right ..) :: mirrored l fun k => len (k + 1)

theorem mirrored_start : ∀ (l : List Stretch) (len : Nat → Nat → Nat) (x k : Nat), start (mirrored l len) x k = start l x k
  | [], _, _, _ => rfl
  | _ :: _, _, _, 0 => rfl
  | s :: l, _, x, k + 1 => mirrored_start l _ (up 8 (up s.begin x + s.long)) k

theorem mirrored_get : ∀ (l : List Stretch) (len : Nat → Nat → Nat) (k : Nat),
    (mirrored l len)[k]? = (l[k]?).map fun s => s.with (fun i => min (len k i) (s.len i)) fun _ => Nat.min_le_right ..
  | [], _, _ => by simp [mirrored]
  | _ :: _, _, 0 => rfl
  | s :: l, len, k + 1 => by simpa [mirrored] using mirrored_get l (fun k => len (k + 1)) k

/-- **Each number lies as far into the mirror as its name or expression into the region, and no two of them have a byte in common** (`apart`, of `mirrored`). -/
theorem numbers_lie_there {l : List Stretch} (len : Nat → Nat → Nat) (r : Thing l) :
    ∃ r' : Thing (mirrored l len), r'.1 = r.1 ∧ r'.place = r.place ∧ (len r.1.1 r.1.2 ≤ r.long → r'.long = len r.1.1 r.1.2) := by
  obtain ⟨⟨k, i⟩, s, hk, hi⟩ := r
  have hk' : l[k]? = some s := hk
  have e : (mirrored l len)[k]? = some (s.with (fun i => min (len k i) (s.len i)) fun _ => Nat.min_le_right ..) := by rw [mirrored_get, hk']; rfl
  refine ⟨⟨(k, i), _, e, hi⟩, rfl, ?_, fun h => ?_⟩
  · simp only [Thing.place, Thing.stretch, hk', e, Option.elim, mirrored_start]; rfl
  · simp only [Thing.long, Thing.stretch, hk', e, Option.elim] at h ⊢
    exact Nat.min_eq_left h

/-! ### The pages that are made together -/

/-- `Region::together` with the pages around `p`: `k` of them, from the multiple of `k` on that's at `p` or before it, counted from where the part begins, and as far as
they're in the part, from page `a` up to `b`: the region's objects, its texts, or what it has in the mirror. (One page alone: `k = 1`. How many it is may be another number
each time, for it goes by what can be read there by then; and a page whose word says that somebody makes it, and that nobody opens, is made by whoever waits for it. The code leaves out those at both
ends that can be read by then.) -/
def block (a b k p : Nat) : Nat × Nat := (a + (p - a) / k * k, min (a + (p - a) / k * k + k) b)

theorem block_has (h : 0 < k) (ha : a ≤ p) (hb : p < b) : (block a b k p).1 ≤ p ∧ p < (block a b k p).2 := by
  have := Nat.div_mul_le_self (p - a) k; have := Nat.lt_div_mul_add h (a := p - a)
  simp only [block]; omega
/-- No page of another part is in it, and there are `k` at most. -/
theorem block_in : a ≤ (block a b k p).1 ∧ (block a b k p).2 ≤ b ∧ (block a b k p).2 ≤ (block a b k p).1 + k := by
  simp only [block]; omega
/-- **Each page is in one alone,** of so many: whoever comes for another page of it makes the same ones. -/
theorem block_one (l : (block a b k p).1 ≤ q) (u : q < (block a b k p).2) : block a b k q = block a b k p := by
  have e : (q - a) / k = (p - a) / k := by
    simp only [block] at l u
    refine Nat.div_eq_of_lt_le (by omega) ?_
    rw [Nat.succ_mul]; omega
  simp only [block, e]

/-- **`Region::finish` comes to every page of a part:** its threads take the numbers up to the `b - a` pages' `k`-th part, rounded up, each once, and with the number `i`
the pages from `a + i * k` on, `k` of them, as far as they're in the part. -/
theorem finish_has_all (h : 0 < k) (ha : a ≤ p) (hb : p < b) : ∃ i, i < (b - a + k - 1) / k ∧ a + i * k ≤ p ∧ p < min (a + i * k + k) b := by
  have l := Nat.div_mul_le_self (p - a) k; have u := Nat.lt_div_mul_add h (a := p - a)
  refine ⟨(p - a) / k, ?_, by omega, by omega⟩
  refine (Nat.lt_div_iff_mul_lt h).mpr ?_
  omega

/-! ### What's on a page -/

/-- What's on the byte `x` of the region when the things `rows` have been written into zeros, one after the other, as far as they're on the pages
that are made (`Out::put`, `Out::text`). -/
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
      · right; show (if _ then _ else zero) = _; rw [if_neg no]; exact h

/-- What a page is made of, on its own: of any list that has all things that reach into it, in any order, with any others. -/
def page {l : List Stretch} (bytes : Thing l → Nat → B) (zero : B) (each : Nat) (rows : Nat → List (Thing l)) (p : Nat) (i : Fin each) : B :=
  written bytes zero (rows p) (p * each + i)

/-- **Every object is whole, over however many pages it goes:** its byte `k` is on the page that has that address, whoever made that page and
when, and whatever else is on it. (Of the region's own objects, and of the numbers in its mirror: `mirrored`.) -/
theorem object_is_whole {l : List Stretch} (bytes : Thing l → Nat → B) (zero : B) (each : Nat) (h : 0 < each)
    (rows : Nat → List (Thing l)) (all : ∀ p r, (∃ x, r.place ≤ x ∧ x < r.place + r.long ∧ x / each = p) → r ∈ rows p) (r : Thing l)
    (k : Nat) (hk : k < r.long) :
    page bytes zero each rows ((r.place + k) / each) ⟨(r.place + k) % each, Nat.mod_lt _ h⟩ = bytes r k := by
  show written _ _ _ (_ * each + (r.place + k) % each) = _
  rw [Nat.mul_comm, Nat.div_add_mod]
  exact written_there k hk (.inl (all _ r ⟨r.place + k, by omega, by omega, rfl⟩))

/-! ### The one memory of all regions

`H` bytes has each half of it, whole pages of `P` bytes. The first half has the regions, one right behind the other, as they were opened. The second half has each region's
mirror, as far into it as the region lies into the first one; and from its end downwards a page for each region that nobody can ever read: where a name would be that no
name is. -/

/-- `Memory::take`: the regions so far, the first one first, each by where it begins and how long it is, and one more of `len` bytes. `none` where there's no room. -/
def take (H P : Nat) (rs : List (Nat × Nat)) (len : Nat) : Option (List (Nat × Nat)) :=
  let off := rs.getLast?.elim 0 fun r => r.1 + r.2
  if off + len > H - (rs.length + 1) * P then none else some (rs ++ [(off, len)])

/-- The regions that somebody has got, in whatever order they were asked for. (The code takes whole pages alone, and stops at anything else.) -/
inductive Taken (H P : Nat) : List (Nat × Nat) → Prop where
  | none : Taken H P []
  | more {rs rs' : List (Nat × Nat)} {n : Nat} : Taken H P rs → 0 < n → P ∣ n → take H P rs n = some rs' → Taken H P rs'

/-- What a place of the memory is: the region `i` has it, on this page, as its own or in the mirror; or it's on the page that nobody can ever read there. -/
inductive Has (H P : Nat) (rs : List (Nat × Nat)) (off : Nat) : Nat → Option Nat → Prop where
  | own {i r} : rs[i]? = some r → r.1 ≤ off → off < r.1 + r.2 → Has H P rs off i (some (off / P))
  | mirror {i r} : rs[i]? = some r → H + r.1 ≤ off → off < H + r.1 + r.2 → Has H P rs off i (some (off / P))
  | never {i} : i < rs.length → 2 * H - (i + 1) * P ≤ off → off < 2 * H - i * P → Has H P rs off i none

/-- `Region::has`: whether the page is one of the region's or of these in the mirror. -/
def has (H P : Nat) (r : Nat × Nat) (page : Nat) : Bool :=
  (r.1 / P ≤ page && page < (r.1 + r.2) / P) || (r.1 / P + H / P ≤ page && page < (r.1 + r.2) / P + H / P)

/-- `Memory::region_at`. (`partition_point` finds how many of the first ones begin at the place or before it: they lie one behind the other.) -/
def regionAt (H P : Nat) (rs : List (Nat × Nat)) (off : Nat) : Option (Nat × Option Nat) :=
  let fromEnd := (2 * H - 1 - off) / P
  if fromEnd < rs.length then some (fromEnd, none)
  else
    let i := (rs.takeWhile fun r => decide (r.1 ≤ off % H)).length
    if i = 0 then none else (rs[i - 1]?).bind fun r => if has H P r (off / P) then some (i - 1, some (off / P)) else none

/-- What's so of all regions together. -/
structure Lie (H P : Nat) (rs : List (Nat × Nat)) : Prop where
  whole : ∀ {i : Nat} {r : Nat × Nat}, rs[i]? = some r → 0 < r.2 ∧ P ∣ r.1 ∧ P ∣ r.2
  after : ∀ {i j : Nat} {r r' : Nat × Nat}, i < j → rs[i]? = some r → rs[j]? = some r' → r.1 + r.2 ≤ r'.1
  /-- There's room behind each for the pages that nobody can ever read. -/
  room : ∀ {i : Nat} {r : Nat × Nat}, rs[i]? = some r → r.1 + r.2 + rs.length * P ≤ H

theorem Taken.lie (t : Taken H P rs) : Lie H P rs := by
  induction t with
  | none => exact ⟨by simp, by simp, by simp⟩
  | @more rs rs' len t pos dvd h ih =>
    simp only [take] at h
    split at h
    · cases h
    · rename_i le
      cases h
      -- (where the last one ends)
      have off : ∀ {i : Nat} {r : Nat × Nat}, rs[i]? = some r → r.1 + r.2 ≤ rs.getLast?.elim 0 fun r => r.1 + r.2 := fun {i r} h => by
        have lt := (List.getElem?_eq_some_iff.mp h).1
        cases e : rs.getLast? with
        | none => rw [List.getLast?_eq_none_iff] at e; subst e; simp at h
        | some last =>
          rw [List.getLast?_eq_getElem?] at e
          show _ ≤ last.1 + last.2
          rcases Nat.lt_or_ge i (rs.length - 1) with l | l
          · have := ih.after l h e; have := ih.whole e; omega
          · have : i = rs.length - 1 := by omega
            subst this; rw [h] at e; cases e; exact Nat.le_refl _
      have dvd' : P ∣ rs.getLast?.elim 0 fun r => r.1 + r.2 := by
        cases e : rs.getLast? with
        | none => exact Nat.dvd_zero P
        | some last =>
          rw [List.getLast?_eq_getElem?] at e
          exact Nat.dvd_add (ih.whole e).2.1 (ih.whole e).2.2
      have new {i : Nat} {r : Nat × Nat} (h : (rs ++ [((rs.getLast?.elim 0 fun r => r.1 + r.2), len)])[i]? = some r) :
          rs[i]? = some r ∨ i = rs.length ∧ r = ((rs.getLast?.elim 0 fun r => r.1 + r.2), len) := by
        rcases Nat.lt_or_ge i rs.length with l | l
        · rw [List.getElem?_append_left l] at h; exact .inl h
        · rw [List.getElem?_append_right l] at h
          obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp h
          simp only [List.length_singleton] at lt
          have : i = rs.length := by omega
          subst this
          simp at e
          exact .inr ⟨rfl, e.symm⟩
      refine ⟨fun h => ?_, fun ij h h' => ?_, fun h => ?_⟩
      · rcases new h with h | ⟨_, rfl⟩
        · exact ih.whole h
        · exact ⟨pos, dvd', dvd⟩
      · rcases new h' with h' | ⟨rfl, rfl⟩
        · have := (List.getElem?_eq_some_iff.mp h').1
          rcases new h with h | ⟨rfl, _⟩
          · exact ih.after ij h h'
          · omega
        · rcases new h with h | ⟨rfl, _⟩
          · exact off h
          · omega
      · simp only [List.length_append, List.length_singleton]
        rcases new h with h | ⟨_, rfl⟩
        · have := off h; omega
        · show _ + len + _ ≤ H; omega

/-- The subtraction in `take` doesn't go below 0, whatever was taken before: there's a page of its own in the mirror's half for each region, and one more. -/
theorem Taken.no_less (t : Taken H P rs) (p : P ≤ H) : (rs.length + 1) * P ≤ H := by
  have g := t.lie
  cases e : rs.getLast? with
  | none => rw [List.getLast?_eq_none_iff] at e; subst e; simpa using p
  | some last =>
    rw [List.getLast?_eq_getElem?] at e
    have := g.room e; have := g.whole e; have := Nat.le_of_dvd this.1 this.2.2
    rw [Nat.succ_mul]; omega

theorem point : ∀ {l : List α} {f : α → Bool} {i : Nat} {a : α}, l[i]? = some a → (∀ j b, j ≤ i → l[j]? = some b → f b = true) → (∀ b, l[i + 1]? = some b → f b = false) →
    (l.takeWhile f).length = i + 1
  | b :: l, f, 0, a, _, h, n => by
    rw [List.takeWhile_cons, ite_eq_left (h 0 b (Nat.le_refl _) rfl)]
    cases l with
    | nil => rfl
    | cons c l => rw [List.takeWhile_cons, ite_eq_right (by simp [n c rfl])]; rfl
  | b :: l, f, i + 1, a, e, h, n => by
    rw [List.takeWhile_cons, ite_eq_left (h 0 b (Nat.zero_le _) rfl), List.length_cons]
    exact congrArg (· + 1) (point (by simpa using e) (fun j c hj hc => h (j + 1) c (by omega) (by simpa using hc)) fun c hc => n c (by simpa using hc))

/-- **Each address that somebody has leads to its own region and its own page, and to no other; and one that nobody was given leads to none.** So no two regions have a byte in
common, nor two mirrors, nor a region and a mirror, nor any of them and a page that nobody can ever read. -/
theorem region_at_right (t : Taken H P rs) (hp : 0 < P) (dvd : P ∣ H) (lt : off < 2 * H) : regionAt H P rs off = some (i, x) ↔ Has H P rs off i x := by
  have g := t.lie
  have few := t.no_less (Nat.le_of_dvd (by omega) dvd)
  rw [Nat.succ_mul] at few
  -- (pages and bytes: what begins and ends at a page's start)
  have ge {a b : Nat} (d : P ∣ a) : a / P ≤ b / P ↔ a ≤ b := by
    rw [Nat.le_div_iff_mul_le hp, Nat.div_mul_cancel d]
  have lt' {a b : Nat} (d : P ∣ a) : b / P < a / P ↔ b < a := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.div_mul_cancel d]
  have both {a : Nat} (d : P ∣ a) : a / P + H / P = (H + a) / P := by
    obtain ⟨m, rfl⟩ := dvd
    rw [Nat.mul_add_div hp, Nat.mul_div_cancel_left _ hp, Nat.add_comm]
  constructor
  · intro h
    simp only [regionAt] at h
    split at h
    · rename_i l
      cases h
      have := Nat.div_mul_le_self (2 * H - 1 - off) P; have := Nat.lt_div_mul_add hp (a := 2 * H - 1 - off)
      have : ((2 * H - 1 - off) / P + 1) * P = (2 * H - 1 - off) / P * P + P := Nat.succ_mul ..
      exact .never l (by omega) (by omega)
    · split at h
      · cases h
      · cases e : rs[(rs.takeWhile fun r => decide (r.1 ≤ off % H)).length - 1]? with
        | none => rw [e] at h; cases h
        | some r =>
          rw [e, Option.bind_some] at h
          split at h
          · rename_i o
            cases h
            obtain ⟨-, d1, d2⟩ := g.whole e
            have d3 := Nat.dvd_add d1 d2
            simp only [has, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, both d1, both d3] at o
            rw [ge d1, lt' d3, ge (Nat.dvd_add dvd d1), lt' (Nat.dvd_add dvd d3)] at o
            rcases o with o | o
            · exact .own e o.1 o.2
            · exact .mirror e o.1 (by omega)
          · cases h
  · intro h
    -- (a place of the region `r`, `o` bytes into its half)
    have its {r : Nat × Nat} (e : rs[i]? = some r) (o : off % H < r.1 + r.2) (o' : r.1 ≤ off % H) (l : off + rs.length * P < 2 * H) (h : has H P r (off / P) = true) :
        regionAt H P rs off = some (i, some (off / P)) := by
      have n : ¬ (2 * H - 1 - off) / P < rs.length := Nat.not_lt.mpr ((Nat.le_div_iff_mul_le hp).mpr (by omega))
      have p : (rs.takeWhile fun r => decide (r.1 ≤ off % H)).length = i + 1 := by
        refine point e (fun j b hj hb => ?_) fun b hb => ?_
        · rcases Nat.lt_or_ge j i with lt | ge
          · have := g.after lt hb e; exact decide_eq_true (by omega)
          · have : j = i := by omega
            subst this; rw [hb] at e; cases e; exact decide_eq_true o'
        · have := g.after (Nat.lt_succ_self i) e hb; exact decide_eq_false (by omega)
      simp only [regionAt, ite_eq_right n, p, Nat.add_sub_cancel, e, Option.bind_some, ite_eq_left h]
      rfl
    cases h with
    | never l h1 h2 =>
      have : (i + 1) * P ≤ rs.length * P := Nat.mul_le_mul_right _ l
      have : (i + 1) * P = i * P + P := Nat.succ_mul ..
      have e : (2 * H - 1 - off) / P = i := Nat.div_eq_of_lt_le (by omega) (by omega)
      simp only [regionAt, e, ite_eq_left l]
    | @own r e h1 h2 =>
      have := g.room e
      have m : off % H = off := Nat.mod_eq_of_lt (by omega)
      obtain ⟨-, d1, d2⟩ := g.whole e
      have d3 := Nat.dvd_add d1 d2
      refine its e (by omega) (by omega) (by omega) ?_
      simp only [has, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge d1, lt' d3]
      exact .inl ⟨h1, h2⟩
    | @mirror r e h1 h2 =>
      have := g.room e
      obtain ⟨o, rfl⟩ : ∃ o, off = H + o := ⟨off - H, by omega⟩
      have m : (H + o) % H = o := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨-, d1, d2⟩ := g.whole e
      have d3 := Nat.dvd_add d1 d2
      refine its e (by omega) (by omega) (by omega) ?_
      simp only [has, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, both d1, both d3]
      rw [ge (Nat.dvd_add dvd d1), lt' (Nat.dvd_add dvd d3)]
      exact .inr ⟨h1, by omega⟩

/-- So one that two have is one's twice. -/
theorem one_has_it (t : Taken H P rs) (hp : 0 < P) (dvd : P ∣ H) (lt : off < 2 * H) (a : Has H P rs off i x) (b : Has H P rs off j y) : i = j ∧ x = y := by
  have := ((region_at_right t hp dvd lt).mpr a).symm.trans ((region_at_right t hp dvd lt).mpr b)
  cases this; exact ⟨rfl, rfl⟩

/-- **No two objects of the process have a byte in common,** whichever regions they're of, and whether they lie there or in the mirror. `objs far i`: what the region `i` has, and
(`far`) what it has in the mirror, neither longer than the region (`ends`). -/
theorem objects_apart (t : Taken H P rs) (hp : 0 < P) (dvd : P ∣ H) (objs : Bool → Nat → List Stretch)
    (fit : ∀ far i r, rs[i]? = some r → start (objs far i) 0 (objs far i).length ≤ r.2) {far far' : Bool} {i j : Nat} {r r' : Nat × Nat}
    (a : Thing (objs far i)) (b : Thing (objs far' j)) (ha : rs[i]? = some r) (hb : rs[j]? = some r') (hk : k < a.long) (hk' : k' < b.long)
    (e : (if far then H else 0) + (r.1 + a.place + k) = (if far' then H else 0) + (r'.1 + b.place + k')) : far = far' ∧ i = j ∧ a.1 = b.1 := by
  have g := t.lie
  have := ends a; have := fit far i r ha; have := g.room ha
  have := ends b; have := fit far' j r' hb; have := g.room hb
  have ef : far = far' := by cases far <;> cases far' <;> simp at e ⊢ <;> omega
  subst ef
  have e := Nat.add_left_cancel e
  have mine : Has H P rs (r.1 + a.place + k) i (some ((r.1 + a.place + k) / P)) := .own ha (by omega) (by omega)
  have other : Has H P rs (r.1 + a.place + k) j (some ((r.1 + a.place + k) / P)) := .own hb (by omega) (by omega)
  have h := (one_has_it t hp dvd (by omega) mine other).1
  subst h
  rw [ha] at hb; cases hb
  refine ⟨rfl, rfl, Classical.byContradiction fun ne => ?_⟩
  have := apart a b fun h => ne (congrArg Subtype.val h)
  omega

/-! ### Several processes

A process that comes out of another one by a `fork`, and goes on, has the same memory below the pages, at both places, and a copy of what that one had noted of its regions. If both opened packs, each would give out the same
addresses by itself, and one would write into the pages that the other one reads (md-block, Dec 29, 2026). So only the process that made the memory opens any (`Memory::is_own`). -/

/-- What each process has noted: its regions, the first one first, each with its pack; `none` of one that isn't there yet. `own` is the process that made the memory. -/
inductive Shared {Q D : Type} [DecidableEq Q] (H P : Nat) (own : Q) : (Q → Option (List ((Nat × Nat) × D))) → Prop where
  | begins : Shared H P own (set (fun _ => none) own (some []))
  | opens {f : Q → Option (List ((Nat × Nat) × D))} {rs : List ((Nat × Nat) × D)} {n : Nat} {r : Nat × Nat} (d : D) : Shared H P own f → f own = some rs → 0 < n → P ∣ n →
      take H P (rs.map (·.1)) n = some (rs.map (·.1) ++ [r]) → Shared H P own (set f own (some (rs ++ [(r, d)])))
  | forks {f : Q → Option (List ((Nat × Nat) × D))} {q c : Q} : Shared H P own f → f q ≠ none → f c = none → Shared H P own (set f c (f q))

section
variable {Q D : Type} [DecidableEq Q] {own q q' : Q} {f : Q → Option (List ((Nat × Nat) × D))} {rs rs' : List ((Nat × Nat) × D)}

/-- What a process has noted is what the one that made the memory had noted first. -/
theorem Shared.first (s : Shared H P own f) : ∃ all, f own = some all ∧ Taken H P (all.map (·.1)) ∧ ∀ q rs, f q = some rs → rs <+: all := by
  induction s with
  | begins =>
    refine ⟨[], set_same .., .none, fun q rs h => ?_⟩
    rcases set_cases (fun _ => none) own (some []) q with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at h <;> cases h
    exact List.prefix_refl _
  | @opens f rs n r d _ h pos dvd t ih =>
    obtain ⟨all, e, tk, pre⟩ := ih
    rw [h] at e; cases e
    refine ⟨_, set_same .., by rw [List.map_append]; exact .more tk pos dvd t, fun q rs' h' => ?_⟩
    rcases set_cases f own (some (rs ++ [(r, d)])) q with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at h'
    · cases h'; exact List.prefix_refl _
    · exact (pre q rs' h').trans (List.prefix_append ..)
  | @forks f q c _ h n ih =>
    obtain ⟨all, e, tk, pre⟩ := ih
    refine ⟨all, by rw [set_other _ _ fun e' => by rw [e', n] at e; cases e]; exact e, tk, fun q' rs' h' => ?_⟩
    rcases set_cases f c (f q) q' with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at h'
    · exact pre q rs' h'
    · exact pre q' rs' h'

/-- **Whichever processes have a region at an address, it's one region, of one pack.** So what one of them writes there the other one would have written, too. -/
theorem one_pack (s : Shared H P own f) (a : f q = some rs) (b : f q' = some rs') {i j : Nat} {r r' : Nat × Nat} {d d' : D} (ha : rs[i]? = some (r, d)) (hb : rs'[j]? = some (r', d'))
    (la : r.1 ≤ off) (ua : off < r.1 + r.2) (lb : r'.1 ≤ off) (ub : off < r'.1 + r'.2) : i = j ∧ r = r' ∧ d = d' := by
  obtain ⟨all, _, tk, pre⟩ := s.first
  have get {rs : List ((Nat × Nat) × D)} {i : Nat} {x : (Nat × Nat) × D} (p : rs <+: all) (h : rs[i]? = some x) : all[i]? = some x := by
    obtain ⟨more, rfl⟩ := p
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  have ga := get (pre _ _ a) ha; have gb := get (pre _ _ b) hb
  have g := tk.lie
  have ma : (all.map (·.1))[i]? = some r := by rw [List.getElem?_map, ga]; rfl
  have mb : (all.map (·.1))[j]? = some r' := by rw [List.getElem?_map, gb]; rfl
  have e : i = j := by
    rcases Nat.lt_trichotomy i j with l | e | l
    · have := g.after l ma mb; omega
    · exact e
    · have := g.after l mb ma; omega
  subst e
  rw [ga] at gb; cases gb
  exact ⟨rfl, rfl, rfl⟩
end

/-- Without that rule: a process and its child, each of which opens a pack of its own. Both have it at the first address. -/
example : take 4 1 [] 1 = some [(0, 1)] ∧ ∃ d d' : Bool, d ≠ d' ∧ [((0, 1), d)][0]? = some ((0, 1), d) ∧ [((0, 1), d')][0]? = some ((0, 1), d') := ⟨rfl, true, false, by decide, rfl, rfl⟩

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
#print axioms PagesMadeWhenRead.a_reader_is_answered
#print axioms PagesMadeWhenRead.only_a_writer_is_refused
#print axioms PagesMadeWhenRead.told_when_back
#print axioms PagesMadeWhenRead.told_stays
#print axioms PagesMadeWhenRead.a_writer_is_refused
#print axioms PagesMadeWhenRead.goes_on
#print axioms PagesMadeWhenRead.comes_through
#print axioms PagesMadeWhenRead.back
#print axioms PagesMadeWhenRead.stays
#print axioms PagesMadeWhenRead.Controls.at_once
#print axioms PagesMadeWhenRead.Controls.with_all
#print axioms PagesMadeWhenRead.Controls.without_whole
#print axioms PagesMadeWhenRead.Controls.without_word
#print axioms PagesMadeWhenRead.Controls.without_texts
#print axioms PagesMadeWhenRead.Controls.without_same
#print axioms PagesMadeWhenRead.Controls.without_closed
#print axioms PagesMadeWhenRead.Controls.without_ends
#print axioms PagesMadeWhenRead.Controls.without_told
#print axioms PagesMadeWhenRead.Controls.without_once
#print axioms PagesMadeWhenRead.Known.Good.start
#print axioms PagesMadeWhenRead.Known.Good.step
#print axioms PagesMadeWhenRead.Layout.apart
#print axioms PagesMadeWhenRead.Layout.ends
#print axioms PagesMadeWhenRead.Layout.texts_alone
#print axioms PagesMadeWhenRead.Layout.numbers_lie_there
#print axioms PagesMadeWhenRead.Layout.block_has
#print axioms PagesMadeWhenRead.Layout.block_in
#print axioms PagesMadeWhenRead.Layout.block_one
#print axioms PagesMadeWhenRead.Layout.finish_has_all
#print axioms PagesMadeWhenRead.Layout.object_is_whole
#print axioms PagesMadeWhenRead.Layout.Taken.no_less
#print axioms PagesMadeWhenRead.Layout.region_at_right
#print axioms PagesMadeWhenRead.Layout.one_has_it
#print axioms PagesMadeWhenRead.Layout.objects_apart
#print axioms PagesMadeWhenRead.Layout.one_pack
#print axioms PagesMadeWhenRead.Objects.counts
#print axioms PagesMadeWhenRead.Objects.stores_elsewhere
#print axioms PagesMadeWhenRead.Objects.same_as_today
#print axioms PagesMadeWhenRead.Objects.one_maker
