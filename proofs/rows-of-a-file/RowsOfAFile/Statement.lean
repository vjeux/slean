import RowsOfAFile.ByName
import RowsOfAFile.Hashes
import RowsOfAFile.Gathered
import RowsOfAFile.SameObjects

/-!
# slean's file: whoever reads it gets what was written, and no file does harm (spec 017 DEC-15)

slean has one kind of file (`engines/slean-pack/src/form`): rows of 18 tables, cut into pieces, each packed by itself, and a front that says where they are. It's read a piece at a time, by whoever wants a row, and nothing of it is copied into objects first: so what's proved here is about bytes. The functions that
write them and those that read them stand in this package as Lean functions, each as the table below says, and the theorems are about these.

1. `each_row_is_read`: whoever opens what `of_rows` wrote and asks for a row of any table gets the row that was written, and an error where there's none. So it is with either way to pack, whatever has been written behind the file since, and whatever was in the memory that it's read into.
2. `each_hash_is_found`: whoever looks for a name's hash in one of the two indexes gets each row that has it, all of them, its number and, of a function, its name; also where they go on from one piece to the next, and wherever the search begins (`partitionNear_is`). So does whoever looks for all hashes from one to another.
3. `each_constant_has_its_module`: whoever asks whose a constant is gets the module that has it, and on which level.
4. `any_bytes_do_no_harm`: whatever the bytes of a file are, opening it and asking it for any row gives an error, or a row whose parts in its own table come before it (so nobody who goes from a row to its parts goes on for ever) and of which, if it's an expression, each other number is that of a row that there is: never a
   panic, and never anything else. `found_calm`, `hashed_calm`: nor does looking for a hash panic, or for some. `valueRow_ok`: nor does asking for a value's references from any of them on, also from behind the last one, as whoever makes a part of its object does: they're the same ones then (`refsOn_is`).
   `refMayBe_is`: and whoever asks first whether a value can have one of some kind, and is told no, misses none.
5. `parts_say_all`: where the heads of a module's official files are taken, the module's row says nothing that these don't: its imports, its extra names and the module system as its first one, and each constant and each entry an official file of that level has. So whoever checks a module by its official files checks all
   that an import of it goes by.
6. `packed_comes_back`: what either way to pack gives is unpacked to what it was given, in the one room where its own bytes lie at the end; `packed_is_long_enough`: it's no shorter than a 255th, which the reader asks for before it makes room; `unpacked_ok`: and whatever is unpacked, nothing is written past the room.
7. `it_is_written`: `of_rows` fails for nothing but a piece or a front that's too large, or a value with parts that its kind has none of (`Value.Whole`), which no store makes; `ofRows_whole`: such a one it never writes.
8. `nameHash_right`: whoever asks for a name's hash, which no file says, gets the one that it has by its parts (`Opened.hashOf`; `written_hash`: of a file that was written, by those of the name that was written), whatever others have worked out meanwhile and in whatever order: for all that's kept is right
   (`kept_is_right`). `nameHash_calm`: it comes to an end. `textHash_is`, `hashAfter_is`: and the hash of a text is that text's own, where it was made with those of the other texts in its piece and kept, too.
9. Where a string lies, a list of levels or a value's object, among all of them, by which `proofs/PagesMadeWhenRead.lean` places the objects that are made later: whatever a file is, each begins no earlier than the one before (`begins_go_up`), and has just as much as lies between its own begin and the next one's (`row_is_between`): a
   string as many bytes as it's long, a list as many levels, and a value as many words of 8 bytes as its object takes (`objectWords`). Whoever asks which value's object has a word gets the one that lies there (`valueAt_is`), and the levels of all lists are found by their number among all of them (`listed_is`).
10. `each_module_is_found`: whoever looks for a module by its name's hash gets each that has it. `found_together`: whatever a file is, where one hash finds two modules, both are among those that are looked at for two of one name. `functionOf_is`: a function's number says which module's it is, and its place there. `nameOfConstant_is`, `partHead_is`: whoever asks for a constant's name alone, or for the first three things that an official file's head says, gets what the whole row says.
11. A library's file is made of its modules' own files: their rows are put together, where equal ones are one, and then get other numbers. `library_says_the_same`: **whoever reads the library finds each constant of each module, all of them and in the same order, of the same kind; and what hangs from its name, its type, its value and what else it has, the
   whole term, name or value, is what hangs from these in the module's own file.** So it is with what the official files' heads and the modules' rows name. That holds for whatever files somebody gives it: where a row can't be read, or names one that isn't there, there's an error and no library (`addFile_ok`, `gathered_is_numbered`, `addFile_calm`).
   Of its parts: `intern_good` (one row for one content, behind what it refers to), `merge_ok` (what was gathered is what the files have), `library_is_numbered` (numbering comes to an end, each row's parts before it, each row that somebody names among them), `rows_fit` (so what the writer is given is what 1 asks for), `what_hangs_is_read`. The order of the
   rows doesn't matter for that. `each_group_is_whole`, `constant_in_its_groups`: what a row refers to is in its group or in one before, and a constant's statement, its value and its proof are in the groups that `Group` says.
   `own_rows_fit`: a module's own file is written of its rows as they were put in, and they're what 1 asks for, too, also each group's.
12. `mdata_is`, `syn_is`: a term's metadata and its syntax, which are rows of bytes, are read as they were written; `mdata_gives`, `syn_gives`: and of any bytes an error or some whose numbers are those of rows that there are. `var_low`: a number of varying length has 64 bits, whatever the bytes are, and none is lost on the way.
   `Ref.decode_encode`: a reference that a table of values keeps as a word is that reference.
13. A module's own file is made of Lean's objects (`walk.rs`, `own.rs`), and objects are made of its rows again: by an import, and for its official files. `the_same_objects`: **whoever opens the file and makes the objects of the module's official files again has those that the module had,** each with all that hangs from it: every name, term, constant and entry, every number in it, and what
   Lean keeps beside these. That holds for any objects: where one of them can't be said by rows (a cell, a promise, a closure, a constant with a byte behind its flags), there's an error and no file.
   Of its parts: `walk_goes`: what an object is taken for is what it is; one that looks like a name or an expression, but has something else beside it than its parts make, stays a value like any other (`name_goes`, `level_goes`, `levels_goes`, `mdata_goes`, `syntax_goes`, `expr_goes`). `constant_goes`: of a constant's row comes the constant's object; `module_goes`: so it is with each official file's
   imports, entries, names and constants, in their order, and `numbers_say`: the module's row says of each which constants are its. `PartIs.one`, `RefIs.one`, `ConstIs.one`: a row is one object, whoever makes it.
   Two things about an object are no part of it here, for Lean's runtime makes none that differ in them: a constructor's bytes are those of whole words, the last one filled with 0 (`wholeWords`), and a large number has no digits that are 0 on top, and no sign where it's 0 (`numObj`). Whoever wrote one into the memory himself gets it back so.

What 8 and 9 say of any file they say of one that's open (`Opened.Checked`), and that's each that `openFile` takes (`Known.checked`).

Of each kind of rows by itself, however its numbers are said, near or far, and in each width: `names_are_read`, `exprs_are_read`, `values_are_read`, `texts_are_read`, `lists_are_read`, `levels_are_read`, `constants_are_read`, `parts_are_read`, `index_is_read`. How they're cut into pieces and found again:
`all_follow`, `blocks_follow`, `blocks_short`, `written_are_found`.

## What a step is

`Out` is what a function gives: something, an error, or a panic; every index, every slice and every number that's taken from another one is asked for as Rust does, so what's proved says that none of them panics. A piece's bytes are a list. What's worked out of it is one, too, or words (`Words`), over a room of which nobody knows
what's in it. Numbers are Lean's natural ones, cut wherever the code's have 16, 32 or 64 bits.

A row is asked for alone here, and worked out each time. In `Form` a piece is read and worked out once, for all who ask: that they all get the same is `proofs/RoomForBytes.lean`.

## What it takes for granted, and who sees to that

* **BLAKE3 gives 32 bytes** (`hash`). Nothing else is asked of it: 4 holds for a file whose hashes fit whatever somebody wrote there.
* **The system reads a file's bytes as they are,** and they don't change while it's open (spec 017 FR77: a file is written under another name and renamed). A module's own file is read at once, as far as an import and the terms need, and closed (`held_is`); what lies behind that, its `.ilean`, its C and the proofs that are kept, is read later of the
  file that's at its path then; and so is a piece of a library's file, which stays open, where its descriptor doesn't lead there any more (C code can close it by its number). That's the same one where the piece has the hash that
  the front says: only there it's taken for granted that no two pieces have one hash.
* **What `of_rows` is given (`Given.Right`, `Content.Closed`):** each row's parts come before it, and each number is that of a row. That's 11, of a library's file and of a module's own one. What's taken there is that the store's builder, `Exprs`, `ValueTable` and `ListTable` do what `intern` says: one row for one content, and an error, or the process's
  end with that word, where a table is full; and that whoever puts a row into a module's own file has the numbers that it names from there (`walk.rs`): where he hadn't, whoever asks for the row gets an error, by 4. Each index is sorted; the modules' constants follow each other (`merge::add` puts a module's behind those that are there, and moves its places by as many);
  a group's ends are no less than those of the group before (`Endings`), and all rows are numbered at the end of the last one.
* **What fits:** a table has fewer than 2^32 rows (names no more than 2^31), a piece fewer than 2^32 bytes, all strings together and all lists of levels too, all values' objects fewer words of 8 bytes, and a value no more than 2^28 references. The writer gives an error where one of these but the last isn't so (the store ends the process before it has 2^31 names or strings); a value with more is written, and
  whoever reads it gets an error.
* **Of objects (13):** what the types of Rust say of a word, a tag and a number's digits (`Graph.Typed`); that who asks twice what an object is gets one answer; that a walk comes to an end (`rounds`: a loop has so many, and where they aren't enough nothing is said), which it does where no object holds itself: in a file each lies behind those that it holds (`check_child`). In memory a cell, a promise or a
  closure can hold itself, into which nobody looks here, and a task can, by way of a cell: that's an error (`Round`), and here there are never enough rounds. And that who makes a row of an object and who makes an object of the row ask the same functions for a name's hash, a level's word and an expression's (`Beside`: `slean_base::names`, `slean_base::term_data`): what they give isn't asked, but that two numbers have different digits (`proofs/big-numbers`).
* **What's in the other rows of bytes:** a string, a natural number from 2^64 on, a module's `.ilean`, its C, a proof that's kept: here it's bytes, and they come back. What they say isn't modelled.

## What isn't here

* Of objects: how many equal ones there are (in the file each is there once), which place each has in an official file, and how that file is written (`writer.rs`; `proofs/FileInPieces.lean`: in pieces it's the same); that an import leaves a term, an entry or a constant for later (`proofs/PagesMadeWhenRead.lean`); and v4.37's two trees of a module's names, which are made anew. That
  `Name.hash` and the words are official Lean's is asked of whole files: what comes back is what Lean wrote, byte for byte.
* In which order a library's constants are numbered, and which of its entries go into the group of those that aren't asked by name (`LEFT_TO_WHO_ASKS`): that's a matter of time alone, by 11.
* What stands for a module's official files (`sums.rs`, `Form::part_sums_are_right`), and that the file's identity and the makers' names are texts of the right form.
* What stands behind the pieces (`behind.rs`), but that nobody who reads the rows sees it.
* That a row of a made-up file is the same in each process: what a piece is worked out in may have held something before, and here nothing says that a made-up piece can't show it. (Within a process it's worked out once, and so the same for all.)

## Whether the model is the code

Each function was read against the code (the table). And `Tie.lean` asks it of real files: the model opens a file that slean wrote, reads each row of it, and writes a file of these rows. That has to be the first one, byte for byte. `a_file_is_the_proofs_own` (`engines/slean-pack/tests/form.rs`) does that on every push with
modules of Lean's library, as files of their own and as a library. And the model of what makes a module's own file of its objects goes through the official files that official Lean wrote of these modules (`OfLean.lean`): it has to come to the rows of slean's file, in the same order, and to the same constants, heads and numbers of the module.

| here | in the code | as read |
|---|---|---|
| `MAGIC` | `engines/slean-pack/src/form/layout.rs` `MAGIC` | `ac1b9157` |
| 64 in `openFile` | `engines/slean-pack/src/form/layout.rs` `HEAD` | `fe0f536f` |
| `putHead` | `engines/slean-pack/src/form/layout.rs` `KIND_AT` | `834a8864` |
| `putHead` | `engines/slean-pack/src/form/layout.rs` `FLAGS_AT` | `9ffbde5c` |
| `putHead`, `openFile` | `engines/slean-pack/src/form/layout.rs` `FRONT_LENGTH_AT` | `9441550b` |
| `putHead`, `openFile` | `engines/slean-pack/src/form/layout.rs` `WRITER_AT` | `dee4add8` |
| `putHead`, `putFile`, `openFile` | `engines/slean-pack/src/form/layout.rs` `IDENTITY_AT` | `70d4d5c1` |
| 2^16 in `Content.isLong`, `sizesLoop` | `engines/slean-pack/src/form/layout.rs` `MOST_UNPACKED` | `78b096ae` |
| 255 in `beginsLoop` | `engines/slean-pack/src/form/layout.rs` `MOST_FROM_ONE` | `7010d317` |
| `kindOf`, and each table's number | `engines/slean-pack/src/form/layout.rs` `Table` | `e2a3abc2` |
| `TABLES` | `engines/slean-pack/src/form/layout.rs` `TABLES` | `26b57ac7` |
| `allTables`: by their numbers | `engines/slean-pack/src/form/layout.rs` `ALL_TABLES` | `68724bac` |
| the groups in `Endings`, `rowsIn`, `isWhole` | `engines/slean-pack/src/form/layout.rs` `Group` | `e2320396` |
| 255 in `Endings`, `rowsIn` | `engines/slean-pack/src/form/layout.rs` `REST` | `249ca00c` |
| `Arr.what`, `Slots` | `engines/slean-pack/src/form/layout.rs` `Array` | `c3e673d3` |
| `putArrRow`, `frontLoop` | `engines/slean-pack/src/form/layout.rs` `ArrayRow` | `82bac84a` |
| 12 in `putFront`, `frontLoop` | `engines/slean-pack/src/form/layout.rs` `ARRAY_ROW` | `697fce5d` |
| `RunRow` | `engines/slean-pack/src/form/layout.rs` `RunRow` | `682c2af4` |
| 12 in `openFront` | `engines/slean-pack/src/form/layout.rs` `RUN_ROW` | `51f8c7b1` |
| `PieceRow` | `engines/slean-pack/src/form/layout.rs` `PieceRow` | `c6feffb6` |
| 24 in `openFront` | `engines/slean-pack/src/form/layout.rs` `PIECE_ROW` | `db2f7294` |
| `padded` | `engines/slean-pack/src/form/layout.rs` `padded` | `d9593b33` |
| `putNumber` | `engines/slean-pack/src/form/layout.rs` `put_number` | `2ddf389d` |
| `number` | `engines/slean-pack/src/form/layout.rs` `number` | `c511be4e` |
| `folded` | `engines/slean-pack/src/form/layout.rs` `folded` | `99f13428` |
| `unfolded` | `engines/slean-pack/src/form/layout.rs` `unfolded` | `54d46d1d` |
| `SHORT`, `LONG`, `ofKind`, `width` | `engines/slean-pack/src/form/layout.rs` `far` | `c973cd3e` |
| `Said.class_` | `engines/slean-pack/src/form/layout.rs` `class` | `93608925` |
| the numbers in `exprRowOf`, `exprOf`, `otherOf`; `NAME` | `engines/slean-pack/src/form/layout.rs` `expr` | `0b3f0a21` |
| `Ref.kind`, `most`, `valueWidth`, `Shape`, `GIVEN`, `RARE`, `EACH`, `ALL`, `MIXED`, `KINDS`, `objectWords`; 2^28 in `valueSize` | `engines/slean-pack/src/form/layout.rs` `value` | `d63c3079` |
| the numbers in `levelNumbers`, `levelOf` | `engines/slean-pack/src/form/layout.rs` `level` | `66a67e00` |
| 6 columns | `engines/slean-pack/src/form/layout.rs` `constant` | `d6ffe9d1` |
| 7 columns | `engines/slean-pack/src/form/layout.rs` `part` | `d8f3900b` |
| 16 numbers and 32 bytes, and which one says what: `moduleRow`, `levelsOf`, `saysOf`, `saidOnce`; `SHOWN` | `engines/slean-pack/src/form/layout.rs` `module` | `3309cf9a` |
| the numbers in `nameRowOf`, `nameOf` | `engines/slean-pack/src/form/layout.rs` `name` | `c4cfbaeb` |
| `EVERY` | `engines/slean-pack/src/form/rows.rs` `EVERY` | `da1e0ae3` |
| `SPARE` | `engines/slean-pack/src/form/rows.rs` `SPARE` | `7d216d0e` |
| `wordOf 4`, `Words.get` | `engines/slean-pack/src/form/rows.rs` `u32_at` | `57dd9b5a` |
| `wordOf 8`, `Words.get` | `engines/slean-pack/src/form/rows.rs` `u64_at` | `1f84f5be` |
| `wordAt` | `engines/slean-pack/src/form/rows.rs` `word_at` | `41a9254d` |
| `set`, `Words.set` | `engines/slean-pack/src/form/rows.rs` `set32` | `36220a07` |
| `set`, `Words.put` | `engines/slean-pack/src/form/rows.rs` `set64` | `4b1a07da` |
| 0, where each reading begins | `engines/slean-pack/src/form/rows.rs` `Read::new` | `7fb429b6` |
| `readNumber` | `engines/slean-pack/src/form/rows.rs` `Read::number` | `76e4bdb3` |
| `readCount` | `engines/slean-pack/src/form/rows.rs` `Read::count` | `8a04a0dc` |
| `far32`, `groups32`, `group32` | `engines/slean-pack/src/form/rows.rs` `Read::far32` | `bab360e9` |
| `far64`, `far64From` | `engines/slean-pack/src/form/rows.rs` `Read::far64` | `54c5b490` |
| `own` | `engines/slean-pack/src/form/rows.rs` `Read::bytes` | `173d91ad` |
| the last line of each `…Work` | `engines/slean-pack/src/form/rows.rs` `Read::is_done` | `804577bd` |
| `lowest` | `engines/slean-pack/src/form/rows.rs` `LOWEST` | `e4a98b76` |
| `nextBytes` | `engines/slean-pack/src/form/rows.rs` `Numbers::bytes` | `9146abab` |
| `far64At` | `engines/slean-pack/src/form/rows.rs` `Numbers::far` | `f850896a` |
| `next64` | `engines/slean-pack/src/form/rows.rs` `Numbers::next` | `06242c96` |
| `nextBefore` | `engines/slean-pack/src/form/rows.rs` `Numbers::before` | `e6b06cb8` |
| `far32At` | `engines/slean-pack/src/form/rows.rs` `Numbers::far32` | `531244f2` |
| `next32` | `engines/slean-pack/src/form/rows.rs` `Numbers::next32` | `ae898f2f` |
| `exprLength` | `engines/slean-pack/src/form/rows.rs` `expr_lengths` | `69c672da` |
| `lengthOf` | `engines/slean-pack/src/form/rows.rs` `EXPR_LENGTHS` | `bcccccda` |
| 4 in `exprFarAt` | `engines/slean-pack/src/form/rows.rs` `EXPR_HEAD` | `5d152e23` |
| `exprFarAt` | `engines/slean-pack/src/form/rows.rs` `Exprs::far_at` | `90f4d3fd` |
| `exprSize` | `engines/slean-pack/src/form/rows.rs` `Exprs::size` | `9d53ea88` |
| `exprWork` | `engines/slean-pack/src/form/rows.rs` `Exprs::work` | `e2223343` |
| `exprRow`, `exprOf` | `engines/slean-pack/src/form/rows.rs` `Exprs::row` | `eb3c633f` |
| `REFS` | `engines/slean-pack/src/form/rows.rs` `REFS` | `4bf0c064` |
| `PARTS` | `engines/slean-pack/src/form/rows.rs` `PARTS` | `578b70b0` |
| `COUNTED` | `engines/slean-pack/src/form/rows.rs` `COUNTED` | `27e90c16` |
| `howOf` | `engines/slean-pack/src/form/rows.rs` `how` | `dc24a184` |
| `long` | `engines/slean-pack/src/form/rows.rs` `long` | `2d3d9b99` |
| `given` | `engines/slean-pack/src/form/rows.rs` `Counted::count` | `c6abec9f` |
| `Counted.read` | `engines/slean-pack/src/form/rows.rs` `Counted::read` | `8b6f25d0` |
| `wordsOf` | `engines/slean-pack/src/form/rows.rs` `words` | `a2068346` |
| `valueFar`, `farCounts` | `engines/slean-pack/src/form/rows.rs` `Values::far` | `3e8250a2` |
| `valueSize` | `engines/slean-pack/src/form/rows.rs` `Values::size` | `404b4f88` |
| `valueWork` | `engines/slean-pack/src/form/rows.rs` `Values::work` | `c92793aa` |
| `valuesBefore`, `overRows` | `engines/slean-pack/src/form/rows.rs` `Values::before` | `075c5e0a` |
| `valueBegins` | `engines/slean-pack/src/form/rows.rs` `Values::begins` | `876b274e` |
| `valueHolding`, `holdingLoop` | `engines/slean-pack/src/form/rows.rs` `Values::holding` | `00d82198` |
| `valueRow` | `engines/slean-pack/src/form/rows.rs` `Values::row` | `d31edf20` |
| `Words.get` in `refFar` | `engines/slean-pack/src/form/rows.rs` `References::word` | `46cb590e` |
| `refMayBe` | `engines/slean-pack/src/form/rows.rs` `References::may_be` | `728e4f5a` |
| `refNumber` | `engines/slean-pack/src/form/rows.rs` `References::number_at` | `f324d293` |
| `refGet` | `engines/slean-pack/src/form/rows.rs` `References::get` | `eb7f9db9` |
| `refsOn`, `refsFrom`; `refsAll`: from the first one on (`refsOn_zero`) | `engines/slean-pack/src/form/rows.rs` `References::one_by_one_from` | `cc0769d1` |
| the same, with `earlierAll`: what `each_row_is_read` says of a value's references | `engines/slean-pack/src/raw.rs` `ValueView::fields_from` | `5ffd48bb` |
| `earlierAll` | `engines/slean-pack/src/raw.rs` `ValueView::earlier` | `122ef35e` |
| `refRead`, `refKind`, `refOf` | `engines/slean-pack/src/form/rows.rs` `References::read` | `820e5290` |
| `nameSize`, `nameWork`, `nameAt` | `engines/slean-pack/src/form/rows.rs` `names` | `ecd7e341` |
| `textWork`, `textBegins`, `textRow` | `engines/slean-pack/src/form/rows.rs` `texts` | `5ba155ae` |
| `columnsWork` | `engines/slean-pack/src/form/rows.rs` `columns` | `2a851d35` |
| `listSize`, `listWork`, `listBegins`, `listNumbers` | `engines/slean-pack/src/form/rows.rs` `lists` | `f8189808` |
| `indexSize`, `indexWork` | `engines/slean-pack/src/form/rows.rs` `index` | `32aa860b` |
| `foundAt`: `rows` words two by two, and the names behind them | `engines/slean-pack/src/form/rows.rs` `Rows::of` | `a40ec395` |
| `rows` in `foundAt` | `engines/slean-pack/src/form/rows.rs` `Rows::len` | `112ce096` |
| `foundAt` | `engines/slean-pack/src/form/rows.rs` `Rows::get` | `72f2c536` |
| `near` | `engines/slean-pack/src/form/rows.rs` `index::near` | `1bd5be13` |
| `firstWith` | `engines/slean-pack/src/form/rows.rs` `Rows::first` | `5ad68dd9` |
| `withFound`, `takeFound` | `engines/slean-pack/src/form/rows.rs` `Rows::with` | `b05ad2f3` |
| 11 in `Arrs` | `engines/slean-pack/src/form/read.rs` `ARRAYS` | `c80ebdcd` |
| `ENTRIES` | `engines/slean-pack/src/form/read.rs` `ENTRIES` | `58931ce5` |
| 12 in `newRows` | `engines/slean-pack/src/form/read.rs` `MARKED` | `e5035567` |
| 64 in `beginsLoop`, `beginOf` | `engines/slean-pack/src/form/read.rs` `STEP` | `c34a4780` |
| 3 columns | `engines/slean-pack/src/form/read.rs` `LEVEL_COLUMNS` | `48166c07` |
| `frontNew` | `engines/slean-pack/src/form/read.rs` `Front::new` | `37f863e3` |
| `Slots.array` | `engines/slean-pack/src/form/read.rs` `Front::array` | `b2fe46bf` |
| `Slots.array`, of the table 0 | `engines/slean-pack/src/form/read.rs` `Front::alone` | `7751853b` |
| `runRow` | `engines/slean-pack/src/form/read.rs` `run` | `c3f177dc` |
| `pieceRow` | `engines/slean-pack/src/form/read.rs` `piece` | `f9aeb701` |
| `roomFor` | `engines/slean-pack/src/form/read.rs` `room_for` | `4b4b2c4c` |
| `runsLoop` | `engines/slean-pack/src/form/read.rs` `Rows::runs` | `defc7fd0` |
| `newRows` | `engines/slean-pack/src/form/read.rs` `Rows::new` | `d3505c61` |
| `Rows.pieces` | `engines/slean-pack/src/form/read.rs` `Rows::pieces` | `72c2a3fa` |
| `rowAt` | `engines/slean-pack/src/form/read.rs` `Rows::at` | `39079212` |
| `firstOf` | `engines/slean-pack/src/form/read.rs` `Rows::first_of` | `e58244b6` |
| `openFile`, `openFront`, `eachOnce` | `engines/slean-pack/src/form/read.rs` `Form::open` | `974f0ce6` |
| the end of `openFront`: `beginsRight`, `modulesLoop` | `engines/slean-pack/src/form/read.rs` `Form::has_its_arrays` | `e4a8f62b` |
| `Rows.n` | `engines/slean-pack/src/form/read.rs` `Form::rows` | `b85f550c` |
| how many `Known.modules` are | `engines/slean-pack/src/form/read.rs` `Form::modules` | `4089bacb` |
| `Opened.ask`: its first two lines | `engines/slean-pack/src/form/read.rs` `Form::at` | `45cfd38d` |
| `Opened.bytes` | `engines/slean-pack/src/form/read.rs` `Form::piece` | `55ed06df` |
| `Known.opened`: `bytes`; `beginOf` | `engines/slean-pack/src/form/read.rs` `Form::unpack` | `9f987c3e` |
| `readPiece`, `pieceOf` | `engines/slean-pack/src/form/read.rs` `Form::read_piece` | `c48db3e7` |
| `Opened.ask` | `engines/slean-pack/src/form/read.rs` `Form::row` | `af66cf31` |
| `Opened.ask`, `Opened.whole` | `engines/slean-pack/src/form/read.rs` `Form::whole` | `b66fc9c9` |
| `Opened.ask`: `kindOf`, `Opened.its` | `engines/slean-pack/src/form/read.rs` `Form::work` | `f5903fcd` |
| `nameRight` | `engines/slean-pack/src/form/read.rs` `Form::name` | `1752e459` |
| `Opened.ask` | `engines/slean-pack/src/form/read.rs` `Form::expr` | `d8d764c5` |
| `Opened.ask` | `engines/slean-pack/src/form/read.rs` `Form::value` | `64270253` |
| `levelAt`, `levelOf` | `engines/slean-pack/src/form/read.rs` `Form::level` | `24d1d4e3` |
| `Opened.ask` | `engines/slean-pack/src/form/read.rs` `Form::bytes_of` | `44bd7269` |
| `Opened.ask` | `engines/slean-pack/src/form/read.rs` `Form::list` | `8a0247aa` |
| `Opened.ask` | `engines/slean-pack/src/form/read.rs` `Form::text` | `7a3cd31f` |
| `constAt` | `engines/slean-pack/src/form/read.rs` `Form::constant` | `a7c39147` |
| `nameOfConstant` | `engines/slean-pack/src/form/read.rs` `Form::name_of_constant` | `2618d9ec` |
| `moduleOf` | `engines/slean-pack/src/form/read.rs` `Form::module_of` | `7d16c568` |
| `moduleWord` | `engines/slean-pack/src/form/read.rs` `Form::module_word` | `4251a289` |
| `levelsOf`, `saysOf` | `engines/slean-pack/src/form/read.rs` `Form::module` | `296df6d6` |
| `partAt` | `engines/slean-pack/src/form/read.rs` `Form::parts` | `7f7e24e5` |
| `partHead` | `engines/slean-pack/src/form/read.rs` `Form::part_heads` | `fa63b6e2` |
| `saidOnce`, `saidOnceAll` | `engines/slean-pack/src/form/read.rs` `Form::is_said_once` | `5aa35764` |
| `partitionNear`: `upFrom`, `downFrom` | `engines/slean-pack/src/form/read.rs` `partition_near` | `a82471d2` |
| `Opened.whole` in `Opened.foundLoop`: of the piece `firstOf` says | `engines/slean-pack/src/form/read.rs` `Form::index_rows` | `938fd2ee` |
| `Opened.found`, `Opened.foundLoop` | `engines/slean-pack/src/form/read.rs` `Form::found` | `412f3a1e` |
| `Opened.hashed`, `Opened.foundLoop` | `engines/slean-pack/src/form/read.rs` `Form::hashed` | `e6dfcdcc` |
| `partition` | `engines/slean-pack/src/form/read.rs` `partition` | `3fb67d37` |
| `withHash`: of the modules, in `modulesOf` | `engines/slean-pack/src/form/read.rs` `with` | `0fc43580` |
| `margin` | `engines/slean-pack/src/form/lz4.rs` `margin` | `4bc5aa4e` |
| 4 in `unpackLoop` | `engines/slean-pack/src/form/lz4.rs` `SHORTEST` | `9c5a4c79` |
| 16 in `copyPlain`, `stepsLoop` | `engines/slean-pack/src/form/lz4.rs` `STEP` | `7c802705` |
| `unpacked` | `engines/slean-pack/src/form/lz4.rs` `unpack` | `80942ad3` |
| `unpackLoop` | `engines/slean-pack/src/form/lz4.rs` `unpacked` | `cd13f159` |
| `copyWithin` | `engines/slean-pack/src/form/lz4.rs` `step` | `a7cb2e86` |
| `readLength` | `engines/slean-pack/src/form/lz4.rs` `length` | `0224aebb` |
| 4 in `quickLoop`, `Match` | `engines/slean-pack/src/form/lz4_pack.rs` `SHORTEST` | `9c5a4c79` |
| 65,535 in `quickLoop`, `lookLoop` | `engines/slean-pack/src/form/lz4_pack.rs` `FARTHEST` | `d8660dc4` |
| 5 in `quick`, `best` | `engines/slean-pack/src/form/lz4_pack.rs` `END` | `06ea7fe6` |
| 12 in `quick`, `best` | `engines/slean-pack/src/form/lz4_pack.rs` `NO_START` | `b5f6ca32` |
| `four` | `engines/slean-pack/src/form/lz4_pack.rs` `four` | `8c4a682a` |
| `same` | `engines/slean-pack/src/form/lz4_pack.rs` `same` | `610ff903` |
| `more` | `engines/slean-pack/src/form/lz4_pack.rs` `more` | `ac9ab83e` |
| `putLength` | `engines/slean-pack/src/form/lz4_pack.rs` `put_length` | `481fd30c` |
| `putSeq` | `engines/slean-pack/src/form/lz4_pack.rs` `put` | `b8ff4c00` |
| `best` | `engines/slean-pack/src/form/lz4_pack.rs` `best` | `fe2dd5d7` |
| `quick` | `engines/slean-pack/src/form/lz4_pack.rs` `quick` | `b5954288` |
| `shiftOf` | `engines/slean-pack/src/form/write.rs` `shift` | `5e734135` |
| `done` | `engines/slean-pack/src/form/write.rs` `Far::done` | `b1dc6f6c` |
| `putFar` | `engines/slean-pack/src/form/write.rs` `Far::put` | `5d2e9b92` |
| `putAll` | `engines/slean-pack/src/form/write.rs` `Far::put_all` | `a69229fe` |
| `place` | `engines/slean-pack/src/form/write.rs` `Far::place` | `f473021a` |
| `Said.put`, `saidOf` | `engines/slean-pack/src/form/write.rs` `Far::put_place` | `2cd64d9c` |
| `Said.plain` | `engines/slean-pack/src/form/write.rs` `Said::plain` | `8c3a1498` |
| `Said.before` | `engines/slean-pack/src/form/write.rs` `Said::before` | `0fa46c99` |
| `Said.class_` | `engines/slean-pack/src/form/write.rs` `Said::class` | `94bef82c` |
| `Said.put` | `engines/slean-pack/src/form/write.rs` `Said::put` | `1aa3d14f` |
| `Said.gather` | `engines/slean-pack/src/form/write.rs` `Said::gather` | `434df6bb` |
| `Content.count` | `engines/slean-pack/src/form/write.rs` `Source::count` | `3958e5f6` |
| `Content.count`: fewer than 2^32, which `of_rows` asks | `engines/slean-pack/src/form/write.rs` `Source::length` | `3e88e273` |
| `ofRows`: a front has fewer than 2^32 bytes | `engines/slean-pack/src/form/write.rs` `length_of_front` | `ddeec8b4` |
| `Content.piece` | `engines/slean-pack/src/form/write.rs` `Source::piece` | `0b78fbc9` |
| `putNames` | `engines/slean-pack/src/form/write.rs` `Source::names` | `0d779dcb` |
| `putExprs` | `engines/slean-pack/src/form/write.rs` `Source::exprs` | `12396d6a` |
| `putValues` | `engines/slean-pack/src/form/write.rs` `Source::values` | `7f781271` |
| `levelNumbers` | `engines/slean-pack/src/form/write.rs` `Source::level` | `2fb385de` |
| `constNumbers` | `engines/slean-pack/src/form/write.rs` `Source::constant` | `8b7cf097` |
| `partNumbers` | `engines/slean-pack/src/form/write.rs` `Source::part` | `ee233a9e` |
| `shapeOf` | `engines/slean-pack/src/form/write.rs` `shape` | `9d0922dd` |
| `Ref.kind` | `engines/slean-pack/src/form/write.rs` `kind_of` | `59456bd7` |
| `putTexts` | `engines/slean-pack/src/form/write.rs` `bytes_rows` | `d2a6b6e6` |
| `putLists` | `engines/slean-pack/src/form/write.rs` `lists_rows` | `aabc146d` |
| `putColumns` | `engines/slean-pack/src/form/write.rs` `columns` | `18cc1397` |
| `putIndex` | `engines/slean-pack/src/form/write.rs` `index_rows` | `b0bdbba4` |
| `halves`, `packPiece` | `engines/slean-pack/src/form/write.rs` `pieces` | `c87c6b50` |
| `IN_A_GROUP` | `engines/slean-pack/src/form/write.rs` `IN_A_GROUP` | `d380c3fb` |
| `hash` in `putFile` | `engines/slean-pack/src/form/write.rs` `identity` | `4460b648` |
| `ofRows`: `rowsIn`, `isWhole`, `stretches`, `piecesOf`, `putFile` | `engines/slean-pack/src/form/write.rs` `of_rows` | `f792b7c9` |
| `addPiece`, `putPieceRow` | `engines/slean-pack/src/form/write.rs` `Front::piece` | `6221450b` |
| `putRuns`, `firstRows`, `arraysOf`, `inOrder`, `putFront` | `engines/slean-pack/src/form/write.rs` `Front::bytes` | `04e00412` |
| a file's length in `openFile`, `openFront` | `engines/slean-pack/src/form/read.rs` `Bytes::size` | `17a32dae` |
| `get` of the file | `engines/slean-pack/src/form/read.rs` `Bytes::read_whole_at` | `25432daf` |
| `held_is` | `engines/slean-pack/src/form/read.rs` `Own::has` | `f30d80cb` |
| `held_is`, or of the file at the path | `engines/slean-pack/src/form/read.rs` `Own::read_of_the_file` | `4877860e` |
| `held_is`: the same of a module's own file, or of what was read of it before it was closed | `engines/slean-pack/src/form/read.rs` `Own::read_whole_at` | `f0b793cf` |
| `held_is`: what's read of it then | `engines/slean-pack/src/form/read.rs` `Own::hold` | `be4027bb` |
| the same: from the first piece on, as far as an import and the terms need | `engines/slean-pack/src/form/read.rs` `Form::hold` | `ec547b10` |
| `openFile`: no piece is read yet | `engines/slean-pack/src/form/read.rs` `Form::of` | `b08bad83` |
| the same, once more | `engines/slean-pack/src/form/read.rs` `Form::again` | `1858844a` |
| which table is asked for | `engines/slean-pack/src/form/read.rs` `table` | `e921fd69` |
| `Opened.checks` | `engines/slean-pack/src/terms.rs` `ExprChecks::expr` | `dc7625f5` |
| `Opened.checks` | `engines/slean-pack/src/terms.rs` `ExprChecks::name` | `d299c815` |
| `Opened.checks` | `engines/slean-pack/src/terms.rs` `ExprChecks::level` | `f6ce573b` |
| `Opened.checks` | `engines/slean-pack/src/terms.rs` `ExprChecks::levels` | `300a529b` |
| `Opened.checks` | `engines/slean-pack/src/terms.rs` `ExprChecks::nat` | `c0aab020` |
| `Opened.checks` | `engines/slean-pack/src/terms.rs` `ExprChecks::str` | `c1810c1c` |
| `Opened.checks` | `engines/slean-pack/src/terms.rs` `ExprChecks::mdata` | `00e124b3` |
| `Opened.checks` | `engines/slean-pack/src/terms.rs` `TermTables::check_row` | `bd34b236` |
| `left` in `hashAlone`: it's counted by so many | `engines/slean-pack/src/form/read.rs` `MANY` | `49e70598` |
| `many` in `nameHash` | `engines/slean-pack/src/form/read.rs` `ALONE` | `e35e8d2d` |
| `nameHash` | `engines/slean-pack/src/form/read.rs` `Form::name_hash` | `18183b1a` |
| `Looks` | `engines/slean-pack/src/form/read.rs` `Form::known_hash` | `3a201acc` |
| `makeHashes` | `engines/slean-pack/src/form/read.rs` `Form::make_hashes` | `c4197afd` |
| `Kept`: which piece's they are | `engines/slean-pack/src/form/read.rs` `Form::room_of_hashes` | `71cf9951` |
| `hashAlone`, `goUp`, `goDown` | `engines/slean-pack/src/form/read.rs` `Form::hash_alone` | `74aa0240` |
| `hashPieces` | `engines/slean-pack/src/form/read.rs` `Form::hash_of_long` | `3379335f` |
| `Opened.hashAfter` | `engines/slean-pack/src/form/read.rs` `Form::hash_after` | `c9661232` |
| `Opened.textHash` | `engines/slean-pack/src/form/read.rs` `Form::text_hash` | `a1aa7b7a` |
| the same: whose texts' they are, a place for each piece of texts, before those of the names | `engines/slean-pack/src/form/read.rs` `Form::room_of_text_hashes` | `34548bd6` |
| `LONG_TEXT` | `engines/slean-pack/src/form/read.rs` `LONG` | `c664b06f` |
| `Opened.textHash`, for who makes the names' objects | `engines/slean-pack/src/terms.rs` `TermTables::str_hash` | `58a9c00b` |
| `Opened.beginsAt` | `engines/slean-pack/src/form/read.rs` `Form::begins` | `ad90d94a` |
| `Opened.beginsAt`, of the strings | `engines/slean-pack/src/form/read.rs` `Form::text_begins` | `2952cfb1` |
| `Opened.beginsAt`, of the lists of levels | `engines/slean-pack/src/form/read.rs` `Form::level_list_begins` | `4547bdd1` |
| `Opened.beginsAt`, of the values | `engines/slean-pack/src/form/read.rs` `Form::value_begins` | `a7d68952` |
| `Opened.valueAt` | `engines/slean-pack/src/form/read.rs` `Form::value_at` | `7b952db5` |
| the same, in bytes: eight times as many | `engines/slean-pack/src/raw.rs` `Values::at` | `d1099b28` |
| `objectWords`, of a row: how long its object is | `engines/slean-pack/src/raw.rs` `ValueView::object_length` | `5eeda9f6` |
| `Opened.listedLevel` | `engines/slean-pack/src/form/read.rs` `Form::listed_level` | `2a978cd5` |
| `modulesOf` | `engines/slean-pack/src/form/read.rs` `Form::modules_of` | `fe59b356` |
| `alike` | `engines/slean-pack/src/form/read.rs` `Form::alike` | `7fd4b558` |
| `moduleOfFunction` | `engines/slean-pack/src/form/read.rs` `Form::module_of_function` | `dec5375b` |
| `functionOf` | `engines/slean-pack/src/form/read.rs` `Form::function` | `90ed8651` |
| `codeOf`: whose functions it asks for, once | `engines/slean-pack/src/form/read.rs` `Form::functions_of` | `100df184` |
| `numbersOfFunctions` | `engines/slean-pack/src/form/read.rs` `Form::numbers_of_functions` | `8520c7a8` |
| `Order.at_`: 2^32 - 1 | `engines/slean-pack/src/form/order.rs` `UNASKED` | `61131960` |
| `RawRow.refers` | `engines/slean-pack/src/form/order.rs` `Asks::refers` | `35e9616c` |
| `Syn.refers` | `engines/slean-pack/src/form/order.rs` `syntax_refers` | `eff3180f` |
| `Head.exts`, `Head.pairs`: the pairs of an array of entries | `engines/slean-pack/src/form/order.rs` `Asks::entries` | `7d2897b6` |
| the same: a value's references | `engines/slean-pack/src/form/order.rs` `Asks::fields` | `72eed666` |
| the same, of each official file | `engines/slean-pack/src/form/order.rs` `Asks::heads` | `a65dcc99` |
| the names that a value's row has | `engines/slean-pack/src/form/order.rs` `Asks::names_in` | `546152de` |
| `RawRow.table`: the ten tables that somebody refers to | `engines/slean-pack/src/form/order.rs` `TABLE` | `52b285f7` |
| `visitLoop` | `engines/slean-pack/src/form/order.rs` `Order::number` | `d86c0a2a` |
| `firstOfAll` | `engines/slean-pack/src/form/order.rs` `Order::new` | `6f5c6b42` |
| `follow`, `Ending` | `engines/slean-pack/src/form/order.rs` `Order::end` | `3d93da07` |
| `statement` | `engines/slean-pack/src/form/order.rs` `Order::statement` | `3686df6c` |
| `ofLibrary`; in which order the constants come, which entries are asked for by name, and which functions an import comes to, is given | `engines/slean-pack/src/form/order.rs` `of_library` | `f458eb0b` |
| `Order.at_`; where a row had no number it would panic | `engines/slean-pack/src/form/source.rs` `Renumbered::new` | `a63e4390` |
| `Raw.renumbered`: `idx (o.old t) i` | `engines/slean-pack/src/form/source.rs` `Renumbered::old` | `6ff4d157` |
| `NatOf.renumber` | `engines/slean-pack/src/form/source.rs` `Renumbered::new_nat` | `3168f375` |
| `Const.renumber`: `extra` | `engines/slean-pack/src/form/source.rs` `Renumbered::value_or_none` | `2eecaf82` |
| `Raw.renumbered` | `engines/slean-pack/src/form/source.rs` `Renumbered::count` | `c9e625a4` |
| `RawRow.renumber`: a string's bytes stay | `engines/slean-pack/src/form/source.rs` `Renumbered::str` | `1676b9f9` |
| `Name.renumber` | `engines/slean-pack/src/form/source.rs` `Renumbered::name` | `0a5d6bc4` |
| `Level.renumber` | `engines/slean-pack/src/form/source.rs` `Renumbered::level` | `e071be6c` |
| `RawRow.renumber`: of a list of levels | `engines/slean-pack/src/form/source.rs` `Renumbered::levels` | `1bffda55` |
| `Expr.renumber` | `engines/slean-pack/src/form/source.rs` `Renumbered::expr` | `78a5a3f6` |
| `RawRow.renumber`: a number's bytes stay | `engines/slean-pack/src/form/source.rs` `Renumbered::nat` | `f8c54674` |
| the same | `engines/slean-pack/src/form/source.rs` `nat_bytes` | `d2487982` |
| `Data.renumber`, `putMData` | `engines/slean-pack/src/form/source.rs` `Renumbered::mdata` | `9f769167` |
| `Syn.renumber`, `putSyn` | `engines/slean-pack/src/form/source.rs` `Renumbered::syntax` | `349f1da4` |
| `Ref.renumber` | `engines/slean-pack/src/form/source.rs` `Renumbered::value` | `7f719355` |
| `RawRow.renumber`: of a list of names | `engines/slean-pack/src/form/source.rs` `Renumbered::list` | `292ffafa` |
| `Const.renumber` | `engines/slean-pack/src/form/source.rs` `Renumbered::constant` | `8f745ae1` |
| `Head.names`: all that gets another number there | `engines/slean-pack/src/form/source.rs` `Renumbered::part` | `431f9eba` |
| `Module.names`: the same | `engines/slean-pack/src/form/source.rs` `Renumbered::module` | `f5a20e38` |
| `putVar` | `engines/slean-pack/src/terms.rs` `put_var` | `03838e13` |
| `putNat` | `engines/slean-pack/src/terms.rs` `nat_value` | `5e94241f` |
| `putMData`, `putData` | `engines/slean-pack/src/terms.rs` `encode_mdata` | `d220c33f` |
| `putSub` | `engines/slean-pack/src/terms.rs` `substring` | `54227cbb` |
| `putInfo` | `engines/slean-pack/src/terms.rs` `source_info` | `4bc98841` |
| `putSyn`, `putPre` | `engines/slean-pack/src/terms.rs` `encode_syntax` | `3d440498` |
| `Take.byte` | `engines/slean-pack/src/terms.rs` `Rec::byte` | `e4509075` |
| `Take.var`, `Take.varLoop`; `var_low`: a number of 64 bits, whatever the bytes are | `engines/slean-pack/src/terms.rs` `Rec::var` | `b20b02db` |
| `Take.id` | `engines/slean-pack/src/terms.rs` `Rec::id` | `8a1f9313` |
| `Take.all` | `engines/slean-pack/src/terms.rs` `Rec::done` | `7ee94f15` |
| `takeMData`, `takeSyn`: a row's bytes | `engines/slean-pack/src/terms.rs` `TermTables::rec` | `b67fa2f4` |
| `takeNat` | `engines/slean-pack/src/terms.rs` `TermTables::nat_value` | `d10fb8f8` |
| `takeMData`, `takeData` | `engines/slean-pack/src/terms.rs` `TermTables::mdata` | `02acff17` |
| `takeSub` | `engines/slean-pack/src/terms.rs` `TermTables::substring` | `93a247b7` |
| `takeInfo` | `engines/slean-pack/src/terms.rs` `TermTables::source_info` | `c161ddac` |
| `takeSyn`, `takePre` | `engines/slean-pack/src/terms.rs` `TermTables::syntax` | `cb288c53` |
| `Raw.Checked`: a name's row | `engines/slean-pack/src/terms.rs` `TermTables::name` | `24397eac` |
| the same | `engines/slean-pack/src/terms.rs` `TermTables::name_as_said` | `63c879f9` |
| `Raw.Checked`: a level's | `engines/slean-pack/src/terms.rs` `TermTables::level` | `f99ed4ed` |
| `Raw.Checked`: a list of levels | `engines/slean-pack/src/terms.rs` `TermTables::level_list` | `3985cda1` |
| the same: all of it, or the first error | `engines/slean-pack/src/terms.rs` `TermTables::levels` | `0baddb5f` |
| `Raw.Checked`: an expression's | `engines/slean-pack/src/terms.rs` `TermTables::expr` | `6898ef9f` |
| `Tables`, and `All` with what's no table that a row refers to | `engines/slean-pack/src/form/gathered.rs` `Gathered` | `89704bb0` |
| `noTables`, `All.none_` | `engines/slean-pack/src/form/gathered.rs` `Gathered::below` | `a6ba7997` |
| `addFile`: `ADDED`, `addRows`, `addRow` | `engines/slean-pack/src/form/gathered.rs` `Gathered::add` | `b347c74f` |
| `intern`, of an expression | `engines/slean-pack/src/form/gathered.rs` `Gathered::expr` | `8833233e` |
| how long each table is by now: `b` in `own_rows_fit` | `engines/slean-pack/src/form/gathered.rs` `Gathered::counts` | `bc16e411` |
| `Tables.raw` | `engines/slean-pack/src/form/gathered.rs` `Gathered::finished` | `7ca53d3a` |
| `Tables.raw`: `count` | `engines/slean-pack/src/form/gathered.rs` `Finished::count` | `ac86e743` |
| `Tables.raw`: an error where there's no such row | `engines/slean-pack/src/form/gathered.rs` `Finished::one` | `59e24a10` |
| `Tables.raw`: `row`, of a name; so the others | `engines/slean-pack/src/form/gathered.rs` `Finished::name` | `2cad4340` |
| the same, of a value | `engines/slean-pack/src/form/gathered.rs` `Finished::value` | `e500be1f` |
| the same, of a list | `engines/slean-pack/src/form/gathered.rs` `Finished::list` | `27d358be` |
| the same, of an expression | `engines/slean-pack/src/form/gathered.rs` `Finished::expr` | `16343e14` |
| `Became.has`, of a value, a list, a constant, a module: an error where it isn't there | `engines/slean-pack/src/form/gathered.rs` `at` | `6d3558e9` |
| `Became.has`, `Became.at_` | `engines/slean-pack/src/form/gathered.rs` `Map::name` | `f42c5a66` |
| the same | `engines/slean-pack/src/form/gathered.rs` `Map::expr` | `8dd4f975` |
| the same | `engines/slean-pack/src/form/gathered.rs` `Map::value` | `70460c85` |
| the same | `engines/slean-pack/src/form/gathered.rs` `Map::list` | `cce80a55` |
| `Ref.renumber`, `Became.knows`: of a value | `engines/slean-pack/src/form/gathered.rs` `Map::reference` | `5dc23030` |
| `intern`, of an expression | `engines/slean-pack/src/form/exprs.rs` `Exprs::intern` | `5db7eb19` |
| `Tables.raw`: `row`, of an expression | `engines/slean-pack/src/form/exprs.rs` `Exprs::view` | `d5f24a32` |
| which contents are one: `intern`'s `a x.table`, `idxOf?` | `engines/slean-pack/src/form/exprs.rs` `says` | `3a6b7248` |
| `intern`, of a list | `engines/slean-pack/src/tables.rs` `ListTable::intern` | `666739fc` |
| `intern`, of a value | `engines/slean-pack/src/tables.rs` `ValueTable::intern` | `561a3ee9` |
| the reference that a word of the table stands for: `Ref.decode`, where it had no room | `engines/slean-pack/src/tables.rs` `ValueTable::of_word` | `68483ac7` |
| the same: `Ref.encode`, where it has none | `engines/slean-pack/src/tables.rs` `word_of` | `bda0c044` |
| `idxOf?`: the row that has this content | `engines/slean-pack/src/tables.rs` `ByContent::find` | `2c6b809a` |
| a new one behind the others | `engines/slean-pack/src/tables.rs` `ByContent::add` | `e5c0626e` |
| `NONE ≤ (a x.table).length`: an error | `engines/slean-pack/src/tables.rs` `number` | `28a2ce69` |
| `addTable` of the seven tables of terms, in `ADDED`'s order | `engines/slean-pack/src/terms.rs` `TermTables::thaw_but_exprs` | `4bede31f` |
| `RawRow.renumber`, `Became.knows`: of a name | `engines/slean-pack/src/terms.rs` `TermTables::name_in` | `ad3ac812` |
| the same, of a level | `engines/slean-pack/src/terms.rs` `TermTables::level_in` | `f6ea00c3` |
| the same, of a list of levels | `engines/slean-pack/src/terms.rs` `TermTables::levels_in` | `3bd794dd` |
| the same, of an expression | `engines/slean-pack/src/terms.rs` `TermTables::expr_in` | `eab6cf16` |
| `Became` | `engines/slean-pack/src/terms.rs` `TermMap` | `994347a4` |
| `Became.has`: an error where it isn't there | `engines/slean-pack/src/terms.rs` `TermMap::at` | `24fcb5e3` |
| `merge` | `engines/slean-pack/src/merge.rs` `below` | `eb51a352` |
| `addModule`, `ofPackage` | `engines/slean-pack/src/merge.rs` `add` | `73fceacc` |
| `library_says_the_same`: `merge`, then `follow`, `Raw.renumbered`, `ofRows` | `engines/slean-pack/src/form/write.rs` `library` | `8af0a36d` |
| `putFile` | `engines/slean-pack/src/form/write.rs` `Made::file` | `5a95a2ec` |
| `Ref.encode` | `engines/slean-pack/src/format.rs` `Ref::encode` | `ce917d96` |
| `Ref.decode` | `engines/slean-pack/src/format.rs` `Ref::decode` | `c9d5716c` |
| `Ref.Small`: a scalar's | `engines/slean-pack/src/format.rs` `Ref::scalar` | `460fd375` |
| the same, of metadata and syntax | `engines/slean-pack/src/terms.rs` `IdMaps` | `4c01babf` |
| `Room`: the rows, what Lean keeps beside each name, level and expression, and what each object is that was asked | `engines/slean-pack/src/form/walk.rs` `Walk` | `9e673201` |
| `Room.new` | `engines/slean-pack/src/form/walk.rs` `Walk::new` | `5bb31d38` |
| `ctor` | `engines/slean-pack/src/form/walk.rs` `Walk::ctor` | `d857388c` |
| `text` | `engines/slean-pack/src/form/walk.rs` `Walk::text` | `755b492b` |
| `nat` | `engines/slean-pack/src/form/walk.rs` `Walk::nat` | `f3bea667` |
| `isNatural` | `engines/slean-base/src/number.rs` `NatForm::of` | `684cb1c6` |
| `smallNat` | `engines/slean-pack/src/form/walk.rs` `Walk::small` | `665f1052` |
| `natValue` | `engines/slean-pack/src/form/walk.rs` `Walk::nat_value` | `409e7bfb` |
| `list` | `engines/slean-pack/src/form/walk.rs` `Walk::list` | `3d1afb2c` |
| `nameUp`, `nameOf_`, `nameDown` | `engines/slean-pack/src/form/walk.rs` `Walk::name` | `ffa1f58d` |
| `dataOf` | `engines/slean-pack/src/form/walk.rs` `Walk::data_of` | `1e7aa828` |
| `levelLoop`, `levelFields` | `engines/slean-pack/src/form/walk.rs` `Walk::level` | `ba6bad45` |
| `levelOf_`, `levelPart`, `levelRow` | `engines/slean-pack/src/form/walk.rs` `Walk::level_of` | `ec3df928` |
| `levels`, `broughtBy` | `engines/slean-pack/src/form/walk.rs` `Walk::levels` | `ff7fd877` |
| `flag` | `engines/slean-pack/src/form/walk.rs` `flag` | `9b79c8d2` |
| `mdata` | `engines/slean-pack/src/form/walk.rs` `Walk::mdata` | `51914917` |
| `entry` | `engines/slean-pack/src/form/walk.rs` `Walk::entry` | `72afb64f` |
| `dataValue` | `engines/slean-pack/src/form/walk.rs` `Walk::data_value` | `a74656cf` |
| `int` | `engines/slean-pack/src/form/walk.rs` `Walk::int` | `f0ce5e39` |
| `substring` | `engines/slean-pack/src/form/walk.rs` `Walk::substring` | `dc9a8d5b` |
| `sourceInfo` | `engines/slean-pack/src/form/walk.rs` `Walk::source_info` | `71a1286d` |
| `syntaxOpen`, `syntaxLoop` | `engines/slean-pack/src/form/walk.rs` `Walk::syntax` | `de334489` |
| `syntaxLeaf` | `engines/slean-pack/src/form/walk.rs` `Walk::syntax_leaf` | `9c887802` |
| `preresolved` | `engines/slean-pack/src/form/walk.rs` `Walk::preresolved` | `8defbdd0` |
| `Node.children`: of a cell, a promise and a closure none | `engines/slean-pack/src/form/walk.rs` `parts` | `16f0b2a8` |
| `exprKids` | `engines/slean-pack/src/form/walk.rs` `EXPRS` | `75001037` |
| `OpenExpr` | `engines/slean-pack/src/form/walk.rs` `Open` | `b015ff3f` |
| `isLikeAnExpr` | `engines/slean-pack/src/form/walk.rs` `is_like_an_expr` | `b627fa72` |
| `openExpr` | `engines/slean-pack/src/form/walk.rs` `Walk::open` | `70bcf6ab` |
| `exprLoop` | `engines/slean-pack/src/form/walk.rs` `Walk::expr` | `caacf9a3` |
| `exprOf_` | `engines/slean-pack/src/form/walk.rs` `Walk::expr_of` | `601a82f2` |
| `viewOf` | `engines/slean-pack/src/form/walk.rs` `Walk::view_of` | `503381d7` |
| `valueLoop` | `engines/slean-pack/src/form/walk.rs` `Walk::value` | `e778ae38` |
| `known` | `engines/slean-pack/src/form/walk.rs` `Walk::known` | `6097439d` |
| `valueOf_` | `engines/slean-pack/src/form/walk.rs` `Walk::value_of` | `ff90afca` |
| `nameParts` | `engines/slean-pack/src/form/own.rs` `Own::new` | `0aec1f8d` |
| `nameNo` | `engines/slean-pack/src/form/own.rs` `Own::name` | `4ef3cff5` |
| `exprNo` | `engines/slean-pack/src/form/own.rs` `Own::expr` | `685ed5b6` |
| `arrayIn` | `engines/slean-pack/src/form/own.rs` `Own::array` | `35a303b9` |
| `arrayRow` | `engines/slean-pack/src/form/own.rs` `Own::array_row` | `8b191c7b` |
| `addAll`, `proofsIn`; the levels are `SHOWN` | `engines/slean-pack/src/form/own.rs` `Own::add_all` | `3412313f` |
| `add`, `dataIn`, `constsIn`; `Head_.Put`; what a level's constants and entries are is in the module's row: `rangeOf`, `entriesOf` | `engines/slean-pack/src/form/own.rs` `Own::add` | `4c91ba93` |
| `constant` | `engines/slean-pack/src/form/own.rs` `Own::constant` | `fd60bc63` |
| `withoutGaps`, `moduleNumbers` | `engines/slean-pack/src/form/own.rs` `Own::file` | `451fdb49` |
| `constantIn`, `kindShape`, `flagIn`, `byteIn`, `valIn`, `hintsIn`, `ruleIn` | `engines/slean-olean/src/decode.rs` `constant_in` | `ce975a35` |
| `ctorIn`, `hasFlags` | `engines/slean-olean/src/decode.rs` `ctor_in` | `b469cdf4` |
| `listIn` | `engines/slean-olean/src/decode.rs` `list_in` | `3fb077c3` |
| `mapVal` | `engines/slean-term/src/decl.rs` `ConstantVal::map` | `56fa6d9f` |
| `mapInfo`, of an inductive type | `engines/slean-term/src/decl.rs` `InductiveVal::map` | `cf41c758` |
| the same, of a constructor | `engines/slean-term/src/decl.rs` `ConstructorVal::map` | `c2ba0c6f` |
| the same, of a recursor: `mapRule` | `engines/slean-term/src/decl.rs` `RecursorVal::map` | `31ae708e` |
| the same, of the others | `engines/slean-term/src/decl.rs` `ConstantInfo::map` | `589d28be` |
| `W.all` | `engines/slean-term/src/decl.rs` `Parts::names` | `c6676d1c` |
| the same | `engines/slean-term/src/decl.rs` `Parts::level_params` | `d4a8974f` |
| `s < 3` in `constantIn` and `constInfo` | `engines/slean-term/src/decl.rs` `DefinitionSafety::from_u8` | `2d3d62ae` |
| `k < 4` there | `engines/slean-term/src/decl.rs` `QuotKind::from_u8` | `50aa5561` |
| `hintsNo` | `engines/slean-pack/src/adapter.rs` `hints_scalar` | `6b427cd6` |
| `nameArray` | `engines/slean-pack/src/adapter.rs` `name_array` | `81e79634` |
| `countRef` | `engines/slean-pack/src/adapter.rs` `count` | `77221bab` |
| `constRow`, `constOwn`, `ownRow`, `ruleRow` | `engines/slean-pack/src/adapter.rs` `const_row` | `f8dbc324` |
| `constInfo`, `rowExtra`, `rowNames`, `rowHints`, `rowRule`, `rowValue` | `engines/slean-pack/src/adapter.rs` `const_info` | `cd92aebb` |
| `RefIs`, for the official files: what a value refers to, each before what it's in | `engines/slean-pack/src/adapter.rs` `Back::value` | `d759d7da` |
| the same: the value's own object | `engines/slean-pack/src/adapter.rs` `Back::put` | `46495a72` |
| `PartIs`: an official file's `ModuleData` | `engines/slean-pack/src/adapter.rs` `Back::part_object` | `fb71af41` |
| the same: which files there are, each made alone | `engines/slean-pack/src/adapter.rs` `files_of` | `8ac62a5a` |
| `PartIs`, for an import: an extension's pair is one of a name and an array, and nothing else | `engines/slean-pack/src/adapter.rs` `EntryList::of` | `80354c5b` |
| the same, of each pair of a part | `engines/slean-pack/src/adapter.rs` `each_list` | `db6be5e7` |
| the same: a pair that another part of the module has, too, is the one that was read there | `engines/slean-pack/src/adapter.rs` `EntryLists::of_part` | `e5768e67` |
| `NameIs` | `engines/slean-term/src/objects.rs` `name` | `7a4b428d` |
| `LevelIs` | `engines/slean-term/src/objects.rs` `level` | `d7faf805` |
| `ExprIs` | `engines/slean-term/src/objects.rs` `expr` | `d42ef357` |
| `NameIs`, `LevelIs`, `ExprIs`: the word behind the fields | `engines/slean-base/src/term_objects.rs` `with_word` | `52be26b5` |
| the byte behind the word | `engines/slean-base/src/term_objects.rs` `Ctor::and` | `89e9e183` |
| a literal's object, and a list's cell: `listObj` | `engines/slean-base/src/term_objects.rs` `alone` | `88def7ec` |
| the same: which constructor it is, and its fields | `engines/slean-base/src/term_objects.rs` `name_str` | `410a00b9` |
| the same | `engines/slean-base/src/term_objects.rs` `name_num` | `034b5e97` |
| the same | `engines/slean-base/src/term_objects.rs` `level_succ` | `cc0a8b1a` |
| the same | `engines/slean-base/src/term_objects.rs` `level_max` | `0b82172c` |
| the same | `engines/slean-base/src/term_objects.rs` `level_imax` | `0a4b46ba` |
| the same | `engines/slean-base/src/term_objects.rs` `level_param` | `7339b449` |
| the same | `engines/slean-base/src/term_objects.rs` `level_mvar` | `ddf0b87a` |
| the same | `engines/slean-base/src/term_objects.rs` `cons` | `cfe6efbb` |
| the same | `engines/slean-base/src/term_objects.rs` `expr_bvar` | `69263dbb` |
| the same | `engines/slean-base/src/term_objects.rs` `expr_fvar` | `ce0aaf68` |
| the same | `engines/slean-base/src/term_objects.rs` `expr_mvar` | `a65e6255` |
| the same | `engines/slean-base/src/term_objects.rs` `expr_sort` | `d7342743` |
| the same | `engines/slean-base/src/term_objects.rs` `expr_const` | `e2a5904a` |
| the same | `engines/slean-base/src/term_objects.rs` `expr_app` | `22e36345` |
| the same | `engines/slean-base/src/term_objects.rs` `expr_lam` | `d7143af8` |
| the same | `engines/slean-base/src/term_objects.rs` `expr_forall` | `04d9a240` |
| the same | `engines/slean-base/src/term_objects.rs` `expr_let` | `20e6cf6f` |
| the same | `engines/slean-base/src/term_objects.rs` `expr_lit` | `a88ff1b3` |
| the same | `engines/slean-base/src/term_objects.rs` `expr_mdata` | `b55fdaba` |
| the same | `engines/slean-base/src/term_objects.rs` `expr_proj` | `591ecf45` |
| the same | `engines/slean-base/src/term_objects.rs` `literal_nat` | `170a5aeb` |
| the same | `engines/slean-base/src/term_objects.rs` `literal_str` | `354d99e5` |
| these for an import: the word and the byte with seven zeros, `wholeWords` | `engines/lean-obj/src/obj.rs` `Obj::of_ctor` | `989e5c12` |
| `RefIs.ctor`, for an import | `engines/lean-obj/src/obj.rs` `Obj::new_ctor_from` | `c15de452` |
| `RefIs.sarray`, for an import | `engines/lean-obj/src/sarray.rs` `Obj::new_sarray_from` | `156845d3` |
| `isAnElement` | `engines/slean-olean/src/layout.rs` `is_an_element` | `eb23e4f3` |
| `wholeWords`, for the official files | `engines/slean-olean/src/encode.rs` `Encoder::ctor` | `7abea35b` |
| a text's object | `engines/slean-olean/src/encode.rs` `Encoder::str_id` | `80f41930` |
| `natObj`, of a number of 64 bits | `engines/slean-olean/src/encode.rs` `Encoder::nat_small` | `7cdb288e` |
| `natObj` | `engines/slean-olean/src/encode.rs` `Encoder::nat_value` | `2663d6a5` |
| the same, of a large one | `engines/slean-olean/src/encode.rs` `Encoder::big_nat` | `949c0b16` |
| `intObj` | `engines/slean-olean/src/encode.rs` `Encoder::int` | `36adb460` |
| `listObj` | `engines/slean-olean/src/encode.rs` `Encoder::list` | `ee1f12b1` |
| `NameIs`, with the hash that the file's reader works out (8) | `engines/slean-olean/src/encode.rs` `Encoder::hashed_name` | `f7369680` |
| `LevelIs`: each part before what it's in | `engines/slean-olean/src/encode.rs` `Encoder::level` | `f7aeefff` |
| `LevelIs` | `engines/slean-olean/src/encode.rs` `Encoder::level_of` | `82d43c8c` |
| `LevelsIs` | `engines/slean-olean/src/encode.rs` `Encoder::levels` | `4cf20102` |
| `ExprIs`: each part before what it's in | `engines/slean-olean/src/encode.rs` `Encoder::expr` | `489b19e7` |
| the same: which parts those are | `engines/slean-olean/src/encode.rs` `kid` | `89b22af9` |
| `ExprIs`, of one without others in it | `engines/slean-olean/src/encode.rs` `Encoder::leaf` | `8d3d49f4` |
| `ExprIs`, of one with others in it | `engines/slean-olean/src/encode.rs` `Encoder::above` | `f3ca4f5f` |
| `MDataIs`, `EntryIs`, `DataIs` | `engines/slean-olean/src/encode.rs` `Encoder::mdata` | `77daf8c0` |
| `SubIs` | `engines/slean-olean/src/encode.rs` `Encoder::substring` | `ec2d79aa` |
| `InfoIs` | `engines/slean-olean/src/encode.rs` `Encoder::source_info` | `1aafc02b` |
| `SynIs`: each part before what it's in | `engines/slean-olean/src/encode.rs` `Encoder::syntax` | `907b6f42` |
| `SynIs`, `PreIs`, of one without arguments | `engines/slean-olean/src/encode.rs` `Encoder::syntax_leaf` | `a6b77fb5` |
| `valObj` | `engines/slean-olean/src/encode.rs` `Encoder::constant_val` | `7a23c820` |
| `infoObj`, `hintsObj`, `ruleObj`: `ConstIs` | `engines/slean-olean/src/encode.rs` `Encoder::constant` | `755b080a` |
| `NameIs`, `ExprIs`, for an import: a text and its hash | `ports/slean-lean/src/env/pack_read.rs` `Heap::text` | `0669d9c4` |
| the same, of a number | `ports/slean-lean/src/env/pack_read.rs` `Heap::number` | `40508bbd` |
| the same, of a name | `ports/slean-lean/src/env/pack_read.rs` `Heap::hashed_name` | `668e7730` |
| the same, of a level | `ports/slean-lean/src/env/pack_read.rs` `Heap::level` | `b58e4498` |
| `LevelsIs` | `ports/slean-lean/src/env/pack_read.rs` `Heap::levels` | `4e43be01` |
| `ExprIs`: a part | `ports/slean-lean/src/env/pack_read.rs` `Heap::expr` | `f246a0c6` |
| `K.lit (n % 2 ^ 64)` | `ports/slean-lean/src/env/pack_read.rs` `Heap::lowest_digit` | `af250c0d` |
| `NameIs` | `ports/slean-lean/src/env/pack_read.rs` `Builder::build_name` | `855fe46f` |
| `LevelIs` | `ports/slean-lean/src/env/pack_read.rs` `Builder::level` | `fc047a94` |
| `LevelsIs` | `ports/slean-lean/src/env/pack_read.rs` `Builder::level_list` | `3f0e7e88` |
| `SubIs` | `ports/slean-lean/src/env/pack_read.rs` `Builder::substring` | `a2a47869` |
| `InfoIs` | `ports/slean-lean/src/env/pack_read.rs` `Builder::source_info` | `70e75bff` |
| `SynIs`, `PreIs` | `ports/slean-lean/src/env/pack_read.rs` `Builder::syntax` | `a6d69abd` |
| `MDataIs`, `EntryIs`, `DataIs` | `ports/slean-lean/src/env/pack_read.rs` `Builder::mdata` | `72bdd18d` |
| `ExprIs` | `ports/slean-lean/src/env/pack_read.rs` `Builder::expr` | `e0859564` |
| `RefIs` | `ports/slean-lean/src/env/pack_read.rs` `Builder::obj` | `420e7805` |
| the same | `ports/slean-lean/src/env/pack_read.rs` `Builder::value` | `6a5e4147` |
| `ConstIs` | `ports/slean-lean/src/env/pack_read.rs` `Builder::constant` | `04f4e90f` |
| `PartIs`: the constants, their names and the extra names | `ports/slean-lean/src/env/pack_read.rs` `Builder::arrays` | `20ea4803` |
| the same, of what an import leaves for later; and an extension's entries | `ports/slean-lean/src/env/pack_read.rs` `Builder::elements` | `1e505642` |
| `PartIs`: the entries, each extension's list with its name | `ports/slean-lean/src/env/pack_read.rs` `Builder::entries` | `386488cf` |
| `PartIs`: the `ModuleData` | `ports/slean-lean/src/env/pack_read.rs` `PackMat::parts_of_range` | `96ca58ca` |
| `infoObj`, `valObj`, `hintsObj`, `ruleObj`, for an import | `ports/slean-leanobj/src/decl.rs` `constant_obj` | `5436353b` |
| `natObj` | `engines/lean-obj/src/num.rs` `Nat::imported` | `188f8568` |
| the same | `engines/lean-obj/src/num.rs` `Nat::of_limbs` | `8a8a0204` |
| `numObj` | `engines/lean-obj/src/num.rs` `Nat::imported_object` | `5c0b6969` |
| `intObj` | `engines/lean-obj/src/num.rs` `Int::imported` | `55e1fbb1` |
| the same | `engines/lean-obj/src/num.rs` `Int::of_parts` | `3860959a` |
| `valueLoop`: an error where an object holds itself; the loop here goes on for ever then, and nothing is said | `engines/slean-olean/src/writer.rs` `Round::is_one` | `763b181e` |
| `OfLean.levelWord` (for `Tie.lean` alone, as those below) | `engines/slean-base/src/term_data.rs` `level_word` | `27eccfe9` |
| `OfLean.exprWord` | `engines/slean-base/src/term_data.rs` `expr_word` | `3779d338` |
| `OfLean.below_` | `engines/slean-base/src/term_data.rs` `below_binder` | `ace8730c` |
| `OfLean.node` | `engines/slean-olean/src/writer.rs` `ImageGraph::node` | `b9407ee6` |
-/

namespace RowsOfAFile

#print axioms each_row_is_read
#print axioms each_hash_is_found
#print axioms each_constant_has_its_module
#print axioms any_bytes_do_no_harm
#print axioms found_calm
#print axioms hashed_calm
#print axioms partitionNear_is
#print axioms parts_say_all
#print axioms packed_comes_back
#print axioms packed_is_long_enough
#print axioms unpacked_ok
#print axioms it_is_written
#print axioms ofRows_whole
#print axioms nameHash_right
#print axioms kept_is_right
#print axioms nameHash_calm
#print axioms textHash_is
#print axioms hashAfter_is
#print axioms written_hash
#print axioms begins_go_up
#print axioms row_is_between
#print axioms listed_is
#print axioms valueAt_is
#print axioms beginsAt_calm
#print axioms each_module_is_found
#print axioms found_together
#print axioms functionOf_is
#print axioms functionOf_calm
#print axioms nameOfConstant_is
#print axioms partHead_is
#print axioms Known.checked
#print axioms library_is_numbered
#print axioms rows_fit
#print axioms what_hangs_is_read
#print axioms const_is_the_same
#print axioms library_says_the_same
#print axioms gathered_is_numbered
#print axioms merge_ok
#print axioms addModule_ok
#print axioms addFile_ok
#print axioms addFile_calm
#print axioms same_when_added
#print axioms intern_good
#print axioms own_rows_fit
#print axioms each_group_is_whole
#print axioms constant_in_its_groups
#print axioms number_ok
#print axioms same_tree
#print axioms RawRow.whole
#print axioms mdata_is
#print axioms mdata_gives
#print axioms syn_is
#print axioms syn_gives
#print axioms var_low
#print axioms Ref.decode_encode
#print axioms Ref.encode_one
#print axioms held_is
#print axioms the_same_objects
#print axioms PartIs.one
#print axioms RefIs.one
#print axioms ConstIs.one
#print axioms module_goes
#print axioms numbers_say
#print axioms constant_goes
#print axioms walk_goes
#print axioms rows_are_read
#print axioms names_are_read
#print axioms exprs_are_read
#print axioms values_are_read
#print axioms valueRow_ok
#print axioms refsOn_is
#print axioms refMayBe_is
#print axioms texts_are_read
#print axioms lists_are_read
#print axioms levels_are_read
#print axioms constants_are_read
#print axioms parts_are_read
#print axioms index_is_read
#print axioms all_follow
#print axioms blocks_follow
#print axioms blocks_short
#print axioms written_are_found

end RowsOfAFile
