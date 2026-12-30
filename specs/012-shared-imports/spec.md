**ID**: `012-shared-imports` · **Created**: 2026-12-26 · **Status**: Draft · **Decider**: vjeux · **Owner**: olean/db · **Builds on**: spec 001, spec 006, spec 011, spec 015, spec 017, spec 044

# An import costs what a file uses

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

A file uses about a thousandth of what it imports. Today slean makes all of it anyway, for every file, and frees it again when the file is done. On quantum-topology, a project of 356,343 files, that's about 1.8 s of processor time for each file, 38% of a build, and freeing it is 6% more.

This spec turns that around. What a build knows is held once, in an index that all of its files share. A file's import only notes which modules the file sees. A constant, a `simp` lemma or an instance is made when something asks for it, and never a second time.

**For whoever builds a large project:** at most 1.8 times faster where imports are as large a part as there, and much less memory. **For whoever opens one file:** `import Mathlib` takes little more than the file itself. **Nothing else changes:** every answer is the one that Lean gives, in Lean's order.

It's built in steps (the last part of the requirements), and each step makes builds faster by itself.

## Terms

- **Build**: what one process does for all of its files, or for the one file that it's given.
- **Index**: what a build holds once for all of its files: the constants and the extensions' entries of every module that one of them imports.
- **Entry**: what a module gives to one of Lean's extensions: a `simp` lemma, an instance, a token, a parser.
- **Visible**: of a module, that a file's import loads it, at the part that it loads (its exported, its server's or its private part, spec 017 FR65); of a constant or an entry, that its module is.
- **Place**: a visible module's position in the file's import, as Lean's own import counts them. Two files can see the same modules in another order.
- **Question**: any reading of the environment: a name looked up, a term matched against a table of patterns, a walk over all entries of an extension.

## Requirements

### What an import does

- **FR1 — An import costs what a file uses.** For each imported constant and for each imported entry an import MUST do nothing: not read it, not copy it, not count it. For each visible module it MAY do one step whose cost doesn't depend on what the module holds: a bit and a number.
- **FR2 — What a file sees is a set and an order.** An import MUST give each visible module its place, exactly the one that Lean's `importModules` gives it, the parts that are loaded of it, and what Lean's import refuses, in the same words. It MUST do so in one walk over the modules' numbers, with no file read, no path looked up and no name compared for a module that the build knows already. *(Dec 28, 2026: it is one walk over numbers, which builds nothing on its way and makes the map, the list of names and what the kernel keeps once at its end; what a pack says of a module is read once a process. Each module's file is still asked, once an import, whether it's the same: spec 044 FR22.)*
- **FR3 — Nothing is freed that wasn't made.** What a build shares MUST NOT be counted, marked or freed by a file's session; what a session frees at its end is what it made itself.

### What a question gets

- **FR4 — A question gets Lean's answer in Lean's order.** Whatever Lean code or slean's own asks of the environment, the answer and the order of its parts MUST be those that Lean gives for this file's import. What's made only because a command asks for it MUST NOT count into that command's heartbeats: Lean's import made it before the first command. That includes a name that several modules declare (3,324 of 1.5 million names in a sample of quantum-topology): it's settled as Lean's import settles it, by the places of the modules that hold it (spec 011 FR31).
- **FR5 — A file goes on from another file's table.** The tables that find entries by the shape of a term (`simp` lemmas, instances and those built like them) are trees of the patterns' keys and maps of names. A file MUST take the table of the running file that's most like it, and make only what's different there: the lists of entries, the names and the first keys that aren't the same in both, and the nodes above these. The table that it gets MUST be the very one that Lean's import makes, object for object, so that nobody who reads it has to know: not `simp`, not a tactic of a package, not a library with machine code. A file that has nobody beside it has nobody to share with, and MUST make its tables as Lean does, with nothing worked out for others: that's a process with one file, and a build until two of its files have run beside each other. An entry that takes another one out (a lemma `← h` takes out `h`), and one that replaces another it's equal to, MUST act as they do when this file's entries are put into an empty table, one after the other. An entry that takes out another does so of the maps of names alone, so such a file goes on from the running file's trees as any other.
- **FR6 — Constants are shared.** A name MUST lead to its constant through the build's index, with no map made for a file. A file's own constants stay in a map of its own.
- **FR17 — Which names modules share is found once.** Whether two modules have a name in common MUST be found once for a build, when the second of them is first imported, and be known by the arrays that the names lie in, never by what a module is called (FR12). An import MUST make its maps of constants with no name looked up on the way: what its own modules share is settled last, in their order, as Lean's import settles it (FR4), and the maps MUST be Lean's own, bucket for bucket and entry for entry. Once a program has freed a module (spec 003 FR17), what's known of any module's names MUST NOT be read again: each import finds out for itself. So does the import of a file that has nobody to share with (FR5), and it MUST NOT enter its names anywhere. It goes through them by parts of its maps' buckets, which threads take side by side, and that MUST say the same. (Dec 28, 2026: from 1.25.0 on it had entered them, which one thread does by itself: a tenth of the time that `import Lean` takes, and a quarter of what a program needs for an import of a few modules.) (The first part of step 4: the index that says who else has a name is the one that will lead it to its constant.)
- **FR18 — An import's maps lie together and go together.** The maps of constants that an import makes for its session MUST lie in memory of their own, and go back to the system in one piece once nobody has a map or an entry of one any more (Lean code may keep the rest of a list that it goes through); while somebody has one, all of them MUST stay. Only the objects' own counts say so: no time, no number and no size. Nothing of them is freed by itself, and no name and no constant is read for it (FR3). (Freed cell by cell they took longer than to be made: some 250 ms of the 3.2 s that a module over Mathlib takes. Lean's own reference counts are all that's needed, since every cell and every array has one. The end of a session asks, once all that the session left is freed, by whoever had it (spec 044 FR47), so its own maps MUST go then. (The kernel knows of environments, and so has their maps, for as long as somebody else has these. It looked while the interpreter still had the ended session's: so these maps stayed until the next session ended, and where many ended at one moment, all of theirs did. Of a `lake build` over Mathlib with 32 threads 31 imports lay there, 45 MiB each, beside the 32 that ran.) An import asks, too: for a file that imports time and again, and for those of which Lean code still had the rest of a list.)
- **FR45 — An import finds constants by their names in the files that have them.** Where each module of an import is in a file whose indexes say which names it has, a library's (Lean's own, a package's) or a module's own, as in a project that's being built, the import MUST NOT read the modules' constants, nor make a map of them. Whoever asks for a name is given its constant, or its module's number, out of the files' indexes (`slean_pack::together`). That MUST be what the three maps have that Lean's `finalizeImport` makes (`constants.map₁` of the private and of the public scope, and `const2ModIdx`), and the same object whichever way and through whichever import somebody comes to it: a constant is made once for each row of a file. Whether an import has a constant, and of which constant its type is one, MUST be said by the file, and no object is made for it: an import asks that of each parser, macro and elaborator of its modules. Of the libraries' files the one with the most names MUST be asked first: whoever finds a name there asks no other. The names that two modules of an import have (a few hundred) MUST be settled at the import, in its order and by Lean's own rule (`subsumesInfo`, which looks up only what came before the later one); where two constants of one name don't go together, the import goes Lean's way, which says so in Lean's words. Lean's code MUST find a map or an array of a module's constants whole whenever it reads one (spec 017 FR72): all are made then, as Lean's import makes them, and before any native code runs that isn't slean's. An import makes its maps at once where a module lies in Lean's own files (`.olean`), or its code in files apart from its data (`leanir`'s, spec 017 FR45). An import can have thousands of modules' own files, and whoever looks for a name MUST NOT ask each of these: the process has one table of the modules that ever had a file of their own, by half of the hash of each name that such a file has a constant or a function of (`slean_pack::own_names`); an import takes those of its own modules that the table says, and asks their files. A file is entered once, by the first import that has it, and whoever looks waits for nobody. What the table says MUST NOT be an answer by itself: a module's file may have been built again without that name. (proofs/NamesOfOwnFiles.lean: whoever looks finds what he'd find in all files, and an import is told of each name that two of its modules have.) Two files with one content are one library's under two paths, and MUST NOT be compared with each other. What somebody has found of a name MUST be found again by one look, whoever asks (`slean_base::found`): a file asks for the same few thousand names again and again, and a search in the indexes reads memory that's in no cache at five places or more. Such an entry MUST NOT be believed where it's found by a hash, but only once the name of what it leads to was compared (proofs/FoundByOneLook.lean). The maps that nobody has read MUST go with the session that imported, as those that were made do (FR18). (Dec 29, 2026, EPYC with 176 processors, medians of five with 8 threads: `import Lean` takes 0.47 s for 0.52, and 1.0 s of processor time for 1.8.)
- **FR7 — A table or a state that nobody asks for isn't made.** The state that an extension makes of its imported entries (`addImportedFn`) MUST be made when something first reads it, from this file's visible entries in the order of their places, with the environment that Lean's import gives it. Where that function can do more than compute, it MUST run at the import, as in Lean. Only an extension of Lean's own whose function is a plain fold over its entries is known to do no more. The others evaluate declarations (attributes, macros, elaborators, linters, simprocs; in Mathlib `positivity`, `gcongr` and `tacticAnalysis`), or are a user's, whose function may print or panic.
- **FR8 — A parser is made once for a build.** The parser of a `syntax` declaration MUST be made once for all files of a build that have the same of it, and each of them MUST have the very one that its own import would have made. A file is given one only where all that it's made of is known to be the same: its constant, never by its name but by the place that it has beside its module's code, which only those files share that have the same of the module (spec 015 FR36); that computing it gives everyone the same value (spec 044 FR18), and runs nothing but that module's own code and functions of Lean's; that the file itself has each of these which the module's code names (of a module whose types alone it has, it has no private function, and Lean ends such an import with an error); the native code that the process has; each parser that it names by an alias, which MUST be the very object that Lean registers itself, for whoever made it as for whoever is given it; and that each category that it names is there. One that names another parser's constant is made for each file, as is each that a program's code had a part in while it was made. The heartbeats that it took MUST be counted for whoever is given it. Nothing says how many are kept, or how long: each stays with its module's code. Nobody counts who has it, so that threads which parse at once don't write to the same place. And nobody waits for another file there: while one finds out who may be given a constant's parser, the others that come to it make their own. Once a program has freed a region (spec 003 FR17), none is given any more: a parser holds its module's strings. An error isn't kept. A file that has nobody beside it has nobody to share with (FR5), and makes its own. *(Dec 30, 2026: only parsers, for up to Lean 4.36. A parser is what most of the constants are that an import evaluates: 2,721 descriptions in Mathlib. From 4.37 on Lean itself makes an imported parser when somebody parses with it. Macros and elaborators are each file's own still: they can be more than data.)*
- **FR9 — Code that runs at an import sees Lean's order.** The `initialize` blocks of a file's modules MUST run at its import, once for each session, in the order of the places, and see the same registrations as in Lean. A block's result MAY be kept and copied for the next session where it's shown that running it again would give the same.

### What stays as it is

- **FR10 — Whoever needs everything gets everything.** A walk over all constants or all entries of an extension (`exact?`, a linter, `env.constants.fold`), and a library with machine code that can reach the environment, MUST find what Lean gives them, complete and in Lean's order. A library that can't reach one MUST NOT cause anything to be made.
- **FR11 — No addresses in any file.** Where a package brings its part of the index, that part MUST hold no address, and each reference in it MUST be checked before it's used (spec 017 FR51, FR76).
- **FR12 — An index is as right as the files it stands for.** An entry of the index MUST belong to the very file that a file's import would read, known as spec 011 FR33 and spec 017 FR74 say. What the index holds MUST be known by the objects that it was made of, never by a module's name: a module that's built again has other objects, so that a file which imports the new one never gets what was made of the old one.
- **FR13 — No second way.** When a step is on, the way that it replaces MUST be deleted with it (spec 006 FR11), for all supported versions.

### Showing it

- **FR14 — Each step has its proof.** Each of FR2, FR4, FR5, FR6 and FR7 MUST come with a theorem on Lean's three standard axioms, tied to the code as spec 006 FR19 asks. The one for FR5: a node of such a table goes by the entries below it alone, those with the same keys in their order, whoever put them in when; so the nodes of another file's table, with those made anew on the way to every entry that differs, are the table that Lean's import makes.
- **FR15 — What an import costs is gated.** *(review)* `perf` MUST hold a limit for the instructions and the memory of three imports: `import Lean`, `import Mathlib`, and a file with the 29 modules of Mathlib that quantum-topology's middle module imports. (These need no other project than Mathlib on the machine that asks.) A step MUST show, on whole builds, that it makes them faster or smaller; one that a whole build doesn't show isn't kept for speed's sake.
- **FR16 — What files share goes with them.** What a build makes for its files MUST be held by those files' sessions alone, and go when none of them has it any more. Nothing of it MAY have a limit, a time or a number that says how long it stays. The table that was made last of each extension MUST be held by all files that run, each from the beginning of its import until it ends, until the next one takes its place: so a file finds one to go on from as long as each begins before all others have ended, however short they are. (A small file has its own table only for the moment between its import and its end. Of 1,000 of them over Mathlib with 32 threads hardly one found another one's, but for the ended sessions that lay there and that nobody had freed yet: once these were freed at once, files made two to five times as many lists of entries anew.) What the build knows of a module's own content (which entry goes where) MAY stay as long as that module's objects. Nothing that a file reads MAY lead into a module that it doesn't import: a program may free that one and write over its file (spec 003 FR17). The table that it only holds may: once a program has freed any region, nobody goes on from such a table, and it's forgotten with no count in it read.

### The steps

The samples are of 1,225 modules of quantum-topology on Lean 4.33.1 with 174 threads, 6,008 s of processor time in all. "After" is an estimate until the step is measured.

| Step | What changes | Requirement | Today | After |
|---|---|---|--:|--:|
| 1 | `simp` lemmas and instances: a file goes on from the table of the running file that's most like it | FR5, FR16 | 397 s | to be measured |
| 2 | Each parser is made once for the build | FR8 | 144 s, with macros and elaborators | to be measured |
| 3 | Tables that nobody asks for aren't made (specializations, `grind`, part of `norm_cast`) | FR7 | 250 s | 15 s |
| 4 | Constants from one index | FR6, FR12 | 202 s | 10 s |
| 5 | An extension's state when it's first read | FR7 | 238 s | 20 s |
| 6 | The walk over the modules by their numbers | FR1, FR2 | 511 s | 10 s |
| 7 | Results of `initialize` blocks are kept | FR9 | 72 s | open |

Two costs have no step of their own, since they go down with the objects that aren't made any more: marking them for other threads (172 s) and freeing them (362 s). Step 1 is first because its tables are 73 of the 126 MB that an import makes.

In step 1 a file still goes through all running files' sets of modules (a bit for each module with entries), and through the lists that differ from the nearest one's. That's more than FR1 allows, and stays until a whole build shows it.

Until step 7 an import can't take less than the 60 ms that Mathlib's `initialize` blocks take in each session. So the first goal is 20 to 30 times less than today, and 100 times needs step 7.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO | unit, benchmark |
| FR2 | `xtask proof-check` (proofs/WalkOfAnImport.lean: the same modules, order, flags, parts and map, or the same error, as `importModulesCore`, for every graph); slean-lean `an_import_leaves_what_stock_leans_leaves` (unit env_import_walk.rs: 9,600 imports of modules that import each other by chance, stock Lean asked about each; files and packs, one thread and many); `an_error_leaves_no_module_that_its_import_was_in`, `what_cannot_be_built_ends_an_import_where_lean_reads_it`; `an_import_takes_what_stock_leans_takes`; `import_phases.lean` in `oracle slean-tests`; TODO: a module's file is asked for each import | unit, corpus |
| FR3 | TODO | unit |
| FR4 | TODO | corpus |
| FR5 | slean-tables `every_file_gets_the_table_that_inserting_one_by_one_makes` (3,000 files that begin and end while up to eight others run, most of them with nearly the modules of one that runs: each table beside the one that Lean's inserts make, object by object), `many_files_at_once_get_their_tables`, `keys_that_share_a_list_stand_in_the_files_order`, `an_entry_that_takes_out_another_leaves_the_trees` (its two files' trees are one, and the names are those worked out by hand), `two_modules_with_one_array_arent_one`, `a_pattern_with_a_million_keys`; slean-lean tests/unit `each_file_has_the_simp_lemmas_that_its_import_makes` and `each_file_has_the_instances_that_its_import_makes` (as many files, each a session of its own, beside the functions that an import calls for each entry; lemmas of one name in several modules, and in half of the files a lemma `h` with `← h`, of which the later takes out the earlier); slean-rt-core `who_runs_beside_nobody_has_nobody_to_share_with`; slean-rt `an_exchanged_map_is_the_one_that_inserts_make` (3,000 pairs of maps, with hashes that many keys share); `oracle slean-tests` (tests/lean/adversarial/modules_lake/tables_that_files_share.scenario: files that import the same modules in other orders, the hash of each whole table and each entry of the workspace's own, before and after three edits, beside stock Lean); `SLEAN_DEBUG=recheck` (every table made Lean's way as well: the process ends where one differs) | unit, integration, corpus |
| FR6 | TODO | unit, corpus |
| FR45 | `xtask proof-check` (proofs/NamesOfOwnFiles.lean, proofs/FoundByOneLook.lean); `oracle slean-tests` (tests/lean/env/constants_by_their_names.lean: each constant of the maps and each module's number is what's found by its name before a map is made, the same object, and no other name is found; tests/lean/adversarial/modules_lake/constants_in_files_of_their_own.scenario: the same of modules in files of their own, some with one theorem, some of the module system, built again with other names between the steps, and what each file is told is what stock Lean says; types_of_constants_by_their_names.lean: whether a name is a constant's, and which constant its type is, before any is made and after; constants_of_the_modules_read.lean, constants_of_some_modules_read.lean, already_imported.lean); slean-pack `what_a_file_says_by_names`, `two_files_whose_constants_are_said_to_have_one_hash`, `a_module_with_one_name_twice`, `who_has_a_name_wherever_the_modules_are` (200 imports of modules in files of their own, in packages' files and in copies of one, some built again with other names: each name's constants, functions and modules are those that one file after the other says), `each_module_is_found_by_its_names`; slean-base `what_was_found_is_told_for_its_key_alone`, `a_guess_is_given_to_whoever_says_that_its_theirs`; lean-obj `a_map_that_nobody_reads_any_more_is_left`, `whether_a_map_has_a_key_is_asked_without_making_it` | proof, corpus, unit |
| FR7 | TODO | unit, integration |
| FR8 | `xtask proof-check` (proofs/ParsersOnce.lean: whatever files ran before, and with whatever aliases and categories, each has the parsers that it would have made alone); slean-tables `a_parser_is_given_to_who_has_what_it_names`; slean-ir `what_is_everyones`; `oracle slean-tests` (tests/lean/adversarial/elab/parsers_of_constants.lean: what a program is told of each kind of constant, and of a description that names what isn't there); `oracle slean-tests` (tests/lean/adversarial/modules_lake/parsers_made_once.scenario: 26 modules of one build that import the same syntax, some of them behind an initializer that puts another parser under one of Lean's names, or one of its own, before and after two edits of the syntax, beside stock Lean; a_parser_whose_code_is_hidden.scenario, a_parser_that_calls_leans_private_function.scenario: modules of which some have the code of a function that a parser's text calls, another module's or Lean's own, and some its type alone, whose import stock Lean refuses); `SLEAN_DEBUG=recheck` (each parser that's given is made once more: the process ends where one differs) | unit, integration, corpus |
| FR9 | TODO | integration |
| FR10 | TODO | integration, corpus |
| FR11 | TODO | unit |
| FR12 | TODO | integration |
| FR13 | `review: the commit that turns a step on deletes what it replaces, on every supported version` | review |
| FR14 | step 1: `xtask proof-check` (proofs/shared-tables) | proof |
| FR15 | `review: whole builds before and after each step, on one quiet machine` | review |
| FR16 | step 1: slean-tables `a_table_goes_with_its_file`, `a_table_leads_to_its_own_modules_alone` (nothing that a file reads leads into a module that it doesn't import), tests/latest.rs `the_last_table_is_there_for_whoever_runs` (its file has ended, and another one goes on from it; one of each extension at a time; none once no file runs; and none is read or counted once a program has freed a region), `a_table_is_forgotten_once_a_region_was_freed` (spec 003 FR17) | unit |
| FR17 | `xtask proof-check` (proofs/NamesInCommon.lean: an import is told each name that it has more than once, whatever others entered before, and its maps are the ones that Lean's inserts make, and so are those of an import that goes by parts, however many there are); slean-olean-abi `what_modules_share_is_what_a_look_at_all_names_finds`, `a_large_import_finds_in_parts_what_a_look_at_all_names_finds`, `the_names_an_earlier_module_took_are_noted`, `constant_maps_have_leans_layout`, `the_first_of_several_conflicts_ends_the_import`, `imports_build_the_same_maps_and_start_no_thread_in_a_taken_budget`, `files_beside_each_other_read_a_name_once`, `a_freed_modules_names_arent_read` | integration, unit |
| FR18 | `xtask proof-check` (proofs/MapsTogether.lean: once each cell was looked at, from the last one made to the first, nobody has one and nobody gets one, whatever other threads do meanwhile); slean-olean-abi `a_sessions_maps_go_together_once_nobody_has_an_entry`, `a_list_stays_while_somebody_goes_through_it`, `the_maps_of_a_session_are_shared_from_the_start`; slean-cli tests/what_ended_files_leave.rs `an_ended_files_maps_go_while_others_run` | integration, unit |

## Decision log

### DEC-1 — An import that costs what a file uses

vjeux, Dec 26, 2026: "I feel like we are terribly inefficient in how we import things. My gut feeling is that real code barely uses any of the import but we do the full work", "Based on this insight how would we take advantage of it to make importing 100x faster?", and "Please spec it out and have a lane implement it".

**Why.** Measured on the same day with Lean 4.33.1's own `.olean` files, for 400 random modules of quantum-topology and 600 of Mathlib (medians):

| of what a module imports, its finished constants name | quantum-topology | Mathlib |
|---|--:|--:|
| constants | 377 of 445,118 | 232 of 189,924 |
| `simp` lemmas | 16 of 57,121 | 15 of 28,405 |
| instances | 152 of 23,932 | 70 of 13,462 |
| modules that these lie in | 97 of 4,733 | 47 of 2,369 |

`simp` also reads lemmas that it then drops: about 2% of its table. An index of 1,547,130 names, asked for the 377 that a module names and whether each is visible, answers in 0.4 ms; joining the sets of what a module's imports see takes 0.01 ms.

**Rejected:**
- *Working out before the import what a file will need.* What `simp` and instance search ask for depends on the goal at that moment.
- *One finished table for all files that see the same entries:* 400 modules see 330 different sets of notation and 397 different sets of `simp` lemmas.
- *A picture of finished objects, mapped from a file:* it holds addresses (spec 017 FR76).

### DEC-2 — The order of imports is Lean's, always

Two files that import the same modules in another order can get different answers: where two entries fit equally well, the later one is tried first. With their imports in reverse order, 571 of 600 modules of Mathlib and 393 of 400 of quantum-topology gave the same constants, none failed, and nearly all that differed were proofs. So the order seldom matters, but it does: an index that all files share knows no order of its own, and each file's places settle every tie. Dec 26, 2026.

### DEC-3 — Shared nodes, not one table with a filter

One table for the whole build, whose answers are filtered by what a file sees, would spare a file its own steps. But every reader of a table would have to know of the filter: `simp`, instance search, a tactic of Mathlib's that reads the table itself, a library with machine code. A shared node is the same object that Lean's import makes, so none of them can tell. Dec 26, 2026.

### DEC-4 — Keeping whole imports isn't a step

Since spec 044 a build keeps an import that two files made, and a later file with the same first modules goes on from it. Walking such an import once, so that it can be shared, is 272 s of the samples above. Without any of them the 1,225 modules took 84.2 s for 85.3 by the clock and 6,278 s for 6,192 of processor time (medians of four rounds by turns): they save what they cost, and no more. They stay as they are, and are measured again after step 1. Dec 26, 2026.

### DEC-5 — Nodes from the running file that's most like it, not trees that a build remembers

Two files of a project see different sets of modules, but the one that runs beside a file has most of what it needs. Counted from every entry of `simp` and the instances, with all its keys, of Mathlib's 8,713 modules, TauCeti's 1,996 and the 356,343 of quantum-topology over their import graphs (simulated):

| | Mathlib, 80 at once | TauCeti, 80 | quantum-topology, 100 |
|---|--:|--:|--:|
| a file's tables | 13 MiB | 21 MiB | 36 MiB |
| whole trees by symbol, held by running files: made, of all bytes | 37% | 51% | 31% |
| whole trees by symbol, kept until the last file that has them: made; held at the peak | 26%, 1.0 GiB | 36%, 1.4 GiB | 6%, 127 GiB |
| nodes from the most similar running file: made; held at the peak | 6.5%, 0.13 GiB | 10%, 0.3 GiB | 6.2%, 0.27 GiB |

Ten symbols have 31% of all entries, and for these nearly every file sees another set of modules: a whole tree is hardly ever the same one twice. A node further down mostly is. And with nodes nothing has to outlive the running files, so nobody has to say how much may stay, or for how long.

"Most like it" is the running file with the fewest entries in modules that only one of the two has. Where two files have the same modules in another order, an entry can stand elsewhere only if a module between has moved, so only the lists that such modules have are looked at.

**Rejected:** *trees by symbol, remembered by the build up to a limit* (the first form of this step, Dec 26, never landed): 4 GiB at most, those let go first that nobody had used for the longest time. It took 7% off a build of 1,225 modules, but the limit was a guess, and the largest trees are the ones that hardly any two files share. Dec 27, 2026.

## Open questions

- **OQ1 — `initialize` blocks.** Which of Mathlib's hundred or so files with such blocks only register things and fill references, so that their result can be kept (FR9)? What shows it?
- **OQ2 — What asks for everything.** Which commands of ordinary files walk over all constants or entries (FR10), and how often in Mathlib and quantum-topology?
- **OQ3 — Memory of the index.** A build holds what any of its files imports. For the 1.5 million constants of a large project, how much is that, and what may be let go of when no file that's left to build sees it (FR16)?
- **OQ4 — Packages.** Does a package's part of the index come with its pack, or is it made on the first import of a build?
