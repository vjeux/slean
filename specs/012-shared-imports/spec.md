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
- **FR5 — Tables of patterns are shared.** The tables that find entries by the shape of a term (`simp` lemmas, instances and those built like them) keep their entries by the symbol that a pattern begins with, a tree for each symbol. Files whose visible entries for a symbol are the same, in the same order, MUST share that symbol's tree. The table that a file gets MUST be the very one that Lean's import makes, object for object, so that nobody who reads it has to know that it's shared: not `simp`, not a tactic of a package, not a library with machine code. An entry that takes another one out (a lemma `← h` takes out `h`), and one that replaces another it's equal to, MUST act as they do when this file's entries are put into an empty table, one after the other.
- **FR6 — Constants are shared.** A name MUST lead to its constant through the build's index, with no map made for a file. A file's own constants stay in a map of its own.
- **FR45 — A file says by a name which constants it has.** A library's file (Lean's own, a package's) and a module's own have indexes that say which names they have. Whoever asks a set of files for a name (`slean_pack::together`) MUST be told what a walk through each module's constants finds: the constant, or its module's number, and of two modules that have the name both. An import can have thousands of modules' own files, and whoever looks for a name MUST NOT ask each of these: the process has one table of the modules that ever had a file of their own, by half of the hash of each name that such a file has a constant or a function of (`slean_pack::own_names`). What it says MUST NOT be an answer by itself: a module's file may have been built again without that name. (proofs/NamesOfOwnFiles.lean.) What somebody has found of a name MAY be found again by one look (`slean_base::found`), and such an entry MUST NOT be believed where it's found by a hash, but only once the name of what it leads to was compared (proofs/FoundByOneLook.lean). **From Lean 4.37 on** an import has no maps of its constants but three prefix trees (`ImportedConsts`: of the private and of the public scope, and of the names that the modules' code has besides), which Lean merges from each module's own, level by level, while somebody searches them. Where each module of an import is in a file with indexes, whoever looks for a name there MUST be given what these trees have under it out of the files: the constant, and the number of the first module that has it. That MUST be the same object that the tree has. The names that two modules of an import have MUST be settled as the import is made, in its order and by Lean's own rule (`resolveImportedEntry`, by `subsumesInfo`); where two constants of one name don't go together the import goes Lean's way, which says so in Lean's words, and so it does where a module is in no such file, or a file has a constant without a name. (proofs/NamesInFiles.lean: for every name the files say what Lean's search finds in the merged tree.) The trees are there for whoever goes through one: the first step merges it, as Lean does. The files stand for the tree that the import made and for no other (`const_trie::in_files`): a program that puts another tree in its place has that one searched.
- **FR7 — A table or a state that nobody asks for isn't made.** The state that an extension makes of its imported entries (`addImportedFn`) MUST be made when something first reads it, from this file's visible entries in the order of their places, with the environment that Lean's import gives it. Where that function can do more than compute, it MUST run at the import, as in Lean. Only an extension of Lean's own whose function is a plain fold over its entries is known to do no more. The others evaluate declarations (attributes, macros, elaborators, linters, simprocs; in Mathlib `positivity`, `gcongr` and `tacticAnalysis`), or are a user's, whose function may print or panic.
- **FR8 — A parser's value is made once for a build.** The value behind an imported parser, macro, elaborator or token MUST be computed once for a build, not once for each file, unless what it's computed from can differ from file to file: another definition of a name, or a reference that a session has for itself (spec 044 FR2). What can't be shown to be the same MUST be computed again.
- **FR9 — Code that runs at an import sees Lean's order.** The `initialize` blocks of a file's modules MUST run at its import, once for each session, in the order of the places, and see the same registrations as in Lean. A block's result MAY be kept and copied for the next session where it's shown that running it again would give the same.

### What stays as it is

- **FR10 — Whoever needs everything gets everything.** A walk over all constants or all entries of an extension (`exact?`, a linter, `env.constants.fold`), and a library with machine code that can reach the environment, MUST find what Lean gives them, complete and in Lean's order. A library that can't reach one MUST NOT cause anything to be made.
- **FR11 — No addresses in any file.** Where a package brings its part of the index, that part MUST hold no address, and each reference in it MUST be checked before it's used (spec 017 FR51, FR76).
- **FR12 — An index is as right as the files it stands for.** An entry of the index MUST belong to the very file that a file's import would read, known as spec 011 FR33 and spec 017 FR74 say. What the index holds MUST be known by the objects that it was made of, never by a module's name: a module that's built again has other objects, so that a file which imports the new one never gets what was made of the old one.
- **FR13 — No second way.** When a step is on, the way that it replaces MUST be deleted with it (spec 006 FR11), for all supported versions.

### Showing it

- **FR14 — Each step has its proof.** Each of FR2, FR4, FR5, FR6 and FR7 MUST come with a theorem on Lean's three standard axioms, tied to the code as spec 006 FR19 asks. The one for FR5: putting all entries into an empty table in their order gives the same table as putting each symbol's entries into a tree of their own, in that order, and then the symbols into the table in the order of their last entries. (Where two symbols share a slot of the table, the one that an entry touches goes to its end.)
- **FR15 — What an import costs is gated.** *(review)* `perf` MUST hold a limit for the instructions and the memory of three imports: `import Lean`, `import Mathlib`, and a file with the 29 modules of Mathlib that quantum-topology's middle module imports. (These need no other project than Mathlib on the machine that asks.) A step MUST show, on whole builds, that it makes them faster or smaller; one that a whole build doesn't show isn't kept for speed's sake.
- **FR16 — What a build shares has a limit.** What a build keeps for its files MUST stay below a limit that goes by the machine's memory. Past it a file MUST make for itself what's missing, with the same answers.

### The steps

The samples are of 1,225 modules of quantum-topology on Lean 4.33.1 with 174 threads, 6,008 s of processor time in all. "After" is an estimate until the step is measured.

| Step | What changes | Requirement | Today | After |
|---|---|---|--:|--:|
| 1 | `simp` lemmas and instances: a tree for each symbol, shared by the files that have the same entries for it; the sets of their names made in one go | FR5, FR16 | 397 s | to be measured |
| 2 | Each parser's, macro's and elaborator's value is made once for the build | FR8 | 144 s | 30 s |
| 3 | Tables that nobody asks for aren't made (specializations, `grind`, part of `norm_cast`) | FR7 | 250 s | 15 s |
| 4 | Constants from one index | FR6, FR12 | 202 s | 10 s |
| 5 | An extension's state when it's first read | FR7 | 238 s | 20 s |
| 6 | The walk over the modules by their numbers | FR1, FR2 | 511 s | 10 s |
| 7 | Results of `initialize` blocks are kept | FR9 | 72 s | open |

Two costs have no step of their own, since they go down with the objects that aren't made any more: marking them for other threads (172 s) and freeing them (362 s). Step 1 is first because its tables are 73 of the 126 MB that an import makes.

In step 1 a file still goes through its modules' symbols, about 30,000 short steps, puts finished trees into a table of its own, and makes the two sets of names (57,000 lemmas, 24,000 instances for a file there). That's more than FR1 allows, and stays until a whole build shows it (OQ5). Counted over the import graph, 5.9% of today's `simp` entries and 4.8% of the instances are still put into trees for 1,225 modules, 2.8% and 2.2% for 35,678.

Until step 7 an import can't take less than the 60 ms that Mathlib's `initialize` blocks take in each session. So the first goal is 20 to 30 times less than today, and 100 times needs step 7.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO | unit, benchmark |
| FR2 | `xtask proof-check` (proofs/WalkOfAnImport.lean: the same modules, order, flags, parts and map, or the same error, as `importModulesCore`, for every graph); slean-lean `an_import_leaves_what_stock_leans_leaves` (unit env_import_walk.rs: 9,600 imports of modules that import each other by chance, stock Lean asked about each; files and packs, one thread and many); `an_error_leaves_no_module_that_its_import_was_in`, `what_cannot_be_built_ends_an_import_where_lean_reads_it`; `an_import_takes_what_stock_leans_takes`; `import_phases.lean` in `oracle slean-tests`; TODO: a module's file is asked for each import | unit, corpus |
| FR3 | TODO | unit |
| FR4 | TODO | corpus |
| FR5 | TODO | unit, corpus |
| FR6 | `xtask proof-check` (proofs/NamesOfAnImport.lean: from Lean 4.37 on, a name leads to the constant that Lean's search in the trees of an import finds, from the node of its prefix, too); `oracle slean-tests` (tests/lean/adversarial/elab/trees_made_by_hand.lean: trees of constants that a program makes, whose children are in other orders than an import has them in, and what's found there); slean-rt `a_name_is_found_from_its_prefix_s_node`, `lookup_cache_memoizes_the_walk`, `files_stand_for_their_own_tree_alone`; slean-lean `children_are_in_the_order_of_lean_s_sort`. One index for all files of a build: TODO | unit, corpus |
| FR45 | `xtask proof-check` (proofs/NamesInFiles.lean, proofs/NamesOfOwnFiles.lean, proofs/FoundByOneLook.lean); `oracle slean-tests` (tests/lean/adversarial/elab/names_of_an_import.lean and names_of_a_module_s_import.lean: each node of an import's trees is gone through, and each name there, and names that nobody has below it, is what a search finds, in all ways that Lean has to ask; tests/lean/adversarial/modules_lake/one_name_in_several_modules.scenario: what a file finds under names that several of its modules have, by the order of its imports and by what each module shows, and two that don't go together; and what an import's trees have at their roots where a module's code has a function without a name); slean-pack `what_a_file_says_by_names`, `two_files_whose_constants_are_said_to_have_one_hash`, `a_module_with_one_name_twice`, `who_has_a_name_wherever_the_modules_are` (200 imports of modules in files of their own, in packages' files and in copies of one, some built again with other names: each name's constants, functions and modules are those that one file after the other says), `each_module_is_found_by_its_names`; slean-base `what_was_found_is_told_for_its_key_alone`, `a_guess_is_given_to_whoever_says_that_its_theirs`; lean-obj `a_map_that_nobody_reads_any_more_is_left`, `whether_a_map_has_a_key_is_asked_without_making_it` | proof, unit |
| FR7 | TODO | unit, integration |
| FR8 | TODO | integration |
| FR9 | TODO | integration |
| FR10 | TODO | integration, corpus |
| FR11 | TODO | unit |
| FR12 | TODO | integration |
| FR13 | `review: the commit that turns a step on deletes what it replaces, on every supported version` | review |
| FR14 | TODO | integration |
| FR15 | `review: whole builds before and after each step, on one quiet machine` | review |
| FR16 | TODO | unit, benchmark |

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

### DEC-3 — Shared trees, not one table with a filter

One table for the whole build, whose answers are filtered by what a file sees, would spare a file its 30,000 steps. But every reader of a table would have to know of the filter: `simp`, instance search, a tactic of Mathlib's that reads the table itself, a library with machine code. A shared tree is the same object that Lean's import makes, so none of them can tell. Dec 26, 2026.

### DEC-4 — Keeping whole imports isn't a step

Since spec 044 a build keeps an import that two files made, and a later file with the same first modules goes on from it. Walking such an import once, so that it can be shared, is 272 s of the samples above. Without any of them the 1,225 modules took 84.2 s for 85.3 by the clock and 6,278 s for 6,192 of processor time (medians of four rounds by turns): they save what they cost, and no more. They stay as they are, and are measured again after step 1. Dec 26, 2026.

### DEC-5 — No tree kept for each beginning, and none freed one by one

A symbol's tree is a function of its entries in their order. Keeping one for every beginning of such a list would be 13.9 million for `simp` alone in 35,678 modules. Kept where an import ends, they're 400,522, of which 231,247 are seen by a second import. What's kept is never freed: counting who holds a tree would be a counter that all threads write to, for each of 5,600 symbols of each import. So FR16 has the limit. Dec 26, 2026.

## Open questions

- **OQ1 — `initialize` blocks.** Which of Mathlib's hundred or so files with such blocks only register things and fill references, so that their result can be kept (FR9)? What shows it?
- **OQ2 — What asks for everything.** Which commands of ordinary files walk over all constants or entries (FR10), and how often in Mathlib and quantum-topology?
- **OQ3 — Memory of the index.** A build holds what any of its files imports. For the 1.5 million constants and the million trees of a large project, how much is that, and what may be let go of when no file that's left to build sees it (FR16)?
- **OQ4 — Packages.** Does a package's part of the index come with its pack, or is it made on the first import of a build?
- **OQ5 — A file's steps in step 1.** Do the 30,000 steps show in a whole build? If they do, a table's upper part can be shared as well, or a filter be put where slean's own code asks (DEC-3).
