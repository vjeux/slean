/-!
# An edit below a module (`lake build` keeps one that asked for nothing that's otherwise)

A module's run asks its imports questions. Which one comes next goes by the answers so far: a run is a tree. If the answers on its way are the
same in another world, the run is the same, and so are its questions and its result (`same`).

A run writes down its questions (`Record`): every name that it asks for, whatever the answer; of a theorem apart from that whether it looked into the proof, for who only uses
it goes by what it states (`Known.stated`, `Changed.proofs`); namespaces; where a declaration stands; the names that end in a
word; a table that's given as a whole; and that it went through everything. After an edit the files of the changed modules are held beside what they were
(`compare`): of which names each says something else now, whether that's more, less or another thing, or that this isn't told by names. A module above is
kept where its record has none of that, and no two modules say something of such a name (`again`). Then its run is what it was, and its record is right for the
next edit, too (`kept`).

A module that's built several times has versions, each with how it differs from the one before (`later`). Whoever ran on one of them is told right by those
behind it (`later_right`, `UpTo.since`); so nobody needs the older files any more.

A module's pack keeps half of each hash in the record, and none of what the packages' packs have (`Stored`): that's enough (`fewer`, `back_right`).
`kept_by_lake` has all of it together, as `lake build` goes by it.

**What it's proved of.** `compare`, `askedIn`, `again` and `later` are written here as they are in the code, and `kept` is about these. An answer (`world`)
is as rich as it can be: of a name all that every module says of it, so that whoever asks less learns no more. Names, tables and modules are
known by hashes (`Known.hash`), which two can share: that's never needed to be otherwise, and a module runs for nothing then.

**What it takes from the code, function by function,** is in the table: which question each of them asks that gets at what an environment has
of its imports, and that it notes what `Record.noted` asks for. `cargo xtask import-doors` is red for one that isn't in it, and `proof-check` for
one that has changed since it was read.

**What isn't here.**
- That a run goes by its text, its options, its Lean and the answers that `Ask` has, and by nothing else. The clock, a random number, a process, the
  standard input, a device, a file that the kernel makes up as it's read, the count of heartbeats, a limit that was met, a library that isn't slean's, a module that a program imports or
  reads by itself, another file that it has elaborated: `everything`. (Who begins an import says whose it is, `Whose`, and only the header's says nothing here: what a run is given for its header `compare` asks of each module.) An address isn't noted; nobody but a
  program can see one, and it's another one at each run. Nor is it a question in which order the threads of a program come to
  something: such a run has several results, and the one that's kept is as right as any other of them (`Record::races` says that there can be several).
- That what stands for an answer from outside (`Value`) stands for that one alone: the record has its digest (`record::answer`: BLAKE3), and of a file that was read that of its bytes.
- That a program which reads a file got what the file held when it was opened, for that's what the record says: at the end of the run each is asked once more, and where it's another file by then, or holds something
  else, nothing can be said (`Run::takes`).
- Why the system refuses a file, where it's there: that can be a directory above it, or how many files are open, and nobody can ask for it again. So who was told that has `everything` (`Told::KindOrWhy`).
- What slean gives a program in the place of a file that the disk doesn't have (a module's `.olean`, which its pack stands for): who got that has `everything`, and who was told that there's nothing is told otherwise from
  the build on that makes the module (`record::now`: nobody can say it then).
- That a table of `BY_NAME` is read by asking the module that has a name for that name alone, and that importing it does nothing else: Lean's source
  says so, table by table (`xtask/src/skip_replay.rs` asks it of real libraries). An entry that's otherwise in one of Lean's other tables (`UNNOTED`) is `none`.
- **A program's table, any that Lean doesn't register itself, is `own`:** nobody knows how it's read, but it's slean's own code that gives somebody its entries, and that says so each
  time, of one module or of all, also where it's asked for one name. An import gives a program's function what every module has, and that's all of the table; but for the functions of tables
  that Lean's own code registers for a program with a function that gives the same whatever it's given (`Step::Ignores`: Lean's source says `fun _ => {}`). Which entries a table gets goes by the
  name that its extension has just then in Lean's list, and a program can change that. So each name under which it ever got some counts.
- That nobody asks beside a function (`Known.beside`) but of the module that has it. Which module has a name `f._boxed` is asked of all, too; the answer only
  says by which number the process knows the code of `f`'s own boxed version.
- Which modules are loaded, in which order, and with which flags: from the imports of each, which `compare` asks to be the same.
- Where a module's source, its packages and `lean` lie, what it's run with, and the variables that Lean itself goes by: `Given::of`, which has to be the same.
- What its library `needs`, for Lean is told nothing of it: Lake alone knows it, and has it in the module's trace. What a target has made there a run comes to by a question (`outside`), by an import whose files the build's traces
  don't name (`has_all`: such a run has no record) or by a library that it loads (`everything`). Everything else in the trace is compared (`same_but_asked`).
- That `Known.stated` is all of a theorem's constant but its proof (`changes.rs`: `statement`), and that nobody in slean's own code gets at that but by the function that notes it: the field
  has another name (`value_unrecorded`), and each that uses it is in the table.
- What a program gets by taking one of Lean's objects apart by hand: the interpreter and just-in-time code tell of each such read
  (`raw_fields.rs`: `ASKED`, and the arrays of states among `ALWAYS`). Whether it's one of Lean's is told by what the field holds, for no object says of
  which type it is: an array that's never freed is a module's, or `some` of a tree; a node with a thunk for what's below it is one of the imports' merged trees (Lean 4.37), of which nobody but an import makes any, or who merges modules' trees himself;
  and a count is one that slean's own code took. More than these can count as such, a user's array that's never freed, say: the module runs for nothing then. (Where a single module has any constant, what's merged is that one's own tree, which has no such node. So who's given that has `all`.)
- What it gets by a function that goes through an object whatever it is, and reads no field that tells: one that copies it, compares it or hashes it
  (`shareCommon`, `deepCopy`), and the writer of the module's own file, which has all that a program put into a table of its own. Each of these says at
  every constructor's object that it's there (`goes_through`), and that's told as a read of each field that's watched. (The module's own data, at the
  root of each official file, isn't: the run has asked for all that lies there.)
- What a run gets that another run of the process has made: an import (its questions come with it, and what its programs were given), the code of an imported function (who runs a
  function has it in its record, or one that comes to it, and `lake build` asks what that is). Nothing else goes from one run to another by a name: `specs/044-session-isolated-refs/global-state.tsv`
  has each value of the process that outlives a run, with what it is.
- That an edit was told by the very build of slean whose run wrote the record. Which edits are told by names, and which table alone, is one thing with what a run writes down of its
  questions: another build may do both in another way, and then its words say nothing here (`Grown::is_at`, `Given::of`).
- That a file of Lean's own is the one of the hash that the `.hash` beside it says, where the file's identity is the same before that is read and after: official Lake goes by that, too, and whoever
  builds a module takes its `.hash` away before the file is another, and writes it last. So a module in such files (`Of::Files`) is none of `ours`, and is what the build's traces say of it.
- That a run's record is that run's, from its first question to its last. A run within it, of a file that its code has elaborated, notes its questions in the same one, and only who began the
  run takes it (`Run`): one that took it away in between left a module's record with the questions behind that, and none before.
- That two that are given the same record are: a module's file and its record are written by one run, and thrown away together. That files of one hash are one
  file, as Lake takes for granted.

| here | in the code | as read |
|---|---|---|
| `compare`, `compareParts` | `engines/slean-pack/src/changes.rs` `steps` | `fb9016ff` |
| `comparePart`, `compareTables`, `compareTable` | `engines/slean-pack/src/changes.rs` `step` | `20d5d201` |
| `differ` | `engines/slean-pack/src/changes.rs` `differ` | `a25cd798` |
| `asStated`: all that the row of a theorem says but its proof | `engines/slean-pack/src/changes.rs` `statement` | `f11004a5` |
| the constants' rows, each with all that it says | `engines/slean-pack/src/changes.rs` `Side::constants` | `928c40a4` |
| the functions' rows | `engines/slean-pack/src/changes.rs` `Side::functions` | `ce19229d` |
| the tables' rows | `engines/slean-pack/src/changes.rs` `Side::tables` | `163b1f3e` |
| `rows` | `engines/slean-pack/src/changes.rs` `Side::entries` | `4b14b9b2` |
| `Changed.ofNames`: a name, and what it ends in | `engines/slean-pack/src/changes.rs` `Changed::name` | `40b0530d` |
| `Known.kind`, `Known.about`: the tables that answer by name | `engines/slean-pack/src/changes.rs` `BY_NAME` | `bbbae3c8` |
| `Known.kind`: `own`, of Lean's tables | `engines/slean-pack/src/changes.rs` `ITS_OWN` | `829c3fb7` |
| the same: `other`, the rest of Lean's. One that's in none of the three is a program's, and `own` | `engines/slean-pack/src/changes.rs` `UNNOTED` | `7f2df4d0` |
| the same: which of the three has a table that Lean registers | `engines/slean-pack/src/changes.rs` `may_grow` | `27ed7be2` |
| `all`: where one that Lean registers is in none of them | `ports/slean-lean/src/env/environment.rs` `before_programs` | `ee0a7357` |
| `askedIn` | `engines/slean-pack/src/changes.rs` `Changed::asked_in` | `f432d600` |
| `again` | `engines/slean-pack/src/changes.rs` `why_again` | `1b9332f7` |
| `Changed.without` | `engines/slean-pack/src/changes.rs` `Changed::without` | `dc508e99` |
| `later` | `engines/slean-pack/src/grown.rs` `Versions::then` | `fab9387f` |
| the same: told by this build of slean, else it counts as told by nobody | `engines/slean-pack/src/grown.rs` `Grown::is_at` | `3dae09f0` |
| the same: which one that is | `ports/slean-lake/src/build/kept.rs` `this_build` | `e39d9787` |
| `UpTo.since`: who saw one of the versions hears of those behind it | `engines/slean-pack/src/grown.rs` `Versions::at` | `2047033c` |
| `Known.names` and `Known.beside`: what a function comes to at once | `engines/slean-pack/src/calls.rs` `calls_in` | `20b9cc63` |
| the same: which functions a module has code of (one without a name has the anonymous one) | `engines/slean-pack/src/calls.rs` `each_function` | `d5487538` |
| the same: all names in one's code | `engines/slean-pack/src/calls.rs` `each_name` | `47338fcd` |
| `Back` | `engines/slean-pack/src/calls.rs` `Callers::back_from` | `a2bf5512` |
| `named`: which of some functions the code of a package's pack names | `engines/slean-pack/src/calls.rs` `named_in` | `ca211577` |
| `Asks.alone`: the names of a module, a pack's | `engines/slean-pack/src/changes.rs` `names_in` | `b2c79744` |
| the same of files of Lean's own | `engines/slean-pack/src/changes.rs` `names_in_files` | `d1b40d7f` |
| the same, first by their hashes alone: a name that a module there says something of, or that its code names, is an object with its hash as a word (or the one without parts) | `engines/slean-pack/src/changes.rs` `Words::in_files` | `b1e8dc8a` |
| the same: so no other one is asked of its objects | `ports/slean-lake/src/build/kept.rs` `Named::words` | `8292dcc9` |
| the same: which of the names a module says something of | `ports/slean-lake/src/build/kept.rs` `Named::has` | `0170ab7f` |
| `Asks.names_all`, of a module in such files: all names in its code, those that `each_name` finds in its pack | `engines/slean-pack/src/calls.rs` `names_in_code_of` | `4bfd4541` |
| which modules a run is given, and what each was then: `Asks.others`, `Asks.how` | `ports/slean-lake/src/build/kept.rs` `decided` | `7ff0b535` |
| the same: all else that the module's trace names is as it was, but what its library needs | `ports/slean-lake/src/build/common.rs` `same_but_asked` | `6f453255` |
| the same: what the trace calls that | `ports/slean-lake/src/build/library.rs` `extra_dep_caption` | `37140877` |
| what they are, by the files that Lean opens (proofs/WalkBelow.lean, `packs_are_the_map`) | `ports/slean-lake/src/build/kept.rs` `Given::of` | `31852de7` |
| the same, Lean's own library first | `ports/slean-lake/src/build/kept.rs` `Given::rows` | `fd28ea2f` |
| the same: each as it was when the module ran, and its versions since | `ports/slean-lake/src/build/kept.rs` `Named::at` | `b94fa79d` |
| the same: what was written down of one, if that's of the pack that this build's traces name | `ports/slean-lake/src/build/kept.rs` `Named::grown` | `cb7c46f3` |
| the same, as one digest; `Asks.still`: a package's pack stands there by its content, so if it's another one the module runs | `ports/slean-lake/src/build/kept.rs` `Given::digest` | `7abe4436` |
| `Asks.how`, `Asks.alone` and `Asks.comes`, handed to `again` | `ports/slean-lake/src/build/kept.rs` `asked_again` | `faa6b15c` |
| `later`, of the copy of the last pack and the new one | `ports/slean-lake/src/build/kept.rs` `grown_since` | `d9d3a59c` |
| the same, of one that comes out of Lake's artifact cache | `ports/slean-lake/src/build/kept.rs` `of_cached` | `b31ac347` |
| which pack is the last that a build made that ended well | `ports/slean-lake/src/build/native_slean.rs` `last_made` | `80396a6a` |
| what stands for the files that an importer sees | `ports/slean-lake/src/build/native_slean.rs` `seen` | `bd69e10a` |
| what a run was given and asked, once its files are there | `ports/slean-lake/src/build/kept.rs` `of_made` | `155b8370` |
| `Stored`: without what the packages' packs have, Lean's own library's among them | `ports/slean-lake/src/build/kept.rs` `without_the_packages` | `41a70707` |
| `Stored`: which packs these are: the packages' alone, no module's of the build, each once | `ports/slean-lake/src/build/kept.rs` `packages` | `6818b42e` |
| `Stored`: a part of each hash | `engines/slean-base/src/record.rs` `Record::in_short` | `dc73b55b` |
| `short` | `engines/slean-base/src/record.rs` `Id::of` | `2e0311eb` |
| `Asks.still`, of a module in files of Lean's own: which files the build's traces name by their hashes, as a run says that it has read them | `ports/slean-lake/src/build/native_slean.rs` `File::is` | `eb4274fc` |
| the same: how a run says it | `engines/slean-pack/src/made_of.rs` `file` | `b22dbcc0` |
| the same: two that are named at one place are one module's, or it's as if nobody had named it | `ports/slean-lake/src/build/native_slean.rs` `Names::name` | `b7bc8d1c` |
| the run has read these files, and no others | `ports/slean-lake/src/build/kept.rs` `has_all` | `35c18617` |
| `Asks.alone`: which of the modules has a name | `ports/slean-lake/src/build/kept.rs` `Packs::who_has` | `6ef6192a` |
| `loads`, for `Asks.alone` and `Asks.comes`: that each pack which the module is given is among those that are asked, whatever an earlier build of the process asked | `ports/slean-lake/src/build/kept.rs` `Packs::numbers` | `9a29761e` |
| `Asks.comes`: `ours` are the modules of the build, `theirs` what the packages' packs have, and `named` what their code names | `ports/slean-lake/src/build/kept.rs` `Calls::comes_to` | `49432e10` |
| the same: of all packs that have a number | `ports/slean-lake/src/build/kept.rs` `Packs::comes_to` | `1368bc2a` |
| the same: whose code those are. `ours` are the modules that this slean has built; one in files of Lean's own is among the others | `ports/slean-lake/src/build/kept.rs` `Calls::add` | `126d7178` |
| `Asks.names_all`: each package's code is asked, and that of each module in files of Lean's own, of each function that's found | `ports/slean-lake/src/build/kept.rs` `Calls::ask` | `9f1404f8` |
| `theirs`, for that and for `Stored` | `ports/slean-lake/src/build/kept.rs` `Theirs::has` | `f6744259` |
| the same: the functions that a package's indexes don't have | `engines/slean-pack/src/changes.rs` `functions_beside` | `e371e8a6` |
| what a module without a run gets: the same files, and a new trace | `ports/slean-lake/src/build/kept.rs` `stays` | `e268fda7` |
| the same: that trace | `engines/slean-pack/src/lake_traces.rs` `put_trace` | `ad5bbd4d` |
| which modules it's asked of | `ports/slean-lake/src/build/module_imports.rs` `elab_fetch` | `23340db1` |
| `kept`'s `outside`: each question that a program put to what's outside Lean is asked again, and what stands for the answer is compared | `engines/slean-base/src/record.rs` `Record::moved` | `ea4eb309` |
| the same: what stands for the answer now, asked as the runtime's functions ask; and that nobody can say it where the system refuses a program something and tells it why, or slean gives it something that the disk doesn't have | `engines/slean-base/src/record.rs` `now` | `ae774862` |
| `Record`, written | `engines/slean-base/src/record.rs` `Record::to_bytes` | `5dcc39bd` |
| `Record`, read | `engines/slean-base/src/record.rs` `Record::from_bytes` | `93ed4814` |
| `noted`, `name` | `engines/slean-rt/src/containers/asked.rs` `name` | `1b6aa26d` |
| the same: a thread that told of it doesn't again | `engines/slean-rt/src/containers/asked.rs` `name_told` | `db2db9b9` |
| `noted`, `proof` | `engines/slean-rt/src/containers/asked.rs` `proof_of` | `bedc24fa` |
| the same: who looks into a theorem's proof takes it here, and `Known.stated` is all else | `ports/lean-types/src/lean/declaration.rs` `TheoremVal::is_looked_into` | `28b79f18` |
| the same | `ports/lean-types/src/lean/declaration.rs` `TheoremVal::value` | `9b2f2ef6` |
| `Known.stated`: a constant for the kernel, which takes a theorem's proof when it unfolds one, or checks what it rejected again | `ports/slean-kernel-lean/src/nbe_bridge.rs` `Dec::constant` | `d6a4dcd4` |
| the same: its parts, the proof as one of which nobody hears | `ports/slean-leanobj/src/decl.rs` `constant_as_stated` | `a148a9f0` |
| the same: that an import's constant is never freed, by which a program's code is told of that takes one apart | `engines/slean-rt/src/containers/asked.rs` `constant_given` | `ba8e69c4` |
| `noted`, `space` | `engines/slean-rt/src/containers/asked.rs` `space` | `1aa852da` |
| `noted`, `place` | `engines/slean-rt/src/containers/asked.rs` `place_of` | `88d2eb26` |
| `noted`, `ending` | `engines/slean-rt/src/containers/asked.rs` `all_ending_as` | `e28e0539` |
| the same | `engines/slean-rt/src/containers/asked.rs` `all_ending_in` | `9f783cf5` |
| `noted`, `table` | `engines/slean-rt/src/containers/asked.rs` `table_of` | `a81c32d3` |
| the same: one module's part, or every module's | `engines/slean-rt/src/containers/asked.rs` `parts_of` | `8ffc26f8` |
| the same: a program's, by each name that it got entries by in this run, or in the one that made its import | `engines/slean-rt/src/containers/asked.rs` `placed_table` | `65b9e56e` |
| the same: which names these are | `engines/slean-rt/src/containers/asked.rs` `placed` | `4387ce80` |
| `noted`, `all` | `engines/slean-rt/src/containers/asked.rs` `everything` | `3e58472f` |
| `noted`, `outside` | `engines/slean-rt/src/containers/asked.rs` `outside` | `0937fea9` |
| one run's record: whose it is | `engines/slean-rt/src/containers/asked.rs` `told` | `b018a1fb` |
| the same: what another run asked for the import that this one is given, and what its programs were given for it | `engines/slean-rt/src/containers/asked.rs` `as_well` | `ddfe03eb` |
| the same: all of that, as it stands when the import is made | `engines/slean-rt/src/containers/asked.rs` `so_far` | `c40795be` |
| the same: written when its files are | `engines/slean-rt/src/containers/asked.rs` `take` | `dc698256` |
| one run's record: who has it, and that a run within another one is a question of that one's which nobody can say | `engines/slean-rt/src/containers/asked.rs` `Run::begins` | `5aa0c554` |
| the same: written when its files are, and by nobody else; of a run within another one it says that nothing can be said | `engines/slean-rt/src/containers/asked.rs` `Run::takes` | `ad39edb9` |
| the same: one that ends without its files leaves nothing to the next | `engines/slean-rt/src/containers/asked.rs` `Run::drop` | `eb8f3632` |
| the same: beside which file, and which runs have none | `ports/slean-lean/src/elab/frontend.rs` `write_what_it_asked` | `de1e8903` |

Who gets at what an environment has of its imports, each with its question, and what else notes one:

| here | in the code | as read |
|---|---|---|
| `name`: a constant, in the tries of all of them (the file's own are asked first or last by `ConstMapExt`'s functions, which ask here) | `engines/slean-rt/src/containers/const_map.rs` `ConstMap::imported_get` | `7d621c1c` |
| `name`, where a program looks into the trees that it was given, or that it made of the modules': `ConstMap`'s functions and `findConstCached?` come here | `ports/slean-frontend/src/cpp/const_cache.rs` `find_entry_cached` | `a1cd11ef` |
| the same, for the module that has it | `ports/slean-frontend/src/cpp/const_cache.rs` `find_mod_idx_cached` | `f8c7865e` |
| the same: `ImportedConsts.find?` | `ports/slean-lean/src/env/const_trie.rs` `imported_consts_find` | `13ac547c` |
| the same: `ImportedConsts.findEntry?` | `ports/slean-lean/src/env/const_trie.rs` `imported_consts_find_entry` | `77788370` |
| the same: what the cache asks, for the constants | `ports/slean-lean/src/env/const_trie.rs` `imported_consts_find_entry_core` | `40ec2330` |
| the same: what the cache asks, for the compiler's names | `ports/slean-lean/src/env/const_trie.rs` `imported_consts_find_extra_entry_core` | `72661f40` |
| `name`: which module declares it, for an entry that this one has of its own (instances, `simp` lemmas) | `ports/slean-lean/src/env/decl_keyed_map.rs` `find_owned` | `468ba168` |
| hands it on: its callers stand here | `engines/slean-rt/src/containers/const_map.rs` `ConstMap::fold` | `9b87ac48` |
| `all`, where a function has all of an object: it's at one | `engines/slean-rt-core/src/observe.rs` `goes_through` | `6be0bbb1` |
| the same: whether anybody would hear of it, for a thread that works for the one that asks | `engines/slean-rt-core/src/observe.rs` `is_told_of` | `1bd53203` |
| the same: a read of each field that's watched so | `engines/slean-ir/src/field_reads.rs` `read_whole` | `77371aa2` |
| the same: of the objects that hold what their structure is known by | `engines/slean-ir/src/field_reads.rs` `is_told_whole` | `838007e9` |
| the same: which fields, all but those that commands alone are told of | `ports/slean-ir-capi/src/lib.rs` `watch_fields` | `81b1f81f` |
| the same: `shareCommon'` | `engines/slean-rt-core/src/sharecommon.rs` `ShareCommonQuick::enter` | `1fb79b7a` |
| the same: `shareCommon` with a state | `engines/slean-rt-core/src/sharecommon.rs` `ShareCommonFn::visit_ctor` | `16489b1f` |
| the same: the comparison of two objects' words | `engines/slean-rt-core/src/sharecommon.rs` `Borrowed::sharecommon_eq` | `8efd7768` |
| the same: the hash of an object's words | `engines/slean-rt-core/src/sharecommon.rs` `Borrowed::sharecommon_hash` | `15588a61` |
| the same: `deepCopy` | `engines/slean-rt-core/src/io.rs` `deep_copy` | `a120ad8b` |
| the same: the writer of the module's file, on the thread that writes it | `engines/slean-olean-abi/src/live.rs` `LiveGraph::node` | `49f3c6d7` |
| the same: what the writer's other threads leave to that one | `engines/slean-olean-abi/src/live.rs` `SeenByAll::plain` | `b93a9a7f` |
| the same: whose data is the module's own | `engines/slean-olean-abi/src/externs.rs` `module_files` | `7ce695f1` |
| the same: all of a module's official files at once, for its own file | `engines/slean-olean-abi/src/externs.rs` `module_file` | `586cc332` |
| the same: who goes through each object there | `ports/slean-lean/src/env/module_data.rs` `Given::file` | `b591a754` |
| `all`, where a program's code reads one of these fields itself | `ports/slean-lean/src/env/raw_fields.rs` `before_read` | `d1706bea` |
| the same: which fields | `ports/slean-lean/src/env/raw_fields.rs` `ASKED` | `f1deb970` |
| `table`: by its index among those that Lean registers | `ports/slean-lean/src/env/environment.rs` `asked_table` | `86afb866` |
| the same: as they were before any program ran | `ports/slean-lean/src/env/environment.rs` `lean_s_table` | `e8f25443` |
| the same: a program is given a state whole | `ports/slean-lean/src/env/environment.rs` `given_whole` | `852c15f5` |
| the same: which one is a program's | `ports/slean-lean/src/env/environment.rs` `is_a_program_s_own` | `76e67554` |
| the same: by which name one gets the modules' entries | `ports/slean-lean/src/env/environment.rs` `has_the_entries_of` | `d5b15de9` |
| the same: said wherever an import gives them out | `ports/slean-lean/src/env/module_data.rs` `set_imported_entries_in` | `4b182861` |
| the same: whoever asks a program's table for a module's part, be it for one name | `ports/slean-lean/src/env/environment.rs` `asked_for_a_program_s` | `efbaee82` |
| the same: asked there | `ports/slean-lean/src/env/environment.rs` `imported_module_entries` | `dcd672af` |
| the same: asked there | `ports/slean-lean/src/env/environment.rs` `imported_module_ir_entries` | `4ddc2c77` |
| the same: an import gives a program's function every module's | `ports/slean-lean/src/env/environment.rs` `gets_every_entry` | `fc0d50ee` |
| the same: but where that gives the same whatever it's given | `ports/slean-lean/src/env/parallel_import.rs` `ignores_entries` | `91d273f8` |
| the same: the function in the list has to be the one of which that was said | `ports/slean-lean/src/env/parallel_import.rs` `step_of` | `a396c5a4` |
| the same: `fun _ => {}` | `ports/slean-lean/src/env/env_extension.rs` `mk_tag_declaration_extension` | `4c1222a1` |
| the same: `fun _ => {}` | `ports/slean-lean/src/env/env_extension.rs` `mk_map_declaration_extension` | `b2046aea` |
| the same: `fun _ _ => pure {}` | `ports/slean-lean/src/env/attributes.rs` `register_tag_attribute` | `02d24f60` |
| the same: `fun _ => pure ([], {})` | `ports/slean-lean/src/env/attributes.rs` `register_parametric_attribute_ext` | `9bf66c2c` |
| the same: `fun _ _ => pure {}` | `ports/slean-lean/src/env/attributes.rs` `register_enum_attributes` | `f22a8e9e` |
| `all`: a table of Lean's with a function of a program's | `ports/slean-lean/src/env/environment.rs` `is_a_program_s` | `9360312f` |
| `space`, answered | `ports/slean-lean/src/env/namespace.rs` `is_namespace_ref` | `235bece7` |
| `place` | `ports/slean-lean/src/env/env_extension.rs` `map_find_with` | `136d734c` |
| `name`: how many functions of a name a module has | `ports/slean-lean/src/compiler_ir/compiler/ir/compiler_m.rs` `count_functions` | `c2f13ac0` |
| the same: one | `ports/slean-lean/src/compiler_ir/compiler/ir/compiler_m.rs` `decl_of_entries` | `6ef8a66b` |
| `all`: the files of a module, for a name that two have | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::on_disk` | `5fe35f78` |
| `name`: in which module, if in one | `ports/slean-lean/src/env/environment.rs` `module_idx_for` | `db84c100` |
| the same, by the import's own copy of that | `ports/slean-kernel-lean/src/records.rs` `Import::module_of` | `b4ae0a7d` |
| `name`: a constant, by the thread's memo of `imported_get` | `ports/slean-lean/src/env/environment.rs` `map1_find_memo` | `3ee34378` |
| `name`: which constant its type is, as its file says, and it isn't given | `ports/slean-lean/src/env/environment.rs` `type_among` | `f158a414` |
| `name`: a constant, by the thread's memo of `imported_get` | `ports/slean-lean/src/env/environment.rs` `stage_read` | `7fd4ecae` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/env_extension.rs` `module_entries` | `d98f2d68` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/env_extension.rs` `is_tagged_ref` | `21f1e2d7` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/attributes.rs` `module_entries_at` | `66bad8e9` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/reducibility_attrs.rs` `reducibility_status_in` | `39906e0e` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/reducibility_attrs.rs` `get_reducibility_status_core_uncached` | `48c45dee` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/structure.rs` `structure_info` | `668c167f` |
| the same: of an attribute with a parameter, in one module | `ports/slean-lean/src/env/attributes.rs` `param_in` | `4f0eaaaf` |
| `name`: whether a module gives the name such an attribute | `ports/slean-lean/src/env/attributes.rs` `is_given_in` | `cece27fe` |
| `name`: one class, in the map that the import made of all entries | `ports/slean-lean/src/env/class.rs` `class_state` | `0d386f11` |
| the file's own class | `ports/slean-lean/src/env/class.rs` `add_class` | `d6aa6bae` |
| the file's own class, or one of another module's that this file says more of | `ports/slean-lean/src/env/olean_db_startup.rs` `univ_out_params_add` | `8d4af579` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/meta/completion_name.rs` `is_recursive_definition_in` | `08fc2999` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/compiler/lcnf/basic_ports.rs` `find_ext_entry_q` | `c7e19acf` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/compiler/lcnf/phase_ext.rs` `find_entry_native` | `afa9df27` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/collect_axioms.rs` `exported_find_q` | `709505c4` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/collect_axioms.rs` `find_in` | `e0ba0123` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/collect_axioms.rs` `Report::axioms` | `07074731` |
| `name`: an entry for another name than the module's was found by, noted there | `ports/slean-lean/src/compiler_ir/compiler/meta_attr.rs` `is_decl_meta` | `0f4953c7` |
| `name`: an entry for another name than the module's was found by, noted there | `ports/slean-lean/src/compiler/lcnf/to_decl.rs` `has_a_proof` | `5fce3b9a` |
| `name`: a function's code, noted beside | `ports/slean-lean/src/compiler_ir/compiler/ir/compiler_m.rs` `module_decl` | `6585aea6` |
| `name`: a function's code, noted beside | `ports/slean-lean/src/compiler_ir/compiler/ir/compiler_m.rs` `interp_decl_row` | `5cdf5ef0` |
| `name`: a function's code, noted beside | `ports/slean-lean/src/compiler_ir/compiler/ir/compiler_m.rs` `of_ir_entries` | `88b8bbc6` |
| `name`: a function's code, noted beside | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `ImportedCode::declaration` | `305ab3f1` |
| `name`: whether a module has the constant; how many functions of it, noted by `count_functions` | `ports/slean-lean/src/compiler_ir/compiler/two_of_a_name.rs` `declares` | `e904fa4a` |
| `name`: one matcher | `ports/slean-lean/src/meta_match/match_/matcher_info.rs` `matcher_info` | `d5fd3b29` |
| the file's own matcher | `ports/slean-lean/src/meta_match/match_/matcher_info.rs` `extension_add_matcher_info` | `c2007146` |
| `space`: asked by these two alone | `ports/slean-lean/src/env/namespace.rs` `with_state` | `25ae649a` |
| `space`: and what the file adds | `ports/slean-lean/src/env/namespace.rs` `register_namespace` | `7ab5bea5` |
| `ending`, and sorted | `ports/slean-lean/src/elab/app.rs` `reverse_field_lookup` | `3d598eca` |
| `ending`, and sorted | `ports/slean-lean/src/elab_decl/pattern_var.rs` `throw_ctor_expected_t` | `87022edb` |
| `ending`; and `all`, for the order of two or more | `ports/slean-lean/src/doc/elab/doc_string/builtin.rs` `get_qualified` | `13133cd9` |
| `table`: a module's part of one is given, or looked into | `ports/slean-lean/src/env/environment.rs` `asked_module_entries` | `b8f3edc9` |
| `table`: a module's part of one is given | `ports/slean-lean/src/env/environment.rs` `get_module_entries` | `99c74b49` |
| `table`: a module's part of one is given | `ports/slean-lean/src/env/environment.rs` `get_module_ir_entries` | `e17fb114` |
| `table`: a program is given the state of one that has every module's part | `ports/slean-lean/src/env/environment.rs` `given_state` | `2f7c5717` |
| `several`: the names that two modules have | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::seen_modules` | `0c6e8343` |
| `several`: the names that two modules have | `ports/slean-lean/src/compiler_ir/compiler/two_of_a_name.rs` `places` | `c3375d26` |
| `several`: the names that two modules have | `ports/slean-lean/src/compiler/lcnf/names_here.rs` `Here::of` | `01a73123` |
| `several`: the names that two modules have | `ports/slean-reuse/src/snapshot.rs` `with_names_taken` | `fb37e89e` |
| `head`: what a module imports, how, and whose it is | `ports/slean-lean/src/compiler/lcnf/names_here.rs` `has` | `5c04fb0e` |
| `head`: what a module imports, how, and whose it is | `ports/slean-lean/src/elab/assert_exists.rs` `environment_import_path` | `e03fe99b` |
| `head`: what a module imports, how, and whose it is | `ports/slean-lean/src/env/deprecated_module.rs` `format_deprecated_module_warning` | `6fcba58a` |
| `head`: what a module imports, how, and whose it is | `ports/slean-lean/src/elab/builtin_command.rs` `elab_show_deprecated_modules` | `73a2025e` |
| `head`: what a module imports, how, and whose it is | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `whose_modules` | `b1f2312c` |
| `head`: what a module imports, how, and whose it is | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `has_non_native_import` | `7848ab32` |
| `head`: what a module imports, how, and whose it is | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::data_of` | `28b427d4` |
| `head`: what a module imports, how, and whose it is | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::whose_modules` | `dc368467` |
| `head`: what a module imports, how, and whose it is | `ports/slean-kernel-lean/src/headers.rs` `ImportRead::by` | `704b7939` |
| `head`: what a module imports, how, and whose it is | `ports/slean-kernel-lean/src/headers.rs` `ImportRead::is_said_by` | `9f801e78` |
| `all`: goes through everything | `ports/slean-lean/src/elab/linter/env_linter_frontend.rs` `all_decls` | `c6e200c6` |
| `all`: goes through everything | `ports/slean-lean/src/elab/linter/env_linter_frontend.rs` `decls_in_package` | `ce08944e` |
| `all`: goes through everything | `ports/slean-lean/src/meta/lazy_discr_tree.rs` `create_imported_discr_tree` | `b02b274c` |
| `all`: goes through everything | `ports/slean-lean/src/server/library_suggestions/basic.rs` `random` | `d415e98b` |
| `all`: goes through everything | `ports/slean-lean/src/server/library_suggestions/me_po.rs` `mepo_core` | `3d09d7a6` |
| `all`: goes through everything | `ports/slean-lean/src/server/library_suggestions/symbol_frequency.rs` `compute_imported_relevant_constants` | `cb8888b8` |
| `all`: goes through everything | `ports/slean-lean/src/server/server/completion/completion_collectors.rs` `complete_namespaces` | `f969b841` |
| `all`: goes through everything | `ports/slean-lean/src/server/server/completion/eligible_header_decls.rs` `get_eligible_header_decls` | `76b79602` |
| `all`: goes through everything | `ports/slean-lean/src/env/environment.rs` `display_stats` | `1bc43603` |
| the same: called by that one alone | `ports/slean-lean/src/meta/lazy_discr_tree.rs` `create_imported_environment_seq_go` | `90d123c1` |
| `all`, where a program goes through what it's given here | `ports/slean-lean/src/env/environment.rs` `all_constants` | `e76d4926` |
| `all`, where a program goes through what it's given here | `ports/slean-lean/src/env/environment.rs` `to_kernel_env` | `26eb6074` |
| a table of `UNNOTED`: an entry more is `none` | `ports/slean-lean/src/compiler/lcnf/passes.rs` `installers_applied` | `f410e151` |
| a table of `UNNOTED`: an entry more is `none` | `ports/slean-lean/src/elab/identifier_suggestion.rs` `lookup` | `fb813f17` |
| a table of `UNNOTED`: an entry more is `none` | `ports/slean-lean/src/elab/recommended_spelling.rs` `all_recommended_spellings` | `beeb4b89` |
| a table of `UNNOTED`: an entry more is `none` | `ports/slean-lean/src/parser/safe/tactic_doc.rs` `name_map_ext_state` | `6fd708b0` |
| a table of `UNNOTED`: an entry more is `none` | `ports/slean-lean/src/tactic/elab/tactic/doc.rs` `entries_by_module` | `cd0930a4` |
| the file's own constants | `ports/slean-lean/src/elab/linter/env_linter_frontend.rs` `decls_in_curr_module` | `9f279cf2` |
| the file's own constants | `ports/slean-lean/src/tactic/elab/tactic/simp.rs` `elab_simp_locals` | `a31ec21b` |
| the file's own constants | `ports/slean-lean/src/server/library_suggestions/basic.rs` `current_file` | `e9251ffa` |
| the file's own constants | `ports/slean-lean/src/server/server/completion/completion_collectors.rs` `for_eligible_decls_with_cancellation` | `eb8c0bdc` |
| the file's own constants | `ports/slean-lean/src/server/server/completion/eligible_header_decls.rs` `allow_completion` | `54ecbd2f` |
| the file's own constants | `ports/slean-lean/src/env/module_data.rs` `fold_stage2` | `9b06a042` |
| the file's own constants, noted for its commands (spec 043 FR20); one that isn't among them is `name`, by `imported_get` | `ports/slean-lean/src/env/environment.rs` `record_kernel` | `82beec3d` |
| the file's own constants | `ports/slean-kernel-lean/src/environment.rs` `insert` | `1945793c` |
| the file's own constants | `ports/slean-kernel-lean/src/environment.rs` `without_constant` | `fd223900` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/environment.rs` `Imports::imports_identity` | `614029d6` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/environment.rs` `Imports::with_constants` | `c1dcfcb4` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/environment.rs` `Environment::constants` | `223d9f9b` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/records.rs` `import_of` | `fb1aff77` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/records.rs` `is_an_import_s` | `ed74c793` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/records.rs` `is_given_by` | `7fcb3090` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/records.rs` `note` | `bf60197f` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/records.rs` `note_import` | `c42881d6` |
| nobody asks: which map it is, for constants that are read once for several files, and never where a run has a record | `ports/slean-kernel-lean/src/nbe_bridge/import_terms.rs` `Terms::begin` | `12018ac7` |
| the same: who says so, and stops where there are records | `ports/slean-kernel-lean/src/nbe_bridge.rs` `reads_once_for_all` | `5e370290` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/records.rs` `of` | `a6545ab7` |
| which object it is, or whether it has any constant | `ports/slean-lean/src/env/environment.rs` `is_kernel_env` | `4eadaeec` |
| which object it is, or whether it has any constant | `ports/slean-lean/src/env/environment.rs` `modules_id` | `472e885b` |
| which object it is, or whether it has any constant | `ports/slean-lean/src/env/environment.rs` `StatesSince::up_to_now` | `952dba92` |
| which object it is, or whether it has any constant | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `idle_key` | `339c62f9` |
| which object it is, or whether it has any constant | `ports/slean-lean/src/elab/frontend.rs` `load_snapshot_libraries` | `71ca74b1` |
| which object it is, or whether it has any constant | `ports/slean-reuse/src/left.rs` `fields` | `c1544eee` |
| hands it on: its callers stand here | `ports/slean-lean/src/env/environment.rs` `constants_up_to` | `cab76db7` |
| hands it on: its callers stand here | `ports/slean-lean/src/env/environment.rs` `imported_entries` | `c81153a4` |
| hands it on, into the state that it's of: an import puts its modules' entries there | `ports/slean-lean/src/env/module_data.rs` `Tables::of` | `7cfe7118` |
| hands it on: its callers stand here | `ports/slean-lean/src/env/environment.rs` `every_imported_entries` | `dbe94944` |
| hands it on: its callers stand here | `ports/slean-lean/src/env/environment.rs` `with_entries_built` | `b425be1a` |
| hands it on: its callers stand here | `ports/slean-lean/src/compiler_ir/compiler/ir/compiler_m.rs` `imported_ir_entries` | `95925399` |
| hands it on: its callers stand here | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `ImportedCode::of` | `d1a41d45` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/env/module_data.rs` `assemble_import` | `6bf8dc88` |
| the same: which of two declarations of a name an import takes | `ports/slean-lean/src/env/module_data.rs` `resolve_imported_entry` | `30f5266c` |
| the same: whether two of them can stand beside one another | `ports/slean-lean/src/env/module_data.rs` `clashes` | `8eb91d3b` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/env/module_data.rs` `finalize_loop` | `664dd5ac` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/env/module_data.rs` `handed_on` | `13892602` |
| the same: what its function goes by, its own entries and those of the extension with their summaries | `ports/slean-lean/src/env/module_data.rs` `entries_for` | `78790467` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/env/module_data.rs` `import_again` | `306b9ba3` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/env/module_data.rs` `ExtendBase::entries_in` | `7203d283` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/meta/instances.rs` `instances_of_summaries` | `8b24421a` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/simp/simp_theorems.rs` `simp_theorems_of_summaries` | `1790849d` |
| `all`: the count of heartbeats is given | `engines/slean-rt-core/src/io.rs` `lean_io_get_num_heartbeats` | `3f811c25` |
| `noted`, `all`: the count of heartbeats | `engines/slean-rt/src/containers/asked.rs` `counted` | `285e5fdb` |
| the same: out of a context that has one (proofs/MovedField.lean) | `engines/slean-rt/src/containers/asked.rs` `count_read` | `4852ddb3` |
| `noted`, `all`: a limit of heartbeats | `engines/slean-rt/src/containers/asked.rs` `met_the_limit` | `a1ecbdf6` |
| `noted`, `code` | `engines/slean-rt/src/containers/asked.rs` `code_of` | `57c1a7b3` |
| `code`: a function that's given by its name | `ports/slean-ir-capi/src/lib.rs` `is_given` | `2091370f` |
| `code`: whatever the file's own functions name | `ports/slean-ir-capi/src/lib.rs` `gives_what_it_names` | `29cc074f` |
| `code`: a lookup of what a function comes to, which isn't noted | `engines/slean-rt/src/containers/asked.rs` `by_code` | `45e92bc5` |
| the same: `calls_in` has each name that's looked up so: a function that a run was given or that its code names, its boxed version, and the one that it's made for | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::module_with_name` | `4be0f156` |
| the same | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::find_decl_at` | `52b8139b` |
| the same | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::pack_code` | `8eb876fe` |
| the same | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::two_among` | `d2357c87` |
| the same: whether one that a command's step names is the file's own. The run that had it was given it, and whoever is given that command back has that run's questions among its own (`Keeps::asked`) | `ports/slean-lean/src/compiler_ir/compiler/ir/compiler_m.rs` `is_the_files_code` | `d798fddf` |
| the same | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::name_query` | `f90a37b3` |
| the same | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::symbol_stem` | `582ac3da` |
| the same: whether it's an extern, by its module's attributes, which `calls_in` has with the code (`As::Code`) | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::is_extern_in` | `ec09c072` |
| `code`: the constants of other modules that the file's own code uses | `ports/slean-ir-capi/src/lib.rs` `slean_late_modules` | `99153855` |
| `noted`, `all`: what every run of the process is given | `engines/slean-rt/src/containers/asked.rs` `for_all_runs` | `e4f0d111` |
| `all`: a library that the run loaded | `ports/slean-ir-capi/src/lib.rs` `slean_library_load` | `c16b77cc` |
| `all`: an import whose file has no name that says which one it was | `ports/slean-lean/src/env/module_data.rs` `write_module_slean` | `b8dc0170` |
| the codes that files share: a run's record has the functions that it was given, and their code says the rest (`code`) | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::codes_in` | `3726e16d` |
| the same, ahead of the import, and no question: what a run asks is noted as the import evaluates it (proofs/CodesOfAModule.lean) | `ports/slean-ir-capi/src/ahead.rs` `begin` | `7292ecf1` |
| the same: the entries whose names are evaluated | `ports/slean-ir-capi/src/ahead.rs` `evaluated` | `5d3f7069` |
| the same: which type a constant has. `type_among` notes the name once the import asks | `ports/slean-lean/src/env/environment.rs` `looks_for_type_ahead` | `1a46fd4f` |
| the code of a function of Lean's own library | `ports/slean-ir-capi/src/lib.rs` `module_ir_body` | `d563614a` |
| `all`: a limit of heartbeats that was met | `ports/slean-kernel-lean/src/nbe_bridge.rs` `heartbeats_spent` | `b68291bc` |
| `all`: a limit of heartbeats that was met | `ports/slean-kernel-lean/src/nbe_bridge.rs` `limit_exception` | `db6b5e6f` |
| `all`: a limit of heartbeats that was met | `ports/slean-lean/src/core/rt/imports.rs` `heartbeats_over` | `c2a7ff45` |
| `all`: the count of heartbeats is given | `ports/slean-lean/src/core/rt/trace.rs` `now` | `414451dc` |
| `all`: the count of heartbeats is given | `ports/slean-lean/src/data/util/heartbeats.rs` `get_init_heartbeats` | `32f43a3a` |
| `outside`, where a program asks | `ports/slean-lean/src/data/util/path.rs` `find_all` | `e83b1278` |
| a snapshot, whose run writes that nothing can be said | `ports/slean-lean/src/elab/frontend.rs` `run_frontend_unsafe_12` | `28fd346c` |
| `noted`, `outside`: while its commands run | `ports/slean-lean/src/elab/frontend.rs` `run_frontend_with_c` | `2655dd55` |
| a snapshot, whose run writes that nothing can be said | `ports/slean-reuse/src/snapshot.rs` `is_data` | `9941e55b` |
| a snapshot, whose run writes that nothing can be said | `ports/slean-reuse/src/snapshot.rs` `packs_of` | `db6934a8` |
| a snapshot, whose run writes that nothing can be said | `ports/slean-reuse/src/snapshot.rs` `read` | `1e856141` |
| a snapshot, whose run writes that nothing can be said | `ports/slean-reuse/src/snapshot.rs` `save` | `9066d200` |
| a module's file, by its path and which one it is; not how large | `ports/slean-lean/src/elab/import.rs` `changed_file` | `98272b52` |
| a module's file, by its path and which one it is; not how large | `ports/slean-lean/src/elab/import.rs` `is_read_again` | `c33ada59` |
| a module's file, by its path and which one it is; not how large | `ports/slean-lean/src/elab/import.rs` `in_memory_base` | `513b9879` |
| the same: whether two imports read the same ones, which is asked before any program of a run runs, or for `slean check` | `ports/slean-lean/src/elab/import.rs` `has_read` | `f3f6d382` |
| `slean check`'s own question, in a session of its own that writes no module: whether an import would still read the same (proofs/CheckedAsTheyCome.lean) | `ports/slean-lean/src/env/module_data.rs` `reads_the_same` | `64eeed12` |
| a module's file, by its path and which one it is; not how large | `ports/slean-lean/src/elab/import.rs` `regions_of` | `3a189245` |
| `all`: a proof from the cache | `ports/slean-reuse/src/proofs.rs` `Probe::hit_or_miss` | `1c36ad58` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/env_extension.rs` `simple_get_state` | `ad8394cc` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `add_entry` | `a753e64e` |
| `table`: which module's part | `ports/slean-lean/src/env/environment.rs` `asked_for_table` | `4d722cc5` |
| the same, of several modules: one that isn't there counts as each | `ports/slean-lean/src/env/environment.rs` `asked_for_tables` | `ba062fff` |
| the same: each module's, of which the first entry is given | `ports/slean-lean/src/env/environment.rs` `first_entry_of_each` | `69f24d49` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `env_ext_modify_state_export` | `dc628525` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `get_state_impl_export` | `b22d695e` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `get_state_unsafe_export` | `41c8b259` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `modify_state_core_export` | `d1953091` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `modify_state_impl_export` | `660f6b7f` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `persistent_get_state` | `a3329096` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `persistent_modify_state` | `8c7af822` |
| a module's file, by its path and which one it is; not how large | `ports/slean-lean/src/env/free_regions.rs` `free_regions` | `fa04bca5` |
| `all`: a table of Lean's with a function of a program's | `ports/slean-lean/src/env/module_data.rs` `compute_ext_entries_with` | `a454ca44` |
| `all`, where a program's code reads one of these fields itself | `ports/slean-lean/src/env/raw_fields.rs` `all_of_a_module` | `0aa43700` |
| `all`: a program is given all constants, or all names that the compiler made, and one module has any: its own tree, which nothing tells from another object | `ports/slean-lean/src/env/raw_fields.rs` `given_a_tree` | `7648803e` |
| `all`: a program's code reads a node of the merged trees itself, or a function of Lean's does for it: `fold`, `size`, `forM` | `ports/slean-lean/src/env/raw_fields.rs` `all_below` | `089723e5` |
| `proof`, where a program's code reads that field itself | `ports/slean-lean/src/env/raw_fields.rs` `proof_of_a_theorem` | `e35e31f0` |
| `all`, where a program's code reads one of these fields itself | `ports/slean-lean/src/env/raw_fields.rs` `files_of_modules` | `17f6a42d` |
| `all`: the states of an environment's extensions, read by a program's code | `ports/slean-lean/src/env/raw_fields.rs` `make_states` | `a316360c` |
| `all`: the states of an environment's extensions, read by a program's code | `ports/slean-lean/src/env/raw_fields.rs` `make_states_of_a_task` | `edbba135` |
| who hears of what the runtime gives, and that code reads | `ports/slean-lean/src/env/raw_fields.rs` `watch_asked` | `7bbcc170` |
| an import that another run made: what that one had asked | `ports/slean-lean/src/env/session_base.rs` `offer` | `83e17406` |
| an import that another run made: what that one had asked, before any program of the run that's given it runs | `ports/slean-lean/src/env/session_base.rs` `prefix` | `db09e18a` |
| an import that another run made: what that one had asked, before any program of the run that's given it runs | `ports/slean-lean/src/env/session_base.rs` `base_of` | `52e6d427` |
| `outside`: whoever reads modules' files for a program says so, and an import can't begin without saying whose it is | `ports/slean-lean/src/env/fs_view.rs` `files_for` | `44741908` |
| the header's import, which is compared by itself: `lean`'s own run of a file, and no other caller of `runFrontend` | `ports/slean-lean/src/meta_match/shell.rs` `shell_main` | `afe823e9` |
| an import of slean's own, for no module's run: a batch of files | `engines/slean-driver/src/check.rs` `Work::of` | `fd74d08f` |
| an import of slean's own, for no module's run: a configuration of Lake's. (Called in a module's run it's a question of that one's: `files_for`) | `ports/slean-lean/src/elab/import.rs` `import_modules_persistent` | `0b0ff053` |
| an import of slean's own, for no module's run: the language server's | `ports/slean-lean/src/server/server/file_worker.rs` `lean_process_closure` | `ba5fa3f8` |
| a file that Lake writes of a configuration of its own, for no module's run | `ports/slean-lake/src/load/lean/elab.rs` `elab_config` | `2463374e` |
| `outside`, where a program asks for one file of a module's | `ports/slean-lean/src/data/util/path.rs` `find_olean` | `00512e1e` |
| `outside`, where a program asks for the files of a text's imports | `ports/slean-lean/src/elab/import.rs` `print_imports` | `7bd069e7` |
| `outside`, where a program reads a module's files itself | `ports/slean-lean/src/env/module_data.rs` `read_module_data` | `dc465f5b` |
| `outside`, where a program reads a module's files itself | `ports/slean-lean/src/env/module_data.rs` `read_module_data_parts` | `0cf4f877` |
| `outside`, where a program reads a module's files itself | `ports/slean-lean/src/env/module_data.rs` `read_module_data_parts_of_mod` | `de970cce` |
| the same, of a module's code, by whoever asks; for a function of Lean's own library that's the row of `module_ir_body` | `ports/slean-lean/src/env/module_data.rs` `read_ir_parts_of_mod` | `885c08de` |
| a file that Lake has written of a configuration: of a module's run a question that nobody can say | `ports/slean-lean/src/env/module_data.rs` `read_written` | `fb461087` |
| what an import reads, once somebody has said whose it is: a module's files | `ports/slean-lean/src/env/module_data.rs` `read_module_data_parts_own` | `85f8b9d2` |
| the same | `ports/slean-lean/src/env/module_data.rs` `read_parts` | `4479baeb` |
| the same: its code | `ports/slean-lean/src/env/module_data.rs` `read_ir_files` | `086c59e6` |
| the same: which files these are, for those who look ahead | `ports/slean-lean/src/env/module_data.rs` `part_chains` | `d9e55d03` |
| the same: where a module is | `ports/slean-lean/src/env/pack_read.rs` `find` | `57e4c2d9` |
| the same: by the search path that the import has, and what it has found there before | `ports/slean-lean/src/data/util/path.rs` `find_olean_own` | `af4ddba1` |
| the same: by the search path that `leanchecker` is given, which makes no module | `ports/slean-lean/src/data/util/path.rs` `find_olean_on` | `96e04ffa` |
| the same | `ports/slean-lean/src/env/pack_read.rs` `find_module` | `6c7de2a8` |
| the same: the directory that has the module's package | `ports/slean-lean/src/data/util/path.rs` `root_on` | `ce3da7f5` |
| `outside`, where a program asks for that: `fs_view::now` says so | `ports/slean-lean/src/data/util/path.rs` `find_root` | `318e47c4` |
| the same: a pack, opened where the walk comes to it | `ports/slean-lean/src/env/import_walk.rs` `Walk::in_pack` | `f80984aa` |
| the same: one that the import was given by its path, for nobody but `Walk::in_pack` | `ports/slean-lean/src/env/pack_read.rs` `open_named` | `f23b88c2` |
| the same: ahead of the walk | `ports/slean-lean/src/env/import_walk.rs` `read_ahead` | `b980d734` |
| the same: for its parts, or for an entry of the import's that has waited until somebody reads it | `ports/slean-lean/src/env/pack_read.rs` `PackMat::open` | `b429103a` |
| the same: of a module's own pack | `ports/slean-lean/src/env/pack_read.rs` `read_parts_of` | `9c5ac6d4` |
| no question of a module's: `lean --slean-version` | `ports/slean-lean/src/env/pack_read.rs` `when_terms_are_made` | `7d060b64` |
| the same | `ports/slean-lean/src/env/import_walk.rs` `Walk::found` | `ab7c7b27` |
| the same: its parts | `ports/slean-lean/src/env/import_walk.rs` `Walk::load_data` | `a075ac68` |
| the same: whether each file of an import that a process has kept is still the one | `ports/slean-lean/src/elab/import.rs` `stale_file` | `7c5a45d2` |
| the same: whether each module's name leads to the file that it was read from, as the module is written | `ports/slean-lean/src/elab/import.rs` `check_files` | `38f5922f` |
| no question: the file that the run itself writes | `engines/slean-olean-abi/src/externs.rs` `is_written` | `933b13b5` |
| no question: how long the header's import took, for a trace | `ports/slean-lean/src/elab/language/lean/main.rs` `mono_seconds` | `f5a2b316` |
| no question of a module's: Lake waits. (`lean`'s own process doesn't find Lake's compiled code, unless a run has loaded it as a library: `outside`, for all of that run) | `ports/slean-lake/src/build/run.rs` `sleep_core` | `e5559c75` |
| the same: when a file was modified, for Lake | `ports/slean-lake/src/build/trace.rs` `modified` | `434f99af` |
| the same: a lock of Lake's | `ports/slean-lake/src/util/lock.rs` `lock` | `6e22654e` |
| the same | `ports/slean-lake/src/util/lock.rs` `try_lock` | `51dbb9c4` |
| the same | `ports/slean-lake/src/util/lock.rs` `unlock` | `1d039a92` |
| `outside`: a file that a program reads. Its size is asked first, which nobody is told of: only whether there's something, of which kind, or why the system refuses to say | `ports/slean-init/src/system/init/system/io.rs` `read_bin_file` | `bd22690f` |
| the same: whether it's a directory, and no word why it might not be | `ports/slean-init/src/system/init/system/io.rs` `is_dir` | `6eebc797` |
| the same: of which kind each file is that's found below a directory, or why the system refuses to say | `ports/slean-init/src/system/init/system/io.rs` `walk_dir_go` | `ef754211` |
| the same: whether it's there, of the time zones | `ports/slean-init/src/system/lean_std/time/zone_db.rs` `path_exists` | `9b69ae52` |
| no question: a temporary file that slean's own code makes, reads and takes away: a solver's | `ports/slean-lean/src/sym/bv_decide/lrat/cert.rs` `load_into` | `80f32a1e` |
| the same | `ports/slean-lean/src/sym/bv_decide/lrat/cert.rs` `run_external` | `37881bd6` |
| the same | `ports/slean-lean/src/tactic/elab/tactic/bv_decide.rs` `with_temp_file` | `084e41c6` |
| the same | `ports/slean-lean/src/tactic_meta/grind_elab/bv_decide.rs` `with_temp_file` | `3dc092c0` |
| `all`: a limit of heartbeats that was met | `ports/slean-lean/src/meta/arena.rs` `MetaCtx::heartbeats_past` | `395ab246` |
-/

namespace ChangedNames

universe u

/-! ## A run -/

/-- What a module's elaboration does with the world: it's through with a result, or asks something and goes on by the answer. -/
inductive Run (Q A R : Type u)
  | done (r : R)
  | ask (q : Q) (go : A → Run Q A R)

variable {Q A R : Type u}

/-- What comes of it in the world `w`. -/
def Run.result (w : Q → A) : Run Q A R → R
  | .done r => r
  | .ask q go => (go (w q)).result w

/-- What it asks there, in order. -/
def Run.asked (w : Q → A) : Run Q A R → List Q
  | .done _ => []
  | .ask q go => q :: (go (w q)).asked w

/-- Where the questions that it asked have the same answers, it's the same run. -/
theorem same (run : Run Q A R) {w w' : Q → A} (h : ∀ q ∈ run.asked w, w q = w' q) :
    run.result w = run.result w' ∧ run.asked w = run.asked w' := by
  induction run with
  | done r => exact ⟨rfl, rfl⟩
  | ask q go ih =>
    have here : w q = w' q := h q (List.mem_cons_self ..)
    have below := ih (w q) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [Run.result, Run.asked, ← here]
    exact ⟨below.1, congrArg _ below.2⟩

/-! ## What an import is made of -/

/-- What an entry of a table is for the name that it's about; or that a table doesn't answer by name: whoever is given something of it says so (`own`), or
nobody does (`other`). -/
inductive Kind
  | entry | code | place | space | own | other
  deriving DecidableEq

variable {Name Const Entry Head Word Outer Value : Type} [DecidableEq Name] [DecidableEq Const] [DecidableEq Entry] [DecidableEq Head]

/-- One of a module's files: its constants, the names of its functions, and its tables. -/
structure Part (Name Const Entry : Type) where
  consts : List (Name × Const)
  functions : List (Name × Unit)
  tables : List (Name × List Entry)
  deriving DecidableEq

/-- A module: what stands in front of its files (its imports among it), and these. -/
structure File (Name Const Entry Head : Type) where
  head : Head
  parts : List (Part Name Const Entry)
  deriving DecidableEq

/-- What's known of names, tables and modules, which have names too. The proof holds whatever it is. -/
structure Known (Name Const Entry Word : Type) where
  /-- The lists of tables. -/
  kind : Name → Kind
  /-- The declaration that an entry of a table is about. -/
  about : Name → Entry → Option Name
  /-- Of an entry that's a function's code: the functions that it calls or closes over. -/
  names : Entry → List Name
  /-- What's asked beside a function of the module that has it, and of no other: whether that has its boxed version, too, and, where the compiler made it for
  another function, that one. -/
  beside : Name → List Name
  /-- What a constant says to whoever doesn't look into its proof: of a theorem another one with the same statement and no proof, say; of any other itself. -/
  stated : Const → Const
  /-- What a name ends in, if that's a word. -/
  last : Name → Option Word
  /-- By what a record has a name, and by what a word. Two can share one. -/
  hash : Name → Nat
  hashW : Word → Nat

variable (K : Known Name Const Entry Word)

/-- What the rows `rows` say of `n`, all of it. -/
def of {V : Type} (n : Name) : List (Name × V) → List V
  | [] => []
  | (m, v) :: rows => if m = n then v :: of n rows else of n rows

/-- The entries of the table `t`. -/
def entriesOf (t : Name) (tables : List (Name × List Entry)) : List Entry := (of t tables).flatten

/-- All that a file says of the name `n`, but a theorem's proof. -/
def Part.says (p : Part Name Const Entry) (n : Name) : List Const × List Unit × (Name → List Entry) :=
  ((of n p.consts).map K.stated, of n p.functions, fun t => if K.kind t = .entry ∨ K.kind t = .code then (entriesOf t p.tables).filter (K.about t · = some n) else [])

/-- Where a file says that `n` stands. -/
def Part.place (p : Part Name Const Entry) (n : Name) (t : Name) : List Entry :=
  if K.kind t = .place then (entriesOf t p.tables).filter (K.about t · = some n) else []

/-- What a file says of a function: whether it has such a constant, how many functions of that name, and their code. -/
abbrev Rows (Name Entry : Type) := Bool × List Unit × (Name → List Entry)

def Part.rows (p : Part Name Const Entry) (n : Name) : Rows Name Entry :=
  ((of n p.consts).isEmpty, of n p.functions, fun t => if K.kind t = .code then (entriesOf t p.tables).filter (K.about t · = some n) else [])

/-- Whether a file has the code of the function `n`. -/
def Rows.isThere (r : Rows Name Entry) : Prop := ∃ t, r.2.2 t ≠ []

/-- What a file says of `n` to code that names it: of the function itself, and, where it has its code, of what's asked beside it. -/
noncomputable def Part.runs (p : Part Name Const Entry) (n : Name) : Rows Name Entry × (Name → Option (Rows Name Entry)) :=
  (p.rows K n, open Classical in fun b => if (p.rows K n).isThere ∧ b ∈ K.beside n then some (p.rows K b) else none)

/-- Whether a file has the namespace `n`. -/
def Part.opens (p : Part Name Const Entry) (n : Name) : Prop := ∃ t, K.kind t = .space ∧ ∃ e ∈ entriesOf t p.tables, K.about t e = some n

/-- The names that a file says something of. -/
def Part.names (p : Part Name Const Entry) : List Name :=
  p.consts.map (·.1) ++ p.functions.map (·.1) ++ p.tables.flatMap fun (t, es) => if K.kind t = .entry ∨ K.kind t = .code then es.filterMap (K.about t) else []

def File.names (f : File Name Const Entry Head) : List Name := f.parts.flatMap (·.names K)

/-! ## What a run asks -/

/-- A question. -/
inductive Ask (Name Word Outer : Type)
  /-- Anything about a name but a theorem's proof: whether a module has it, and which, its constant, its function, what a table has for it. -/
  | name (n : Name)
  /-- The constants of a name with their proofs. -/
  | proof (n : Name)
  /-- The names that end in a word (a message that says which types have such a field), and anything about them, but not in which order they come. -/
  | ending (s : Word)
  /-- A function to run: it and whatever its code comes to. Whoever runs it asks the imports for no more. -/
  | code (n : Name)
  /-- Whether one of these modules has a namespace: any, or one whose names everybody is shown. -/
  | space (among : Name → Bool) (n : Name)
  /-- Where a declaration stands. -/
  | place (n : Name)
  /-- A module's part of a table, given as a whole. -/
  | table (t module : Name)
  /-- Whether a module has two entries for one name in a table that answers by name. -/
  | twice (t module : Name)
  /-- What stands in front of a module's files. -/
  | head (module : Name)
  /-- The names that two modules say something of: an import ends with an error at one, or takes the first of the two. -/
  | several
  /-- A file or a variable outside of Lean. -/
  | outside (k : Outer)
  /-- Everything from end to end, or what depends on all of it: how many names there are, their order. -/
  | all

/-- An answer. -/
inductive Answer (Name Const Entry Head Outer Value : Type)
  | name (says : Name → List (List Const × List Unit × (Name → List Entry)))
  | proof (consts : Name → List (List Const))
  | ending (says : Name → Name → List (List Const × List Unit × (Name → List Entry)))
  | code (runs : Name → Name → List (Rows Name Entry × (Name → Option (Rows Name Entry))))
  | space (there : Prop)
  | place (says : Name → List (Name → List Entry))
  | table (entries : List (List Entry))
  | twice (has : List Prop)
  | head (h : Head)
  | several (says : Name → Name → List (List Const × List Unit × (Name → List Entry)) → Prop)
  | outside (x : Value)
  | all (fs : Name → File Name Const Entry Head) (o : Outer → Value)

/-- What the modules `fs` say of `n`. -/
def says (fs : Name → File Name Const Entry Head) (n i : Name) : List (List Const × List Unit × (Name → List Entry)) := (fs i).parts.map (·.says K n)

/-- What the modules `fs` say of `n` to code that names it. -/
noncomputable def runs (fs : Name → File Name Const Entry Head) (n i : Name) : List (Rows Name Entry × (Name → Option (Rows Name Entry))) :=
  (fs i).parts.map (·.runs K n)

/-- Whether the code in `r` names `b`. -/
def Rows.calls (r : Rows Name Entry) (b : Name) : Prop := ∃ t, ∃ e ∈ r.2.2 t, b ∈ K.names e

/-- Whether the code that one of the modules has of the function `a` names `b`, or that of one that's asked beside it there. -/
def Calls (fs : Name → File Name Const Entry Head) (a b : Name) : Prop :=
  ∃ i, ∃ d ∈ runs K fs a i, d.1.calls K b ∨ ∃ c, ∃ r, d.2 c = some r ∧ r.calls K b

/-- Whether the function `n` comes to another one, by the code that the modules have. -/
inductive Comes (fs : Name → File Name Const Entry Head) (n : Name) : Name → Prop
  | here : Comes fs n n
  | on {a b : Name} (to : Comes fs n a) (calls : Calls K fs a b) : Comes fs n b

/-- Whether the entries `es` of the table `t` have two for one name. -/
def Twice (t : Name) (es : List Entry) : Prop := ∃ n, 2 ≤ (es.filter (K.about t · = some n)).length

/-- The world that the modules `fs` make, with what's outside. -/
noncomputable def world (fs : Name → File Name Const Entry Head) (o : Outer → Value) : Ask Name Word Outer → Answer Name Const Entry Head Outer Value
  | .name n => .name (says K fs n)
  | .proof n => .proof fun i => (fs i).parts.map fun p => of n p.consts
  | .ending s => .ending fun n i => if (K.last n).map K.hashW = some (K.hashW s) then says K fs n i else []
  | .code n => .code fun m i => open Classical in if Comes K fs n m then runs K fs m i else []
  | .space among n => .space (∃ i, among i = true ∧ ∃ p ∈ (fs i).parts, p.opens K n)
  | .place n => .place fun i => (fs i).parts.map (·.place K n)
  | .table t i => .table ((fs i).parts.map fun p => entriesOf t p.tables)
  | .twice t i => .twice ((fs i).parts.map fun p => Twice K t (entriesOf t p.tables))
  | .head i => .head (fs i).head
  | .several => .several fun n i a => a = says K fs n i ∧ ∃ i j, i ≠ j ∧ n ∈ (fs i).names K ∧ n ∈ (fs j).names K
  | .outside k => .outside (o k)
  | .all => .all fs o

/-! ## What it writes down -/

/-- A run's record. Names, words and tables are there by their hashes. -/
structure Record (Outer Value : Type) where
  names : List Nat
  /-- The functions that it was given to run. What their code names isn't among the names. -/
  codes : List Nat
  /-- The theorems into whose proofs it looked. -/
  proofs : List Nat
  spaces : List Nat
  places : List Nat
  ends : List Nat
  /-- A table and a module; or a table, of each module. -/
  tables : List (Nat × Option Nat)
  outside : List (Outer × Value)
  whole : Bool

/-- Whether the record says that the module `i`'s part of the table `t` was given. -/
def Record.given (r : Record Outer Value) (t i : Nat) : Bool := (t, some i) ∈ r.tables || (t, none) ∈ r.tables

/-- What a record has to have of a question that was answered so. That a run asked for what no edit of names changes isn't written down. -/
def Record.noted (r : Record Outer Value) : Ask Name Word Outer → Answer Name Const Entry Head Outer Value → Prop
  | .name n, _ => K.hash n ∈ r.names ∨ K.hash n ∈ r.codes
  | .proof n, _ => (K.hash n ∈ r.names ∨ K.hash n ∈ r.codes) ∧ K.hash n ∈ r.proofs
  | .ending s, _ => K.hashW s ∈ r.ends
  | .code n, _ => K.hash n ∈ r.codes
  | .space _ n, _ => K.hash n ∈ r.spaces
  | .place n, _ => K.hash n ∈ r.places
  | .table t i, _ => K.kind t ≠ .other → r.given (K.hash t) (K.hash i) = true
  | .twice t i, _ => K.kind t ≠ .other → K.kind t ≠ .entry → K.kind t ≠ .code → r.given (K.hash t) (K.hash i) = true
  | .outside k, .outside x => (k, x) ∈ r.outside
  | .all, _ => r.whole = true
  | _, _ => True

/-! ## How a module's files differ from what they were -/

/-- Of what a module says something else than before, by hashes: more, something else, or nothing any more. -/
structure Changed where
  /-- Names: their constants, their functions, or what a table has for them. -/
  names : List Nat := []
  /-- Those of them by which code that names them runs otherwise. -/
  codes : List Nat := []
  /-- What those end in. -/
  ends : List Nat := []
  /-- Names whose constants have other proofs, and else say what they said. -/
  proofs : List Nat := []
  /-- Whether they're namespaces. -/
  spaces : List Nat := []
  /-- Where they stand. -/
  moved : List Nat := []
  /-- Tables that have other entries. -/
  tables : List Nat := []
  deriving DecidableEq

def Changed.and (x y : Changed) : Changed := ⟨x.names ++ y.names, x.codes ++ y.codes, x.ends ++ y.ends, x.proofs ++ y.proofs, x.spaces ++ y.spaces, x.moved ++ y.moved, x.tables ++ y.tables⟩

def Changed.ofNames (ns : List Name) : Changed := { names := ns.map K.hash, ends := ns.filterMap fun n => (K.last n).map K.hashW }

/-- The names for which `new` has another row than `old`: one more, another one, or none any more. `none` where a name has two rows in one of them. -/
def differ {V : Type} (same : V → V → Bool) (old new : List (Name × V)) : Option (List Name) :=
  if (old.map (·.1)).Nodup ∧ (new.map (·.1)).Nodup then
    some ((new.filter fun r => !(of r.1 old).any (same · r.2)).map (·.1) ++ (old.filter fun r => (of r.1 new).isEmpty).map (·.1))
  else none

/-- A table's entries, each with the name that it's about; `none` where one is about none. -/
def rows (t : Name) : List Entry → Option (List (Name × Entry))
  | [] => some []
  | e :: es => match K.about t e, rows t es with
    | some n, some rs => some ((n, e) :: rs)
    | _, _ => none

def byName (t : Name) (a z : List Entry) (told : List Name → Changed) : Option Changed :=
  match rows K t a, rows K t z with
  | some a, some z => (differ (fun u v => decide (u = v)) a z).map told
  | _, _ => none

/-- The table `t`, whose entries were `a` and are `z`, others. -/
def compareTable (t : Name) (a z : List Entry) : Option Changed :=
  match K.kind t with
  | .own => some { tables := [K.hash t] }
  | .other => none
  | .entry => byName K t a z fun xs => (Changed.ofNames K xs).and { tables := [K.hash t] }
  | .code => byName K t a z fun xs => (Changed.ofNames K xs).and { codes := xs.map K.hash, tables := [K.hash t] }
  | .place => byName K t a z fun xs => { moved := xs.map K.hash, tables := [K.hash t] }
  | .space => byName K t a z fun xs => { spaces := xs.map K.hash, tables := [K.hash t] }

/-- Each of the tables `ts`, in the file that had `a` and has `z`. -/
def compareTables (a z : List (Name × List Entry)) : List Name → Option Changed
  | [] => some {}
  | t :: ts =>
    match if of t a = of t z then some {} else compareTable K t (entriesOf t a) (entriesOf t z), compareTables a z ts with
    | some x, some y => some (x.and y)
    | _, _ => none

/-- The tables that one of two files has. -/
def tablesOf (a z : List (Name × List Entry)) : List Name := z.map (·.1) ++ (a.filter fun t => (of t.1 z).isEmpty).map (·.1)

/-- Whether all that the constants of the name `n` say is the same but for their proofs. -/
def asStated (p q : Part Name Const Entry) (n : Name) : Bool := decide ((of n p.consts).map K.stated = (of n q.consts).map K.stated)

def comparePart (p q : Part Name Const Entry) : Option Changed :=
  match differ (fun u v => decide (u = v)) p.consts q.consts, differ (fun _ _ => true) p.functions q.functions,
    differ (fun _ _ => true) p.tables q.tables, compareTables K p.tables q.tables (tablesOf p.tables q.tables) with
  | some all, some fs, some _, some x =>
    let cs := all.filter (!asStated K p q ·)
    let more : Changed := {
      codes := (cs.filter (fun n => (of n p.consts).isEmpty != (of n q.consts).isEmpty) ++ fs).map K.hash
      proofs := (all.filter (asStated K p q)).map K.hash }
    some (((Changed.ofNames K (cs ++ fs)).and more).and x)
  | _, _, _, _ => none

def compareParts : (old new : List (Part Name Const Entry)) → Option Changed
  | [], [] => some {}
  | p :: ps, q :: qs => match comparePart K p q, compareParts ps qs with
    | some x, some y => some (x.and y)
    | _, _ => none
  | _, _ => none

/-- How `new` differs from `old`: `none` where that isn't told by names. -/
def compare (old new : File Name Const Entry Head) : Option Changed :=
  if old = new then some {}
  else if old.head = new.head then compareParts K old.parts new.parts
  else none

/-! ## Whether a module runs again -/

/-- Whether the record has something of what's otherwise in the module `i`. A record that a module's pack keeps has a part of each hash (`short`, `Stored`). -/
def askedIn (short : Nat → Nat) (r : Record Outer Value) (x : Changed) (i : Name) : Bool :=
  x.names.any (short · ∈ r.names) || x.names.any (short · ∈ r.codes) || x.proofs.any (short · ∈ r.proofs) || x.spaces.any (short · ∈ r.spaces) || x.moved.any (short · ∈ r.places) ||
    x.ends.any (short · ∈ r.ends) || x.tables.any fun t => r.given (short t) (short (K.hash i))

/-- The names by which code runs otherwise that names them, since one of the modules `loads` says something else of them. -/
def codesOf (loads : List Name) (changed : Name → Option (List Changed)) : List Nat := loads.flatMap fun i => ((changed i).getD []).flatMap (·.codes)

/-- `changed`: the versions since the last run of each of the modules `loads`, by how each differs from the one before, if somebody can say. `elsewhere`:
whether another one than that says something of a name now, or something else since. `comes`: whether one of these functions comes to one of those names. -/
def again (short : Nat → Nat) (r : Record Outer Value) (loads : List Name) (changed : Name → Option (List Changed)) (elsewhere : Nat → Name → Bool)
    (comes : List Nat → List Nat → Bool) : Bool :=
  r.whole || (loads.any fun i => match changed i with
    | none => true
    | some xs => xs.any fun x => askedIn K short r x i || x.names.any (elsewhere · i)) || comes r.codes (codesOf loads changed)

/-! ## What the comparison says is so -/

section
variable {V : Type}

theorem mem_of {n : Name} {v : V} : ∀ {rows : List (Name × V)}, v ∈ of n rows ↔ (n, v) ∈ rows
  | [] => by simp [of]
  | (m, u) :: rows => by
    by_cases h : m = n
    · subst h; simp [of, mem_of (rows := rows)]
    · simp [of, h, Ne.symm h, mem_of (rows := rows)]

theorem of_nodup {n : Name} {u : V} {us : List V} : ∀ {rows : List (Name × V)}, (rows.map (·.1)).Nodup → of n rows = u :: us → us = []
  | [], _, h => by simp [of] at h
  | (m, v) :: rows, nd, h => by
    simp only [List.map_cons, List.nodup_cons] at nd
    by_cases hm : m = n
    · subst hm
      simp only [of, ite_true, List.cons.injEq] at h
      cases us with
      | nil => rfl
      | cons w ws =>
        have : w ∈ of m rows := by rw [h.2]; exact List.mem_cons_self ..
        exact absurd (List.mem_map.2 ⟨(m, w), mem_of.1 this, rfl⟩) nd.1
    · simp only [of, hm, ite_false] at h; exact of_nodup nd.2 h

/-- Of each name both have no row, or one that's the same, or it's among those that are told. -/
theorem differ_spec {same : V → V → Bool} {old new : List (Name × V)} {xs : List Name} (h : differ same old new = some xs) (n : Name) :
    (of n old).length ≤ 1 ∧ (of n new).length ≤ 1 ∧
      ((of n old = [] ∧ of n new = []) ∨ (∃ u v, of n old = [u] ∧ of n new = [v] ∧ same u v = true) ∨ n ∈ xs) := by
  unfold differ at h
  split at h
  · rename_i nd
    cases h
    have more : ∀ v ∈ of n new, (of n old).any (same · v) = false →
        n ∈ (new.filter fun r => !(of r.1 old).any (same · r.2)).map (·.1) := fun v hv no =>
      List.mem_map.2 ⟨(n, v), List.mem_filter.2 ⟨mem_of.1 hv, by simp only [no, Bool.not_false]⟩, rfl⟩
    cases a : of n old with
    | nil => cases z : of n new with
      | nil => exact ⟨by simp, by simp, .inl ⟨rfl, rfl⟩⟩
      | cons v vs =>
        obtain rfl := of_nodup nd.2 z
        exact ⟨by simp, by simp, .inr (.inr (List.mem_append_left _ (more v (by simp [z]) (by simp [a]))))⟩
    | cons u us =>
      obtain rfl := of_nodup nd.1 a
      cases z : of n new with
      | nil =>
        have : (n, u) ∈ old := mem_of.1 (by simp [a])
        exact ⟨by simp, by simp, .inr (.inr (List.mem_append_right _ (List.mem_map.2 ⟨(n, u), List.mem_filter.2 ⟨this, by simp [z]⟩, rfl⟩)))⟩
      | cons v vs =>
        obtain rfl := of_nodup nd.2 z
        refine ⟨by simp, by simp, ?_⟩
        by_cases is : same u v = true
        · exact .inr (.inl ⟨u, v, rfl, rfl, is⟩)
        · exact .inr (.inr (List.mem_append_left _ (more v (by simp [z]) (by simpa [a] using is))))
  · cases h

theorem differ_same [DecidableEq V] {old new : List (Name × V)} {xs : List Name} (h : differ (fun u v => decide (u = v)) old new = some xs) (n : Name) :
    of n old = of n new ∨ n ∈ xs := by
  rcases (differ_spec h n).2.2 with ⟨a, z⟩ | ⟨u, v, a, z, is⟩ | told
  · exact .inl (a.trans z.symm)
  · exact .inl (by rw [a, z, of_decide_eq_true is])
  · exact .inr told

theorem of_nil_iff {n : Name} {rows : List (Name × V)} : of n rows = [] ↔ n ∉ rows.map (·.1) := by
  constructor
  · intro h hm
    obtain ⟨⟨_, v⟩, hv, rfl⟩ := List.mem_map.1 hm
    have := mem_of.2 hv; rw [h] at this; exact List.not_mem_nil this
  · intro h
    cases e : of n rows with
    | nil => rfl
    | cons v vs => exact absurd (List.mem_map.2 ⟨(n, v), mem_of.1 (by simp [e]), rfl⟩) h
end

omit [DecidableEq Name] [DecidableEq Const] [DecidableEq Entry] in
variable {K} in
theorem rows_of [DecidableEq Name] {t : Name} : ∀ {es : List Entry} {rs : List (Name × Entry)}, rows K t es = some rs → ∀ n,
    of n rs = es.filter (K.about t · = some n)
  | [], rs, h, n => by simp only [rows, Option.some.injEq] at h; subst h; rfl
  | e :: es, rs, h, n => by
    simp only [rows] at h
    split at h
    · rename_i m qs hm hq
      cases h
      have ih := rows_of hq n
      by_cases e : m = n <;> simp [of, hm, e, ih]
    · cases h

/-- All that `x` has, `y` has, too. -/
structure Changed.In (x y : Changed) : Prop where
  names : x.names ⊆ y.names
  codes : x.codes ⊆ y.codes
  ends : x.ends ⊆ y.ends
  proofs : x.proofs ⊆ y.proofs
  spaces : x.spaces ⊆ y.spaces
  moved : x.moved ⊆ y.moved
  tables : x.tables ⊆ y.tables

theorem Changed.In.trans {x y z : Changed} (a : x.In y) (b : y.In z) : x.In z :=
  ⟨a.names.trans b.names, a.codes.trans b.codes, a.ends.trans b.ends, a.proofs.trans b.proofs, a.spaces.trans b.spaces, a.moved.trans b.moved, a.tables.trans b.tables⟩

theorem Changed.in_left (x y : Changed) : x.In (x.and y) := by constructor <;> exact List.subset_append_left ..
theorem Changed.in_right (x y : Changed) : y.In (x.and y) := by constructor <;> exact List.subset_append_right ..

/-- It tells of the name `n`, and of what that ends in. -/
def Changed.tells (x : Changed) (n : Name) : Prop := K.hash n ∈ x.names ∧ ∀ w, K.last n = some w → K.hashW w ∈ x.ends

variable {K} in
omit [DecidableEq Name] [DecidableEq Const] [DecidableEq Entry] in
theorem Changed.tells.more {x y : Changed} {n : Name} (h : x.tells K n) (sub : x.In y) : y.tells K n :=
  ⟨sub.names h.1, fun w hw => sub.ends (h.2 w hw)⟩

omit [DecidableEq Name] [DecidableEq Const] [DecidableEq Entry] in
theorem Changed.tells_ofNames {ns : List Name} {n : Name} (h : n ∈ ns) : (Changed.ofNames K ns).tells K n :=
  ⟨List.mem_map_of_mem h, fun w hw => List.mem_filterMap.2 ⟨n, h, by simp [hw]⟩⟩

/-! ### One table -/

/-- What the table `t` says, before (`a`) and after (`z`): the same, or `x` tells of it. -/
structure TableSays (x : Changed) (t : Name) (a z : List Entry) : Prop where
  code : K.kind t = .code → ∀ n, a.filter (K.about t · = some n) = z.filter (K.about t · = some n) ∨ K.hash n ∈ x.codes
  says : K.kind t = .entry ∨ K.kind t = .code → ∀ n, a.filter (K.about t · = some n) = z.filter (K.about t · = some n) ∨ x.tells K n
  place : K.kind t = .place → ∀ n, a.filter (K.about t · = some n) = z.filter (K.about t · = some n) ∨ K.hash n ∈ x.moved
  opens : K.kind t = .space → ∀ n, ((∃ e ∈ a, K.about t e = some n) ↔ ∃ e ∈ z, K.about t e = some n) ∨ K.hash n ∈ x.spaces
  once : K.kind t = .entry ∨ K.kind t = .code → a = z ∨ ¬Twice K t a ∧ ¬Twice K t z
  other : K.kind t = .other → a = z
  told : a = z ∨ K.hash t ∈ x.tables

omit [DecidableEq Entry] [DecidableEq Const] in
theorem TableSays.refl (x : Changed) (t : Name) (a : List Entry) : TableSays K x t a a :=
  ⟨fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ => .inl Iff.rfl, fun _ => .inl rfl, fun _ => rfl, .inl rfl⟩

variable {K}

omit [DecidableEq Entry] [DecidableEq Const] in
theorem TableSays.more {x y : Changed} {t : Name} {a z : List Entry} (h : TableSays K x t a z) (sub : x.In y) : TableSays K y t a z where
  code k n := (h.code k n).imp_right (sub.codes ·)
  says k n := (h.says k n).imp_right (·.more sub)
  place k n := (h.place k n).imp_right (sub.moved ·)
  opens k n := (h.opens k n).imp_right (sub.spaces ·)
  once := h.once
  other := h.other
  told := h.told.imp_right (sub.tables ·)

omit [DecidableEq Entry] [DecidableEq Const] in
theorem TableSays.trans {x : Changed} {t : Name} {a b c : List Entry} (h : TableSays K x t a b) (h' : TableSays K x t b c) : TableSays K x t a c where
  code k n := (h.code k n).elim (fun e => (h'.code k n).imp_left e.trans) .inr
  says k n := (h.says k n).elim (fun e => (h'.says k n).imp_left e.trans) .inr
  place k n := (h.place k n).elim (fun e => (h'.place k n).imp_left e.trans) .inr
  opens k n := (h.opens k n).elim (fun e => (h'.opens k n).imp_left e.trans) .inr
  once k := by
    rcases h.once k with rfl | ⟨p, q⟩
    · exact h'.once k
    · rcases h'.once k with rfl | ⟨_, s⟩
      · exact .inr ⟨p, q⟩
      · exact .inr ⟨p, s⟩
  other k := (h.other k).trans (h'.other k)
  told := h.told.elim (fun e => h'.told.imp_left e.trans) .inr

omit [DecidableEq Entry] [DecidableEq Const] in
theorem mem_filter_about {t n : Name} {es : List Entry} : (es.filter (K.about t · = some n) = []) ↔ ¬∃ e ∈ es, K.about t e = some n := by
  simp [List.filter_eq_nil_iff]

omit [DecidableEq Const] in
theorem byName_spec {t : Name} {a z : List Entry} {told : List Name → Changed} {x : Changed} (h : byName K t a z told = some x) :
    ∃ xs, x = told xs ∧ (∀ n, a.filter (K.about t · = some n) = z.filter (K.about t · = some n) ∨ n ∈ xs) ∧ ¬Twice K t a ∧ ¬Twice K t z := by
  unfold byName at h
  split at h
  · rename_i ra rz ha hz
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨xs, rfl, fun n => ?_, fun ⟨n, two⟩ => ?_, fun ⟨n, two⟩ => ?_⟩
    · rw [← rows_of ha n, ← rows_of hz n]; exact differ_same hx n
    · rw [← rows_of ha n] at two; have := (differ_spec hx n).1; omega
    · rw [← rows_of hz n] at two; have := (differ_spec hx n).2.1; omega
  · cases h

omit [DecidableEq Const] in
theorem compareTable_spec {t : Name} {a z : List Entry} {x : Changed} (h : compareTable K t a z = some x) : TableSays K x t a z := by
  unfold compareTable at h
  split at h <;> rename_i k
  · cases h; constructor <;> simp [k]
  · cases h
  · obtain ⟨xs, rfl, same, once⟩ := byName_spec h
    refine ⟨by simp [k], fun _ n => (same n).imp_right fun hn => ?_, by simp [k], by simp [k], fun _ => .inr once, by simp [k], .inr (by simp [Changed.and])⟩
    exact (Changed.tells_ofNames K hn).more (Changed.in_left ..)
  · obtain ⟨xs, rfl, same, once⟩ := byName_spec h
    refine ⟨fun _ n => (same n).imp_right fun hn => ?_, fun _ n => (same n).imp_right fun hn => ?_, by simp [k], by simp [k], fun _ => .inr once, by simp [k],
      .inr (by simp [Changed.and])⟩
    · exact List.mem_append_right _ (List.mem_map_of_mem hn)
    · exact (Changed.tells_ofNames K hn).more (Changed.in_left ..)
  · obtain ⟨xs, rfl, same, _⟩ := byName_spec h
    exact ⟨by simp [k], by simp [k], fun _ n => (same n).imp_right fun hn => List.mem_map_of_mem hn, by simp [k], by simp [k], by simp [k], .inr (by simp)⟩
  · obtain ⟨xs, rfl, same, _⟩ := byName_spec h
    refine ⟨by simp [k], by simp [k], by simp [k], fun _ n => (same n).imp (fun e => ?_) fun hn => List.mem_map_of_mem hn, by simp [k], by simp [k],
      .inr (by simp)⟩
    rw [← Decidable.not_iff_not, ← mem_filter_about, ← mem_filter_about, e]

/-! ### A file -/

/-- `P` holds of the first of both lists, of the second of both, and so on, and they're as long. -/
inductive Each {A : Type} (P : A → A → Prop) : List A → List A → Prop
  | nil : Each P [] []
  | cons {a b as bs} (here : P a b) (rest : Each P as bs) : Each P (a :: as) (b :: bs)

theorem Each.refl {A : Type} {P : A → A → Prop} (h : ∀ a, P a a) : ∀ as, Each P as as
  | [] => .nil
  | a :: as => .cons (h a) (refl h as)

theorem Each.trans {A : Type} {P Q R : A → A → Prop} (h : ∀ {a b c}, P a b → Q b c → R a c) {as bs cs : List A} (p : Each P as bs) (q : Each Q bs cs) :
    Each R as cs := by
  induction p generalizing cs with
  | nil => cases q; exact .nil
  | cons here _ ih => cases q with | cons here' rest' => exact .cons (h here here') (ih rest')

theorem Each.map {A : Type} {B : Type u} {P : A → A → Prop} {f : A → B} (h : ∀ {a b}, P a b → f a = f b) {as bs : List A} (p : Each P as bs) :
    as.map f = bs.map f := by
  induction p with
  | nil => rfl
  | cons here _ ih => rw [List.map_cons, List.map_cons, h here, ih]

theorem Each.map_in {A : Type} {B : Type u} {P : A → A → Prop} {f : A → B} {as bs : List A} (p : Each P as bs) :
    (∀ {a b}, b ∈ bs → P a b → f a = f b) → as.map f = bs.map f := by
  induction p with
  | nil => exact fun _ => rfl
  | cons here _ ih => exact fun h => by rw [List.map_cons, List.map_cons, h (List.mem_cons_self ..) here, ih fun hb => h (List.mem_cons_of_mem _ hb)]

theorem Each.some {A : Type} {P : A → A → Prop} {f : A → Prop} (h : ∀ {a b}, P a b → (f a ↔ f b)) {as bs : List A} (p : Each P as bs) :
    (∃ a ∈ as, f a) ↔ ∃ b ∈ bs, f b := by
  induction p with
  | nil => simp
  | cons here _ ih => simp [h here, ih]

omit [DecidableEq Const] [DecidableEq Entry] in
theorem absent {t : Name} {a z : List (Name × List Entry)} (h : t ∉ tablesOf a z) : of t a = [] ∧ of t z = [] := by
  simp only [tablesOf, List.mem_append, not_or] at h
  have hz : of t z = [] := of_nil_iff.2 h.1
  refine ⟨of_nil_iff.2 fun ha => h.2 ?_, hz⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
  exact List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [hz]⟩, rfl⟩

omit [DecidableEq Const] in
theorem compareTables_spec {a z : List (Name × List Entry)} : ∀ {ts : List Name} {x : Changed}, compareTables K a z ts = some x → ∀ t ∈ ts,
    TableSays K x t (entriesOf t a) (entriesOf t z)
  | [], _, _, _, ht => absurd ht List.not_mem_nil
  | t :: ts, x, h, u, hu => by
    simp only [compareTables] at h
    split at h
    · rename_i y w hy hw
      cases h
      rcases List.mem_cons.1 hu with rfl | hu
      · refine TableSays.more ?_ (Changed.in_left ..)
        split at hy
        · rename_i is; rw [entriesOf, entriesOf, is]; exact .refl ..
        · exact compareTable_spec hy
      · exact (compareTables_spec hw u hu).more (Changed.in_right ..)
    · cases h

variable (K) in
/-- What one of a module's files says, before (`p`) and after (`q`): the same, or `x` tells of it. -/
structure PartSays (x : Changed) (p q : Part Name Const Entry) : Prop where
  rows : ∀ n, ((of n p.consts).map K.stated = (of n q.consts).map K.stated ∧ of n p.functions = of n q.functions) ∨ x.tells K n
  proofs : ∀ n, of n p.consts = of n q.consts ∨ x.tells K n ∨ K.hash n ∈ x.proofs
  there : ∀ n, ((of n p.consts).isEmpty = (of n q.consts).isEmpty ∧ of n p.functions = of n q.functions) ∨ K.hash n ∈ x.codes
  tables : ∀ t, TableSays K x t (entriesOf t p.tables) (entriesOf t q.tables)

theorem comparePart_spec {p q : Part Name Const Entry} {x : Changed} (h : comparePart K p q = some x) : PartSays K x p q := by
  unfold comparePart at h
  split at h
  · rename_i all fs ts y hc hf _ hy
    cases h
    have is_same : (fun _ _ : Unit => true) = fun u v => decide (u = v) := by funext u v; simp
    rw [is_same] at hf
    generalize hcs : all.filter (!asStated K p q ·) = cs
    -- of a name whose constants say something else, more than another proof
    have among : ∀ {n}, n ∈ all → (of n p.consts).map K.stated = (of n q.consts).map K.stated ∨ n ∈ cs := fun {n} hn => by
      by_cases is : asStated K p q n = true
      · exact .inl (of_decide_eq_true is)
      · exact .inr (hcs ▸ List.mem_filter.2 ⟨hn, by simpa using is⟩)
    let more : Changed := {
      codes := (cs.filter (fun n => (of n p.consts).isEmpty != (of n q.consts).isEmpty) ++ fs).map K.hash
      proofs := (all.filter (asStated K p q)).map K.hash }
    have told : ∀ {n}, n ∈ cs ++ fs → (((Changed.ofNames K (cs ++ fs)).and more).and y).tells K n := fun h =>
      ((Changed.tells_ofNames K h).more (Changed.in_left _ more)).more (Changed.in_left _ y)
    refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun t => ?_⟩
    · have a : (of n p.consts).map K.stated = (of n q.consts).map K.stated ∨ n ∈ cs := (differ_same hc n).elim (fun a => .inl (by rw [a])) among
      rcases a with a | hn
      · rcases differ_same hf n with b | hn
        · exact .inl ⟨a, b⟩
        · exact .inr (told (List.mem_append_right _ hn))
      · exact .inr (told (List.mem_append_left _ hn))
    · rcases differ_same hc n with a | hn
      · exact .inl a
      · by_cases is : asStated K p q n = true
        · refine .inr (.inr (List.mem_append_left y.proofs (List.mem_append_right (Changed.ofNames K (cs ++ fs)).proofs ?_)))
          exact List.mem_map_of_mem (f := K.hash) (List.mem_filter.2 ⟨hn, is⟩)
        · exact .inr (.inl (told (List.mem_append_left _ (hcs ▸ List.mem_filter.2 ⟨hn, by simpa using is⟩))))
    · have told : n ∈ cs.filter (fun n => (of n p.consts).isEmpty != (of n q.consts).isEmpty) ++ fs →
          K.hash n ∈ (((Changed.ofNames K (cs ++ fs)).and more).and y).codes := fun h =>
        List.mem_append_left y.codes (List.mem_append_right (Changed.ofNames K (cs ++ fs)).codes (List.mem_map_of_mem (f := K.hash) h))
      rcases differ_same hf n with b | hn
      · by_cases e : (of n p.consts).isEmpty = (of n q.consts).isEmpty
        · exact .inl ⟨e, b⟩
        · have hn : n ∈ cs := by
            rcases differ_same hc n with a | hn
            · exact absurd (by rw [a]) e
            · refine (among hn).resolve_left fun same => e ?_
              have := congrArg List.isEmpty same
              simpa only [List.isEmpty_map] using this
          exact .inr (told (List.mem_append_left _ (List.mem_filter.2 ⟨hn, by simpa using e⟩)))
      · exact .inr (told (List.mem_append_right _ hn))
    · by_cases ht : t ∈ tablesOf p.tables q.tables
      · exact (compareTables_spec hy t ht).more (Changed.in_right ..)
      · rw [entriesOf, entriesOf, (absent ht).1, (absent ht).2]; exact .refl ..
  · cases h

section
omit [DecidableEq Const] [DecidableEq Entry]
variable {x y : Changed} {p q s : Part Name Const Entry}

theorem PartSays.refl (x : Changed) (p : Part Name Const Entry) : PartSays K x p p := ⟨fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl rfl, fun _ => .inl ⟨rfl, rfl⟩, fun _ => .refl ..⟩

theorem PartSays.more (h : PartSays K x p q) (sub : x.In y) : PartSays K y p q :=
  ⟨fun n => (h.rows n).imp_right (·.more sub), fun n => (h.proofs n).imp_right fun h => h.imp (·.more sub) (sub.proofs ·), fun n => (h.there n).imp_right (sub.codes ·),
    fun t => (h.tables t).more sub⟩

theorem PartSays.trans (h : PartSays K x p q) (h' : PartSays K x q s) : PartSays K x p s where
  rows n := (h.rows n).elim (fun e => (h'.rows n).imp_left fun e' => ⟨e.1.trans e'.1, e.2.trans e'.2⟩) .inr
  proofs n := (h.proofs n).elim (fun e => (h'.proofs n).imp_left e.trans) .inr
  there n := (h.there n).elim (fun e => (h'.there n).imp_left fun e' => ⟨e.1.trans e'.1, e.2.trans e'.2⟩) .inr
  tables t := (h.tables t).trans (h'.tables t)

theorem PartSays.says (h : PartSays K x p q) {n : Name} (not_told : ¬x.tells K n) : p.says K n = q.says K n := by
  obtain ⟨a, b⟩ := (h.rows n).resolve_right not_told
  simp only [Part.says, a, b, Prod.mk.injEq, true_and]
  funext t
  split
  · rename_i k; exact ((h.tables t).says k n).resolve_right not_told
  · rfl

theorem PartSays.same_rows (h : PartSays K x p q) {n : Name} (not_told : K.hash n ∉ x.codes) : p.rows K n = q.rows K n := by
  obtain ⟨a, b⟩ := (h.there n).resolve_right not_told
  simp only [Part.rows, a, b, Prod.mk.injEq, true_and]
  funext t
  split
  · rename_i k; exact ((h.tables t).code k n).resolve_right not_told
  · rfl

theorem PartSays.runs (h : PartSays K x p q) {n : Name} (not_told : K.hash n ∉ x.codes)
    (beside : (q.rows K n).isThere → ∀ b ∈ K.beside n, K.hash b ∉ x.codes) : p.runs K n = q.runs K n := by
  unfold Part.runs
  rw [h.same_rows not_told]
  refine congrArg _ (funext fun b => ?_)
  split
  · rename_i is; rw [h.same_rows (beside is.1 b is.2)]
  · rfl

theorem PartSays.place (h : PartSays K x p q) {n : Name} (not_told : K.hash n ∉ x.moved) : p.place K n = q.place K n := by
  funext t
  simp only [Part.place]
  split
  · rename_i k; exact ((h.tables t).place k n).resolve_right not_told
  · rfl

theorem PartSays.opens (h : PartSays K x p q) {n : Name} (not_told : K.hash n ∉ x.spaces) : p.opens K n ↔ q.opens K n :=
  exists_congr fun t => and_congr_right fun k => ((h.tables t).opens k n).resolve_right not_told

theorem PartSays.table (h : PartSays K x p q) {t : Name} (not_told : K.kind t = .other ∨ K.hash t ∉ x.tables) : entriesOf t p.tables = entriesOf t q.tables :=
  not_told.elim (h.tables t).other (h.tables t).told.resolve_right

theorem PartSays.twice (h : PartSays K x p q) {t : Name} (k : K.kind t = .entry ∨ K.kind t = .code) : Twice K t (entriesOf t p.tables) = Twice K t (entriesOf t q.tables) := by
  rcases (h.tables t).once k with e | ⟨a, b⟩
  · rw [e]
  · exact propext ⟨fun h => absurd h a, fun h => absurd h b⟩
end

/-! ### A module -/

variable (K) in
/-- What a module says, before (`f`) and after (`g`): each of its files the same, or `x` tells of it. What stands in front of them is the same. -/
structure Says (x : Changed) (f g : File Name Const Entry Head) : Prop where
  head : f.head = g.head
  parts : Each (PartSays K x) f.parts g.parts

theorem compareParts_spec : ∀ {ps qs : List (Part Name Const Entry)} {x : Changed}, compareParts K ps qs = some x → Each (PartSays K x) ps qs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp [compareParts] at h
  | _ :: _, [], _, h => by simp [compareParts] at h
  | p :: ps, q :: qs, x, h => by
    simp only [compareParts] at h
    split at h
    · rename_i y z hy hz
      cases h
      have weaker : ∀ {ps qs : List (Part Name Const Entry)}, Each (PartSays K z) ps qs → Each (PartSays K (y.and z)) ps qs := fun h => by
        induction h with
        | nil => exact .nil
        | cons here _ ih => exact .cons (here.more (Changed.in_right ..)) ih
      exact .cons ((comparePart_spec hy).more (Changed.in_left ..)) (weaker (compareParts_spec hz))
    · cases h

section
omit [DecidableEq Const] [DecidableEq Entry] [DecidableEq Head]
variable {x y : Changed} {f g h : File Name Const Entry Head}

theorem Says.refl (x : Changed) (f : File Name Const Entry Head) : Says K x f f := ⟨rfl, .refl (.refl x) _⟩

theorem Says.trans (a : Says K x f g) (b : Says K y g h) : Says K (x.and y) f h :=
  ⟨a.head.trans b.head, a.parts.trans (fun p q => (p.more (Changed.in_left ..)).trans (q.more (Changed.in_right ..))) b.parts⟩

theorem Says.more (a : Says K x f g) (sub : x.In y) : Says K y f g :=
  ⟨a.head, a.parts.trans (P := PartSays K x) (Q := PartSays K y) (R := PartSays K y) (fun p q => (p.more sub).trans q) (.refl (.refl y) _)⟩
end

/-- **What the comparison says of a module is so.** -/
theorem compare_spec {f g : File Name Const Entry Head} {x : Changed} (h : compare K f g = some x) : Says K x f g := by
  unfold compare at h
  split at h
  · rename_i e; subst e; exact .refl ..
  · split at h
    · rename_i e; exact ⟨e, compareParts_spec h⟩
    · cases h

/-! ### Some of its files -/

/-- Those of `ps` whose place `v` has. -/
def look {A : Type} (v : Nat → Bool) : List A → List A
  | [] => []
  | p :: ps => if v 0 then p :: look (fun k => v (k + 1)) ps else look (fun k => v (k + 1)) ps

/-- What one sees of a module that opens the files `v` of it: of one of the module system's often the first alone. -/
def File.seen (f : File Name Const Entry Head) (v : Nat → Bool) : File Name Const Entry Head := { f with parts := look v f.parts }

omit [DecidableEq Const] [DecidableEq Entry] [DecidableEq Head] in
/-- What's so of all its files is so of those that somebody sees. (`lake build` compares those alone: an edit in a proof is none for whoever isn't given it.) -/
theorem Says.seen {x : Changed} {f g : File Name Const Entry Head} (h : Says K x f g) (v : Nat → Bool) : Says K x (f.seen v) (g.seen v) := by
  refine ⟨h.head, ?_⟩
  simp only [File.seen]
  have := h.parts
  generalize f.parts = ps, g.parts = qs at this
  induction this generalizing v with
  | nil => exact .nil
  | cons here _ ih =>
    simp only [look]
    split
    · exact .cons here (ih _)
    · exact ih _

/-! ## A module's versions -/

/-- All that these tell. -/
def together : List Changed → Changed
  | [] => {}
  | x :: xs => x.and (together xs)

/-- What `x` tells and `y` doesn't. -/
def Changed.without (x y : Changed) : Changed :=
  ⟨x.names.filter (· ∉ y.names), x.codes.filter (· ∉ y.codes), x.ends.filter (· ∉ y.ends), x.proofs.filter (· ∉ y.proofs), x.spaces.filter (· ∉ y.spaces), x.moved.filter (· ∉ y.moved), x.tables.filter (· ∉ y.tables)⟩

/-- What's written down of a module that's `g` once it's built again, where `of` was written down of what it was: its versions in order, each with how it
differs from the one before. `how`: how this one does, if somebody can say. What it tells is taken out of those before it: who asks for one's asks for
all since. -/
def later (of : List (Changed × File Name Const Entry Head)) (how : Option Changed) (g : File Name Const Entry Head) : List (Changed × File Name Const Entry Head) :=
  match how with
  | none => [({}, g)]
  | some x => of.map (fun v => (v.1.without x, v.2)) ++ [(x, g)]

variable (K) in
/-- Each version in `of` differs from `f`, the last of them, as those behind it tell. -/
def UpTo (f : File Name Const Entry Head) : List (Changed × File Name Const Entry Head) → Prop
  | [] => True
  | v :: after => Says K (together (after.map (·.1))) v.2 f ∧ UpTo f after

section
omit [DecidableEq Const] [DecidableEq Entry] [DecidableEq Head]
variable {f g : File Name Const Entry Head} {versions : List (Changed × File Name Const Entry Head)}

omit [DecidableEq Name] in
theorem together_later (x : Changed) (g : File Name Const Entry Head) : ∀ after : List (Changed × File Name Const Entry Head),
    ((together (after.map (·.1))).and x).In (together ((after.map (fun v => (v.1.without x, v.2)) ++ [(x, g)]).map (·.1)))
  | [] => by constructor <;> simp [together, Changed.and]
  | v :: after => by
    have ih := together_later x g after
    have split : ∀ {as bs xs all : List Nat}, bs ++ xs ⊆ all → (as ++ bs) ++ xs ⊆ as.filter (· ∉ xs) ++ all := fun {as bs xs all} sub n hn => by
      by_cases hx : n ∈ xs
      · exact List.mem_append_right _ (sub (List.mem_append_right _ hx))
      · rcases List.mem_append.1 hn with hn | hn
        · rcases List.mem_append.1 hn with hn | hn
          · exact List.mem_append_left _ (List.mem_filter.2 ⟨hn, by simpa using hx⟩)
          · exact List.mem_append_right _ (sub (List.mem_append_left _ hn))
        · exact absurd hn hx
    simp only [List.map_cons, List.cons_append, together]
    exact ⟨split ih.names, split ih.codes, split ih.ends, split ih.proofs, split ih.spaces, split ih.moved, split ih.tables⟩

/-- **What's written down of a module's versions stays right** as it's built again. -/
theorem later_right (h : UpTo K f versions) {how : Option Changed} (is : ∀ x, how = some x → Says K x f g) : UpTo K g (later versions how g) := by
  cases how with
  | none => exact ⟨.refl .., trivial⟩
  | some x =>
    simp only [later]
    induction versions with
    | nil => exact ⟨.refl .., trivial⟩
    | cons v after ih => exact ⟨(h.1.trans (is x rfl)).more (together_later x g after), ih h.2⟩

/-- Who saw one of them, whichever, is told right by those behind it. -/
theorem UpTo.since : ∀ {before : List (Changed × File Name Const Entry Head)} {v after}, UpTo K f (before ++ v :: after) →
    Says K (together (after.map (·.1))) v.2 f
  | [], _, _, h => h.1
  | _ :: before, _, _, h => UpTo.since (before := before) h.2
end

/-! ## What's kept -/

omit [DecidableEq Const] [DecidableEq Entry] in
/-- The names of a file are the ones that it says something of. -/
theorem not_mem_names {p : Part Name Const Entry} {n : Name} : n ∉ p.names K ↔ p.says K n = ([], [], fun _ => []) := by
  simp only [Part.names, Part.says, List.mem_append, not_or, Prod.mk.injEq, List.map_eq_nil_iff, of_nil_iff, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => ?_, fun h hm => ?_⟩)
  · funext t
    split
    · rename_i k
      rw [mem_filter_about]
      rintro ⟨e, he, hn⟩
      obtain ⟨es, hes, he⟩ := List.mem_flatten.1 he
      exact h (List.mem_flatMap.2 ⟨(t, es), mem_of.1 hes, by simp only [k, ite_true]; exact List.mem_filterMap.2 ⟨e, he, hn⟩⟩)
    · rfl
  · obtain ⟨⟨t, es⟩, hes, hn⟩ := List.mem_flatMap.1 hm
    split at hn
    · rename_i k
      obtain ⟨e, he, hn⟩ := List.mem_filterMap.1 hn
      have := congrFun h t
      simp only [k, ite_true] at this
      exact mem_filter_about.1 this ⟨e, List.mem_flatten.2 ⟨es, mem_of.2 hes, he⟩, hn⟩
    · cases hn

omit [DecidableEq Const] [DecidableEq Entry] [DecidableEq Head] in
theorem not_mem_file {f : File Name Const Entry Head} {n : Name} :
    n ∉ f.names K ↔ ∀ v ∈ f.parts.map (·.says K n), v = ([], [], fun _ => []) := by
  simp only [File.names, List.mem_flatMap, not_exists, not_and, not_mem_names, List.forall_mem_map]

variable {loads : List Name} {fs fs' : Name → File Name Const Entry Head} {o o' : Outer → Value} {r : Record Outer Value}
  {changed : Name → Option (List Changed)} {elsewhere : Nat → Name → Bool} {comes : List Nat → List Nat → Bool}

variable (K) in
/-- What `again` is given is so. `fs`: what the run is given of each module, as it was then; `fs'`: as it is now. -/
structure Told (r : Record Outer Value) (loads : List Name) (fs fs' : Name → File Name Const Entry Head) (changed : Name → Option (List Changed)) (elsewhere : Nat → Name → Bool)
    (comes : List Nat → List Nat → Bool) : Prop where
  /-- Which modules it loads goes by its own imports and by theirs, which `compare` asks to be the same; the others give it nothing. -/
  others : ∀ i ∉ loads, fs i = fs' i ∧ (fs' i).parts = []
  how : ∀ i ∈ loads, ∀ xs, changed i = some xs → Says K (together xs) (fs i) (fs' i)
  /-- Where no other module has a name, none of them says anything of it now, and none says something else of it. -/
  elsewhere : ∀ h i, elsewhere h i = false → ∀ j ∈ loads, j ≠ i → h ∉ ((fs' j).names K).map K.hash ∧ ∀ xs, changed j = some xs → h ∉ (together xs).names
  /-- Where none of the functions `cs` comes to one of `ds`, by the code that the modules have now, it's said so; nor to one beside which a module that has it
  has another one of those that it says something else of. -/
  comes : comes r.codes (codesOf loads changed) = false → ∀ n, K.hash n ∈ r.codes → ∀ m, Comes K fs' n m → K.hash m ∉ codesOf loads changed ∧
    ∀ i ∈ loads, ∀ p ∈ (fs' i).parts, (p.rows K m).isThere → ∀ xs, changed i = some xs → ∀ b ∈ K.beside m, K.hash b ∉ (together xs).codes

variable (K) in
/-- How the module `i` differs, where the record says that this one needn't run. -/
structure Untouched (r : Record Outer Value) (loads : List Name) (changed : Name → Option (List Changed)) (fs fs' : Name → File Name Const Entry Head) (i : Name)
    (x : Changed) : Prop where
  is : Says K x (fs i) (fs' i)
  names : ∀ h ∈ x.names, h ∉ r.names
  called : ∀ h ∈ x.names, h ∉ r.codes
  codes : ∀ h ∈ x.codes, h ∈ codesOf loads changed
  own : ∀ h ∈ x.codes, i ∈ loads ∧ ∃ xs, changed i = some xs ∧ h ∈ (together xs).codes
  ends : ∀ h ∈ x.ends, h ∉ r.ends
  proofs : ∀ h ∈ x.proofs, h ∉ r.proofs
  spaces : ∀ h ∈ x.spaces, h ∉ r.spaces
  moved : ∀ h ∈ x.moved, h ∉ r.places
  tables : ∀ h ∈ x.tables, r.given h (K.hash i) = false
  alone : ∀ n, K.hash n ∈ x.names → ∀ j, j ≠ i → n ∉ (fs j).names K ∧ n ∉ (fs' j).names K

omit [DecidableEq Name] [DecidableEq Const] [DecidableEq Entry] [DecidableEq Head] in
/-- What they tell together one of them does. -/
theorem mem_together {h : Nat} (f : Changed → List Nat) (nothing : f {} = []) (both : ∀ x y, f (x.and y) = f x ++ f y) : ∀ {xs : List Changed},
    h ∈ f (together xs) → ∃ x ∈ xs, h ∈ f x
  | [], hh => by simp [together, nothing] at hh
  | x :: xs, hh => by
    rw [together, both, List.mem_append] at hh
    rcases hh with hh | hh
    · exact ⟨x, List.mem_cons_self .., hh⟩
    · obtain ⟨y, hy, hh⟩ := mem_together f nothing both hh; exact ⟨y, List.mem_cons_of_mem _ hy, hh⟩

omit [DecidableEq Const] [DecidableEq Entry] [DecidableEq Head] in
theorem untouched (told : Told K r loads fs fs' changed elsewhere comes) (keep : again K id r loads changed elsewhere comes = false) (i : Name) :
    ∃ x, Untouched K r loads changed fs fs' i x := by
  simp only [again, Bool.or_eq_false_iff, and_assoc] at keep
  have known : ∀ j ∈ loads, ∃ xs, changed j = some xs ∧ ∀ x ∈ xs, askedIn K id r x j = false ∧ ∀ h ∈ x.names, elsewhere h j = false := fun j hj => by
    have mine := (List.any_eq_false.1 keep.2.1) j hj
    cases how : changed j with
    | none => simp [how] at mine
    | some xs =>
      simp only [how, Bool.not_eq_true, List.any_eq_false, Bool.or_eq_true, not_or] at mine
      exact ⟨xs, rfl, mine⟩
  by_cases hi : i ∈ loads
  · obtain ⟨xs, how, none_of⟩ := known i hi
    have asked := fun x hx => (none_of x hx).1
    simp only [askedIn, id, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq, Bool.not_eq_true, and_assoc] at asked
    refine ⟨together xs, told.how i hi xs how, fun h hh => ?_, fun h hh => ?_, fun h hh => ?_, fun h hh => ⟨hi, xs, how, hh⟩, fun h hh => ?_, fun h hh => ?_, fun h hh => ?_,
      fun h hh => ?_, fun h hh => ?_, fun n hn j ne => ?_⟩
    · obtain ⟨x, hx, hh⟩ := mem_together (·.names) rfl (fun _ _ => rfl) hh; exact (asked x hx).1 h hh
    · obtain ⟨x, hx, hh⟩ := mem_together (·.names) rfl (fun _ _ => rfl) hh; exact (asked x hx).2.1 h hh
    · obtain ⟨x, hx, hh⟩ := mem_together (·.codes) rfl (fun _ _ => rfl) hh
      exact List.mem_flatMap.2 ⟨i, hi, List.mem_flatMap.2 ⟨x, by simpa [how] using hx, hh⟩⟩
    · obtain ⟨x, hx, hh⟩ := mem_together (·.ends) rfl (fun _ _ => rfl) hh; exact (asked x hx).2.2.2.2.2.1 h hh
    · obtain ⟨x, hx, hh⟩ := mem_together (·.proofs) rfl (fun _ _ => rfl) hh; exact (asked x hx).2.2.1 h hh
    · obtain ⟨x, hx, hh⟩ := mem_together (·.spaces) rfl (fun _ _ => rfl) hh; exact (asked x hx).2.2.2.1 h hh
    · obtain ⟨x, hx, hh⟩ := mem_together (·.moved) rfl (fun _ _ => rfl) hh; exact (asked x hx).2.2.2.2.1 h hh
    · obtain ⟨x, hx, hh⟩ := mem_together (·.tables) rfl (fun _ _ => rfl) hh; exact (asked x hx).2.2.2.2.2.2 h hh
    · obtain ⟨x, hx, hh⟩ := mem_together (·.names) rfl (fun _ _ => rfl) hn
      by_cases hj : j ∈ loads
      · obtain ⟨now, how_j⟩ := told.elsewhere _ _ ((none_of x hx).2 _ hh) j hj ne
        have now : n ∉ (fs' j).names K := fun h => now (List.mem_map_of_mem h)
        obtain ⟨ys, how', _⟩ := known j hj
        have same := (told.how j hj ys how').parts.map (f := (·.says K n)) fun h => h.says fun t => how_j ys how' t.1
        exact ⟨by rw [not_mem_file, same, ← not_mem_file]; exact now, now⟩
      · obtain ⟨same, nothing⟩ := told.others j hj
        have : n ∉ (fs' j).names K := by simp [File.names, nothing]
        exact ⟨same ▸ this, this⟩
  · exact ⟨{}, by rw [(told.others i hi).1]; exact .refl .., by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

omit [DecidableEq Const] [DecidableEq Entry] [DecidableEq Head] in
/-- **What the record has of a question makes its answer the same.** -/
theorem answers (told : Told K r loads fs fs' changed elsewhere comes) (keep : again K id r loads changed elsewhere comes = false) (outside : ∀ kx ∈ r.outside, o' kx.1 = kx.2)
    (q : Ask Name Word Outer) (noted : r.noted K q (world K fs o q)) : world K fs o q = world K fs' o' q := by
  have all := fun i => untouched told keep i
  -- of a name that the record has every module says the same
  have same : ∀ n, (∀ i x, Untouched K r loads changed fs fs' i x → ¬x.tells K n) → says K fs n = says K fs' n := fun n hn => by
    funext i
    obtain ⟨x, hx⟩ := all i
    exact hx.is.parts.map fun h => h.says (hn i x hx)
  cases q with
  | name n =>
    simp only [world, Answer.name.injEq]
    exact same n fun i x hx t => noted.elim (hx.names _ t.1) (hx.called _ t.1)
  | proof n =>
    simp only [world, Answer.proof.injEq]
    funext i
    obtain ⟨x, hx⟩ := all i
    exact hx.is.parts.map fun h => (h.proofs n).resolve_right fun t => t.elim (fun t => noted.1.elim (hx.names _ t.1) (hx.called _ t.1)) fun t => hx.proofs _ t noted.2
  | code n =>
    simp only [world, Answer.code.injEq]
    -- each module says the same to code that names one of the functions that it comes to
    simp only [again, Bool.or_eq_false_iff, and_assoc] at keep
    have none_of := told.comes keep.2.2 n noted
    have code : ∀ m, Comes K fs' n m → runs K fs m = runs K fs' m := fun m to => by
      funext i
      obtain ⟨x, hx⟩ := all i
      obtain ⟨none, beside⟩ := none_of m to
      refine hx.is.parts.map_in fun hq h => h.runs (fun t => none (hx.codes _ t)) fun there b hb t => ?_
      obtain ⟨hi, xs, how, hh⟩ := hx.own _ t
      exact beside i hi _ hq there xs how b hb hh
    have calls : ∀ {a b}, Comes K fs' n a → (Calls K fs a b ↔ Calls K fs' a b) := fun to => by simp only [Calls, code _ to]
    -- it comes to the same ones
    have to : ∀ m, Comes K fs n m → Comes K fs' n m := fun m h => by
      induction h with
      | here => exact .here
      | on _ c ih => exact .on ih ((calls ih).1 c)
    have back : ∀ m, Comes K fs' n m → Comes K fs n m := fun m h => by
      induction h with
      | here => exact .here
      | on t c ih => exact .on ih ((calls t).2 c)
    funext m i
    by_cases h : Comes K fs' n m
    · rw [ite_eq_left h, ite_eq_left (back m h), code m h]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (to m h')]
  | ending s =>
    simp only [world, Answer.ending.injEq]
    funext n i
    split
    · rename_i ends
      refine congrFun (same n fun i x hx t => ?_) i
      obtain ⟨w, hw, hs⟩ := Option.map_eq_some_iff.1 ends
      exact hx.ends _ (t.2 w hw) (hs ▸ noted)
    · rfl
  | space among n =>
    simp only [world, Answer.space.injEq]
    refine propext (exists_congr fun i => and_congr_right fun _ => ?_)
    obtain ⟨x, hx⟩ := all i
    exact hx.is.parts.some fun h => h.opens fun t => hx.spaces _ t noted
  | place n =>
    simp only [world, Answer.place.injEq]
    funext i
    obtain ⟨x, hx⟩ := all i
    exact hx.is.parts.map fun h => h.place fun t => hx.moved _ t noted
  | table t i =>
    simp only [world, Answer.table.injEq]
    obtain ⟨x, hx⟩ := all i
    refine hx.is.parts.map fun h => h.table ?_
    by_cases k : K.kind t = .other
    · exact .inl k
    · exact .inr fun ht => by have := hx.tables _ ht; rw [noted k] at this; cases this
  | twice t i =>
    simp only [world, Answer.twice.injEq]
    obtain ⟨x, hx⟩ := all i
    refine hx.is.parts.map fun h => ?_
    by_cases k : K.kind t = .entry ∨ K.kind t = .code
    · exact h.twice k
    · refine congrArg _ (h.table ?_)
      by_cases k' : K.kind t = .other
      · exact .inl k'
      · exact .inr fun ht => by have := hx.tables _ ht; rw [noted k' (fun h => k (.inl h)) fun h => k (.inr h)] at this; cases this
  | head i =>
    simp only [world, Answer.head.injEq]
    obtain ⟨x, hx⟩ := all i
    exact hx.is.head
  | several =>
    simp only [world, Answer.several.injEq]
    funext n i a
    by_cases hn : ∃ i x, Untouched K r loads changed fs fs' i x ∧ K.hash n ∈ x.names
    · -- one says something else of it: it's the only one that says anything of it, then and now
      obtain ⟨k, x, hx, hn⟩ := hn
      have one : ∀ {i j : Name}, i ≠ j → i ≠ k ∨ j ≠ k := fun ne => Decidable.or_iff_not_imp_left.2 fun h => fun h' => ne ((Decidable.not_not.1 h).trans h'.symm)
      refine propext ⟨fun ⟨_, i, j, ne, hi, hj⟩ => ?_, fun ⟨_, i, j, ne, hi, hj⟩ => ?_⟩
      · rcases one ne with h | h
        · exact absurd hi (hx.alone n hn i h).1
        · exact absurd hj (hx.alone n hn j h).1
      · rcases one ne with h | h
        · exact absurd hi (hx.alone n hn i h).2
        · exact absurd hj (hx.alone n hn j h).2
    · have eq := same n fun i x hx t => hn ⟨i, x, hx, t.1⟩
      have iff : ∀ j, n ∈ (fs j).names K ↔ n ∈ (fs' j).names K := fun j => by
        have := congrFun eq j
        simp only [says] at this
        rw [← Decidable.not_iff_not, not_mem_file, not_mem_file, this]
      simp only [eq, iff]
  | outside k =>
    simp only [world, Answer.outside.injEq]
    exact (outside _ noted).symm
  | all =>
    have : r.whole = true := noted
    simp [again, this] at keep

omit [DecidableEq Const] [DecidableEq Entry] [DecidableEq Head] in
/-- **A module that isn't run again is what it would be, and its record stays right.** `run` is its run, by its own text and options, which are the same as at
its last; `r` is a record that has what each of its questions asks of one. Of what it's given some is otherwise now, as `told` says; `again` says that it needn't
run, and what its record has from outside is as it was. Then the run would give the same result and ask the same, and `r` has what that asks of a record, for the
next edit. -/
theorem kept {R : Type} (run : Run (Ask Name Word Outer) (Answer Name Const Entry Head Outer Value) R)
    (noted : ∀ q ∈ run.asked (world K fs o), r.noted K q (world K fs o q))
    (told : Told K r loads fs fs' changed elsewhere comes) (keep : again K id r loads changed elsewhere comes = false) (outside : ∀ kx ∈ r.outside, o' kx.1 = kx.2) :
    run.result (world K fs o) = run.result (world K fs' o') ∧ run.asked (world K fs o) = run.asked (world K fs' o') ∧
      ∀ q ∈ run.asked (world K fs' o'), r.noted K q (world K fs' o' q) := by
  have each : ∀ q ∈ run.asked (world K fs o), world K fs o q = world K fs' o' q := fun q hq => answers told keep outside q (noted q hq)
  have is := same run each
  exact ⟨is.1, is.2, fun q hq => by rw [← is.2] at hq; exact each q hq ▸ noted q hq⟩

/-! ### What a pack keeps of a record -/

/-- What a module's pack keeps of the record `r`: `s`, which has a part of each hash, and of the names and functions all but those of the packages' packs
(`theirs`). -/
structure Stored (short : Nat → Nat) (theirs : Nat → Prop) (r s : Record Outer Value) : Prop where
  names : ∀ h ∈ r.names, short h ∈ s.names ∨ theirs h
  codes : ∀ h ∈ r.codes, short h ∈ s.codes ∨ theirs h
  proofs : ∀ h ∈ r.proofs, short h ∈ s.proofs
  spaces : ∀ h ∈ r.spaces, short h ∈ s.spaces
  places : ∀ h ∈ r.places, short h ∈ s.places
  ends : ∀ h ∈ r.ends, short h ∈ s.ends
  tables : ∀ t m, (t, m) ∈ r.tables → (short t, m.map short) ∈ s.tables
  outside : s.outside = r.outside
  whole : s.whole = r.whole

omit [DecidableEq Name] [DecidableEq Const] [DecidableEq Entry] [DecidableEq Head] in
/-- **What's kept of a record is enough.** Two names that share a part of their hashes make a module run that needn't. One of a package's pack is another
module's, whichever changed: where a module says something else of it, two have it, and whoever loads that runs again whatever its record says. What the
functions come to that aren't kept has to be told by the others (`with_fewer`: `back_right`). -/
theorem fewer {short : Nat → Nat} {theirs : Nat → Prop} {s : Record Outer Value} {comes' : List Nat → List Nat → Bool} (stored : Stored short theirs r s)
    (packages : ∀ h, theirs h → ∀ i ∈ loads, ∀ xs, changed i = some xs → xs ≠ [] → elsewhere h i = true)
    (with_fewer : ∀ ds, comes' s.codes ds = false → comes r.codes ds = false)
    (keep : again K short s loads changed elsewhere comes' = false) : again K id r loads changed elsewhere comes = false := by
  simp only [again, Bool.or_eq_false_iff] at keep ⊢
  refine ⟨⟨stored.whole ▸ keep.1.1, List.any_eq_false.2 fun i hi => ?_⟩, with_fewer _ keep.2⟩
  have mine := (List.any_eq_false.1 keep.1.2) i hi
  cases how : changed i with
  | none => simp [how] at mine
  | some xs =>
    simp only [how, Bool.not_eq_true, List.any_eq_false, Bool.or_eq_true, not_or] at mine ⊢
    intro x hx
    obtain ⟨asked, alone⟩ := mine x hx
    refine ⟨?_, alone⟩
    have ours : ∀ h ∈ x.names, ¬theirs h := fun h hh of => absurd (packages h of i hi xs how (List.ne_nil_of_mem hx)) (by simpa using alone h hh)
    simp only [askedIn, id, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq, and_assoc] at asked ⊢
    obtain ⟨names, codes, proofs, spaces, places, ends, tables⟩ := asked
    refine ⟨fun h hh hr => (stored.names h hr).elim (names h hh) (ours h hh), fun h hh hr => (stored.codes h hr).elim (codes h hh) (ours h hh),
      fun h hh hr => proofs h hh (stored.proofs h hr), fun h hh hr => spaces h hh (stored.spaces h hr), fun h hh hr => places h hh (stored.places h hr), fun h hh hr => ends h hh (stored.ends h hr),
      fun t ht hr => tables t ht ?_⟩
    simp only [Record.given, Bool.or_eq_true, decide_eq_true_eq] at hr ⊢
    exact hr.imp (stored.tables t _) (stored.tables t _)

/-! ### Whose code comes to a function -/

variable (K) in
/-- What's found by going back from the functions `ds`, by the code that the modules `ours` have: which functions name one of them or have it beside them
(whatever module that one is of), which ones name those, and so on. -/
inductive Back (fs : Name → File Name Const Entry Head) (ours : Name → Prop) (ds : List Nat) : Nat → Prop
  | here {h : Nat} (is : h ∈ ds) : Back fs ours ds h
  | on {a b : Name} (to : Back fs ours ds (K.hash b)) {i : Name} (is : ours i) {p : Part Name Const Entry} (hp : p ∈ (fs i).parts)
      (names : (p.rows K a).calls K b ∨ (p.rows K a).isThere ∧ b ∈ K.beside a) : Back fs ours ds (K.hash a)

omit [DecidableEq Const] [DecidableEq Entry] [DecidableEq Head] in
/-- **Going back through the project's own code is enough** (`Asks.comes`), if the code of the other modules, the packages', names none of those that are found
(`named`). Nearly always it doesn't: it's built without the project. But a package's pack can lack a module that its own import, which this build makes then. Where
one of those that are found is among the packages' names too, it's said that it comes to one. So it's enough to ask with what's kept of the functions `cs` that
were given (`Stored`): the packages' needn't be among them. -/
theorem back_right {fs : Name → File Name Const Entry Head} {ours : Name → Prop} {short : Nat → Nat} {theirs named : Nat → Prop} {cs left ds : List Nat}
    (names_all : ∀ i, ¬ours i → ∀ p ∈ (fs i).parts, ∀ a b, (p.rows K a).calls K b → named (K.hash b)) (less : ∀ h ∈ cs, short h ∈ left ∨ theirs h)
    (none_of : ∀ h, Back K fs ours ds h → short h ∉ left ∧ ¬theirs h ∧ ¬named h) {n : Name} (hn : K.hash n ∈ cs) {m : Name} (to : Comes K fs n m) :
    ¬Back K fs ours ds (K.hash m) := by
  induction to with
  | here => exact fun h => (less _ hn).elim (none_of _ h).1 (none_of _ h).2.1
  | @on a b _ calls ih =>
    obtain ⟨i, d, hd, by_it⟩ := calls
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
    intro h
    -- it's the function's own code that names `b`, or that of one beside it in the same file
    obtain ⟨c, names, back⟩ : ∃ c, (p.rows K c).calls K b ∧ (ours i → Back K fs ours ds (K.hash c) → Back K fs ours ds (K.hash a)) := by
      rcases by_it with names | ⟨c, r, hc, names⟩
      · exact ⟨a, names, fun _ back => back⟩
      · simp only [Part.runs] at hc
        split at hc
        · rename_i beside
          cases hc
          exact ⟨c, names, fun is back => .on back is hp (.inr beside)⟩
        · cases hc
    by_cases is : ours i
    · exact ih (back is (.on h is hp (.inl names)))
    · exact (none_of _ h).2.2 (names_all i is p hp _ _ names)

/-! ### All of it together -/

variable (K) in
/-- What `lake build` goes by when it asks `again` of what the module's pack keeps, `s`: that each is so. `ours`: the modules of the build; `theirs`: what the
packages' packs have, Lean's own library among them; `named`: what the code there names. -/
structure Asks (short : Nat → Nat) (ours : Name → Prop) (theirs named : Nat → Prop) (s : Record Outer Value) (loads : List Name)
    (fs fs' : Name → File Name Const Entry Head) (changed : Name → Option (List Changed)) (elsewhere : Nat → Name → Bool)
    (comes : List Nat → List Nat → Bool) : Prop where
  others : ∀ i ∉ loads, fs i = fs' i ∧ (fs' i).parts = []
  how : ∀ i ∈ loads, ∀ xs, changed i = some xs → Says K (together xs) (fs i) (fs' i)
  alone : ∀ h i, elsewhere h i = false → ∀ j ∈ loads, j ≠ i → h ∉ ((fs' j).names K).map K.hash ∧ ∀ xs, changed j = some xs → h ∉ (together xs).names
  packages : ∀ h, theirs h → ∀ i ∈ loads, ∀ xs, changed i = some xs → xs ≠ [] → elsewhere h i = true
  comes : ∀ ds, comes s.codes ds = false → ∀ h, Back K fs' ours ds h → short h ∉ s.codes ∧ ¬theirs h ∧ ¬named h
  names_all : ∀ i, ¬ours i → ∀ p ∈ (fs' i).parts, ∀ a b, (p.rows K a).calls K b → named (K.hash b)
  /-- A package's pack is the one that was there. -/
  still : ∀ i, ¬ours i → ∀ xs, changed i = some xs → xs = []

omit [DecidableEq Const] [DecidableEq Entry] [DecidableEq Head] in
/-- **A module that `lake build` keeps is what it would be if it ran again, and what's kept of its record stays right.** `run`: what its elaboration asks, and
what comes of it; `noted`: each of its questions is in the record `r` that its last run wrote; `s`: what its pack keeps of that. (`kept`, `fewer` and
`back_right`.) -/
theorem kept_by_lake {R : Type} {short : Nat → Nat} {ours : Name → Prop} {theirs named : Nat → Prop} {s : Record Outer Value}
    (run : Run (Ask Name Word Outer) (Answer Name Const Entry Head Outer Value) R)
    (noted : ∀ q ∈ run.asked (world K fs o), r.noted K q (world K fs o q)) (stored : Stored short theirs r s)
    (asks : Asks K short ours theirs named s loads fs fs' changed elsewhere comes) (keep : again K short s loads changed elsewhere comes = false)
    (outside : ∀ kx ∈ s.outside, o' kx.1 = kx.2) :
    run.result (world K fs o) = run.result (world K fs' o') ∧ run.asked (world K fs o) = run.asked (world K fs' o') ∧
      ∀ q ∈ run.asked (world K fs' o'), r.noted K q (world K fs' o' q) := by
  classical
  let to (cs ds : List Nat) : Bool := !decide (∀ n, K.hash n ∈ cs → ∀ m, Comes K fs' n m → ¬Back K fs' ours ds (K.hash m))
  have told : Told K r loads fs fs' changed elsewhere to := ⟨asks.others, asks.how, asks.alone, fun h n hn m hm => by
    have none : ¬Back K fs' ours (codesOf loads changed) (K.hash m) := by simp only [to, Bool.not_eq_false', decide_eq_true_eq] at h; exact h n hn m hm
    refine ⟨fun h => none (.here h), fun i hi p hp there xs how b hb hh => ?_⟩
    by_cases is : ours i
    · obtain ⟨x, hx, hh⟩ := mem_together (·.codes) rfl (fun _ _ => rfl) hh
      exact none (.on (.here (List.mem_flatMap.2 ⟨i, hi, List.mem_flatMap.2 ⟨x, by simpa [how] using hx, hh⟩⟩)) is hp (.inr ⟨there, hb⟩))
    · simp [asks.still i is xs how, together] at hh⟩
  refine kept run noted told (fewer stored asks.packages (fun ds h => ?_) keep) (stored.outside ▸ outside)
  simp only [to, Bool.not_eq_false', decide_eq_true_eq]
  exact fun n hn m hm => back_right asks.names_all stored.codes (asks.comes ds h) hn hm

/-! ## It isn't said of nothing -/

section Examples

/-- Names are numbers here, and one ends in its last digit; the entries of the table 1 are about themselves, and those of the table 2 say where they stand.
A constant from 100 on is a theorem that states its hundreds, and the rest is its proof. -/
def known : Known Nat Nat (Nat × Nat) Nat where
  kind t := if t = 1 then .entry else if t = 2 then .place else if t = 3 then .space else if t = 4 then .own else .other
  about _ e := some e.1
  names e := if e.2 = 0 then [] else [e.2]
  beside n := [n + 100]
  stated c := if c < 100 then c else c / 100 * 100
  last n := some (n % 10)
  hash n := n
  hashW s := s

abbrev F := File Nat Nat (Nat × Nat) Nat

/-- A module with some constants, each with what it says; each has an entry in the table 1, and in the table 2 where it stands. -/
def m (cs : List (Nat × Nat)) : F := ⟨0, [⟨cs, [], [(1, cs.map fun c => (c.1, 5)), (2, cs.map fun c => (c.1, 7))]⟩]⟩

/-- The lemma 25 is added; 12 says something else, which code that names it doesn't see; 12 is gone. -/
example : compare known (m [(12, 1)]) (m [(12, 1), (25, 1)]) = some { names := [25, 25], codes := [25], ends := [5, 5], moved := [25], tables := [1, 2] } := by decide
example : compare known (m [(12, 1)]) (m [(12, 2)]) = some { names := [12], ends := [2] } := by decide
example : compare known (m [(12, 1), (13, 1)]) (m [(13, 1)]) = some { names := [12, 12], codes := [12], ends := [2, 2], moved := [12], tables := [1, 2] } := by decide
/-- The theorem 12 gets another proof; then it states something else. -/
example : compare known (m [(12, 301)]) (m [(12, 302)]) = some { proofs := [12] } := by decide
example : compare known (m [(12, 301)]) (m [(12, 401)]) = some { names := [12], ends := [2] } := by decide
/-- An entry more in a table of which nobody knows how it's read, and two rows for one name, aren't told by names. -/
example : compare known (m []) ⟨0, [⟨[], [], [(1, []), (2, []), (6, [(9, 9)])]⟩]⟩ = none := by decide
example : compare known (m []) (m [(12, 1), (12, 2)]) = none := by decide

def asked (names places ends : List Nat) : Record Nat Nat := ⟨names, [], [], [], places, ends, [], [], false⟩

/-- Two modules, 0 and 1, that a third one loads; 12 of the first one says something else since. -/
def otherwise (i : Nat) : Option (List Changed) := if i = 0 then some [{ names := [12], ends := [2], moved := [12] }] else some []
/-- Who asked for 13 needn't run; who asked for 12, for where that stands or for what ends in a 2 does; and whoever loads another module with a 12. -/
example : again known id (asked [13] [13] [3]) [0, 1] otherwise (fun _ _ => false) (fun _ _ => false) = false := by decide
example : again known id (asked [12] [] []) [0, 1] otherwise (fun _ _ => false) (fun _ _ => false) = true := by decide
example : again known id (asked [] [12] []) [0, 1] otherwise (fun _ _ => false) (fun _ _ => false) = true := by decide
example : again known id (asked [] [] [2]) [0, 1] otherwise (fun _ _ => false) (fun _ _ => false) = true := by decide
example : again known id (asked [13] [] []) [0, 1] otherwise (fun h _ => h = 12) (fun _ _ => false) = true := by decide
/-- Where 12 has another proof, who asked for 12 needn't run, but for who looked into its proof. -/
example : again known id (asked [12] [12] [2]) [0, 1] (fun _ => some [{ proofs := [12] }]) (fun _ _ => false) (fun _ _ => false) = false := by decide
example : again known id { asked [12] [12] [2] with proofs := [12] } [0, 1] (fun _ => some [{ proofs := [12] }]) (fun _ _ => false) (fun _ _ => false) = true := by decide
/-- By a part of the hashes alone (here the tens), who asked for 13 runs for nothing. -/
example : again known (· / 10) (asked [1] [] []) [0, 1] otherwise (fun _ _ => false) (fun _ _ => false) = true := by decide
/-- One of which nobody can say how it differs. -/
example : again known id (asked [] [] []) [0, 1] (fun _ => none) (fun _ _ => false) (fun _ _ => false) = true := by decide

/-- The table 5 has functions' code here: 12 names 13. A run that was given 12 has asked for 13, too: that 13's code is otherwise is told, and Lake's to ask. -/
def code (n : Nat) : F := ⟨0, [⟨[], [], [(5, [(12, 13), (13, n)])]⟩]⟩
example : compare { known with kind := fun t => if t = 5 then .code else .other } (code 0) (code 14) =
    some { names := [13], codes := [13], ends := [3], tables := [5] } := by decide
example : Comes { known with kind := fun t => if t = 5 then .code else .other } (fun _ => code 0) 12 13 :=
  .on .here ⟨0, _, List.mem_cons_self .., .inl ⟨5, (12, 13), by decide, by decide⟩⟩
/-- 112 stands beside 12 in a module that has 12: who was given 12 runs again once that comes. In a module that hasn't it's nothing to 12. -/
example : Back { known with kind := fun t => if t = 5 then .code else .other } (fun _ => code 0) (fun _ => True) [112] 12 :=
  .on (b := 112) (.here (by decide)) (i := 0) trivial (List.mem_cons_self ..) (.inr ⟨⟨5, by decide⟩, by decide⟩)
/-- Who was given 12 runs again where that comes to 13, by what Lake says. -/
example : again known id ({ asked [] [] [] with codes := [12] } : Record Nat Nat) [0] (fun _ => some [{ names := [13], codes := [13], ends := [3] }]) (fun _ _ => false)
    (fun cs ds => cs.any fun c => ds.any fun d => c = d || (c = 12 && d = 13)) = true := by decide

/-- An edit, and another one: what both tell is told by the later one alone, and whoever saw the first version hears of both. -/
example : (later (later [({}, m [(12, 1)])] (compare known (m [(12, 1)]) (m [(12, 2)])) (m [(12, 2)])) (compare known (m [(12, 2)]) (m [(12, 3)])) (m [(12, 3)])).map
    (·.1.names) = [[], [], [12]] := by decide
/-- With nothing taken out for that reason but the names, an ending could be lost: 22 ends as 12 does. -/
example : (Changed.ofNames known [12]).without (Changed.ofNames known [22]) = { names := [12], ends := [] } := by decide

end Examples

end ChangedNames

#print axioms ChangedNames.kept
#print axioms ChangedNames.fewer
#print axioms ChangedNames.back_right
#print axioms ChangedNames.kept_by_lake
#print axioms ChangedNames.later_right
#print axioms ChangedNames.UpTo.since
