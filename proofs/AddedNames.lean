/-!
# An edit that only adds (`lake build` keeps a module that asked for nothing that's new)

A module's run asks its imports questions. Which one comes next goes by the answers so far: a run is a tree. If the answers on its way are the
same in another world, the run is the same, and so are its questions and its result (`same`).

After an edit the files of the changed modules are held beside what they were (`compare`): each says all that it said, and tells what it says
besides, or something else has changed. A run's record has the questions that such an addition can answer otherwise (`Record.noted`): a name that
no module says anything of, a namespace that isn't there, a place, the names that end in a word, a table given as a whole, and that it went
through everything. The module is kept where none of what's new is in its record, and no two modules say something of a new name (`again`). Then
its run is what it was, and its record is right for the next edit, too (`kept`).

**What it's proved of.** `compare`, `askedIn` and `again` are written here as they are in the code, and `kept` is about these. An answer (`world`)
is as rich as it can be: of a name all that every module says of it, so that whoever asks less learns no more. Names, tables and modules are
known by hashes (`Known.hash`), which two can share: that's never needed to be otherwise, and a module runs for nothing then.

**What it takes from the code, function by function,** is in the second table: which question each of them asks that gets at what an environment has
of its imports, and that it notes what `Record.noted` asks for. `cargo xtask import-doors` is red for one that isn't in it, and `proof-check` for
one that has changed since it was read.

**What isn't here.**
- That a run goes by its text, its options, its Lean and the answers that `Ask` has, and by nothing else. The clock, a random number, a process, the
  standard input, the count of heartbeats, a limit that was met, a library that isn't slean's: `everything`. An address isn't noted; nobody but a
  program can see one, and it's another one at each run.
- That a table of `BY_NAME` is read by asking the module that has a name for that name alone, and that importing it does nothing else: Lean's source
  says so, table by table (`xtask/src/skip_replay.rs` asks it of real libraries). An entry more in any other table is `none`.
- Which modules are loaded, in which order, and with which flags: from the imports of each, which `compare` asks to be the same.
- What a program gets by taking one of Lean's objects apart by hand: the interpreter and just-in-time code tell of each such read
  (`raw_fields.rs`: `ASKED`, and the arrays of states among `ALWAYS`).
- What it gets by a function that goes through an object whatever it is, and reads no field that tells: one that copies it, compares it or hashes it
  (`shareCommon`, `deepCopy`), and the writer of the module's own file, which has all that a program put into a table of its own. Each of these says at
  every constructor's object that it's there (`goes_through`), and that's told as a read of each field that's watched. (The module's own data, at the
  root of its file, isn't: the run has asked for all that lies there.)
- That two that are given the same record are: a module's file and its record are written by one run, and thrown away together.

| here | in the code | as read |
|---|---|---|
| `compare`, `compareParts`, `comparePart`, `compareTables`, `compareTable` | `engines/slean-pack/src/changes.rs` `compare` | `2f7de1b8` |
| `more`, `moreThan` | `engines/slean-pack/src/changes.rs` `more` | `e2887ad7` |
| `Part.names` | `engines/slean-pack/src/changes.rs` `Side::all_names` | `9e556f5c` |
| the constants' rows, each with all that it says | `engines/slean-pack/src/changes.rs` `Side::constants` | `1d08f3be` |
| the functions' rows | `engines/slean-pack/src/changes.rs` `Side::functions` | `ce19229d` |
| the tables' rows | `engines/slean-pack/src/changes.rs` `Side::tables` | `163b1f3e` |
| `rows` | `engines/slean-pack/src/changes.rs` `Side::entries` | `4b14b9b2` |
| `New`: a name, what it ends in, and whether the module had it | `engines/slean-pack/src/changes.rs` `Added::name` | `aa98bb52` |
| `Known.kind`, `Known.about`: the tables that answer by name | `engines/slean-pack/src/changes.rs` `BY_NAME` | `876ea4d9` |
| `Known.kind`: `own` | `engines/slean-pack/src/changes.rs` `ITS_OWN` | `40e30975` |
| `askedIn` | `engines/slean-pack/src/changes.rs` `Added::asked_in` | `ce25f44f` |
| `again` | `engines/slean-pack/src/changes.rs` `why_again` | `bbd4e9b6` |
| `elsewhere`: the names of a module that didn't change, a pack's | `engines/slean-pack/src/changes.rs` `names_in` | `df312329` |
| the same of files of Lean's | `engines/slean-pack/src/changes.rs` `names_in_olean` | `4af02aed` |
| `kept`'s `outside` | `engines/slean-base/src/in_vain.rs` `Record::moved` | `39762e12` |
| `Record`, written | `engines/slean-base/src/in_vain.rs` `Record::to_bytes` | `92f1849d` |
| `Record`, read | `engines/slean-base/src/in_vain.rs` `Record::from_bytes` | `d39990ab` |
| `noted`, `name` | `engines/slean-rt/src/containers/asked.rs` `nobody_has` | `2fc099a1` |
| the same: a thread that told of it doesn't again | `engines/slean-rt/src/containers/asked.rs` `name_told` | `db2db9b9` |
| `noted`, `space` | `engines/slean-rt/src/containers/asked.rs` `not_shown` | `982dbe6d` |
| `noted`, `place` | `engines/slean-rt/src/containers/asked.rs` `place_of` | `88d2eb26` |
| `noted`, `ending` | `engines/slean-rt/src/containers/asked.rs` `all_ending_as` | `e28e0539` |
| the same | `engines/slean-rt/src/containers/asked.rs` `all_ending_in` | `9f783cf5` |
| `noted`, `table` | `engines/slean-rt/src/containers/asked.rs` `table_of` | `e0125235` |
| `noted`, `all` | `engines/slean-rt/src/containers/asked.rs` `everything` | `3e58472f` |
| `noted`, `outside` | `engines/slean-rt/src/containers/asked.rs` `outside` | `f8054927` |
| the same: from when on a program may run, until the record is taken | `engines/slean-rt/src/containers/asked.rs` `programs` | `15073a3f` |
| one run's record: whose it is | `engines/slean-rt/src/containers/asked.rs` `told` | `802944d1` |
| the same: what another run asked for the import that this one is given | `engines/slean-rt/src/containers/asked.rs` `as_well` | `60998f5f` |
| the same: written when its files are | `engines/slean-rt/src/containers/asked.rs` `take` | `93d069b1` |
| the same: beside which file, and which runs have none | `ports/slean-lean/src/elab/frontend.rs` `write_what_it_asked` | `5d3c948b` |

Who gets at what an environment has of its imports, each with its question, and what else notes one:

| here | in the code | as read |
|---|---|---|
| `name`: a constant, in the map of all of them | `engines/slean-rt/src/containers/const_map.rs` `KernelConstants::imported_get` | `eabc9eb7` |
| the same: the file's own first | `engines/slean-rt/src/containers/const_map.rs` `KernelConstants::find` | `80bb6e9e` |
| the same: the file's own last | `engines/slean-rt/src/containers/const_map.rs` `KernelConstants::find_prime` | `849c63ad` |
| the same | `engines/slean-rt/src/containers/const_map.rs` `KernelConstants::contains` | `83cf3dda` |
| `name`, where a program looks in the map that it was given | `ports/slean-lean/src/data/data/s_map.rs` `imported` | `21fba36e` |
| `all`, where it goes through that | `ports/slean-lean/src/data/data/s_map.rs` `fold` | `d7e7c28d` |
| the same | `ports/slean-lean/src/data/data/s_map.rs` `pairs` | `ed3dd38b` |
| the same | `ports/slean-lean/src/data/data/s_map.rs` `fold_m` | `bb3975b3` |
| the same | `ports/slean-lean/src/data/data/s_map.rs` `num_buckets` | `af829f65` |
| `all`, where a function has all of an object: it's at one | `engines/slean-rt-core/src/observe.rs` `goes_through` | `6be0bbb1` |
| the same: whether anybody would hear of it, for a thread that works for the one that asks | `engines/slean-rt-core/src/observe.rs` `is_told_of` | `1bd53203` |
| the same: a read of each field that's watched so | `engines/slean-ir/src/field_reads.rs` `read_whole` | `77371aa2` |
| the same: of the objects that hold what their structure is known by | `engines/slean-ir/src/field_reads.rs` `is_told_whole` | `b189cbe0` |
| the same: which fields, all but those that commands alone are told of | `ports/slean-ir-capi/src/lib.rs` `watch_fields` | `ce892fda` |
| the same: `shareCommon'` | `engines/slean-rt-core/src/sharecommon.rs` `ShareCommonQuick::enter` | `1fb79b7a` |
| the same: `shareCommon` with a state | `engines/slean-rt-core/src/sharecommon.rs` `ShareCommonFn::visit_ctor` | `16489b1f` |
| the same: the comparison of two objects' words | `engines/slean-rt-core/src/sharecommon.rs` `Borrowed::sharecommon_eq` | `e89b9b1d` |
| the same: the hash of an object's words | `engines/slean-rt-core/src/sharecommon.rs` `Borrowed::sharecommon_hash` | `437831a9` |
| the same: `deepCopy` | `engines/slean-rt-core/src/io.rs` `deep_copy` | `6453df8b` |
| the same: the writer of the module's file, on the thread that writes it | `engines/slean-olean-abi/src/live.rs` `LiveGraph::node` | `be224589` |
| the same: what the writer's other threads leave to that one | `engines/slean-olean-abi/src/live.rs` `SeenByAll::plain` | `73c2a7e1` |
| the same: whose data is the module's own | `engines/slean-olean-abi/src/externs.rs` `module_files` | `fda7cd60` |
| `all`, where a program's code reads one of these fields itself | `ports/slean-lean/src/env/raw_fields.rs` `before_read` | `a71f65e7` |
| the same: which fields | `ports/slean-lean/src/env/raw_fields.rs` `ASKED` | `71fe326e` |
| `table`: by its index among those that Lean registers | `ports/slean-lean/src/env/environment.rs` `asked_table` | `8671e443` |
| the same: as they were before any program ran | `ports/slean-lean/src/env/environment.rs` `lean_s_table` | `e8f25443` |
| the same: a program is given a state whole | `ports/slean-lean/src/env/environment.rs` `given_whole` | `2640881e` |
| `all`: a table of Lean's with a function of a program's | `ports/slean-lean/src/env/environment.rs` `is_a_program_s` | `9360312f` |
| `space`, answered | `ports/slean-lean/src/env/namespace.rs` `is_namespace_ref` | `5457c4b3` |
| `place` | `ports/slean-lean/src/env/env_extension.rs` `map_find_with` | `6bf7c6ae` |
| `name`: how many functions of a name a module has | `ports/slean-lean/src/compiler_ir/compiler/ir/compiler_m.rs` `count_functions` | `f1978185` |
| the same: one | `ports/slean-lean/src/compiler_ir/compiler/ir/compiler_m.rs` `decl_of_entries` | `e685db74` |
| `all`: the files of a module, for a name that two have | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::on_disk` | `6d23c0bb` |
| `name`: in which module, if in one | `ports/slean-lean/src/env/environment.rs` `module_idx_for` | `94667848` |
| the same, by the import's own copy of that | `ports/slean-kernel-lean/src/records.rs` `Import::module_of` | `5ab60c04` |
| `name`: a constant, by the thread's memo of `imported_get` | `ports/slean-lean/src/env/environment.rs` `map1_find_memo` | `071893f8` |
| `name`: a constant, by the thread's memo of `imported_get` | `ports/slean-lean/src/env/environment.rs` `stage_read` | `78e266b8` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/environment.rs` `module_entries_for_names` | `522c8892` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/environment.rs` `module_ir_entries_for_names` | `1dde60ad` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/env_extension.rs` `module_entries` | `d98f2d68` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/env_extension.rs` `is_tagged_ref` | `ca02f556` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/attributes.rs` `module_entries_at` | `d3bf55cf` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/reducibility_attrs.rs` `reducibility_status_in` | `5cbefbde` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/reducibility_attrs.rs` `get_reducibility_status_core_uncached` | `d13eb1b3` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/structure.rs` `structure_info` | `807f716f` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/meta/completion_name.rs` `is_recursive_definition_in` | `08fc2999` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/compiler/lcnf/basic_ports.rs` `find_ext_entry_q` | `9c04353a` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/compiler/lcnf/phase_ext.rs` `find_entry_native` | `6174d36e` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/collect_axioms.rs` `exported_find_q` | `5f5f10d8` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/collect_axioms.rs` `find_in` | `6711c2d8` |
| `name`: an entry of the module that has the name; nobody else has one | `ports/slean-lean/src/env/collect_axioms.rs` `Report::axioms` | `229e4722` |
| `name`: an entry of another module than the name's, noted there | `ports/slean-lean/src/compiler_ir/compiler/meta_attr.rs` `is_decl_meta` | `bf4c9e9e` |
| `name`: an entry of another module than the name's, noted there | `ports/slean-lean/src/compiler/lcnf/to_decl.rs` `has_a_proof` | `8ebb0267` |
| `name`: a function's code, noted where a module has none | `ports/slean-lean/src/compiler_ir/compiler/ir/compiler_m.rs` `module_decl` | `8925d772` |
| `name`: a function's code, noted where a module has none | `ports/slean-lean/src/compiler_ir/compiler/ir/compiler_m.rs` `interp_decl_row` | `ba640be9` |
| `name`: a function's code, noted where a module has none | `ports/slean-lean/src/compiler_ir/compiler/ir/compiler_m.rs` `of_ir_entries` | `88b8bbc6` |
| `name`: a function's code, noted where a module has none | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `ImportedCode::declaration` | `305ab3f1` |
| `name`: whether a module has the constant; how many functions of it, noted by `count_functions` | `ports/slean-lean/src/compiler_ir/compiler/two_of_a_name.rs` `declares` | `e904fa4a` |
| `name`: one matcher | `ports/slean-lean/src/meta_match/match_/matcher_info.rs` `matcher_info` | `d96bc495` |
| the file's own matcher | `ports/slean-lean/src/meta_match/match_/matcher_info.rs` `extension_add_matcher_info` | `82618be2` |
| `space`: asked by these two alone | `ports/slean-lean/src/env/namespace.rs` `with_state` | `d72ed81b` |
| `space`: and what the file adds | `ports/slean-lean/src/env/namespace.rs` `register_namespace` | `352a1ddb` |
| `ending`, and sorted | `ports/slean-lean/src/elab/app.rs` `reverse_field_lookup` | `e048c368` |
| `ending`, and sorted | `ports/slean-lean/src/elab_decl/pattern_var.rs` `throw_ctor_expected_t` | `a1f1c8a7` |
| `ending`; and `all`, for the order of two or more | `ports/slean-lean/src/doc/elab/doc_string/builtin.rs` `get_qualified` | `13133cd9` |
| `table`: a module's part of one is given | `ports/slean-lean/src/env/environment.rs` `get_module_entries` | `a96e739d` |
| `table`: a module's part of one is given | `ports/slean-lean/src/env/environment.rs` `get_module_ir_entries` | `dc14a418` |
| `table`: a program is given the state of one that has every module's part | `ports/slean-lean/src/env/environment.rs` `given_state` | `d03d5bba` |
| `several`: the names that two modules have | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::seen_modules` | `38fce6e8` |
| `several`: the names that two modules have | `ports/slean-lean/src/compiler_ir/compiler/two_of_a_name.rs` `places` | `c3375d26` |
| `several`: the names that two modules have | `ports/slean-lean/src/compiler/lcnf/names_here.rs` `Here::of` | `000003eb` |
| `several`: the names that two modules have | `ports/slean-lean/src/elab/frontend/snapshot.rs` `with_names_taken` | `8cad7469` |
| `head`: what a module imports, how, and whose it is | `ports/slean-lean/src/compiler/lcnf/names_here.rs` `has` | `5c04fb0e` |
| `head`: what a module imports, how, and whose it is | `ports/slean-lean/src/elab/assert_exists.rs` `environment_import_path` | `fa2ba4d4` |
| `head`: what a module imports, how, and whose it is | `ports/slean-lean/src/env/deprecated_module.rs` `format_deprecated_module_warning` | `6fcba58a` |
| `head`: what a module imports, how, and whose it is | `ports/slean-lean/src/elab/builtin_command.rs` `elab_show_deprecated_modules` | `364e7790` |
| `head`: what a module imports, how, and whose it is | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `whose_modules` | `b1f2312c` |
| `head`: what a module imports, how, and whose it is | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::data_of` | `28b427d4` |
| `head`: what a module imports, how, and whose it is | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::whose_modules` | `dc368467` |
| `head`: what a module imports, how, and whose it is | `ports/slean-kernel-lean/src/headers.rs` `ImportRead::by` | `704b7939` |
| `head`: what a module imports, how, and whose it is | `ports/slean-kernel-lean/src/headers.rs` `ImportRead::is_said_by` | `9f801e78` |
| `all`: goes through everything | `ports/slean-lean/src/elab/linter/env_linter_frontend.rs` `all_decls` | `76fd8365` |
| `all`: goes through everything | `ports/slean-lean/src/elab/linter/env_linter_frontend.rs` `decls_in_package` | `63d982eb` |
| `all`: goes through everything | `ports/slean-lean/src/meta/lazy_discr_tree.rs` `create_imported_discr_tree` | `b02b274c` |
| `all`: goes through everything | `ports/slean-lean/src/server/library_suggestions/basic.rs` `random` | `4a9d9a0c` |
| `all`: goes through everything | `ports/slean-lean/src/server/library_suggestions/me_po.rs` `mepo_core` | `3d09d7a6` |
| `all`: goes through everything | `ports/slean-lean/src/server/server/completion/completion_collectors.rs` `complete_namespaces` | `f37a37f9` |
| `all`: goes through everything | `ports/slean-lean/src/server/server/completion/eligible_header_decls.rs` `get_eligible_header_decls` | `061022c3` |
| `all`: goes through everything | `ports/slean-lean/src/env/environment.rs` `display_stats` | `82dfd776` |
| `all`: goes through everything | `ports/slean-lean/src/env/environment.rs` `const2_mod_idx` | `4ea0420c` |
| the same: called by that one alone | `ports/slean-lean/src/meta/lazy_discr_tree.rs` `create_imported_environment_seq_go` | `bd784815` |
| `all`, where a program goes through what it's given here | `ports/slean-lean/src/env/environment.rs` `all_constants` | `4c6602cf` |
| `all`, where a program goes through what it's given here | `ports/slean-lean/src/env/environment.rs` `to_kernel_env` | `da0c6fcf` |
| a table that isn't among `BY_NAME` and `ITS_OWN`: an entry more is `none` | `ports/slean-lean/src/compiler/lcnf/passes.rs` `installers_applied` | `4666b2be` |
| a table that isn't among `BY_NAME` and `ITS_OWN`: an entry more is `none` | `ports/slean-lean/src/elab/identifier_suggestion.rs` `lookup` | `78c8dffb` |
| a table that isn't among `BY_NAME` and `ITS_OWN`: an entry more is `none` | `ports/slean-lean/src/elab/recommended_spelling.rs` `all_recommended_spellings` | `ae59de59` |
| a table that isn't among `BY_NAME` and `ITS_OWN`: an entry more is `none` | `ports/slean-lean/src/parser/safe/tactic_doc.rs` `name_map_ext_state` | `0a17529b` |
| a table that isn't among `BY_NAME` and `ITS_OWN`: an entry more is `none` | `ports/slean-lean/src/tactic/elab/tactic/doc.rs` `entries_by_module` | `adabd166` |
| the file's own constants | `ports/slean-lean/src/elab/linter/env_linter_frontend.rs` `decls_in_curr_module` | `9f279cf2` |
| the file's own constants | `ports/slean-lean/src/tactic/elab/tactic/simp.rs` `elab_simp_locals` | `0cbe0950` |
| the file's own constants | `ports/slean-lean/src/server/library_suggestions/basic.rs` `current_file` | `bee183dd` |
| the file's own constants | `ports/slean-lean/src/server/library_suggestions/symbol_frequency.rs` `local_symbol_frequency_map` | `1386d32c` |
| the file's own constants | `ports/slean-lean/src/server/library_suggestions_startup.rs` `snq_init_fn_lam_3` | `7c28d97b` |
| the file's own constants | `ports/slean-lean/src/server/server/completion/completion_collectors.rs` `for_eligible_decls_with_cancellation` | `174c623a` |
| the file's own constants | `ports/slean-lean/src/server/server/completion/eligible_header_decls.rs` `allow_completion` | `5879b2dd` |
| the file's own constants | `ports/slean-lean/src/server/snapshot_rpc/proof_state.rs` `replay_added` | `f43c3910` |
| the file's own constants | `ports/slean-lean/src/server/snapshot_rpc/proof_state.rs` `proof_axioms` | `fa92d45e` |
| the file's own constants | `ports/slean-lean/src/env/module_data.rs` `fold_stage2` | `9b06a042` |
| the file's own constants | `ports/slean-kernel-lean/src/environment.rs` `insert` | `1945793c` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/environment.rs` `Imports::imports_identity` | `614029d6` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/environment.rs` `Imports::with_constants` | `c1dcfcb4` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/environment.rs` `Environment::constants` | `223d9f9b` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/records.rs` `import_of` | `fb1aff77` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/records.rs` `is_an_import_s` | `ed74c793` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/records.rs` `is_given_by` | `7fcb3090` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/records.rs` `note` | `9d0ba08e` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/records.rs` `note_import` | `e3bf2b97` |
| which object it is, or whether it has any constant | `ports/slean-kernel-lean/src/records.rs` `of` | `a6545ab7` |
| which object it is, or whether it has any constant | `ports/slean-lean/src/env/environment.rs` `is_kernel_env` | `5195e48e` |
| which object it is, or whether it has any constant | `ports/slean-lean/src/env/module_data.rs` `apart` | `200882ed` |
| which object it is, or whether it has any constant | `ports/slean-lean/src/env/environment.rs` `StatesSince::up_to_now` | `389bdaa6` |
| which object it is, or whether it has any constant | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `idle_key_in` | `c1aa9b8e` |
| which object it is, or whether it has any constant | `ports/slean-lean/src/elab/frontend.rs` `load_snapshot_libraries` | `71ca74b1` |
| which object it is, or whether it has any constant | `ports/slean-lean/src/reuse/left.rs` `fields` | `d85e3f11` |
| hands it on: its callers stand here | `ports/slean-lean/src/env/environment.rs` `constants_up_to` | `cab76db7` |
| hands it on: its callers stand here | `ports/slean-lean/src/env/environment.rs` `imported_entries` | `c81153a4` |
| hands it on: its callers stand here | `ports/slean-lean/src/env/environment.rs` `every_imported_entries` | `dbe94944` |
| hands it on: its callers stand here | `ports/slean-lean/src/env/environment.rs` `with_entries_built` | `094dd0f8` |
| hands it on: its callers stand here | `ports/slean-lean/src/compiler_ir/compiler/ir/compiler_m.rs` `imported_ir_entries` | `95925399` |
| hands it on: its callers stand here | `ports/slean-lean/src/compiler_ir/compiler/init_attr.rs` `ImportedCode::of` | `d1a41d45` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/env/module_data.rs` `assemble_import` | `c6f7832e` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/env/module_data.rs` `cold_const_maps` | `ab33a5df` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/env/module_data.rs` `extended_const_maps` | `fedd1932` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/env/module_data.rs` `finalize_loop` | `6ad3c93a` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/env/module_data.rs` `continued_state` | `da3f6837` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/env/module_data.rs` `imported_state_again` | `02f3858c` |
| the import itself: `several`, and what an extension's function finds is its state's | `ports/slean-lean/src/env/module_data.rs` `set_imported_entries_from` | `68dac537` |
| `all`: the count of heartbeats is given | `engines/slean-rt-core/src/io.rs` `lean_io_get_num_heartbeats` | `3f811c25` |
| `noted`, `all`: the count of heartbeats | `engines/slean-rt/src/containers/asked.rs` `counted` | `285e5fdb` |
| `noted`, `all`: a limit of heartbeats | `engines/slean-rt/src/containers/asked.rs` `met_the_limit` | `a1ecbdf6` |
| `noted`, `name`: in a map that a program was given | `engines/slean-rt/src/containers/asked.rs` `not_in` | `70608109` |
| `noted`, `all`: through such a map | `engines/slean-rt/src/containers/asked.rs` `through` | `a8befac1` |
| nothing, in a process that writes records: each file asks for the codes of its imports itself | `ports/slean-ir-capi/src/lib.rs` `LeanEnv::codes_in` | `43fcde91` |
| the code of a function that the module has: an addition gives it no other | `ports/slean-ir-capi/src/lib.rs` `module_ir_body` | `d1b01f10` |
| `all`: a limit of heartbeats that was met | `ports/slean-kernel-lean/src/nbe_bridge.rs` `heartbeats_spent` | `b68291bc` |
| `all`: a limit of heartbeats that was met | `ports/slean-kernel-lean/src/nbe_bridge.rs` `limit_exception` | `db6b5e6f` |
| `all`: a limit of heartbeats that was met | `ports/slean-lean/src/core/rt/imports.rs` `heartbeats_over` | `c2a7ff45` |
| `all`: the count of heartbeats is given | `ports/slean-lean/src/core/rt/trace.rs` `now` | `414451dc` |
| `all`: the count of heartbeats is given | `ports/slean-lean/src/data/util/heartbeats.rs` `get_init_heartbeats` | `1902db3f` |
| `outside`, where a program asks | `ports/slean-lean/src/data/util/path.rs` `find_all` | `bc8bd7cc` |
| a snapshot, whose run writes that nothing can be said | `ports/slean-lean/src/elab/frontend.rs` `run_frontend_unsafe_12` | `28fd346c` |
| `noted`, `outside`: while its commands run | `ports/slean-lean/src/elab/frontend.rs` `run_frontend_with_c` | `10b69a43` |
| a snapshot, whose run writes that nothing can be said | `ports/slean-lean/src/elab/frontend/snapshot.rs` `packs_of` | `c43d2b44` |
| a snapshot, whose run writes that nothing can be said | `ports/slean-lean/src/elab/frontend/snapshot.rs` `read` | `a91a8592` |
| a snapshot, whose run writes that nothing can be said | `ports/slean-lean/src/elab/frontend/snapshot.rs` `save` | `d05457d9` |
| a module's file, by its path and which one it is; not how large | `ports/slean-lean/src/elab/import.rs` `changed_file` | `98272b52` |
| a module's file, by its path and which one it is; not how large | `ports/slean-lean/src/elab/import.rs` `in_memory_base` | `53353a6e` |
| a module's file, by its path and which one it is; not how large | `ports/slean-lean/src/elab/import.rs` `regions_of` | `5ecb047a` |
| `all`: a proof from the cache | `ports/slean-lean/src/elab/proof_cache.rs` `Probe::hit_or_miss` | `944e00e4` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/env_extension.rs` `simple_get_state` | `87183d3c` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `add_entry` | `9e144714` |
| `table`: which module's part | `ports/slean-lean/src/env/environment.rs` `asked_for_table` | `956e593e` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `env_ext_modify_state_export` | `5e253647` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `get_state_impl_export` | `b22d695e` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `get_state_unsafe_export` | `109919ef` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `modify_state_impl_export` | `660f6b7f` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `persistent_get_state` | `eb50f042` |
| `table`: every module's part, noted by `persistent_get_state` | `ports/slean-lean/src/server/library_suggestions/sine_qua_non.rs` `imported_trigger_maps` | `4c899e43` |
| `table`: every module's part, noted by `persistent_get_state` | `ports/slean-lean/src/server/library_suggestions/symbol_frequency.rs` `imported_maps` | `ed088b9c` |
| `table`: a program is given the state of one, or its function is | `ports/slean-lean/src/env/environment.rs` `persistent_modify_state` | `de8861b7` |
| a module's file, by its path and which one it is; not how large | `ports/slean-lean/src/env/free_regions.rs` `free_regions` | `fa04bca5` |
| `all`: a table of Lean's with a function of a program's | `ports/slean-lean/src/env/module_data.rs` `compute_ext_entries_with` | `be694a70` |
| `all`, where a program's code reads one of these fields itself | `ports/slean-lean/src/env/raw_fields.rs` `all_modules_of_names` | `bda79abd` |
| `all`, where a program's code reads one of these fields itself | `ports/slean-lean/src/env/raw_fields.rs` `all_of_a_module` | `14180536` |
| `all`: the count of heartbeats is given | `ports/slean-lean/src/env/raw_fields.rs` `count_at_first` | `e851e9a8` |
| `all`, where a program's code reads one of these fields itself | `ports/slean-lean/src/env/raw_fields.rs` `files_of_modules` | `c8c7fec5` |
| a program is given the map of all constants | `ports/slean-lean/src/env/raw_fields.rs` `given_constants` | `436abd45` |
| `all`, where a program's code reads one of these fields itself | `ports/slean-lean/src/env/raw_fields.rs` `given_map` | `5ff215d9` |
| `all`: the states of an environment's extensions, read by a program's code | `ports/slean-lean/src/env/raw_fields.rs` `make_states` | `a316360c` |
| `all`: the states of an environment's extensions, read by a program's code | `ports/slean-lean/src/env/raw_fields.rs` `make_states_of_a_task` | `edbba135` |
| who hears of what the runtime gives, and that code reads | `ports/slean-lean/src/env/raw_fields.rs` `watch_asked` | `a1c87f71` |
| an import that another run made: what that one had asked | `ports/slean-lean/src/env/session_base.rs` `offer` | `31f91a02` |
| an import that another run made: what that one had asked | `ports/slean-lean/src/env/session_base.rs` `prefix` | `3caa9d63` |
| an import that another run made: what that one had asked | `ports/slean-lean/src/env/session_base.rs` `refresh_extended` | `6fd318e0` |
| an import that another run made: what that one had asked | `ports/slean-lean/src/env/session_base.rs` `take_base` | `4adb9a63` |
| `all`: a limit of heartbeats that was met | `ports/slean-lean/src/meta/arena.rs` `MetaCtx::heartbeats_past` | `395ab246` |
-/

namespace AddedNames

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

/-- What an entry of a table is for the name that it's about; or that a table doesn't answer by name: it's read by asking for one module's part alone, or
nothing is known of how it's read. -/
inductive Kind
  | entry | place | space | own | other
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
structure Known (Name Entry Word : Type) where
  /-- The lists of tables. -/
  kind : Name → Kind
  /-- The declaration that an entry of a table is about. -/
  about : Name → Entry → Option Name
  /-- What a name ends in, if that's a word. -/
  last : Name → Option Word
  /-- By what a record has a name, and by what a word. Two can share one. -/
  hash : Name → Nat
  hashW : Word → Nat

variable (K : Known Name Entry Word)

/-- What the rows `rows` say of `n`, all of it. -/
def of {V : Type} (n : Name) : List (Name × V) → List V
  | [] => []
  | (m, v) :: rows => if m = n then v :: of n rows else of n rows

/-- The entries of the table `t`. -/
def entriesOf (t : Name) (tables : List (Name × List Entry)) : List Entry := (of t tables).flatten

/-- All that a file says of the name `n`. -/
def Part.says (p : Part Name Const Entry) (n : Name) : List Const × List Unit × (Name → List Entry) :=
  (of n p.consts, of n p.functions, fun t => if K.kind t = .entry then (entriesOf t p.tables).filter (K.about t · = some n) else [])

/-- Where a file says that `n` stands. -/
def Part.place (p : Part Name Const Entry) (n : Name) (t : Name) : List Entry :=
  if K.kind t = .place then (entriesOf t p.tables).filter (K.about t · = some n) else []

/-- Whether a file has the namespace `n`. -/
def Part.opens (p : Part Name Const Entry) (n : Name) : Prop := ∃ t, K.kind t = .space ∧ ∃ e ∈ entriesOf t p.tables, K.about t e = some n

/-- The names that a file says something of. -/
def Part.names (p : Part Name Const Entry) : List Name :=
  p.consts.map (·.1) ++ p.functions.map (·.1) ++ p.tables.flatMap fun (t, es) => if K.kind t = .entry then es.filterMap (K.about t) else []

def File.names (f : File Name Const Entry Head) : List Name := f.parts.flatMap (·.names K)

/-! ## What a run asks -/

/-- A question. -/
inductive Ask (Name Word Outer : Type)
  /-- Anything about a name: whether a module has it, and which, its constant, its function, what a table has for it. -/
  | name (n : Name)
  /-- The names that end in a word (a message that says which types have such a field), and anything about them, but not in which order they come. -/
  | ending (s : Word)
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
  | ending (says : Name → Name → List (List Const × List Unit × (Name → List Entry)))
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

/-- Whether the entries `es` of the table `t` have two for one name. -/
def Twice (t : Name) (es : List Entry) : Prop := ∃ n, 2 ≤ (es.filter (K.about t · = some n)).length

/-- The world that the modules `fs` make, with what's outside. -/
def world (fs : Name → File Name Const Entry Head) (o : Outer → Value) : Ask Name Word Outer → Answer Name Const Entry Head Outer Value
  | .name n => .name (says K fs n)
  | .ending s => .ending fun n i => if (K.last n).map K.hashW = some (K.hashW s) then says K fs n i else []
  | .space among n => .space (∃ i, among i = true ∧ ∃ p ∈ (fs i).parts, p.opens K n)
  | .place n => .place fun i => (fs i).parts.map (·.place K n)
  | .table t i => .table ((fs i).parts.map fun p => entriesOf t p.tables)
  | .twice t i => .twice ((fs i).parts.map fun p => Twice K t (entriesOf t p.tables))
  | .head i => .head (fs i).head
  | .several => .several fun n i a => a = says K fs n i ∧ ∃ i j, i ≠ j ∧ n ∈ (fs i).names K ∧ n ∈ (fs j).names K
  | .outside k => .outside (o k)
  | .all => .all fs o

/-! ## What it writes down -/

/-- A run's record. -/
structure Record (Outer Value : Type) where
  names : List Nat
  spaces : List Nat
  places : List Nat
  ends : List Nat
  /-- A table and a module; or a table, of each module. -/
  tables : List (Nat × Option Nat)
  outside : List (Outer × Value)
  whole : Bool

/-- Whether the record says that the module `i`'s part of the table `t` was given. -/
def Record.given (r : Record Outer Value) (t i : Name) : Bool := (K.hash t, some (K.hash i)) ∈ r.tables || (K.hash t, none) ∈ r.tables

/-- What a record has to have of a question that was answered so. That something was found isn't written down, nor that a run asked for what no
addition changes. -/
def Record.noted (r : Record Outer Value) : Ask Name Word Outer → Answer Name Const Entry Head Outer Value → Prop
  | .name n, .name a => (∀ i, ∀ v ∈ a i, v = ([], [], fun _ => [])) → K.hash n ∈ r.names
  | .ending s, _ => K.hashW s ∈ r.ends
  | .space _ n, .space there => ¬there → K.hash n ∈ r.spaces
  | .place n, _ => K.hash n ∈ r.places
  | .table t i, _ => K.kind t ≠ .other → r.given K t i = true
  | .twice t i, _ => K.kind t ≠ .other → K.kind t ≠ .entry → r.given K t i = true
  | .outside k, .outside x => (k, x) ∈ r.outside
  | .all, _ => r.whole = true
  | _, _ => True

/-! ## How a module's files differ from what they were -/

/-- What a module says more than before. -/
structure New (Name : Type) where
  /-- The names of which it says something now, and said nothing. -/
  names : List Name := []
  /-- The namespaces that it didn't have. -/
  spaces : List Name := []
  /-- The declarations that stand elsewhere. -/
  moved : List Name := []
  /-- The tables that have an entry more, or another one. -/
  tables : List Name := []
  deriving DecidableEq

def New.and (x y : New Name) : New Name := ⟨x.names ++ y.names, x.spaces ++ y.spaces, x.moved ++ y.moved, x.tables ++ y.tables⟩

/-- The names of `new`'s rows for which `left` has none, where each of `left`'s is there, the `same` as before; `none` otherwise, or where a name has two rows.
`seen`: those that were gone through. -/
def more {V : Type} (same : V → V → Bool) : (left new : List (Name × V)) → (seen : List Name) → Option (List Name)
  | left, [], _ => if left.isEmpty then some [] else none
  | left, (n, v) :: new, seen =>
    if n ∈ seen then none
    else match of n left with
      | [] => (more same left new (n :: seen)).map (n :: ·)
      | u :: _ => if same u v then more same (left.filter (·.1 ≠ n)) new (n :: seen) else none

/-- `more` from the start: no name has two rows in `old`. -/
def moreThan {V : Type} (same : V → V → Bool) (old new : List (Name × V)) : Option (List Name) :=
  if (old.map (·.1)).Nodup then more same old new [] else none

/-- A table's entries, each with the name that it's about; `none` where one is about none. -/
def rows (t : Name) : List Entry → Option (List (Name × Entry))
  | [] => some []
  | e :: es => match K.about t e, rows t es with
    | some n, some rs => some ((n, e) :: rs)
    | _, _ => none

/-- The table `t`, whose entries were `a` and are `z`, others. `before`: the names that the module said something of. -/
def compareTable (before : List Name) (t : Name) (a z : List Entry) : Option (New Name) :=
  match K.kind t with
  | .own => some { tables := [t] }
  | .other => none
  | .space => match rows K t a, rows K t z with
    | some a, some z => (moreThan (fun u v => u = v) a z).map fun xs => { spaces := xs, tables := [t] }
    | _, _ => none
  | .entry => match rows K t a, rows K t z with
    | some a, some z => (moreThan (fun u v => u = v) a z).bind fun xs =>
      if xs.any (· ∈ before) then none else some { names := xs, tables := [t] }
    | _, _ => none
  | .place => match rows K t a, rows K t z with
    | some a, some z => (moreThan (fun _ _ => true) a z).bind fun xs =>
      if xs.any (· ∈ before) then none
      else some { names := xs, moved := (z.filter fun r => (of r.1 a).any (· ≠ r.2)).map (·.1), tables := [t] }
    | _, _ => none

/-- The tables `z` of a file, beside those that it had. -/
def compareTables (before : List Name) (a : List (Name × List Entry)) : List (Name × List Entry) → Option (New Name)
  | [] => some {}
  | (t, es) :: z =>
    match if of t a = [es] then some {} else compareTable K before t (entriesOf t a) es, compareTables before a z with
    | some x, some y => some (x.and y)
    | _, _ => none

def comparePart (before : List Name) (old new : Part Name Const Entry) : Option (New Name) :=
  match moreThan (fun u v => u = v) old.consts new.consts, moreThan (fun _ _ => true) old.functions new.functions,
    moreThan (fun _ _ => true) old.tables new.tables, compareTables K before old.tables new.tables with
  | some cs, some fs, some _, some x => if (cs ++ fs).any (· ∈ before) then none else some (New.and { names := cs ++ fs } x)
  | _, _, _, _ => none

def compareParts (before : List Name) : (old new : List (Part Name Const Entry)) → Option (New Name)
  | [], [] => some {}
  | p :: ps, q :: qs => match comparePart K before p q, compareParts before ps qs with
    | some x, some y => some (x.and y)
    | _, _ => none
  | _, _ => none

/-- How `new` differs from `old`: `none` where it isn't only by additions. -/
def compare (old new : File Name Const Entry Head) : Option (New Name) :=
  if old = new then some {}
  else if old.head = new.head then compareParts K (old.names K) old.parts new.parts
  else none

/-! ## Whether a module runs again -/

/-- Whether the record has something of what's new in the module `i`. -/
def askedIn (r : Record Outer Value) (x : New Name) (i : Name) : Bool :=
  r.whole || x.names.any (K.hash · ∈ r.names) || x.spaces.any (K.hash · ∈ r.spaces) || x.moved.any (K.hash · ∈ r.places) ||
    x.names.any (K.hash · ∈ r.places) || x.names.any (fun n => (K.last n).any (K.hashW · ∈ r.ends)) || x.tables.any (r.given K · i)

/-- `below`: the modules that it loads, each with how it differs from what it was at the last run. -/
def again (r : Record Outer Value) (below : List (Name × Option (New Name))) (elsewhere : Name → Name → Bool) : Bool :=
  below.any fun (i, x) => match x with
    | none => true
    | some x => askedIn K r x i || x.names.any (elsewhere · i)

/-- The modules among `loads` that are others than before, each with how it differs. -/
def below (fs fs' : Name → File Name Const Entry Head) (loads : List Name) : List (Name × Option (New Name)) :=
  (loads.filter fun i => fs i ≠ fs' i).map fun i => (i, compare K (fs i) (fs' i))

/-- Whether another module than `i` says something of the name `n`, or said it. -/
def elsewhere (fs fs' : Name → File Name Const Entry Head) (loads : List Name) (n i : Name) : Bool :=
  loads.any (fun j => j ≠ i && K.hash n ∈ ((fs j).names K).map K.hash) ||
    (below K fs fs' loads).any fun (j, x) => j ≠ i && x.any fun x => K.hash n ∈ x.names.map K.hash

/-! ## What the comparison says is so -/

section
variable {V : Type}

theorem mem_of {n : Name} {v : V} : ∀ {rows : List (Name × V)}, v ∈ of n rows ↔ (n, v) ∈ rows
  | [] => by simp [of]
  | (m, u) :: rows => by
    by_cases h : m = n
    · subst h; simp [of, mem_of (rows := rows)]
    · simp [of, h, Ne.symm h, mem_of (rows := rows)]

theorem of_filter {n m : Name} (h : n ≠ m) : ∀ rows : List (Name × V), of n (rows.filter (·.1 ≠ m)) = of n rows
  | [] => rfl
  | (k, v) :: rows => by
    have ih := of_filter h rows
    by_cases hk : k = m
    · subst hk; simp only [ne_eq, decide_not] at ih; simp [of, ih, Ne.symm h]
    · simp only [ne_eq, decide_not] at ih; simp [of, hk, ih]

theorem more_spec {same : V → V → Bool} : ∀ {new left : List (Name × V)} {seen xs : List Name}, more same left new seen = some xs → ∀ n,
    (n ∈ seen → of n new = []) ∧ (n ∈ xs → n ∉ seen ∧ of n left = [] ∧ ∃ v, of n new = [v]) ∧
    (n ∉ xs → n ∉ seen → (of n left = [] ∧ of n new = []) ∨ ∃ u us v, of n left = u :: us ∧ of n new = [v] ∧ same u v = true)
  | [], left, seen, xs, h, n => by
    simp only [more] at h
    split at h
    · rename_i e; cases h; simp [List.isEmpty_iff.1 e, of]
    · cases h
  | (m, v) :: new, left, seen, xs, h, n => by
    simp only [more] at h
    split at h
    · cases h
    · rename_i fresh
      split at h
      · rename_i none_left
        rw [Option.map_eq_some_iff] at h
        obtain ⟨ys, hys, rfl⟩ := h
        obtain ⟨a, b, c⟩ := more_spec hys n
        by_cases hm : m = n
        · subst hm
          have here := a (List.mem_cons_self ..)
          refine ⟨fun hs => absurd hs fresh, fun _ => ⟨fresh, none_left, v, by simp [of, here]⟩, fun hx => absurd (List.mem_cons_self ..) hx⟩
        · have ne := Ne.symm hm
          simp only [List.mem_cons, ne, false_or, of, hm, ite_false] at a b c ⊢
          exact ⟨a, b, c⟩
      · rename_i u us some_left
        split at h
        · rename_i is
          obtain ⟨a, b, c⟩ := more_spec h n
          by_cases hm : m = n
          · subst hm
            have here := a (List.mem_cons_self ..)
            refine ⟨fun hs => absurd hs fresh, fun hx => absurd (List.mem_cons_self ..) (b hx).1, fun _ _ => .inr ⟨u, us, v, some_left, by simp [of, here], is⟩⟩
          · have ne := Ne.symm hm
            rw [of_filter ne] at b c
            simp only [List.mem_cons, ne, false_or, of, hm, ite_false] at a b c ⊢
            exact ⟨a, b, c⟩
        · cases h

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

theorem moreThan_spec {same : V → V → Bool} {old new : List (Name × V)} {xs : List Name} (h : moreThan same old new = some xs) (n : Name) :
    (n ∈ xs → of n old = [] ∧ ∃ v, of n new = [v]) ∧
    (n ∉ xs → (of n old = [] ∧ of n new = []) ∨ ∃ u v, of n old = [u] ∧ of n new = [v] ∧ same u v = true) := by
  simp only [moreThan] at h
  split at h
  · rename_i nd
    obtain ⟨_, b, c⟩ := more_spec h n
    refine ⟨fun hx => (b hx).2, fun hx => ?_⟩
    rcases c hx List.not_mem_nil with h | ⟨u, us, v, hu, hv, is⟩
    · exact .inl h
    · obtain rfl := of_nodup nd hu; exact .inr ⟨u, v, hu, hv, is⟩
  · cases h

theorem moreThan_same [DecidableEq V] {old new : List (Name × V)} {xs : List Name} (h : moreThan (fun u v => decide (u = v)) old new = some xs)
    {n : Name} (hn : n ∉ xs) : of n old = of n new := by
  rcases (moreThan_spec h n).2 hn with ⟨a, b⟩ | ⟨u, v, a, b, is⟩
  · rw [a, b]
  · rw [a, b, of_decide_eq_true is]
end

omit [DecidableEq Name] [DecidableEq Entry] in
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

/-! ### One table -/

/-- What one table says of names, places and namespaces, before and after, as `x` tells it. -/
structure TableSays (before : List Name) (t : Name) (a z : List Entry) (x : New Name) : Prop where
  fresh : ∀ n ∈ x.names, n ∉ before
  says : K.kind t = .entry → ∀ n ∉ x.names, a.filter (K.about t · = some n) = z.filter (K.about t · = some n)
  place : K.kind t = .place → ∀ n ∉ x.names, n ∉ x.moved → a.filter (K.about t · = some n) = z.filter (K.about t · = some n)
  opens : K.kind t = .space → ∀ n, ((∃ e ∈ a, K.about t e = some n) → ∃ e ∈ z, K.about t e = some n) ∧
    ((∃ e ∈ z, K.about t e = some n) → n ∈ x.spaces ∨ ∃ e ∈ a, K.about t e = some n)
  /-- Its new names are ones that it has an entry for. -/
  has : ∀ n ∈ x.names, (K.kind t = .entry → ∃ e ∈ z, K.about t e = some n)
  once : K.kind t = .entry → ¬Twice K t a ∧ ¬Twice K t z
  other : K.kind t = .other → a = z
  told : a ≠ z → t ∈ x.tables

omit [DecidableEq Entry] in
theorem mem_filter_about {t n : Name} {es : List Entry} : (es.filter (K.about t · = some n) = []) ↔ ¬∃ e ∈ es, K.about t e = some n := by
  simp [List.filter_eq_nil_iff]

theorem compareTable_spec {before : List Name} {t : Name} {a z : List Entry} {x : New Name} (h : compareTable K before t a z = some x) :
    TableSays K before t a z x := by
  unfold compareTable at h
  split at h
  · rename_i k; cases h
    exact ⟨by simp, by simp [k], by simp [k], by simp [k], by simp, by simp [k], by simp [k], by simp⟩
  · cases h
  · rename_i k
    split at h
    · rename_i ra rz ha hz
      rw [Option.map_eq_some_iff] at h
      obtain ⟨xs, hx, rfl⟩ := h
      refine ⟨by simp, by simp [k], by simp [k], fun _ n => ?_, by simp, by simp [k], by simp [k], by simp⟩
      have oa := rows_of ha n
      have oz := rows_of hz n
      have spec := moreThan_spec hx n
      by_cases hn : n ∈ xs
      · have := (spec.1 hn).1
        rw [oa, mem_filter_about] at this
        exact ⟨fun h => absurd h this, fun _ => .inl hn⟩
      · have := moreThan_same hx hn
        rw [oa, oz] at this
        have iff : (∃ e ∈ a, K.about t e = some n) ↔ ∃ e ∈ z, K.about t e = some n := by
          rw [← Decidable.not_iff_not, ← mem_filter_about, ← mem_filter_about, this]
        exact ⟨iff.1, fun h => .inr (iff.2 h)⟩
    · cases h
  · rename_i k
    split at h
    · rename_i ra rz ha hz
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨xs, hx, h⟩ := h
      split at h
      · cases h
      · rename_i none_before
        cases h
        refine ⟨by simpa using none_before, fun _ n hn => ?_, by simp [k], by simp [k], fun n hn _ => ?_, fun _ => ?_, by simp [k], by simp⟩
        · have := moreThan_same hx hn; rwa [rows_of ha n, rows_of hz n] at this
        · obtain ⟨_, v, hv⟩ := (moreThan_spec hx n).1 hn
          rw [rows_of hz n] at hv
          have : v ∈ z.filter (K.about t · = some n) := by rw [hv]; exact List.mem_cons_self ..
          have := List.mem_filter.1 this
          exact ⟨v, this.1, by simpa using this.2⟩
        · simp only [Twice, ← rows_of ha, ← rows_of hz, not_exists, Nat.not_le]
          refine ⟨fun n => ?_, fun n => ?_⟩ <;> by_cases hn : n ∈ xs
          · rw [((moreThan_spec hx n).1 hn).1]; simp
          · rcases (moreThan_spec hx n).2 hn with ⟨p, _⟩ | ⟨u, _, p, _⟩ <;> rw [p] <;> simp
          · obtain ⟨_, v, p⟩ := (moreThan_spec hx n).1 hn; rw [p]; simp
          · rcases (moreThan_spec hx n).2 hn with ⟨_, p⟩ | ⟨_, v, _, p, _⟩ <;> rw [p] <;> simp
    · cases h
  · rename_i k
    split at h
    · rename_i ra rz ha hz
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨xs, hx, h⟩ := h
      split at h
      · cases h
      · rename_i none_before
        cases h
        refine ⟨by simpa using none_before, by simp [k], fun _ n hn hm => ?_, by simp [k], by simp [k], by simp [k], by simp [k], by simp⟩
        rw [← rows_of ha n, ← rows_of hz n]
        rcases (moreThan_spec hx n).2 hn with ⟨p, q⟩ | ⟨u, v, p, q, _⟩
        · rw [p, q]
        · have : (n, v) ∈ rz := mem_of.1 (by rw [q]; exact List.mem_cons_self ..)
          have same : u = v := Decidable.byContradiction fun ne => hm <| by
            refine List.mem_map.2 ⟨(n, v), List.mem_filter.2 ⟨this, ?_⟩, rfl⟩
            simp only [p, List.any_cons, List.any_nil, Bool.or_false]; simpa using ne
          rw [p, q, same]
    · cases h

/-! ### The tables of a file -/

/-- What the tables of a file say, before (`a`) and after (`z`), as `x` tells it. -/
structure TablesSay (before : List Name) (a z : Name → List Entry) (x : New Name) : Prop where
  fresh : ∀ n ∈ x.names, n ∉ before
  says : ∀ t, K.kind t = .entry → ∀ n ∉ x.names, (a t).filter (K.about t · = some n) = (z t).filter (K.about t · = some n)
  place : ∀ t, K.kind t = .place → ∀ n ∉ x.names, n ∉ x.moved → (a t).filter (K.about t · = some n) = (z t).filter (K.about t · = some n)
  opens : ∀ t, K.kind t = .space → ∀ n, ((∃ e ∈ a t, K.about t e = some n) → ∃ e ∈ z t, K.about t e = some n) ∧
    ((∃ e ∈ z t, K.about t e = some n) → n ∈ x.spaces ∨ ∃ e ∈ a t, K.about t e = some n)
  once : ∀ t, K.kind t = .entry → a t = z t ∨ ¬Twice K t (a t) ∧ ¬Twice K t (z t)
  other : ∀ t, K.kind t = .other → a t = z t
  told : ∀ t, a t ≠ z t → t ∈ x.tables

omit [DecidableEq Name] in
theorem mem_and {x y : New Name} {n : Name} : (n ∈ (x.and y).names ↔ n ∈ x.names ∨ n ∈ y.names) ∧
    (n ∈ (x.and y).spaces ↔ n ∈ x.spaces ∨ n ∈ y.spaces) ∧ (n ∈ (x.and y).moved ↔ n ∈ x.moved ∨ n ∈ y.moved) ∧
    (n ∈ (x.and y).tables ↔ n ∈ x.tables ∨ n ∈ y.tables) := by simp [New.and]

omit [DecidableEq Entry] in
/-- With more told, it's still so. -/
theorem TablesSay.and {before : List Name} {a z : Name → List Entry} {x y : New Name} (h : TablesSay K before a z x) (hy : ∀ n ∈ y.names, n ∉ before) :
    TablesSay K before a z (x.and y) where
  fresh n hn := (mem_and.1.1 hn).elim (h.fresh n) (hy n)
  says t k n hn := h.says t k n fun h' => hn (mem_and.1.2 (.inl h'))
  place t k n hn hm := h.place t k n (fun h' => hn (mem_and.1.2 (.inl h'))) fun h' => hm (mem_and.2.2.1.2 (.inl h'))
  opens t k n := ⟨(h.opens t k n).1, fun h' => ((h.opens t k n).2 h').imp_left fun h' => mem_and.2.1.2 (.inl h')⟩
  once := h.once
  other := h.other
  told t ne := mem_and.2.2.2.2 (.inl (h.told t ne))

omit [DecidableEq Name] in
theorem New.and_comm_mem {x y : New Name} {n : Name} : (n ∈ (x.and y).names ↔ n ∈ (y.and x).names) ∧ (n ∈ (x.and y).spaces ↔ n ∈ (y.and x).spaces) ∧
    (n ∈ (x.and y).moved ↔ n ∈ (y.and x).moved) ∧ (n ∈ (x.and y).tables ↔ n ∈ (y.and x).tables) := by simp [New.and, or_comm]

/-- `compareTables` of the tables `z`, each of which stands there once: those of them that aren't there leave the old ones as they were. -/
theorem compareTables_spec {before : List Name} {a : List (Name × List Entry)} : ∀ {z : List (Name × List Entry)} {x : New Name},
    compareTables K before a z = some x → (z.map (·.1)).Nodup → TablesSay K before (fun t => if t ∈ z.map (·.1) then entriesOf t a else []) (entriesOf · z) x
  | [], x, h, _ => by
    simp only [compareTables, Option.some.injEq] at h; subst h
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [entriesOf, of]
  | (t, es) :: z, x, h, nd => by
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [compareTables] at h
    split at h
    · rename_i y w hy hw
      cases h
      have rest := compareTables_spec hw nd.2
      have absent : of t z = [] := by
        cases e : of t z with
        | nil => rfl
        | cons v vs => exact absurd (List.mem_map.2 ⟨(t, v), mem_of.1 (by rw [e]; exact List.mem_cons_self ..), rfl⟩) nd.1
      -- what the head says of the table `t`, and the rest of the others
      have here : TableSays K before t (entriesOf t a) es y ∨ (entriesOf t a = es ∧ y = {}) := by
        split at hy
        · rename_i is; cases hy; exact .inr ⟨by simp [entriesOf, is], rfl⟩
        · exact .inl (compareTable_spec K hy)
      have at_t : entriesOf t ((t, es) :: z) = es := by simp [entriesOf, of, absent]
      have at_other : ∀ u, u ≠ t → entriesOf u ((t, es) :: z) = entriesOf u z := fun u hu => by simp [entriesOf, of, Ne.symm hu]
      have in_other : ∀ u, u ≠ t → (u ∈ ((t, es) :: z).map (·.1) ↔ u ∈ z.map (·.1)) := fun u hu => by simp [hu]
      have fresh_y : ∀ n ∈ y.names, n ∉ before := here.elim (·.fresh) fun h => by simp [h.2]
      refine ⟨fun n hn => (mem_and.1.1 hn).elim (fresh_y n) (rest.fresh n), fun u k n hn => ?_, fun u k n hn hm => ?_, fun u k n => ?_, fun u k => ?_, fun u k => ?_, fun u ne => ?_⟩
        <;> by_cases hu : u = t
      · subst hu; simp only [List.map_cons, List.mem_cons, true_or, ite_true, at_t]
        exact here.elim (fun h => h.says k n fun h' => hn (mem_and.1.2 (.inl h'))) fun h => by rw [h.1]
      · simp only [at_other u hu, in_other u hu]; exact rest.says u k n fun h' => hn (mem_and.1.2 (.inr h'))
      · subst hu; simp only [List.map_cons, List.mem_cons, true_or, ite_true, at_t]
        exact here.elim (fun h => h.place k n (fun h' => hn (mem_and.1.2 (.inl h'))) fun h' => hm (mem_and.2.2.1.2 (.inl h'))) fun h => by rw [h.1]
      · simp only [at_other u hu, in_other u hu]
        exact rest.place u k n (fun h' => hn (mem_and.1.2 (.inr h'))) fun h' => hm (mem_and.2.2.1.2 (.inr h'))
      · subst hu; simp only [List.map_cons, List.mem_cons, true_or, ite_true, at_t]
        exact here.elim (fun h => ⟨(h.opens k n).1, fun h' => ((h.opens k n).2 h').imp_left fun h' => mem_and.2.1.2 (.inl h')⟩)
          fun h => by rw [h.1]; exact ⟨id, .inr⟩
      · simp only [at_other u hu, in_other u hu]
        exact ⟨(rest.opens u k n).1, fun h' => ((rest.opens u k n).2 h').imp_left fun h' => mem_and.2.1.2 (.inr h')⟩
      · subst hu; simp only [List.map_cons, List.mem_cons, true_or, ite_true, at_t]
        exact here.elim (fun h => .inr (h.once k)) fun h => .inl h.1
      · simp only [at_other u hu, in_other u hu]; exact rest.once u k
      · subst hu; simp only [List.map_cons, List.mem_cons, true_or, ite_true, at_t]
        exact here.elim (fun h => h.other k) (·.1)
      · simp only [at_other u hu, in_other u hu]; exact rest.other u k
      · subst hu; simp only [List.map_cons, List.mem_cons, true_or, ite_true, at_t] at ne
        exact mem_and.2.2.2.2 (.inl (here.elim (·.told ne) fun h => absurd h.1 ne))
      · simp only [at_other u hu, in_other u hu] at ne; exact mem_and.2.2.2.2 (.inr (rest.told u ne))
    · cases h

/-! ### A file -/

/-- What one of a module's files says, before (`p`) and after (`q`), as `x` tells it. -/
structure PartSays (before : List Name) (p q : Part Name Const Entry) (x : New Name) : Prop where
  fresh : ∀ n ∈ x.names, n ∉ before
  says : ∀ n ∉ x.names, p.says K n = q.says K n
  place : ∀ n ∉ x.names, n ∉ x.moved → p.place K n = q.place K n
  opens : ∀ n, (p.opens K n → q.opens K n) ∧ (q.opens K n → n ∈ x.spaces ∨ p.opens K n)
  once : ∀ t, K.kind t = .entry → entriesOf t p.tables = entriesOf t q.tables ∨ ¬Twice K t (entriesOf t p.tables) ∧ ¬Twice K t (entriesOf t q.tables)
  other : ∀ t, K.kind t = .other → entriesOf t p.tables = entriesOf t q.tables
  told : ∀ t, entriesOf t p.tables ≠ entriesOf t q.tables → t ∈ x.tables

omit [DecidableEq Entry] in
/-- Every table of the old file is one of the new one's: so where the new one has none, the old one had none. -/
theorem absent_of_more {p q : List (Name × List Entry)} {xs : List Name} (h : moreThan (fun _ _ => true) p q = some xs) :
    (fun t => if t ∈ q.map (·.1) then entriesOf t p else []) = fun t => entriesOf t p := by
  funext t
  split
  · rfl
  · rename_i ht
    have none_new : of t q = [] := by
      cases e : of t q with
      | nil => rfl
      | cons v vs => exact absurd (List.mem_map.2 ⟨(t, v), mem_of.1 (by rw [e]; exact List.mem_cons_self ..), rfl⟩) ht
    by_cases hx : t ∈ xs
    · obtain ⟨_, v, hv⟩ := (moreThan_spec h t).1 hx; rw [none_new] at hv; cases hv
    · rcases (moreThan_spec h t).2 hx with ⟨a, _⟩ | ⟨_, v, _, hv, _⟩
      · simp [entriesOf, a]
      · rw [none_new] at hv; cases hv

omit [DecidableEq Entry] in
theorem nodup_of_more {V : Type} {same : V → V → Bool} : ∀ {new left : List (Name × V)} {seen xs : List Name}, more same left new seen = some xs →
    (new.map (·.1)).Nodup ∧ ∀ n ∈ new.map (·.1), n ∉ seen
  | [], _, _, _, _ => by simp
  | (n, v) :: new, left, seen, xs, h => by
    simp only [more] at h
    split at h
    · cases h
    · rename_i fresh
      have go : ∀ {left' : List (Name × V)} {ys}, more same left' new (n :: seen) = some ys →
          (((n, v) :: new).map (·.1)).Nodup ∧ ∀ m ∈ ((n, v) :: new).map (·.1), m ∉ seen := fun h => by
        obtain ⟨nd, un⟩ := nodup_of_more h
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
        exact ⟨⟨fun hm => un n hm (List.mem_cons_self ..), nd⟩, fresh, fun m hm h' => un m hm (List.mem_cons_of_mem _ h')⟩
      split at h
      · rw [Option.map_eq_some_iff] at h; obtain ⟨ys, hys, _⟩ := h; exact go hys
      · split at h
        · exact go h
        · cases h

theorem comparePart_spec {before : List Name} {p q : Part Name Const Entry} {x : New Name} (h : comparePart K before p q = some x) :
    PartSays K before p q x := by
  unfold comparePart at h
  split at h
  · rename_i cs fs ts y hc hf ht hy
    split at h
    · cases h
    · rename_i none_before
      cases h
      have nd : (q.tables.map (·.1)).Nodup := by
        have := ht; simp only [moreThan] at this; split at this
        · exact (nodup_of_more this).1
        · cases this
      have T := compareTables_spec K hy nd
      rw [absent_of_more ht] at T
      have T : TablesSay K before (entriesOf · p.tables) (entriesOf · q.tables) y := T
      refine ⟨fun n hn => (mem_and.1.1 hn).elim (fun h hb => none_before (List.any_eq_true.2 ⟨n, h, by simpa using hb⟩)) (T.fresh n),
        fun n hn => ?_, fun n hn hm => ?_, fun n => ⟨?_, ?_⟩, T.once, T.other, fun t ne => mem_and.2.2.2.2 (.inr (T.told t ne))⟩
      · have hn' : n ∉ cs ∧ n ∉ fs ∧ n ∉ y.names := by simpa [New.and, not_or, and_assoc] using hn
        have is_same : (fun _ _ : Unit => true) = fun u v => decide (u = v) := by funext u v; simp
        rw [is_same] at hf
        have hfun : of n p.functions = of n q.functions := moreThan_same hf hn'.2.1
        simp only [Part.says, moreThan_same hc hn'.1, hfun, Prod.mk.injEq, true_and]
        funext t
        split
        · rename_i k; exact T.says t k n hn'.2.2
        · rfl
      · have hn' : n ∉ y.names ∧ n ∉ y.moved := ⟨fun h => hn (mem_and.1.2 (.inr h)), fun h => hm (mem_and.2.2.1.2 (.inr h))⟩
        funext t
        simp only [Part.place]
        split
        · rename_i k; exact T.place t k n hn'.1 hn'.2
        · rfl
      · rintro ⟨t, k, h⟩; exact ⟨t, k, (T.opens t k n).1 h⟩
      · rintro ⟨t, k, h⟩
        rcases (T.opens t k n).2 h with h | h
        · exact .inl (mem_and.2.1.2 (.inr h))
        · exact .inr ⟨t, k, h⟩
  · cases h

/-- What a module's files say, before (`ps`) and after (`qs`), one by one. -/
inductive PartsSay (before : List Name) (x : New Name) : List (Part Name Const Entry) → List (Part Name Const Entry) → Prop
  | nil : PartsSay before x [] []
  | cons {p q ps qs} (here : PartSays K before p q x) (rest : PartsSay before x ps qs) : PartsSay before x (p :: ps) (q :: qs)

variable {K} in
omit [DecidableEq Const] [DecidableEq Entry] in
theorem PartSays.and {before : List Name} {p q : Part Name Const Entry} {x z : New Name} (h : PartSays K before p q x) (hz : ∀ n ∈ z.names, n ∉ before)
    (sub : ∀ n, (n ∈ x.names → n ∈ z.names) ∧ (n ∈ x.spaces → n ∈ z.spaces) ∧ (n ∈ x.moved → n ∈ z.moved) ∧ (n ∈ x.tables → n ∈ z.tables)) :
    PartSays K before p q z where
  fresh := hz
  says n hn := h.says n fun h' => hn ((sub n).1 h')
  place n hn hm := h.place n (fun h' => hn ((sub n).1 h')) fun h' => hm ((sub n).2.2.1 h')
  opens n := ⟨(h.opens n).1, fun h' => ((h.opens n).2 h').imp_left (sub n).2.1⟩
  once := h.once
  other := h.other
  told t ne := (sub t).2.2.2 (h.told t ne)

variable {K} in
omit [DecidableEq Const] [DecidableEq Entry] in
theorem PartsSay.and {before : List Name} {x z : New Name} (hz : ∀ n ∈ z.names, n ∉ before)
    (sub : ∀ n, (n ∈ x.names → n ∈ z.names) ∧ (n ∈ x.spaces → n ∈ z.spaces) ∧ (n ∈ x.moved → n ∈ z.moved) ∧ (n ∈ x.tables → n ∈ z.tables))
    {ps qs : List (Part Name Const Entry)} (h : PartsSay K before x ps qs) : PartsSay K before z ps qs := by
  induction h with
  | nil => exact .nil
  | cons here _ ih => exact .cons (here.and hz sub) ih

theorem compareParts_spec {before : List Name} : ∀ {ps qs : List (Part Name Const Entry)} {x : New Name}, compareParts K before ps qs = some x →
    (∀ n ∈ x.names, n ∉ before) ∧ PartsSay K before x ps qs
  | [], [], _, h => by simp only [compareParts, Option.some.injEq] at h; subst h; exact ⟨by simp, .nil⟩
  | [], _ :: _, _, h => by simp [compareParts] at h
  | _ :: _, [], _, h => by simp [compareParts] at h
  | p :: ps, q :: qs, x, h => by
    simp only [compareParts] at h
    split at h
    · rename_i y z hy hz
      cases h
      have P := comparePart_spec K hy
      obtain ⟨fz, Z⟩ := compareParts_spec hz
      have fresh : ∀ n ∈ (y.and z).names, n ∉ before := fun n hn => (mem_and.1.1 hn).elim (P.fresh n) (fz n)
      have l : ∀ n, (n ∈ y.names → n ∈ (y.and z).names) ∧ (n ∈ y.spaces → n ∈ (y.and z).spaces) ∧ (n ∈ y.moved → n ∈ (y.and z).moved) ∧
          (n ∈ y.tables → n ∈ (y.and z).tables) := fun n =>
        ⟨fun h => mem_and.1.2 (.inl h), fun h => mem_and.2.1.2 (.inl h), fun h => mem_and.2.2.1.2 (.inl h), fun h => mem_and.2.2.2.2 (.inl h)⟩
      have r : ∀ n, (n ∈ z.names → n ∈ (y.and z).names) ∧ (n ∈ z.spaces → n ∈ (y.and z).spaces) ∧ (n ∈ z.moved → n ∈ (y.and z).moved) ∧
          (n ∈ z.tables → n ∈ (y.and z).tables) := fun n =>
        ⟨fun h => mem_and.1.2 (.inr h), fun h => mem_and.2.1.2 (.inr h), fun h => mem_and.2.2.1.2 (.inr h), fun h => mem_and.2.2.2.2 (.inr h)⟩
      exact ⟨fresh, .cons (P.and fresh l) (Z.and fresh r)⟩
    · cases h

/-- **What the comparison says of a module is so:** it stands behind the same, and each of its files says what it said, but for what's told. -/
theorem compare_spec {f g : File Name Const Entry Head} {x : New Name} (h : compare K f g = some x) :
    f.head = g.head ∧ (∀ n ∈ x.names, n ∉ f.names K) ∧ PartsSay K (f.names K) x f.parts g.parts := by
  unfold compare at h
  split at h
  · rename_i e; cases h; subst e
    refine ⟨rfl, by simp, ?_⟩
    generalize f.names K = before
    induction f.parts with
    | nil => exact .nil
    | cons p ps ih => exact .cons ⟨by simp, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => ⟨id, .inr⟩, fun _ _ => .inl rfl, fun _ _ => rfl, fun _ ne => absurd rfl ne⟩ ih
  · split at h
    · rename_i e; obtain ⟨a, b⟩ := compareParts_spec K h; exact ⟨e, a, b⟩
    · cases h

/-! ## What's kept -/

omit [DecidableEq Name] in
theorem of_nil_iff {V : Type} [DecidableEq Name] {n : Name} {rows : List (Name × V)} : of n rows = [] ↔ n ∉ rows.map (·.1) := by
  constructor
  · intro h hm
    obtain ⟨⟨_, v⟩, hv, rfl⟩ := List.mem_map.1 hm
    have := mem_of.2 hv; rw [h] at this; exact List.not_mem_nil this
  · intro h
    cases e : of n rows with
    | nil => rfl
    | cons v vs => exact absurd (List.mem_map.2 ⟨(n, v), mem_of.1 (by rw [e]; exact List.mem_cons_self ..), rfl⟩) h

omit [DecidableEq Const] [DecidableEq Entry] in
/-- The names of a file are the ones that it says something of. -/
theorem not_mem_names {p : Part Name Const Entry} {n : Name} : n ∉ p.names K ↔ p.says K n = ([], [], fun _ => []) := by
  simp only [Part.names, Part.says, List.mem_append, not_or, Prod.mk.injEq, of_nil_iff, and_assoc]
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
      exact (mem_filter_about K).1 this ⟨e, List.mem_flatten.2 ⟨es, mem_of.2 hes, he⟩, hn⟩
    · cases hn

omit [DecidableEq Const] [DecidableEq Entry] [DecidableEq Head] in
theorem not_mem_file {f : File Name Const Entry Head} {n : Name} :
    n ∉ f.names K ↔ ∀ v ∈ f.parts.map (·.says K n), v = ([], [], fun _ => []) := by
  simp only [File.names, List.mem_flatMap, not_exists, not_and, not_mem_names, List.forall_mem_map]

variable {K} in
omit [DecidableEq Const] [DecidableEq Entry] in
/-- What each file says of something is the same, where it is for each pair. -/
theorem PartsSay.map {before : List Name} {x : New Name} {ps qs : List (Part Name Const Entry)} (h : PartsSay K before x ps qs) {B : Type u}
    {f : Part Name Const Entry → B} (same : ∀ p q, PartSays K before p q x → f p = f q) : ps.map f = qs.map f := by
  induction h with
  | nil => rfl
  | cons here _ ih => simp only [List.map_cons, same _ _ here, ih]

variable {K} in
omit [DecidableEq Const] [DecidableEq Entry] in
theorem PartsSay.opens {before : List Name} {x : New Name} {ps qs : List (Part Name Const Entry)} (h : PartsSay K before x ps qs) (n : Name) :
    ((∃ p ∈ ps, p.opens K n) → ∃ q ∈ qs, q.opens K n) ∧ ((∃ q ∈ qs, q.opens K n) → n ∈ x.spaces ∨ ∃ p ∈ ps, p.opens K n) := by
  induction h with
  | nil => simp
  | cons here _ ih =>
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, hn⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨_, List.mem_cons_self .., (here.opens n).1 hn⟩
      · obtain ⟨q, hq, hn⟩ := ih.1 ⟨p, hp, hn⟩; exact ⟨q, List.mem_cons_of_mem _ hq, hn⟩
    · rintro ⟨q, hq, hn⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ((here.opens n).2 hn).imp_right fun h => ⟨_, List.mem_cons_self .., h⟩
      · exact (ih.2 ⟨q, hq, hn⟩).imp_right fun ⟨p, hp, hn⟩ => ⟨p, List.mem_cons_of_mem _ hp, hn⟩

/-! ### What a module sees -/

/-- Those of `ps` whose place `v` has. -/
def look {A : Type} (v : Nat → Bool) : List A → List A
  | [] => []
  | p :: ps => if v 0 then p :: look (fun k => v (k + 1)) ps else look (fun k => v (k + 1)) ps

theorem mem_look {A : Type} {p : A} : ∀ {ps : List A} {v : Nat → Bool}, p ∈ look v ps → p ∈ ps
  | [], _, h => h
  | q :: ps, v, h => by
    simp only [look] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_look h)
    · exact List.mem_cons_of_mem _ (mem_look h)

variable {K} in
omit [DecidableEq Const] [DecidableEq Entry] in
theorem PartsSay.look {before : List Name} {x : New Name} {ps qs : List (Part Name Const Entry)} (h : PartsSay K before x ps qs) (v : Nat → Bool) :
    PartsSay K before x (look v ps) (look v qs) := by
  induction h generalizing v with
  | nil => exact .nil
  | cons here _ ih =>
    simp only [AddedNames.look]
    split
    · exact .cons here (ih _)
    · exact ih _

/-- What a module sees of the modules `fs`: of those that it loads the files that it opens, `v` (of one of the module system's often the first alone).
Which modules it loads goes by its own imports and by theirs, which `compare` asks to be the same: they're those that it loaded before. -/
def seen (nothing : Head) (v : Name → Nat → Bool) (loads : List Name) (fs : Name → File Name Const Entry Head) (i : Name) : File Name Const Entry Head :=
  if i ∈ loads then { fs i with parts := look (v i) (fs i).parts } else ⟨nothing, []⟩

variable {nothing : Head} {v : Name → Nat → Bool} {loads : List Name} {fs fs' : Name → File Name Const Entry Head} {o o' : Outer → Value}
  {r : Record Outer Value}

/-- How a module `i` that this one loads can have changed, where its record says that it needn't run. -/
structure ChangedSo (r : Record Outer Value) (fs fs' : Name → File Name Const Entry Head) (loads : List Name) (i : Name) (x : New Name) : Prop where
  is : compare K (fs i) (fs' i) = some x
  not_asked : askedIn K r x i = false
  alone : ∀ n ∈ x.names, elsewhere K fs fs' loads n i = false

theorem changed_so (h : again K r (below K fs fs' loads) (elsewhere K fs fs' loads) = false) {i : Name} (hi : i ∈ loads) (ne : fs i ≠ fs' i) :
    ∃ x, ChangedSo K r fs fs' loads i x := by
  have mem : (i, compare K (fs i) (fs' i)) ∈ below K fs fs' loads := List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi, by simpa using ne⟩, rfl⟩
  have := (List.any_eq_false.1 h) _ mem
  cases e : compare K (fs i) (fs' i) with
  | none => simp [e] at this
  | some x =>
    simp only [e, Bool.or_eq_true, not_or, Bool.not_eq_true] at this
    exact ⟨x, e, this.1, fun n hn => by simpa using (List.any_eq_false.1 this.2) n hn⟩

/-- In each module that it loads: it's the same, or has changed so. -/
theorem same_or_so (h : again K r (below K fs fs' loads) (elsewhere K fs fs' loads) = false) (i : Name) :
    seen nothing v loads fs i = seen nothing v loads fs' i ∨
      ∃ x, i ∈ loads ∧ ChangedSo K r fs fs' loads i x ∧ PartsSay K ((fs i).names K) x (seen nothing v loads fs i).parts (seen nothing v loads fs' i).parts ∧
        (seen nothing v loads fs i).head = (seen nothing v loads fs' i).head := by
  by_cases hi : i ∈ loads
  · by_cases ne : fs i = fs' i
    · exact .inl (by simp only [seen, hi, ne])
    · obtain ⟨x, hx⟩ := changed_so K h hi ne
      obtain ⟨hd, _, ps⟩ := compare_spec K hx.is
      exact .inr ⟨x, hi, hx, by simpa only [seen, hi, ite_true] using ps.look (v i), by simpa only [seen, hi, ite_true] using hd⟩
  · exact .inl (by simp only [seen, hi, ite_false])

/-- A name that a module says something of now, and said nothing of before: no module that's loaded said anything of it, and none but that one does. -/
theorem nobody_said (keep : again K r (below K fs fs' loads) (elsewhere K fs fs' loads) = false) {i : Name} {x : New Name}
    (hx : ChangedSo K r fs fs' loads i x) {n : Name} (hn : n ∈ x.names) (j : Name) :
    n ∉ (seen nothing v loads fs j).names K ∧ (j ≠ i → n ∉ (seen nothing v loads fs' j).names K) := by
  have sub : ∀ (gs : Name → File Name Const Entry Head), n ∈ (seen nothing v loads gs j).names K → j ∈ loads ∧ n ∈ (gs j).names K := fun gs h => by
    by_cases hj : j ∈ loads
    · simp only [seen, hj, ite_true, File.names, List.mem_flatMap] at h
      obtain ⟨p, hp, h⟩ := h
      exact ⟨hj, List.mem_flatMap.2 ⟨p, mem_look hp, h⟩⟩
    · simp [seen, hj, File.names] at h
  have alone := hx.alone n hn
  simp only [elsewhere, Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and] at alone
  have others : j ≠ i → j ∈ loads → n ∉ (fs j).names K := fun ne hj hm => alone.1 j hj (by simpa using ne) (List.mem_map_of_mem hm)
  refine ⟨fun h => ?_, fun ne h => ?_⟩
  · obtain ⟨hj, h⟩ := sub fs h
    by_cases ne : j = i
    · subst ne; exact (compare_spec K hx.is).2.1 n hn h
    · exact others ne hj h
  · obtain ⟨hj, h⟩ := sub fs' h
    by_cases e : fs j = fs' j
    · exact others ne hj (e ▸ h)
    · obtain ⟨y, hy⟩ := changed_so K keep hj e
      have not_new : n ∉ y.names := fun hm => by
        have := alone.2 (j, compare K (fs j) (fs' j)) (List.mem_map.2 ⟨j, List.mem_filter.2 ⟨hj, by simpa using e⟩, rfl⟩) (by simpa using ne)
        rw [hy.is] at this
        exact this (by simpa using ⟨n, hm, rfl⟩)
      have still : (fs j).parts.map (·.says K n) = (fs' j).parts.map (·.says K n) :=
        (compare_spec K hy.is).2.2.map fun _ _ here => here.says n not_new
      exact (not_mem_file K).2 (still ▸ (not_mem_file K).1 (others ne hj)) h

/-- **What the record has of a question makes its answer the same.** -/
theorem answers (keep : again K r (below K fs fs' loads) (elsewhere K fs fs' loads) = false) (changed : ∃ i ∈ loads, fs i ≠ fs' i)
    (outside : ∀ kx ∈ r.outside, o' kx.1 = kx.2) (q : Ask Name Word Outer)
    (noted : r.noted K q (world K (seen nothing v loads fs) o q)) : world K (seen nothing v loads fs) o q = world K (seen nothing v loads fs') o' q := by
  -- none of the parts of `askedIn` holds for a module that changed
  have so : ∀ {i x}, ChangedSo K r fs fs' loads i x → r.whole = false ∧ (∀ n ∈ x.names, K.hash n ∉ r.names) ∧ (∀ n ∈ x.spaces, K.hash n ∉ r.spaces) ∧
      (∀ n ∈ x.moved, K.hash n ∉ r.places) ∧ (∀ n ∈ x.names, K.hash n ∉ r.places) ∧
      (∀ n ∈ x.names, ∀ w, K.last n = some w → K.hashW w ∉ r.ends) ∧ ∀ t ∈ x.tables, r.given K t i = false := fun hx => by
    have := hx.not_asked
    simp only [askedIn, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq, Option.any_eq_true, not_exists, not_and, Bool.not_eq_true, and_assoc] at this
    obtain ⟨a, b, c, d, e, f, g⟩ := this
    exact ⟨a, b, c, d, e, fun n hn w hw => f n hn w hw, g⟩
  -- a name that's none of the new ones: each module says the same of it
  have old : ∀ n, (∀ i x, ChangedSo K r fs fs' loads i x → n ∉ x.names) → says K (seen nothing v loads fs) n = says K (seen nothing v loads fs') n := fun n hn => by
    funext i
    rcases same_or_so K (nothing := nothing) (v := v) keep i with h | ⟨x, _, hx, ps, _⟩
    · simp only [says, h]
    · exact ps.map fun _ _ here => here.says n (hn i x hx)
  -- and a new one: no module said anything of it
  have fresh : ∀ {i x}, ChangedSo K r fs fs' loads i x → ∀ n ∈ x.names, ∀ j, ∀ a ∈ says K (seen nothing v loads fs) n j, a = ([], [], fun _ => []) :=
    fun hx n hn j => (not_mem_file K).1 (nobody_said K (nothing := nothing) (v := v) keep hx hn j).1
  cases q with
  | name n =>
    simp only [world, Answer.name.injEq]
    exact old n fun i x hx hn => (so hx).2.1 n hn (noted fun j => fresh hx n hn j)
  | ending s =>
    simp only [world, Answer.ending.injEq]
    funext n i
    split
    · rename_i ends
      refine congrFun (old n fun i x hx hn => ?_) i
      obtain ⟨w, hw, hs⟩ := Option.map_eq_some_iff.1 ends
      exact (so hx).2.2.2.2.2.1 n hn w hw (hs ▸ noted)
    · rfl
  | space among n =>
    simp only [world, Answer.space.injEq]
    refine propext ⟨?_, ?_⟩
    · rintro ⟨i, hi, there⟩
      refine ⟨i, hi, ?_⟩
      rcases same_or_so K (nothing := nothing) (v := v) keep i with h | ⟨x, _, _, ps, _⟩
      · rwa [← h]
      · exact (ps.opens n).1 there
    · rintro ⟨i, hi, there⟩
      rcases same_or_so K (nothing := nothing) (v := v) keep i with h | ⟨x, _, hx, ps, _⟩
      · exact ⟨i, hi, by rwa [h]⟩
      · rcases (ps.opens n).2 there with is_new | there
        · exact Classical.byContradiction fun none_there => (so hx).2.2.1 n is_new (noted none_there)
        · exact ⟨i, hi, there⟩
  | place n =>
    simp only [world, Answer.place.injEq]
    funext i
    rcases same_or_so K (nothing := nothing) (v := v) keep i with h | ⟨x, _, hx, ps, _⟩
    · rw [h]
    · exact ps.map fun _ _ here => here.place n (fun hn => (so hx).2.2.2.2.1 n hn noted) fun hn => (so hx).2.2.2.1 n hn noted
  | table t i =>
    simp only [world, Answer.table.injEq]
    rcases same_or_so K (nothing := nothing) (v := v) keep i with h | ⟨x, _, hx, ps, _⟩
    · rw [h]
    · refine ps.map fun _ _ here => ?_
      by_cases k : K.kind t = .other
      · exact here.other t k
      · refine Decidable.byContradiction fun ne => ?_
        have := (so hx).2.2.2.2.2.2 t (here.told t ne)
        rw [noted k] at this; cases this
  | twice t i =>
    simp only [world, Answer.twice.injEq]
    rcases same_or_so K (nothing := nothing) (v := v) keep i with h | ⟨x, _, hx, ps, _⟩
    · rw [h]
    · refine ps.map fun _ _ here => ?_
      by_cases k : K.kind t = .other
      · rw [here.other t k]
      · by_cases k' : K.kind t = .entry
        · rcases here.once t k' with h | ⟨a, b⟩
          · rw [h]
          · exact propext ⟨fun h => absurd h a, fun h => absurd h b⟩
        · have : entriesOf t _ = entriesOf t _ := Decidable.byContradiction fun ne => by
            have := (so hx).2.2.2.2.2.2 t (here.told t ne)
            rw [noted k k'] at this; cases this
          rw [this]
  | head i =>
    simp only [world, Answer.head.injEq]
    rcases same_or_so K (nothing := nothing) (v := v) keep i with h | ⟨x, _, _, _, h⟩
    · rw [h]
    · exact h
  | several =>
    simp only [world, Answer.several.injEq]
    funext n i a
    by_cases hn : ∃ i x, ChangedSo K r fs fs' loads i x ∧ n ∈ x.names
    · obtain ⟨i, x, hx, hn⟩ := hn
      have no := nobody_said K (nothing := nothing) (v := v) keep hx hn
      refine propext ⟨fun ⟨_, j, _, _, hj, _⟩ => absurd hj (no j).1, fun ⟨_, j, k, ne, hj, hk⟩ => ?_⟩
      by_cases hj' : j = i
      · exact absurd hk ((no k).2 fun h => ne (hj'.trans h.symm))
      · exact absurd hj ((no j).2 hj')
    · have same := old n fun i x hx h => hn ⟨i, x, hx, h⟩
      have iff : ∀ j, n ∈ (seen nothing v loads fs j).names K ↔ n ∈ (seen nothing v loads fs' j).names K := fun j => by
        have := congrFun same j
        simp only [says] at this
        rw [← Decidable.not_iff_not, not_mem_file, not_mem_file, this]
      simp only [same, iff]
  | outside k =>
    simp only [world, Answer.outside.injEq]
    exact (outside _ noted).symm
  | all =>
    obtain ⟨i, hi, ne⟩ := changed
    obtain ⟨x, hx⟩ := changed_so K keep hi ne
    have : r.whole = true := noted
    rw [(so hx).1] at this; cases this

/-- **A module that isn't run again is what it would be, and its record stays right.** `run` is its run, by its own text and options, which are the
same as at its last; `r` is a record that has what each of its questions asks of one. Some of the modules that it loads are others now, `again` says that
it needn't run, and what its record has from outside is as it was. Then the run would give the same result, ask the same, and `r` has what that asks of
a record, for the next edit. -/
theorem kept {R : Type} (run : Run (Ask Name Word Outer) (Answer Name Const Entry Head Outer Value) R)
    (noted : ∀ q ∈ run.asked (world K (seen nothing v loads fs) o), r.noted K q (world K (seen nothing v loads fs) o q))
    (changed : ∃ i ∈ loads, fs i ≠ fs' i) (keep : again K r (below K fs fs' loads) (elsewhere K fs fs' loads) = false)
    (outside : ∀ kx ∈ r.outside, o' kx.1 = kx.2) :
    run.result (world K (seen nothing v loads fs) o) = run.result (world K (seen nothing v loads fs') o') ∧
      run.asked (world K (seen nothing v loads fs) o) = run.asked (world K (seen nothing v loads fs') o') ∧
      ∀ q ∈ run.asked (world K (seen nothing v loads fs') o'), r.noted K q (world K (seen nothing v loads fs') o' q) := by
  have each : ∀ q ∈ run.asked (world K (seen nothing v loads fs) o), world K (seen nothing v loads fs) o q = world K (seen nothing v loads fs') o' q :=
    fun q hq => answers K keep changed outside q (noted q hq)
  have is := same run each
  exact ⟨is.1, is.2, fun q hq => by rw [← is.2] at hq; exact each q hq ▸ noted q hq⟩

/-! ## It isn't said of nothing -/

section Examples

/-- Names are numbers here, and one ends in its last digit; the entries of the table 1 are about themselves, and those of the table 2 say where they stand. -/
def known : Known Nat (Nat × Nat) Nat where
  kind t := if t = 1 then .entry else if t = 2 then .place else if t = 3 then .space else if t = 4 then .own else .other
  about _ e := some e.1
  last n := some (n % 10)
  hash n := n
  hashW s := s

abbrev F := File Nat Nat (Nat × Nat) Nat

def m (n : Nat) : F := ⟨0, [⟨[(n, 1)], [], [(1, [(n, 5)]), (2, [(n, 7)])]⟩]⟩

/-- The module 0 before and after an edit that adds the lemma 25 above the one that was there, which now stands two lines below. -/
def before (i : Nat) : F := if i = 0 then m 12 else m 13
def after (i : Nat) : F := if i = 0 then ⟨0, [⟨[(25, 1), (12, 1)], [], [(1, [(12, 5), (25, 6)]), (2, [(25, 7), (12, 9)])]⟩]⟩ else m 13

example : compare known (before 0) (after 0) = some { names := [25, 25, 25], moved := [12], tables := [1, 2] } := by decide

def asked (names places ends : List Nat) : Record Nat Nat := ⟨names, [], places, ends, [], [], false⟩

/-- Who asked for 24 in vain isn't run again; who asked for 25, where 12 stands, or what ends in a 5 is. -/
example : again known (asked [24] [13] [4]) (below known before after [0, 1]) (elsewhere known before after [0, 1]) = false := by decide
example : again known (asked [25] [] []) (below known before after [0, 1]) (elsewhere known before after [0, 1]) = true := by decide
example : again known (asked [] [12] []) (below known before after [0, 1]) (elsewhere known before after [0, 1]) = true := by decide
example : again known (asked [] [] [5]) (below known before after [0, 1]) (elsewhere known before after [0, 1]) = true := by decide

/-- A name that another module has already isn't one that's only added; and one that says something else isn't either. -/
example : again known (asked [] [] []) (below known before (fun i => if i = 0 then after 0 else m 25) [0, 1])
    (elsewhere known before (fun i => if i = 0 then after 0 else m 25) [0, 1]) = true := by decide
example : compare known (before 0) ⟨0, [⟨[(12, 2)], [], [(1, [(12, 5)]), (2, [(12, 7)])]⟩]⟩ = none := by decide
example : compare known (before 0) ⟨0, [⟨[(12, 1)], [], [(1, [(12, 5)]), (2, [(12, 7)]), (6, [(9, 9)])]⟩]⟩ = none := by decide

end Examples

end AddedNames

#print axioms AddedNames.kept
