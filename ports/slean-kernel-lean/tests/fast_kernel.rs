//! The fast kernel on `addDecl` (spec 014 FR15), through the toolchain's `lean`
//! (`cargo xtask slean`, spec 004 FR71).

use slean_test_env::tools::users_command;
use std::path::PathBuf;

fn lean() -> Option<PathBuf> {
    slean_test_env::slean_toolchain().map(|t| t.join("bin/lean"))
}

const ADD_DECL: &str = "fast_kernel_add_decl.lean";
const QUOT: &str = "fast_kernel_quot.lean";
const LAZY: &str = "fast_kernel_lazy.lean";
const OWN_TERMS: &str = "fast_kernel_own_terms.lean";
const MANY_BINDERS: &str = "fast_kernel_many_binders.lean";
const BIG_NUMERAL: &str = "fast_kernel_big_numeral.lean";
const NEGATIVE_LITERAL: &str = "fast_kernel_negative_literal.lean";
const BIG_NAME_NUMBER: &str = "fast_kernel_big_name_number.lean";
const MUTUAL_BLOCK: &str = "fast_kernel_mutual_block.lean";
const OTHER_IMPORTS: &str = "fast_kernel_other_imports.lean";
const WORD_LITERALS: &str = "fast_kernel_word_literals.lean";
const ANONYMOUS_NAME: &str = "fast_kernel_anonymous_name.lean";
const HEARTBEATS: &str = "fast_kernel_heartbeats.lean";
const DIAGNOSTICS: &str = "fast_kernel_diagnostics.lean";
const BIG_PROJECTIONS: &str = "fast_kernel_big_projections.lean";
const LAZY_VALUES: &str = "fast_kernel_lazy_values.lean";
const UNSAFE_BLOCKS: &str = "fast_kernel_unsafe_blocks.lean";
const UNCHECKED_INDUCTIVES: &str = "fast_kernel_unchecked_inductives.lean";
const QUERIES: &str = "fast_kernel_queries.lean";
const EXCEPTIONS: &str = "fast_kernel_exceptions.lean";
const EXCEPTION_ENV: &str = "fast_kernel_exception_env.lean";
const WIDE_RECURSOR: &str = "fast_kernel_wide_recursor.lean";
const NAT_SIZE: &str = "fast_kernel_nat_size.lean";
const NAT_TINY: &str = "fast_kernel_nat_tiny.lean";
const NAT_OPERANDS: &str = "fast_kernel_nat_operands.lean";
const MANY_CONSTANTS: &str = "fast_kernel_many_constants.lean";
const NATIVE: &str = "fast_kernel_native.lean";
const DEPTH: &str = "fast_kernel_depth.lean";
const DEPTH_COUNT: &str = "fast_kernel_depth_count.lean";
const DEPTH_EDGES: &str = "fast_kernel_depth_edges.lean";
const WRONG_RECURSION: &str = "fast_kernel_wrong_recursion.lean";
const MANY_ARGUMENTS: &str = "fast_kernel_many_arguments.lean";
const SORRY: &str = "fast_kernel_sorry.lean";
const INNER_EXCEPTIONS: &str = "fast_kernel_inner_exceptions.lean";
const SMALL_STACK: &str = "fast_kernel_small_stack.lean";
const WHAT_GOT_IN: &str = "what_got_in.lean";
const WHAT_IS_WRITTEN: &str = "what_is_written.lean";
const WHAT_SAVING_RUNS: &str = "what_saving_runs.lean";
const WHAT_THE_LIBRARY_SHOWS: &str = "what_the_library_shows.lean";
const WHAT_IS_SHOWN: &str = "what_is_shown.lean";
const WITHOUT_A_CHECK: &str = "without_a_check.lean";
const OTHER_FILES: &str = "other_files.lean";
const ANOTHER_IMPORT: &str = "another_import.lean";
const IMPORTS_REPLACED: &str = "imports_replaced.lean";
const OTHER_HEADERS: &str = "other_headers.lean";
const AXIOMS_SAID: &str = "axioms_said.lean";
const KINDS_SAID: &str = "kinds_said.lean";
const GOES_ON: &str = "goes_on.lean";
const SWAPS: &str = "swaps.lean";
const THEOREMS_AHEAD: &str = "theorems_ahead.lean";
const THEOREMS_AHEAD_NATIVE: &str = "theorems_ahead_native.lean";
const OF_NO_BINDER: &str = "what_a_block_has_of_no_binder.lean";
const BEHIND_A_THEOREM: &str = "what_runs_behind_a_theorem.lean";
const HOLD_UP_NOBODY: &str = "checks_ahead_hold_up_nobody.lean";
const KEEPS_ITS_WORKER: &str = "a_turn_keeps_its_worker.lean";

/// spec 014 FR15: a numeral of some 2 M bits in a declaration's terms is decoded for the fast
/// kernel from its limbs: both kernels accept the two theorems over it, and the fast kernel's
/// decoding takes well under the seconds it took through decimal text (7 s for this one; most of
/// an hour for the 33 M bits of Mathlib's `norm_num` on `2 ^ 2 ^ 25 % (2 ^ 25 - 1)`).
#[test]
fn a_big_numeral_is_decoded_in_linear_time() {
    let Some(lean) = lean() else { return };
    let log =
        std::env::temp_dir().join(format!("slean-fast-kernel-big-{}.log", std::process::id()));
    let _ = std::fs::remove_file(&log);
    let out = run(
        &lean,
        BIG_NUMERAL,
        &[(
            "SLEAN_LOG",
            format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
        )],
    );
    let text = std::fs::read_to_string(&log).unwrap_or_else(|e| panic!("the log: {e}\n{out}"));
    let _ = std::fs::remove_file(&log);
    assert!(out.trim().is_empty(), "{out}");
    let line = text
        .lines()
        .find(|l| l.starts_with("slean-kernel: fkBigNumeralRfl "))
        .unwrap_or_else(|| panic!("no fkBigNumeralRfl line in the log:\n{text}"));
    assert!(line.contains("fast=accept"), "{line}");
    let fast_ms: f64 = line
        .split(' ')
        .find_map(|w| w.strip_prefix("fast_ms="))
        .and_then(|v| v.parse().ok())
        .unwrap_or_else(|| panic!("no fast_ms= in {line}"));
    assert!(fast_ms < 2000.0, "{line}");
    assert!(
        text.lines()
            .any(|l| l.starts_with("slean-kernel: fkBigNumeralMod ") && l.contains("fast=accept")),
        "{text}"
    );
}

/// spec 014 FR15: the check of an `unsafe` or a `partial` definition reduces around a variable of no binder, or a metavariable, in another one of its
/// block, as Lean's kernel does: the block is refused for what stock Lean, asked in the same run, refuses it for. (It said "unexpected free variable in
/// a declaration" of the first one that unfolded it: found by `kernel-fuzz`.)
#[test]
fn a_block_is_refused_for_what_stock_lean_refuses_it_for() {
    let (Some(lean), Some(stock)) = (lean(), slean_test_env::stock_lean()) else {
        return;
    };
    let theirs = run(&stock.join("bin/lean"), OF_NO_BINDER, &[]);
    assert_eq!(theirs.lines().count(), 47, "{theirs}");
    assert_eq!(run(&lean, OF_NO_BINDER, &[]), theirs);
}

/// spec 014 FR20, FR78: to Lean a natural number below 2^63 that's an object is another one than the scalar with its value, and only `unsafe` code makes one, which a module of
/// official Lean's keeps. Nothing of such a module is taken for what its digits say: not one constant for another, whether both are imported or one is the file's own, not a
/// universe parameter for another, and no literal for another. Official Lean says the same of each, asked in the same run, and its `leanchecker` of a proof that got in without a check.
/// (Each of them proved `False` until Jan 1, 2027.)
#[test]
fn a_number_in_a_form_that_lean_never_makes_stands_for_no_other() {
    let refused = |what: &str| format!("{what}: refused\n");
    let names: String = (0..4).map(|i| refused(&format!("names {i}"))).collect();
    let others = ["universe parameters", "a literal", "a literal by itself"].map(refused);
    let asks = names.clone() + &others.concat() + "the usual one: accepted\n";
    let modules = ["Forms", "IsTrue", "IsFalse", "Unchecked"];
    both_say_of_stock_leans_modules(
        "two_forms",
        &modules,
        &[("Asks", &asks), ("Beside", &names)],
    );
}

/// spec 014 FR119: Lean goes by the word that stands beside a level and a term, and doesn't look for a universe parameter in one that says that it has none. Official Lean takes a
/// theorem that's right only by that, and writes its module; and what its kernel refuses over that module slean's does, which puts the parameter's value in wherever the parameter is. So
/// it refuses what names a constant that says something else of itself than its parts do. (Each of them proved `False` until Jan 1, 2027.)
#[test]
fn a_term_that_says_something_else_than_its_parts_is_refused() {
    let refused: String = (0..4).map(|i| format!("{i}: refused\n")).collect();
    let asks = refused + "the usual one: accepted\nwhat has none of them: accepted\n";
    let modules = ["Words", "Lies", "Unchecked"];
    both_say_of_stock_leans_modules("words", &modules, &[("Asks", &asks)]);
}

/// Official Lean writes the `modules` of `tests/data/<of>` in their order; of each file of `asks` over them official Lean and slean, by its files and its packs, say what stands beside it;
/// and the `leanchecker` of both refuses the theorem that the last module, `Unchecked`, has without a check.
fn both_say_of_stock_leans_modules(of: &str, modules: &[&str], asks: &[(&str, &str)]) {
    let (Some(lean), Some(stock)) = (lean(), slean_test_env::stock_lean()) else {
        return;
    };
    let here = Modules::new(of, "asks");
    here.by(&stock, modules);
    let run =
        |toolchain: &_, tool: &_, pack: &_, args: &[&str]| here.run(toolchain, tool, pack, args);
    let slean = lean
        .parent()
        .and_then(|bin| bin.parent())
        .expect("a toolchain");
    for (name, said) in asks {
        here.copy(&[*name]);
        let file = format!("{name}.lean");
        for (toolchain, pack) in [(&*stock, "0"), (slean, "0"), (slean, "1")] {
            let (ends_well, says) = run(toolchain, "lean", pack, &[&file]);
            assert!(
                ends_well && says == *said,
                "{file}, {}, {pack}: {says}",
                toolchain.display()
            );
        }
    }
    for toolchain in [&*stock, slean] {
        let (is_right, says) = run(toolchain, "leanchecker", "0", &["Unchecked"]);
        let of_it = "while replaying declaration 'wrong'";
        assert!(
            !is_right && says.contains(of_it),
            "{}: {says}",
            toolchain.display()
        );
    }
}

/// A directory `dir` of its own with modules of `tests/data/<of>`.
struct Modules<'a> {
    of: &'a str,
    dir: PathBuf,
}

impl Modules<'_> {
    fn new<'a>(of: &'a str, what: &str) -> Modules<'a> {
        let dir = std::env::temp_dir().join(format!("slean-{of}-{what}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a directory");
        Modules { of, dir }
    }

    fn run(
        &self,
        toolchain: &std::path::Path,
        tool: &str,
        pack: &str,
        args: &[&str],
    ) -> (bool, String) {
        let mut c = users_command(toolchain.join("bin").join(tool));
        c.env("SLEAN_PROOF_CACHE", "0").env("SLEAN_PACK", pack);
        // (`leanchecker` starts `lean`)
        let path = std::env::join_paths([toolchain.join("bin")]).expect("a path");
        c.env("LEAN_PATH", ".")
            .env("PATH", path)
            .current_dir(&self.dir);
        let out = c.args(args).output().expect("run it");
        let said = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
        (out.status.success(), said)
    }

    fn copy(&self, modules: &[&str]) {
        for file in modules.iter().map(|module| format!("{module}.lean")) {
            let text = data(self.of).join(&file);
            std::fs::copy(text, self.dir.join(&file)).expect("the module");
        }
    }

    /// The modules as `toolchain` writes them, without a word.
    fn by(&self, toolchain: &std::path::Path, modules: &[&str]) {
        self.copy(modules);
        for module in modules {
            let [olean, file] = ["olean", "lean"].map(|end| format!("{module}.{end}"));
            let made = self.run(toolchain, "lean", "0", &["-o", &olean, &file]);
            assert_eq!(made, (true, String::new()), "{module}");
        }
    }
}

impl Drop for Modules<'_> {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// spec 014 FR99, spec 002 FR45: a module's list of axioms is the one under the very name of Lean's own, as Lean compares names. A module of official Lean's has two more, under a name whose 0 is an object
/// and under one that holds another hash, which say that a `sorry` rests on nothing. Official Lean goes by neither, asked in the same run. (1.30.0 went by the last one of the three: Jan 1,
/// 2027.)
#[test]
fn a_list_under_nearly_the_name_of_lean_s_own_is_no_report() {
    let (Some(lean), Some(stock)) = (lean(), slean_test_env::stock_lean()) else {
        return;
    };
    let two = Modules::new("two_forms", "lists");
    two.by(&stock, &["OwnLists", "Listed"]);
    two.copy(&["Reports"]);
    let slean = lean
        .parent()
        .and_then(|bin| bin.parent())
        .expect("a toolchain");
    let of = |theorem: &str| format!("'{theorem}' depends on axioms: [sorryAx]\n");
    let said = (true, of("bad") + &of("worse"));
    for (toolchain, pack) in [(&*stock, "0"), (slean, "0"), (slean, "1")] {
        let says = two.run(toolchain, "lean", pack, &["Reports.lean"]);
        assert_eq!(says, said, "{}, {pack}", toolchain.display());
    }
}

/// spec 014 FR98: the kernel goes by what it took in, whatever is written over Lean's objects afterwards: over a number
/// in a type, in a value or in what it made of an inductive type, over the constant that Lean's map has for a name, over
/// an imported one or over the map itself. The expected text is worked out by hand. The run ends with the constants that
/// are still changed then (FR99).
#[test]
fn a_constant_changed_after_it_got_in_is_refused() {
    let Some(lean) = lean() else { return };
    for jit in ["0", "1"] {
        let out = run(&lean, WHAT_GOT_IN, &[("SLEAN_JIT", jit.to_string())]);
        assert_eq!(out, expected(WHAT_GOT_IN), "SLEAN_JIT={jit}");
    }
}

/// spec 014 FR99: a run fails, and leaves neither module nor snapshot, when a constant of its own says another thing at its
/// end than what the kernel took in, and a report on axioms counts a constant that does as one of them; a module isn't written
/// whose header the file's own code made other than its source says. What each case has to say stands in the file, worked out
/// by hand.
#[test]
fn what_a_module_says_is_what_got_in() {
    each_case_ends_as_it_says(WHAT_IS_WRITTEN, 21, &[]);
}

/// spec 014 FR103: a constant that got in without a check, whoever put it there, is checked when a run ends or a report on axioms asks,
/// and where it's wrong, the run fails and leaves neither module nor snapshot; so it does where only something that was built on it is
/// left. Where the user asks for constants without a check, they are let in, and are axioms. What each case has to say stands in the
/// file, worked out by hand.
#[test]
fn what_got_in_without_a_check_is_checked_at_the_end() {
    each_case_ends_as_it_says(WITHOUT_A_CHECK, 15, &[]);
}

/// Two modules of one name, which the cases of `other_files.lean` import: where each is, and its text.
const TWO_OF_A_NAME: [(&str, &str); 2] = [
    ("One", "def one : Nat := 1"),
    ("other/One", "def one : Nat := 2"),
];

/// spec 014 FR104: no module is written over another file than an import's name leads to, neither the run's own nor one that its file
/// writes; over the same file by another path, and over a copy of it, one is. What each case has to say stands in the file, worked out by
/// hand.
#[test]
fn a_module_is_written_over_the_files_that_names_lead_to() {
    each_case_ends_as_it_says(OTHER_FILES, 8, &TWO_OF_A_NAME);
}

/// spec 014 FR99: a file whose own code has made an import of its own, and goes on in that, gets its module: with what that import read, whatever the source says, and by
/// every rule for a file's own import (FR104, FR105). What each case has to say stands in the file, worked out by hand; and an importer is given all that the module names,
/// by slean and by stock Lean.
#[test]
fn a_module_is_written_with_the_import_that_its_file_made() {
    let beside = [
        ("One", "def one : Nat := 1"),
        ("Two", "def two : Nat := 2"),
        ("other/Two", "def two : Nat := 3"),
    ];
    each_case_ends_as_it_says(ANOTHER_IMPORT, 5, &beside);
    let asks = "import Case\nimport Lean\nopen Lean\nrun_meta do\n  let env ← getEnv\n  let some i := env.getModuleIdx? `Case | throwError \"none\"\n  \
                let mods := env.header.moduleData[i]!.imports.map (·.module.toString)\n  logInfo (\",\".intercalate mods.toList)\n#print axioms t";
    an_importer_is_told(ANOTHER_IMPORT, &beside, asks, &|_, _, _| ());
}

/// spec 014 FR105: a file's constants are checked over those that its imports have, and over no others: at the end, and before a module
/// or a snapshot of it is written, its environment has to have those still.
#[test]
fn an_environment_has_the_constants_of_its_imports() {
    each_case_ends_as_it_says(IMPORTS_REPLACED, 8, &[KEPT, ("Swaps", &swaps())]);
}

/// spec 014 FR105: those are the ones of the import that its header tells of, with the same files: another import of the same modules has
/// others, and what a program finishes by `finalizeImport` is no import's.
#[test]
fn an_environment_s_header_is_its_import_s() {
    let [one, other] = TWO_OF_A_NAME;
    let beside = [one, other, KEPT, ("Swaps", &swaps())];
    each_case_ends_as_it_says(OTHER_HEADERS, 12, &beside);
}

/// spec 014 FR99: a module says of each constant what it rests on, and a report in the file does, whatever the file's own code made of the
/// extension that has that or of its table; where a module can't have the list, it isn't written. A file that imports the module is told
/// the same, by slean and by stock Lean. What each case has to say stands in the file, worked out by hand.
#[test]
fn a_module_says_what_its_constants_rest_on() {
    let ax = ("Ax", "module\npublic axiom bad : False");
    let beside = [ax, KEPT, ("Swaps", &*swaps())];
    each_case_ends_as_it_says(AXIOMS_SAID, 5, &beside);
    let asks = "import Case\n#print axioms boom\n#print axioms fine";
    an_importer_is_told(AXIOMS_SAID, &beside, asks, &|_, _, _| ());
}

/// spec 014 FR112: a module says of a constant that it was declared as a theorem, or as a definition, only where it is one: not where the kernel
/// refused it and an axiom stands in its place, and not where the file's own code made the list; where it can't have the list, it isn't written. A file
/// that imports the module is told so, by slean and by stock Lean, and slean's `leanchecker` finds the module right, and the one that stock Lean writes for the
/// same text not. What each case has to say stands in the file, worked out by hand.
#[test]
fn a_module_says_what_its_constants_were_declared_as() {
    let beside = [KEPT, ("Swaps", &*swaps())];
    each_case_ends_as_it_says(KINDS_SAID, 17, &beside);
    let asks = "module\nimport Case\n#print wrong\n#print not_five\n#print right\n#print five";
    an_importer_is_told(KINDS_SAID, &beside, asks, &|dir, stock, case| {
        let run = |program: std::path::PathBuf, args: &[&str]| {
            let mut c = users_command(program);
            c.env("SLEAN_PROOF_CACHE", "0").env("LEAN_PATH", dir);
            let o = c.current_dir(dir).args(args).output().expect("run it");
            let out = String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned();
            (o.status.success(), out)
        };
        let checker = lean().expect("slean's").with_file_name("leanchecker");
        let says = run(checker.clone(), &["Case"]);
        assert!(says.0, "{}", says.1);
        // (whoever isn't a `module` sees all of it, and is told the same of the two)
        let both = [&checker.with_file_name("lean"), stock];
        std::fs::write(
            dir.join("Uses.lean"),
            "import Case\n#print wrong\n#print not_five",
        )
        .expect("a file");
        for lean in both {
            let says = run(lean.clone(), &["Uses.lean"]);
            assert_eq!(says.1, "axiom wrong : False\naxiom not_five : Nat\n");
        }
        // What takes only theorems, or definitions, refuses the two (DIFFERENCES.md), and still takes the theorem that got in.
        std::fs::write(
            dir.join("Uses.lean"),
            "module\nimport Lean\nimport Case\nattribute [local grind =] wrong\nattribute [local simp] not_five\nattribute [local simp] right",
        )
        .expect("a file");
        for lean in both {
            let says = run(lean.clone(), &["Uses.lean"]);
            let wrong = says.1.lines().filter(|l| l.contains(": error: "));
            let wrong: Vec<&str> = wrong.collect();
            assert!(wrong.len() == 2, "{}", says.1);
            assert!(wrong[0].contains("can only be applied to equational theorems"));
            assert!(wrong[1].contains("It is not a proposition nor a definition"));
        }
        let written = run(stock.clone(), &["Case.lean", "-o", "Case.olean"]);
        assert!(written.0, "{}", written.1);
        let says = run(checker, &["Case"]);
        let mut why = case.lines().filter_map(|l| l.strip_prefix("-- checker: "));
        let why = why.next().expect("what the checker says");
        assert!(!says.0 && says.1.contains(why), "{}", says.1);
    });
}

/// spec 014 FR112: of a theorem whose statement is wrong, its error dropped, a module says nothing, also where the code that has the same name is only made later, by `leanir`: slean's
/// `leanchecker` accepts the module, and the one that stock Lean writes for the same text (v4.33.1 says nothing of it, either). And whoever imports it beside another module's constant of that name is told what that one is.
#[test]
fn a_module_says_nothing_of_a_theorem_that_isnt_there() {
    let (Some(lean), Some(stock)) = (lean(), slean_test_env::stock_lean()) else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-code-later-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let text = "module\npublic def twice (n : UInt64) : UInt64 := n + n\n#guard_msgs (drop error) in\n\
                public theorem twice._boxed (n : Nat) (m : Bool) : n = m := sorry";
    let setup = r#"{"name": "Case", "isModule": true, "plugins": [], "options": {}, "importArts": {}, "dynlibs": []}"#;
    let uses = "import Case\nimport Other\n#print twice._boxed";
    let texts = [
        ("Case.lean", text),
        ("Other.lean", "module\npublic axiom twice._boxed : False"),
        ("Uses.lean", uses),
        ("setup.json", setup),
    ];
    for (name, text) in texts {
        std::fs::write(dir.join(name), text).expect("a file");
    }
    let checker = lean.with_file_name("leanchecker");
    let sides = [
        (&lean, "axiom twice._boxed : False\n"),
        // (since v4.36 a theorem is noted before its statement is elaborated; this version notes it once it's declared)
        (&stock.join("bin/lean"), "axiom twice._boxed : False\n"),
    ];
    for (lean, told) in sides {
        let run = |program: &std::path::Path, args: &[&str]| {
            let mut c = users_command(program);
            c.env("SLEAN_PROOF_CACHE", "0").env("LEAN_PATH", &dir);
            let o = c.current_dir(&dir).args(args).output().expect("run it");
            let out = [o.stdout, o.stderr].concat();
            (
                o.status.success(),
                String::from_utf8_lossy(&out).into_owned(),
            )
        };
        let later = "-Dcompiler.postponeCompile=true";
        let all: [(&str, &[&str]); 3] = [
            ("lean", &[later, "Case.lean", "-o", "Case.olean"]),
            ("leanir", &["setup.json", "Case.ir", "Case.c"]),
            ("lean", &["Other.lean", "-o", "Other.olean"]),
        ];
        for (program, args) in all {
            let made = run(&lean.with_file_name(program), args);
            assert!(made.0, "{program}: {}", made.1);
        }
        assert_eq!(run(lean, &["Uses.lean"]).1, told);
        let says = run(&checker, &["Case"]);
        let refused = "it says something of twice._boxed, which it doesn't declare";
        assert!(says.0 != says.1.contains(refused), "{}", says.1);
        assert_eq!(says.0, told.starts_with("axiom"), "{}", says.1);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Asks a file with the text `asks` that imports each case of `file` ([`each_case_ends_as_it_says`]) that has `-- tells: ` lines, by slean and by stock Lean: it has to
/// say these. `and` is asked behind that, with the directory of the case's module, stock Lean and the case.
fn an_importer_is_told(
    file: &str,
    beside: &[(&str, &str)],
    asks: &str,
    and: &dyn Fn(&std::path::Path, &PathBuf, &str),
) {
    let (Some(lean), Some(stock)) = (lean(), slean_test_env::stock_lean()) else {
        return;
    };
    let stock = stock.join("bin/lean");
    let dir = std::env::temp_dir().join(format!("slean-tells-{file}-{}", std::process::id()));
    write_modules(&lean, &dir, beside);
    let run = |lean: &std::path::Path, args: &[&str]| {
        let mut c = users_command(lean);
        c.env("SLEAN_PROOF_CACHE", "0").env("LEAN_PATH", &dir);
        let o = c.current_dir(&dir).args(args).output().expect("run lean");
        String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned()
    };
    for (name, text) in cases(file) {
        let told: Vec<&str> = text
            .lines()
            .filter_map(|l| l.strip_prefix("-- tells: "))
            .collect();
        if told.is_empty() {
            continue;
        }
        std::fs::write(dir.join("Case.lean"), &text).expect("the module");
        std::fs::write(dir.join("Uses.lean"), asks).expect("its importer");
        let written = run(&lean, &["Case.lean", "-o", "Case.olean"]);
        for lean in [&lean, &stock] {
            let says = run(lean, &["Uses.lean"]);
            let says: Vec<&str> = says.lines().collect();
            assert_eq!(says, told, "{name}, {}, after:\n{written}", lean.display());
        }
        and(&dir, &stock, &text);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR107: theorems that wait for the kernel are checked beside one another, and only a clock tells. A file of right and wrong ones says
/// what stock Lean says of it in the same run, in the same order; and with what the kernel refuses put away its module has the same bytes,
/// whether none is checked ahead or one, 4 or 16 at once, on one thread or on many. (The log says which were.)
#[test]
fn theorems_are_checked_beside_one_another_and_nothing_tells() {
    let (Some(lean), Some(stock)) = (lean(), slean_test_env::stock_lean()) else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-ahead-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let text = std::fs::read_to_string(data(THEOREMS_AHEAD)).expect("the file");
    let put_away = "#guard_msgs (drop error) in\n";
    let of = |name: &str| dir.join(name);
    std::fs::write(of("Wrong.lean"), &text).expect("the file");
    std::fs::write(of("Right.lean"), text.replace("-- (refused)\n", put_away)).expect("the file");
    // What it says of `file`, and its module; and how many theorems were found ahead of their turns.
    let run = |lean: &std::path::Path, file: &str, ahead: Option<u32>, threads: &str| {
        let (module, log) = (of("Module.olean"), of("log"));
        let _ = (std::fs::remove_file(&module), std::fs::remove_file(&log));
        let mut c = users_command(lean);
        c.env("SLEAN_PROOF_CACHE", "0");
        c.env("SLEAN_LOG", format!("fast-kernel-all={}", log.display()));
        if let Some(n) = ahead {
            c.env("SLEAN_TUNE", format!("theorems-ahead={n}"));
        }
        c.current_dir(&dir)
            .args([file, "-o", "Module.olean", threads]);
        let o = c.output().expect("run lean");
        let out = String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned();
        let log = std::fs::read_to_string(&log).unwrap_or_default();
        let found = log
            .lines()
            .filter(|l| l.starts_with("slean-kernel ahead: "));
        (out, std::fs::read(&module).ok(), found.count())
    };
    let (wrong, none, _) = run(&stock.join("bin/lean"), "Wrong.lean", None, "-j8");
    assert!(none.is_none() && wrong.contains("(kernel) unknown constant 'never'"));
    let (right, module, found) = run(&lean, "Right.lean", Some(0), "-j8");
    assert!(module.is_some() && found == 0, "{right}");
    let ways = [(0, "-j1"), (1, "-j8"), (4, "-j8"), (16, "-j32"), (4, "-j1")];
    let ways = ways.map(|(n, j)| (Some(n), j)).into_iter();
    for (ahead, threads) in ways.chain([(None, "-j8"), (None, "-j1")]) {
        let how = format!("{ahead:?} ahead, {threads}");
        let (out, none, of_wrong) = run(&lean, "Wrong.lean", ahead, threads);
        assert_eq!(out, wrong, "{how}");
        let (out, its, of_right) = run(&lean, "Right.lean", ahead, threads);
        assert_eq!(out, right, "{how}");
        assert!(none.is_none() && its == module, "{how}: another module");
        if ahead.is_some_and(|n| n > 0) && threads != "-j1" {
            assert!(
                of_wrong > 5 && of_right > 5,
                "{how}: {of_wrong}, {of_right}"
            );
        }
        if ahead == Some(0) {
            assert_eq!((of_wrong, of_right), (0, 0), "{how}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR107, spec 010 FR77: an elaborator that has to know what the kernel says of a theorem (`Elab.async` off) lets what's queued behind it run meanwhile,
/// with as few threads as stock Lean does in the same run. (One that went on before its theorem's turn had come held its worker, and the task that
/// was to end it stood in the queue.)
#[test]
fn what_is_queued_behind_a_theorem_runs_meanwhile() {
    let (Some(lean), Some(stock)) = (lean(), slean_test_env::stock_lean()) else {
        return;
    };
    let file = data(BEHIND_A_THEOREM);
    for threads in ["-j1", "-j2", "-j4"] {
        let right = run_path_with(&stock.join("bin/lean"), &file, &[threads], &[]);
        assert_eq!(right.matches(": told").count(), 2, "{threads}: {right}");
        assert_eq!(
            run_path_with(&lean, &file, &[threads], &[]),
            right,
            "{threads}"
        );
    }
}

/// The exit code of `lean` on `text`, none where it was still at it after a minute and was stopped.
fn exit_code(lean: &std::path::Path, text: &str, threads: &str) -> Option<i32> {
    static COUNT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
    let n = COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let file = std::env::temp_dir().join(format!("slean-exits-{}-{n}.lean", std::process::id()));
    std::fs::write(&file, text).expect("the file");
    let mut c = users_command(lean);
    c.env("SLEAN_PROOF_CACHE", "0").arg(threads).arg(&file);
    let mut its = c.spawn().expect("run lean");
    let from = std::time::Instant::now();
    let code = loop {
        if let Some(status) = its.try_wait().expect("its end") {
            break status.code();
        }
        if from.elapsed().as_secs() >= 60 {
            its.kill().expect("it's there");
            its.wait().expect("its end");
            break None;
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    };
    let _ = std::fs::remove_file(&file);
    code
}

/// spec 014 FR107: who checks ahead takes no worker that stock Lean has for the file's own tasks: with thirteen theorems whose checks never end, or take a second or two, and few threads, a task
/// that's queued behind them runs as it does there. (Each such check was a task of Lean's: with as many as there were workers the file stood still for good.)
#[test]
fn checks_ahead_hold_up_nobody() {
    let (Some(lean), Some(stock)) = (lean(), slean_test_env::stock_lean()) else {
        return;
    };
    let text = std::fs::read_to_string(data(HOLD_UP_NOBODY)).expect("the file");
    for (exponent, threads, right) in [
        ("14", "-j2", 13),
        ("14", "-j3", 11),
        ("14", "-j4", 11),
        ("14", "-j16", 11),
        ("7", "-j3", 11),
        ("7", "-j4", 11),
    ] {
        let text = text.replace("EXPONENT", exponent);
        for lean in [&stock.join("bin/lean"), &lean] {
            let how = format!("{exponent}, {threads}, {}", lean.display());
            assert_eq!(exit_code(lean, &text, threads), Some(right), "{how}");
        }
    }
}

/// spec 014 FR107, spec 010 FR110: a turn that waits for its check, which somebody makes ahead of it, keeps its worker, as in stock Lean, where it checks: a program that goes by that comes to
/// its end.
#[test]
fn a_turn_keeps_its_worker() {
    let (Some(lean), Some(stock)) = (lean(), slean_test_env::stock_lean()) else {
        return;
    };
    let text = std::fs::read_to_string(data(KEEPS_ITS_WORKER)).expect("the file");
    for lean in [&stock.join("bin/lean"), &lean] {
        assert_eq!(
            exit_code(lean, &text, "-j2"),
            Some(11),
            "{}",
            lean.display()
        );
    }
}

/// spec 014 FR107: where the process has a limit on its address space, checks are made one after another, and what fits so is done: 30 theorems
/// that a program adds, each with a few hundred MiB for its check. (Checked beside one another, by as many as there were processors, they
/// ended the process where the limit is 6 GiB: found by a table that a tactic checks in parts.) And with none they're checked beside one another,
/// also where the memory that these checks have together is short (spec 014 FR28): some stop then, and are made again beside others.
#[cfg(target_os = "linux")]
#[test]
fn checks_beside_one_another_keep_to_a_limit_of_addresses() {
    let Some(lean) = lean() else { return };
    let dir = std::env::temp_dir().join(format!("slean-limited-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let text = r#"import Lean
open Lean
def work (seed : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => ((seed + n) * (seed + n) % 7 != 9) && work seed n
set_option maxRecDepth 100000
run_meta do
  for k in [0:COUNT] do
    -- (the first ones are light: they say nothing of what the others hold)
    let e := mkApp2 (mkConst ``work) (mkNatLit k) (mkNatLit (if k < 6 then 80 else SIZE))
    -- `false = !e`, not `e = true`: that one would be run as a program, too, which holds little (spec 014 FR111)
    let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst ``Bool.false) (mkApp (mkConst ``not) e)
    let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)
    addDecl (.thmDecl { name := .num `t k, levelParams := [], type, value })
"#;
    // how many were found ahead of their turns, and how many had to stop
    let found = |how: &str, count: &str, size: &str| {
        let text = text.replace("COUNT", count).replace("SIZE", size);
        std::fs::write(dir.join("Many.lean"), text).expect("the file");
        let log = dir.join("log");
        let _ = std::fs::remove_file(&log);
        let mut c = users_command(std::path::Path::new("/bin/sh"));
        let to = |area: &str| format!("{area}={}", log.display());
        c.args(["-c", &format!("{how} exec \"$0\" -j16 Many.lean")])
            .arg(&lean)
            .env("SLEAN_PROOF_CACHE", "0")
            .env(
                "SLEAN_LOG",
                ["fast-kernel-all", "nbe-heavy"].map(to).join(","),
            );
        let o = c.current_dir(&dir).output().expect("run lean");
        let said = String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned();
        assert_eq!((o.status.code(), &*said), (Some(0), ""), "{how}");
        let log = std::fs::read_to_string(&log).expect("the log");
        ["slean-kernel ahead: ", "puts its declaration off"].map(|what| log.matches(what).count())
    };
    assert_eq!(found("ulimit -v 6291456;", "36", "8000"), [0, 0]);
    // (of as many as there are, whatever else the machine does)
    let [ahead, _] = found("export SLEAN_TUNE=theorems-ahead=16;", "36", "8000");
    assert!(ahead > 5, "{ahead}");
    let little = "export SLEAN_TUNE=theorems-ahead=16,nbe-heavy-budget-mib=500;";
    // (whether two large ones are there at once is the system's to say: on a busy machine they weren't in one of ten runs)
    let mut tries: Vec<[usize; 2]> = Vec::new();
    while !tries.last().is_some_and(|t| t[0] > 2 && t[1] > 0) {
        assert!(tries.len() < 6, "{tries:?}");
        tries.push(found(little, "20", "24000"));
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR107, FR43: a check that's made ahead of its turn runs no compiled code. Theorems whose check does stand between ones that take some
/// milliseconds; each run of the code leaves a line. The file says what stock Lean says of it in the same run, and the code runs as often with 1, 4
/// and 16 checked ahead as with none: once for each that's right, as in stock Lean. (One that's refused is checked more than once.)
#[test]
fn a_check_ahead_of_its_turn_runs_no_compiled_code() {
    let (Some(lean), Some(stock)) = (lean(), slean_test_env::stock_lean()) else {
        return;
    };
    let log = std::env::temp_dir().join(format!("slean-ahead-native-{}", std::process::id()));
    // What it says, the runs of the code, and what was found ahead.
    let run = |lean: &std::path::Path, ahead: u32| {
        let _ = std::fs::remove_file(&log);
        let mut c = users_command(lean);
        c.env("SLEAN_PROOF_CACHE", "0")
            .env("SLEAN_TUNE", format!("theorems-ahead={ahead}"))
            .env("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))
            .arg("-j16")
            .arg(data(THEOREMS_AHEAD_NATIVE));
        let o = c.output().expect("run lean");
        let out = String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned();
        let lines = out.lines().map(str::to_owned);
        let (runs, says): (Vec<_>, Vec<_>) = lines.partition(|l| l.starts_with("ran "));
        let log = std::fs::read_to_string(&log).unwrap_or_default();
        let found = log
            .lines()
            .filter_map(|l| l.strip_prefix("slean-kernel ahead: "));
        let found: Vec<String> = found.map(str::to_owned).collect();
        (says, runs, found)
    };
    let right = |runs: &[String]| {
        let right = runs.iter().filter(|r| *r != "ran 4").cloned();
        right.collect::<Vec<_>>()
    };
    let (says, runs, _) = run(&stock.join("bin/lean"), 0);
    assert_eq!(right(&runs), ["ran 1", "ran 2", "ran 3", "ran 5", "ran 6"]);
    let (none_ahead, its_runs, found) = run(&lean, 0);
    assert_eq!((&none_ahead, right(&its_runs)), (&says, right(&runs)));
    assert!(found.is_empty(), "{found:?}");
    for ahead in [1, 4, 16, 16] {
        let (ours, runs, found) = run(&lean, ahead);
        assert_eq!(
            (&ours, &runs),
            (&says, &its_runs),
            "{ahead} ahead: {found:?}"
        );
        assert!(found.len() > 5, "{ahead} ahead: {found:?}");
        assert!(!found.iter().any(|n| n.ends_with(".true")), "{found:?}");
    }
    let _ = std::fs::remove_file(&log);
}

/// spec 014 FR107: checks are made ahead only on threads that Lean's workers leave of those that `-j` gives: with `-j2`, where one task computes all the while and the turn has the other worker,
/// none is; with one more there are some. (They were made beside all workers: a file of 24 large evaluations held 420 MiB with `-j4` for 340.)
#[cfg(target_os = "linux")]
#[test]
fn checks_ahead_take_no_more_threads_than_are_left() {
    let Some(lean) = lean() else { return };
    let dir = std::env::temp_dir().join(format!("slean-left-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let text = r#"import Lean
open Lean
def work (seed : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => ((seed + n) * (seed + n) % 7 != 9) && work seed n
set_option maxRecDepth 100000
run_meta do
  let is_over ← IO.mkRef false
  let computes ← IO.asTask do
    repeat if ← is_over.get then break
  for k in [0:24] do
    let e := mkApp2 (mkConst ``work) (mkNatLit k) (mkNatLit 4000)
    let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``Bool.true)
    let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    addDecl (.thmDecl { name := .num `t k, levelParams := [], type, value })
  let _ ← IO.wait (← getEnv).checked
  is_over.set true
  let _ ← IO.wait computes
"#;
    std::fs::write(dir.join("Left.lean"), text).expect("the file");
    let found = |threads: &str, tune: &str| {
        let log = dir.join("log");
        let _ = std::fs::remove_file(&log);
        let mut c = users_command(&lean);
        c.env("SLEAN_PROOF_CACHE", "0")
            .env("SLEAN_LOG", format!("fast-kernel-all={}", log.display()));
        if !tune.is_empty() {
            c.env("SLEAN_TUNE", tune);
        }
        let o = c.current_dir(&dir).args([threads, "Left.lean"]).output();
        let o = o.expect("run lean");
        let said = String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned();
        assert_eq!((o.status.code(), &*said), (Some(0), ""), "{threads}");
        let log = std::fs::read_to_string(&log).expect("the log");
        log.matches("slean-kernel ahead: ").count()
    };
    for _ in 0..3 {
        assert_eq!(found("-j2", ""), 0);
    }
    // (with a number asked for it goes neither by the threads nor by what else the machine does: so these theorems are ones that can be checked ahead, and the log says it)
    assert!(found("-j2", "theorems-ahead=1") > 0);
    let _ = std::fs::remove_dir_all(&dir);
}

/// The module that `Swaps`, whose text [`swaps`] gives, keeps an environment in.
const KEPT: (&str, &str) = (
    "Kept",
    "module\npublic import Lean\npublic initialize kept : IO.Ref (Option Lean.Environment) ← IO.mkRef none",
);

fn swaps() -> String {
    std::fs::read_to_string(data(SWAPS)).expect("the module")
}

/// spec 014 FR105, spec 043 FR25: a snapshot says which files it was saved over by what the run's import read, whatever a command made of
/// the header since: a run doesn't go on from it once one of them is another file. And none is saved where the header that a load goes by
/// says something else by then. (Worked out by hand: with the file replaced, `one` is 2 to whoever imports the module, and `is_one` was
/// checked with 1.)
#[test]
fn a_snapshot_is_of_the_files_that_its_import_read() {
    let Some(lean) = lean() else { return };
    let dir = std::env::temp_dir().join(format!("slean-of-files-{}", std::process::id()));
    let one = ("One", "def one : Nat := 1");
    let other = ("other/One", "def one : Nat := 2");
    std::fs::create_dir_all(dir.join("other")).expect("a directory");
    write_modules(&lean, &dir, &[one, other, KEPT, ("Swaps", &swaps())]);
    let run = |after: &str, args: &[&str]| {
        let text = format!("import One\nimport Swaps\ntheorem is_one : one = 1 := rfl\n{after}");
        std::fs::write(dir.join("Case.lean"), text).expect("the file");
        let mut c = users_command(&lean);
        c.env("SLEAN_PROOF_CACHE", "0").env("LEAN_PATH", &dir);
        let o = c.current_dir(&dir).arg("Case.lean").args(args).output();
        let o = o.expect("run lean");
        let out = String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned();
        (o.status.success(), out)
    };
    let (snapshot, first) = (dir.join("Case.incr"), dir.join("One.olean"));
    let (saves, goes_on) = ("--incr-save=Case.incr", "--incr-load=Case.incr");
    let (well, out) = run("put \"this one without its files\"", &[saves]);
    assert!(well && snapshot.exists(), "{out}");
    let (well, out) = run("", &[goes_on]);
    assert!(well, "with the same files: {out}");
    std::fs::copy(dir.join("other/One.olean"), &first).expect("another file");
    let (well, out) = run("", &[goes_on]);
    assert!(!well && out.contains("failed to read 'Case.incr'"), "{out}");
    let (well, out) = run("", &[]);
    assert!(!well, "is 2 for who reads it: {out}");

    std::fs::remove_file(&snapshot).expect("the snapshot");
    write_modules(&lean, &dir, &[one]);
    // (a run that writes nothing goes by the file's header as well)
    let other = "import failed: the environment found for the module is one of other imports";
    let unknown = "the imported constants aren't known to be those that the imports have";
    let module = dir.join("Case.olean");
    let ways: [(&[&str], &str); 3] = [
        (&[saves], unknown),
        (&["-o", "Case.olean"], other),
        (&[], other),
    ];
    for (args, why) in ways {
        let (well, out) = run("rename_one", args);
        assert!(!well && out.contains(why), "{args:?}: {out}");
        assert!(!snapshot.exists() && !module.exists(), "{args:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR105: the REPL has no environment and no proof state over other imported constants than those of the one that a command or
/// a tactic went on from.
#[test]
fn the_repl_goes_on_with_the_imports_that_it_was_given() {
    let Some(lean) = lean() else { return };
    let text = std::fs::read_to_string(data(IMPORTS_REPLACED)).expect("the file");
    let (head, _) = text.split_once("\n-- case: ").expect("what its cases use");
    let dir = std::env::temp_dir().join(format!("slean-replaced-{}", std::process::id()));
    write_modules(&lean, &dir, &[KEPT, ("Swaps", &swaps())]);
    let on = |text: &str| format!("{{\"cmd\": {}, \"env\": 0}}", quoted(text));
    let to = |text: &str| format!("{{\"tactic\": {}, \"proofState\": 0}}", quoted(text));
    let refused = "the imported constants aren't known to be those that the imports have";
    // Each request, a text that its answer has, and whether that has an id for what comes of it.
    let asks = [
        (format!("{{\"cmd\": {}}}", quoted(head)), "\"env\": 0", true),
        (on("put \"wrong imports\""), refused, false),
        (on("put \"Init\""), refused, false),
        (on("theorem on : False := by sorry"), "\"env\": 1", true),
        (to("put \"wrong imports\""), refused, false),
        (to("(put \"wrong imports\"; exact trivial)"), refused, false),
        (to("(put \"Init\"; exact sorry)"), refused, false),
        (to("have : 1 = 1 := rfl"), "\"proofState\": 1", true),
        (
            on("public theorem right : True := trivial\n#print axioms right"),
            "'right' does not depend on any axioms",
            true,
        ),
    ];
    let asked: Vec<&str> = asks.iter().map(|(ask, ..)| &**ask).collect();
    for ((ask, says, has_id), answer) in asks.iter().zip(repl(&lean, &dir, &asked)) {
        assert!(answer.contains(says), "{ask}: no {says}\n{answer}");
        let id = ["\"env\"", "\"proofState\""]
            .iter()
            .any(|id| answer.contains(id));
        assert_eq!(id, *has_id, "{ask}\n{answer}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR105: what a REPL's user does keeps the imported constants, and nothing of it is refused: a pickle and what is read of it, an
/// environment's and a proof state's, the same import again, an environment of before it, and a program that frees an import's memory.
#[test]
fn the_repl_refuses_no_environment_of_its_own() {
    let Some(lean) = lean() else { return };
    let dir = std::env::temp_dir().join(format!("slean-own-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let on = |env: usize, text: &str| format!("{{\"cmd\": {}, \"env\": {env}}}", quoted(text));
    let frees = "#eval show IO Unit from do\n  let env ← Lean.importModules #[{ module := `Init }] {}\n  \
                 unsafe env.freeRegions";
    // (the number of the environment that each makes, if it's one)
    let asks = [
        "{\"cmd\": \"import Lean\"}".to_string(), // 0
        on(
            0,
            "def f (n : Nat) : Nat := n + 1\ntheorem f1 : f 1 = 2 := rfl",
        ), // 1
        "{\"pickleTo\": \"a.olean\", \"env\": 1}".to_string(),
        "{\"unpickleEnvFrom\": \"a.olean\"}".to_string(), // 2
        on(2, "theorem f2 : f 2 = 3 := rfl\n#print axioms f2"), // 3
        on(3, "theorem p (h : f 1 = 2) : True := by sorry"), // 4
        "{\"pickleTo\": \"p.olean\", \"proofState\": 0}".to_string(),
        "{\"unpickleProofStateFrom\": \"p.olean\"}".to_string(),
        "{\"tactic\": \"trivial\", \"proofState\": 1}".to_string(),
        "{\"cmd\": \"import Lean\\ntheorem again : 1 = 1 := rfl\"}".to_string(), // 5
        on(3, "theorem f3 : f 3 = 4 := rfl\n#print axioms f3"),                  // 6
        on(5, frees),                                                            // 7
        on(0, "theorem b : 1 = 1 := rfl\n#print axioms b"),                      // 8
        on(5, "theorem c : 1 = 1 := again\n#print axioms c"),                    // 9
        on(1, frees),                                                            // 10
        "{\"pickleTo\": \"b.olean\", \"env\": 6}".to_string(),
        "{\"unpickleEnvFrom\": \"b.olean\"}".to_string(), // 11
        on(11, "theorem d : f 3 = 4 := f3\n#print axioms d"), // 12
    ];
    let asked: Vec<&str> = asks.iter().map(|ask| &**ask).collect();
    let answers = repl(&lean, &dir, &asked);
    assert_eq!(answers.len(), asks.len());
    for (ask, answer) in asks.iter().zip(answers) {
        let has_id = answer.contains("\"env\": ") || answer.contains("\"proofState\": ");
        assert!(
            has_id && !answer.contains("\"severity\": \"error\""),
            "{ask}\n{answer}"
        );
        if ask.contains("#print axioms") {
            assert!(
                answer.contains("does not depend on any axioms"),
                "{ask}\n{answer}"
            );
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR98, FR103, FR105: a run believes of a snapshot's environments only those that the kernel of the run that saved it made and
/// found right, and says what it says without the snapshot. Where one isn't right that nobody has at the end any more, the snapshot has
/// the header alone.
#[test]
fn a_run_goes_on_from_right_environments_alone() {
    let Some(lean) = lean() else { return };
    let dir = std::env::temp_dir().join(format!("slean-goes-on-{}", std::process::id()));
    write_modules(&lean, &dir, &[KEPT, ("Swaps", &swaps())]);
    let all = std::fs::read_to_string(data(GOES_ON)).expect("the file");
    let (head, _) = all.split_once("\n-- case: ").expect("what its cases use");
    let cases = cases(GOES_ON);
    assert_eq!(cases.len(), 11);
    let run = |text: &str, args: &[&str]| {
        for old in ["Case.olean", "ran"] {
            let _ = std::fs::remove_file(dir.join(old));
        }
        std::fs::write(dir.join("Case.lean"), text).expect("the case");
        let mut c = users_command(&lean);
        c.env("SLEAN_PROOF_CACHE", "0").env("LEAN_PATH", &dir);
        let o = c.current_dir(&dir).arg("Case.lean").args(args).output();
        let o = o.expect("run lean");
        let out = String::from_utf8_lossy(&o.stdout) + String::from_utf8_lossy(&o.stderr);
        // (what the first command of the text did, if it was elaborated)
        let whole = dir.join("ran").exists();
        (o.status.success(), out.into_owned(), whole)
    };
    // (one module more than the cases import)
    let other = "module\npublic meta import Swaps\nimport Lean.Elab.Tactic.Omega";
    std::fs::write(dir.join("Other.lean"), other).expect("the other file");
    let mut c = users_command(&lean);
    c.env("LEAN_PATH", &dir).current_dir(&dir);
    let saved = c.args(["Other.lean", "--incr-save=Other.incr"]).status();
    assert!(saved.expect("run lean").success());
    let writes = ["-o", "Case.olean"];
    for (name, text) in cases {
        let (first, then) = text.split_once("\n-- then:\n").expect("two parts");
        let (then, says) = then.split_once("\n-- goes on from: ").expect("its end");
        let (goes_on, end) = says.split_once("\n-- ends: ").expect("how it ends");
        let then = format!("{head}\n{then}");
        let (well, out, _) = run(first, &["--incr-save=Case.incr"]);
        assert!(
            well && dir.join("Case.incr").exists(),
            "{name}, first:\n{out}"
        );
        let mut said = None;
        for from in [None, Some("--incr-load=Case.incr")] {
            let args: Vec<&str> = writes.into_iter().chain(from).collect();
            let (well, out, whole) = run(&then, &args);
            let right = match end.trim() {
                "well" => well && dir.join("Case.olean").exists(),
                why => !well && out.contains(why) && !dir.join("Case.olean").exists(),
            };
            assert!(right, "{name}, {args:?}: {well}\n{out}");
            // (word for word the same)
            assert_eq!(said.get_or_insert_with(|| out.clone()), &out, "{name}");
            let is_later = from.is_some() && goes_on == "a later command";
            assert_eq!(whole, !is_later, "{name}, {args:?}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR98: a run that goes on from a snapshot and saves one leaves that as good as one by itself does, whatever is edited next: an earlier
/// theorem than it had to check, say. (Until Dec 30, 2026 it said only which environments its own kernel had met, and whoever went on from another one was
/// told that the kernel never took in a theorem there.) And one whose header was edited has nothing of the snapshot that it was given.
#[test]
fn a_snapshot_of_a_run_that_went_on_from_one_is_as_good() {
    let Some(lean) = lean() else { return };
    let dir = std::env::temp_dir().join(format!("slean-one-after-another-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    // The file with these imports and proofs, run with `args`: what it says, and whether its first command was elaborated.
    let run = |imports: &str, proofs: [&str; 3], args: &[&str]| {
        let _ = std::fs::remove_file(dir.join("ran"));
        let [one, two, three] = proofs;
        let text = format!(
            "import Lean.Elab.Command\n{imports}\nrun_cmd IO.FS.writeFile \"ran\" \"\"\ntheorem one : 1 = 1 := {one}\ntheorem two : 2 = 2 := {two}\n\
             theorem three : 3 = 3 := {three}\n#print axioms three"
        );
        std::fs::write(dir.join("Case.lean"), text).expect("the file");
        let mut c = users_command(&lean);
        c.env("SLEAN_PROOF_CACHE", "0").current_dir(&dir);
        let o = c.arg("Case.lean").args(args).output().expect("run lean");
        let said = String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned();
        let whole = dir.join("ran").exists();
        (o.status.code(), said, whole)
    };
    let right = |whole| {
        let says = "'three' does not depend on any axioms\n";
        (Some(0), says.to_owned(), whole)
    };
    let (other, rfl, by_rfl) = ("import Lean.Elab.Tactic.ElabTerm", "rfl", "by rfl");
    let (saves, again) = ("--incr-save=Case.incr", "--incr-load=Case.incr");
    assert_eq!(run("", [rfl; 3], &[saves]), right(true));
    assert_eq!(run(other, [rfl; 3], &[again, saves]), right(true));
    for proofs in [[rfl, rfl, by_rfl], [rfl, by_rfl, by_rfl], [by_rfl; 3]] {
        assert_eq!(
            run(other, proofs, &[again, saves]),
            right(false),
            "{proofs:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The modules `all`, each where it is in `dir` and its text, written by `lean`.
fn write_modules(lean: &std::path::Path, dir: &std::path::Path, all: &[(&str, &str)]) {
    std::fs::create_dir_all(dir).expect("a directory");
    for (at, text) in all {
        let source = dir.join(format!("{at}.lean"));
        std::fs::create_dir_all(source.parent().expect("a file's")).expect("a directory");
        std::fs::write(&source, text).expect("the source");
        let mut c = users_command(lean);
        c.env("SLEAN_PROOF_CACHE", "0").env("LEAN_PATH", dir);
        c.current_dir(dir);
        let o = c.arg(&source).arg("-o").arg(source.with_extension("olean"));
        assert!(o.status().expect("run lean").success(), "{at}");
    }
}

/// The REPL's answers to `asks`, one after the other, in the directory `dir`, whose modules it finds.
fn repl(lean: &std::path::Path, dir: &std::path::Path, asks: &[&str]) -> Vec<String> {
    let mut repl = users_command(lean.with_file_name("repl"))
        .env("SLEAN_PROOF_CACHE", "0")
        .env("LEAN_PATH", dir)
        .current_dir(dir)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("run repl");
    let mut to = repl.stdin.take().expect("its input");
    let all: String = asks.iter().map(|ask| format!("{ask}\n\n")).collect();
    std::io::Write::write_all(&mut to, all.as_bytes()).expect("the requests");
    drop(to);
    let out = repl.wait_with_output().expect("its answers");
    let out = String::from_utf8_lossy(&out.stdout);
    let answers: Vec<String> = out.trim().split("\n\n").map(str::to_owned).collect();
    assert_eq!(answers.len(), asks.len(), "{out}");
    answers
}

/// `text` as JSON has it.
fn quoted(text: &str) -> String {
    let text = text.replace('\\', "\\\\").replace('"', "\\\"");
    format!("\"{}\"", text.replace('\n', "\\n"))
}

/// Runs `lean` on each of the `count` cases of `file`, beside the modules `beside`: with a module to write, in official files and in a file of its own, without one, and
/// with a snapshot to save. It has to say the lines that end as those after `-- says: ` do, and end as `-- ends: ` says, or, where it writes a
/// module, as `-- writes: ` does, and where that's a file of its own, as `-- own file: ` does. (Each case in a directory of its own with the modules beside it, eight at once.)
fn each_case_ends_as_it_says(file: &str, count: usize, beside: &[(&str, &str)]) {
    let Some(lean) = lean() else { return };
    let dir = std::env::temp_dir().join(format!("slean-{file}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let cases = cases(file);
    assert_eq!(cases.len(), count);
    let left = std::sync::Mutex::new(cases.into_iter().enumerate());
    std::thread::scope(|s| {
        for _ in 0..8 {
            s.spawn(|| {
                loop {
                    let next = left.lock().unwrap().next();
                    let Some((i, (name, text))) = next else { break };
                    let own = dir.join(i.to_string());
                    write_modules(&lean, &own, beside);
                    a_case_ends_as_it_says(&lean, &own, &name, &text);
                }
            });
        }
    });
    let _ = std::fs::remove_dir_all(&dir);
}

/// [`each_case_ends_as_it_says`] of one, in the directory `dir`.
fn a_case_ends_as_it_says(lean: &std::path::Path, dir: &std::path::Path, name: &str, text: &str) {
    let of = |name: &str| dir.join(name);
    let (file, snapshot) = (of("Case.lean"), of("Case.incr"));
    std::fs::write(&file, text).expect("the case");
    let said = |what: &'static str| text.lines().filter_map(move |l| l.strip_prefix(what));
    let (olean, own) = ("Case.olean", "Case.slean");
    for (writes, saves, module) in [
        (true, false, olean),
        (false, false, olean),
        (true, true, olean),
        (true, false, own),
        (true, true, own),
    ] {
        let module = of(module);
        for old in [&module, &snapshot] {
            let _ = std::fs::remove_file(old);
        }
        let mut c = users_command(lean);
        c.env("SLEAN_PROOF_CACHE", "0").env("LEAN_PATH", dir);
        c.current_dir(dir).arg("Case.lean");
        if writes {
            c.arg("-o").arg(&module);
        }
        if saves {
            c.arg(format!("--incr-save={}", snapshot.display()));
        }
        let o = c.output().expect("run lean");
        let out = String::from_utf8_lossy(&o.stdout) + String::from_utf8_lossy(&o.stderr);
        let at = module.display();
        let run = format!("{name}, a module written at {at}: {writes}, a snapshot saved: {saves}");
        for says in said("-- says: ") {
            let there = out.lines().any(|l| l.ends_with(says));
            assert!(there, "{run}: no {says}\n{out}");
        }
        let left = (module.exists(), snapshot.exists());
        // (what official files have room for, and slean's own don't)
        if let Some(why) = said("-- own file: ")
            .next()
            .filter(|_| at.to_string().ends_with(own))
        {
            let right = !o.status.success() && out.contains(why) && left == (false, saves);
            assert!(right, "{run}: {}, left: {left:?}\n{out}", o.status);
            continue;
        }
        for end in said("-- ends: ") {
            let right = match end {
                "well" => o.status.success() && left == (writes, saves),
                why => !o.status.success() && out.contains(why) && left == (false, false),
            };
            assert!(right, "{run}: {}, left: {left:?}\n{out}", o.status);
        }
        // (what only a run that writes a module ends with, after it saved its snapshot)
        for why in said("-- writes: ") {
            let right = match writes {
                true => !o.status.success() && out.contains(why) && left == (false, saves),
                false => o.status.success(),
            };
            assert!(right, "{run}: {}, left: {left:?}\n{out}", o.status);
        }
    }
}

/// spec 014 FR103: whoever imports a module is told which constants nobody checked, in what the module says of axioms: by slean, and by
/// Lean itself.
#[test]
fn an_importer_is_told_which_constants_nobody_checked() {
    let (Some(lean), Some(stock)) = (lean(), slean_test_env::stock_lean()) else {
        return;
    };
    let stock = stock.join("bin/lean");
    let dir = std::env::temp_dir().join(format!("slean-told-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let cases = cases(WITHOUT_A_CHECK);
    let of = |name: &str| cases.iter().find(|(n, _)| n == name).expect("the case");
    let (_, asks) = of("a file that asks for it");
    let uses = "import Asks\ntheorem of : False := on\ntheorem also : True := both.2\n\
                #print axioms wrong\n#print axioms of\n#print axioms also\n#print axioms fine";
    let told = "'wrong' depends on axioms: [wrong]\n'of' depends on axioms: [wrong]\n\
                'also' depends on axioms: [mine, right]\n'fine' does not depend on any axioms\n";
    std::fs::write(dir.join("Asks.lean"), asks).expect("the module");
    std::fs::write(dir.join("Uses.lean"), uses).expect("its importer");
    let run = |lean: &std::path::Path, args: &[&str]| {
        let mut c = users_command(lean);
        c.env("SLEAN_PROOF_CACHE", "0").env("LEAN_PATH", &dir);
        let o = c.current_dir(&dir).args(args).output().expect("run lean");
        let said = String::from_utf8_lossy(&o.stdout) + String::from_utf8_lossy(&o.stderr);
        said.into_owned()
    };
    let written = run(&lean, &["Asks.lean", "-o", "Asks.olean"]);
    for lean in [&lean, &stock] {
        let says = run(lean, &["Uses.lean"]);
        assert_eq!(says, told, "{}, after:\n{written}", lean.display());
    }
    // And of a constant that is in the kernel's environment alone (a constructor of `False`): up to v4.34 Lean's own list has none for
    // it, though a file that imports the module finds it.
    let alone = "import Lean\nopen Lean Elab Command\nset_option debug.skipKernelTC true in\nexample : 1 = 1 := rfl\n\
                 run_cmd do\n  let find (n : Name) := mkPrivateNameCore `Lean.Environment n\n  \
                 let add ← unsafe evalConst (Kernel.Environment → ConstantInfo → Kernel.Environment) (find `Lean.Kernel.Environment.add)\n  \
                 let set ← unsafe evalConst (Environment → Kernel.Environment → Environment) (find `Lean.Environment.setCheckedSync)\n  \
                 let env ← getEnv\n  setEnv (set env (add env.toKernelEnv (.ctorInfo {\n    \
                 name := `False.intro, levelParams := [], type := mkConst ``False, induct := ``False, cidx := 0, numParams := 0\n    \
                 numFields := 0, isUnsafe := false })))";
    let uses = "import Alone\ntheorem of : False := False.intro\n#print axioms of";
    std::fs::write(dir.join("Alone.lean"), alone).expect("the module");
    std::fs::write(dir.join("Uses.lean"), uses).expect("its importer");
    let written = run(&lean, &["Alone.lean", "-o", "Alone.olean"]);
    for lean in [&lean, &stock] {
        let says = run(lean, &["Uses.lean"]);
        let told = "'of' depends on axioms: [False.intro]\n";
        assert_eq!(says, told, "{}, after:\n{written}", lean.display());
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 DEC-27: a file has a theorem of an imported module about the constants that the file has under these names, also where that module had
/// them by an import that the file doesn't see. Lean makes such a theorem about a definition by cases in the first module that needs one, here
/// in `Uses`, and whoever comes later takes it. Stock Lean says the same.
#[test]
fn a_theorem_of_a_module_is_about_what_the_file_has() {
    let (Some(lean), Some(stock)) = (lean(), slean_test_env::stock_lean()) else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-by-cases-{}", std::process::id()));
    let modules = [
        (
            "Frame",
            "module\n@[expose] public section\ninductive Reg where | rax | rdi | rsi | rsp | r8\n\
             structure State where\n  gpr : Reg → Nat\n\
             def sat : State where\n  gpr r := match r with | .rdi => 1 | .rsi => 10 | .rsp => 8 | _ => 0",
        ),
        ("Passes", "module\npublic import Frame"),
        (
            "Uses",
            "module\nimport Passes\npublic theorem some_reg : ∃ f : Nat → Nat, ∀ n, f n = 0 := by\n  \
             have h : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rsp → sat.gpr r = 0 := by\n    \
             intro r a b c; simp [sat]\n  exact ⟨fun _ => sat.gpr .rax, fun _ => h _ nofun nofun nofun⟩",
        ),
    ];
    write_modules(&lean, &dir, &modules);
    let case = "module\npublic import Frame\npublic import Uses\n\
                public theorem right (r : Reg) (a : r ≠ .rdi) (b : r ≠ .rsi) (c : r ≠ .rsp) : sat.gpr r = 0 := by\n  \
                simp [sat]\n#print axioms right";
    std::fs::write(dir.join("Case.lean"), case).expect("the file");
    for lean in [&lean, &stock.join("bin/lean")] {
        let mut c = users_command(lean);
        c.env("SLEAN_PROOF_CACHE", "0").env("LEAN_PATH", &dir);
        let o = c.current_dir(&dir).arg("Case.lean").output();
        let o = o.expect("run lean");
        let says = String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned();
        let of = lean.display();
        assert_eq!(says, "'right' depends on axioms: [propext]\n", "{of}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR105, spec 011 FR31: an import that was made of an earlier one's is known by the modules that it read itself, also where they add no
/// constant to the earlier one's: it has a map of its own. So the REPL writes an environment of either, and reads it again with its modules.
#[test]
fn an_import_made_of_another_one_is_known_by_its_own_modules() {
    let Some(lean) = lean() else { return };
    let dir = std::env::temp_dir().join(format!("slean-made-of-{}", std::process::id()));
    let modules = [
        ("One", "module\npublic theorem one : 1 = 1 := rfl"),
        ("Adds", "module\npublic import One"),
    ];
    write_modules(&lean, &dir, &modules);
    let cmd = |text: &str| format!("{{\"cmd\": {}}}", quoted(text));
    let on = |env: usize, text: &str| format!("{{\"cmd\": {}, \"env\": {env}}}", quoted(text));
    let shows =
        "open Lean in run_meta logInfo m!\"{(← getEnv).header.moduleNames.contains `Adds}\"";
    let asks = [
        cmd("import Lean\nimport One\ntheorem a : 1 = 1 := one"), // 0
        cmd("import Lean\nimport One\nimport Adds\ntheorem b : 1 = 1 := one"), // 1
        cmd("import Lean\nimport One\ntheorem c : 1 = 1 := one"), // 2
        "{\"pickleTo\": \"a.olean\", \"env\": 0}".to_string(),
        "{\"pickleTo\": \"b.olean\", \"env\": 1}".to_string(),
        "{\"unpickleEnvFrom\": \"a.olean\"}".to_string(), // 3
        "{\"unpickleEnvFrom\": \"b.olean\"}".to_string(), // 4
        on(3, shows),
        on(4, shows),
    ];
    let asked: Vec<&str> = asks.iter().map(|ask| &**ask).collect();
    let answers = repl(&lean, &dir, &asked);
    assert_eq!(answers.len(), asks.len(), "{answers:?}");
    let is_wrong = |a: &String| a.contains("\"severity\": \"error\"") || !a.contains("\"env\": ");
    assert!(!answers.iter().any(is_wrong), "{answers:?}");
    let shown = |a: &String, what: &str| a.contains(&format!("\"data\": \"{what}\""));
    assert!(
        shown(&answers[7], "false") && shown(&answers[8], "true"),
        "{answers:?}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR103: a snapshot doesn't say which constants nobody checked, so one of a file that asks for them has the header alone: what
/// the next run says of axioms is what one without it does.
#[test]
fn a_snapshot_with_constants_that_nobody_checked_has_the_header_alone() {
    let Some(lean) = lean() else { return };
    let dir = std::env::temp_dir().join(format!("slean-saved-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let cases = cases(WITHOUT_A_CHECK);
    let of = |name: &str| cases.iter().find(|(n, _)| n == name).expect("the case");
    let (_, asks) = of("a file that asks for it");
    let run = |text: &str, args: &[&str]| {
        std::fs::write(dir.join("Case.lean"), text).expect("the case");
        let mut c = users_command(&lean);
        c.env("SLEAN_PROOF_CACHE", "0").current_dir(&dir);
        let o = c.arg("Case.lean").args(args).output().expect("run lean");
        let out = String::from_utf8_lossy(&o.stdout) + String::from_utf8_lossy(&o.stderr);
        (o.status.success(), out.into_owned())
    };
    let more = "\ntheorem of : False := wrong\n#print axioms of";
    let (well, _) = run(asks, &["--incr-save=Case.incr"]);
    assert!(well && dir.join("Case.incr").exists());
    // The next version asks as well; and one that doesn't any more, though the constants are still the same.
    let (well, out) = run(&format!("{asks}{more}"), &["--incr-load=Case.incr"]);
    assert!(
        well && out.contains("'of' depends on axioms: [wrong]"),
        "{out}"
    );
    let silent = asks.replace("set_option debug.skipKernelTC true in\n", "");
    let (well, out) = run(&format!("{silent}{more}"), &["--incr-load=Case.incr"]);
    assert!(
        !well && out.contains("'wrong' was added without a check, and the kernel refuses it"),
        "{out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR103: the REPL says after each command what of its environment is wrong for having got in without a check, but for the
/// commands that go on from one that asks for it; it pickles nothing that the kernel refuses, and a proof that a tactic made of such a
/// constant isn't completed.
#[test]
fn the_repl_checks_what_got_in_without_a_check() {
    let Some(lean) = lean() else { return };
    let text = std::fs::read_to_string(data(WITHOUT_A_CHECK)).expect("the file");
    let (head, _) = text.split_once("\n-- case: ").expect("what its cases use");
    let dir = std::env::temp_dir().join(format!("slean-unchecked-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let on = |env: usize, text: &str| format!("{{\"cmd\": {}, \"env\": {env}}}", quoted(text));
    let pickle = |env: usize, to: &str| format!("{{\"pickleTo\": \"{to}\", \"env\": {env}}}");
    let assume =
        |name: &str, says: &str| format!("assume `{name} (mkConst ``{says}) (mkConst ``trivial)");
    let (a_wrong, a_right) = (assume("wrong", "False"), assume("right", "True"));
    let asks_for_it = "set_option debug.skipKernelTC true in\nexample : 1 = 1 := rfl";
    let by_wrong = format!("(\n  run_tac liftMetaM ({a_wrong})\n  exact False.elim wrong)");
    let refused = "(kernel) 'wrong' was added without a check, and the kernel refuses it";
    // Each request, a text that its answer has besides, and whether it has that error.
    let asks = [
        (
            format!("{{\"cmd\": {}}}", quoted(head)),
            "\"env\": 0",
            false,
        ),
        (on(0, &format!("run_meta {a_wrong}")), "\"env\": 1", true),
        (on(1, "theorem on : False := wrong"), "\"env\": 2", true),
        (on(0, asks_for_it), "\"env\": 3", false),
        (on(3, &format!("run_meta {a_wrong}")), "\"env\": 4", false),
        (
            on(4, "theorem on : False := wrong\n#print axioms on"),
            "'on' depends on axioms: [wrong]",
            false,
        ),
        (pickle(5, "wrong.olean"), "\"message\"", true),
        (on(0, &format!("run_meta {a_right}")), "\"env\": 6", false),
        (pickle(6, "right.olean"), "\"env\": 6", false),
        (
            "{\"unpickleEnvFrom\": \"right.olean\"}".into(),
            "\"env\": 7",
            false,
        ),
        (
            on(7, "theorem on : True := right\n#print axioms on"),
            "'on' does not depend on any axioms",
            false,
        ),
        (
            on(0, "theorem t : 1 = 2 := by sorry"),
            "\"proofState\": 0",
            false,
        ),
        (
            format!("{{\"tactic\": {}, \"proofState\": 0}}", quoted(&by_wrong)),
            "\"Error: kernel type check failed: (kernel) 'wrong'",
            true,
        ),
    ];
    let asked: Vec<&str> = asks.iter().map(|(ask, ..)| &**ask).collect();
    for ((ask, says, is_refused), answer) in asks.iter().zip(repl(&lean, &dir, &asked)) {
        assert!(answer.contains(says), "{ask}: no {says}\n{answer}");
        assert_eq!(answer.contains(refused), *is_refused, "{ask}\n{answer}");
    }
    let is_there = ["wrong.olean", "right.olean"].map(|f| dir.join(f).exists());
    assert_eq!(is_there, [false, true], "the pickles");
    let _ = std::fs::remove_dir_all(&dir);
}

/// The cases of the test file `name`: each one's name and its text, which starts with what stands above them all.
fn cases(name: &str) -> Vec<(String, String)> {
    let text = std::fs::read_to_string(data(name)).expect("the cases");
    let mut parts = text.split("\n-- case: ");
    let head = parts.next().expect("what every case has");
    let case = |case: &str| {
        let (name, body) = case.split_once('\n').expect("a case's text");
        (name.to_string(), format!("{head}\n{body}"))
    };
    parts.map(case).collect()
}

/// spec 014 FR99: what is compared are the bytes of a module, before any of them is written: what the file's own code, which saving a
/// module runs, writes over a constant, over an import's name or over what a constant was declared as (FR112) gets into no file.
#[test]
fn what_saving_a_module_runs_is_in_vain() {
    let Some(lean) = lean() else { return };
    let dir = std::env::temp_dir().join(format!("slean-saving-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let cases = cases(WHAT_SAVING_RUNS);
    assert_eq!(cases.len(), 4);
    // (in official files, and in a file of its own)
    let of = |module: &'static str| cases.iter().map(move |(name, text)| (name, text, module));
    for (name, text, module) in of("Case.olean").chain(of("Case.slean")) {
        std::fs::write(dir.join("Case.lean"), text).expect("the case");
        let mut c = users_command(&lean);
        c.env("SLEAN_PROOF_CACHE", "0").current_dir(&dir);
        let o = c.args(["Case.lean", "-o", module]).output();
        let o = o.expect("run lean");
        let out = String::from_utf8_lossy(&o.stdout) + String::from_utf8_lossy(&o.stderr);
        let mut lines = text.lines();
        let ends = lines.find_map(|l| l.strip_prefix("-- ends: "));
        let ends = ends.expect("how the case ends");
        assert!(
            !o.status.success() && out.contains(ends),
            "{name}, {module}: {}: {out}",
            o.status
        );
        let there = std::fs::read_dir(&dir).expect("the directory").count();
        assert_eq!(
            there, 1,
            "{name}, {module}: files that a run which failed left"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR98, FR99: a module with a theorem that the kernel's own terms can't hold, and an axiom in its place for whoever
/// imports it, is written.
#[test]
fn a_module_shows_an_unfit_theorem_as_an_axiom() {
    is_written(WHAT_IS_SHOWN, None);
}

/// spec 014 FR99: a module of Lean's own library is written, with the code of a function by recursion and what its importers see
/// of that.
#[test]
fn a_module_of_the_library_is_written() {
    let setup = r#"{"name": "Init.Shown", "isModule": true, "plugins": [], "options": {}, "importArts": {}, "dynlibs": []}"#;
    is_written(WHAT_THE_LIBRARY_SHOWS, Some(setup));
}

/// The test's `file`, a `module`, is written, all three parts of it. `setup` is what Lake says of it, if it does.
fn is_written(file: &str, setup: Option<&str>) {
    let Some(lean) = lean() else { return };
    let dir = std::env::temp_dir().join(format!("slean-{file}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let of = |part: &str| dir.join(format!("Shown.olean{part}"));
    let mut c = users_command(&lean);
    c.env("SLEAN_PROOF_CACHE", "0")
        .arg(data(file))
        .arg("-o")
        .arg(of(""));
    if let Some(setup) = setup {
        let at = dir.join("setup.json");
        std::fs::write(&at, setup).expect("the setup");
        c.arg("--setup").arg(at);
    }
    let o = c.output().expect("run lean");
    let said = String::from_utf8_lossy(&o.stdout) + String::from_utf8_lossy(&o.stderr);
    let parts = ["", ".server", ".private"].map(|p| of(p).exists());
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        o.status.success() && parts == [true; 3],
        "{parts:?}\n{said}"
    );
}

/// spec 014 FR98: an environment of the REPL's keeps what got into it from one command to the next, each of which is a
/// session of its own (spec 044): a constant that a command on one environment changes is refused in another that has it, and neither
/// that environment nor a proof state in it is pickled (FR99).
#[test]
fn the_repls_environments_keep_what_got_in() {
    let Some(lean) = lean() else { return };
    let text = std::fs::read_to_string(data(WHAT_GOT_IN)).expect("the file");
    let (head, _) = text.split_once("/-! 1. ").expect("what its parts use");
    let dir = std::env::temp_dir().join(format!("slean-got-in-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let command = |text: &str, env: &str| format!("{{\"cmd\": {}{env}}}", quoted(text));
    let pickle = |to: &str, of: &str| format!("{{\"pickleTo\": \"{to}\", {of}}}");
    let asks = [
        command(&format!("{head}\ndef two : Nat := 2"), ""),
        command("theorem later : two = 2 := by sorry", ", \"env\": 0"),
        command(
            "#eval! show MetaM Unit from do\n  let some v := (← info ``two).value? | throwError \"no value\"\n  set (numbers 2 v) 3",
            ", \"env\": 0",
        ),
        command("theorem three : two = 3 := rfl", ", \"env\": 1"),
        pickle("state.olean", "\"env\": 1"),
        pickle("proof.olean", "\"proofState\": 0"),
    ];
    let answers = repl(&lean, &dir, &asks.each_ref().map(|ask| &**ask));
    let changed = "(kernel) 'two' was changed after it was added to the environment";
    let refused = answers.iter().filter(|a| a.contains(changed)).count();
    assert_eq!(refused, 3, "{}", answers.join("\n"));
    let left = std::fs::read_dir(&dir).expect("the directory").count();
    assert_eq!(left, 0, "a pickle of a changed constant");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 014 FR15 (DIFFERENCES.md, terms slean's kernel cannot hold): a natural number literal
/// holding a negative number (an `Int` cast to `Nat` by `unsafeCast`, lake's
/// tests/challenge-olean-issue, with which Lean's kernel proves `False`) is refused, with an error
/// naming the declaration, and so `boom` is not proved.
#[test]
fn a_negative_natural_number_literal_is_refused() {
    let Some(lean) = lean() else { return };
    let out = run(&lean, NEGATIVE_LITERAL, &[]);
    assert!(!out.contains("disagreement"), "{out}");
    assert!(out.contains("slean-kernel cannot check 'badNat'"), "{out}");
}

/// `file`'s output with the fast kernel deciding, after asserting it is the reference kernel's
/// and logs no disagreement.
fn the_references_output(file: &str) -> Option<String> {
    let lean = lean()?;
    let reference = expected(file);
    let nbe = run(&lean, file, &[]);
    assert!(!nbe.contains("disagreement"), "{nbe}");
    assert_eq!(nbe, reference);
    Some(nbe)
}

/// spec 014 FR20, FR78 (the kernel soundness audit, Dec 14): two constants whose names differ in a number
/// past 2^64 are two constants (read as one, `True.intro` proved the second, which unfolds to `False`), and
/// both are declared, as in Lean.
#[test]
fn names_with_a_number_past_a_machine_word_are_the_references() {
    the_references_output(BIG_NAME_NUMBER);
}

/// spec 014 FR44: a recursion on a type of 40 constructors (a recursor of 42 binders before its
/// major premise and 40 rules, a `casesOn` of 42 lambdas bound at once) decides what the reference
/// decides: every constructor's number decodes back to it, and a wrong number is refused.
#[test]
fn a_recursion_on_a_type_of_many_constructors_is_the_references() {
    the_references_output(WIDE_RECURSOR);
}

/// spec 014 FR15 (the kernel soundness audit, Dec 14): a mutual block whose member's type names
/// another member is the reference kernel's, which rejects it (`add_mutual` checks every type
/// before any member is visible), and a partial definition that names itself is rejected, as the
/// reference rejects it (`add_definition` checks it as a safe one, alone); the fast kernel
/// accepted both.
#[test]
fn a_mutual_block_and_a_partial_definition_are_the_references() {
    let Some(out) = the_references_output(MUTUAL_BLOCK) else {
        return;
    };
    assert!(out.contains("block rejected"), "{out}");
    assert!(out.contains("unknown constant 'loop'"), "{out}");
}

/// spec 014 FR15: unsafe definitions, partial definitions and unsafe or partial mutual blocks are
/// checked by the fast kernel (none is left to the reference: Lean's library has some 3,800, its
/// tests some 8,300), with the reference's outcome.
#[test]
fn unsafe_and_partial_declarations_are_the_fast_kernels() {
    let Some(lean) = lean() else { return };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-unsafe-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        UNSAFE_BLOCKS,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    let reference = expected(UNSAFE_BLOCKS);
    assert_eq!(nbe, reference);
    assert!(
        nbe.contains("true") && nbe.contains("seven' does not depend"),
        "{nbe}"
    );
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census_lines(&census) {
        assert!(!l.contains("unsupported") && !l.contains("reject"), "{l}");
    }
}

/// spec 014 FR15: the inductive blocks the elaborator adds without checking, which Lean's kernel
/// checks and generates the constants of all the same (`add_inductive`), are the fast kernel's
/// (none left to the reference: Lean's library adds some 2,300), with the reference's outcome.
#[test]
fn unchecked_inductive_blocks_are_the_fast_kernels() {
    let Some(lean) = lean() else { return };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-unchecked-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        UNCHECKED_INDUCTIVES,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    let reference = expected(UNCHECKED_INDUCTIVES);
    assert_eq!(nbe, reference);
    assert!(
        nbe.contains("Color.green") && nbe.contains("Tree.rec_1"),
        "{nbe}"
    );
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census_lines(&census) {
        assert!(
            !l.contains("unchecked") && !l.contains("reject") && !l.contains("no answer"),
            "{l}"
        );
    }
}

/// spec 014 FR29: `Kernel.whnf`, `Kernel.isDefEq` and `Kernel.check` in a local context of
/// variables and `let` variables (metadata included) are answered by the fast kernel, with the
/// reference's answers, and ill-typed terms with its exceptions (spec 014 FR31), a variable outside
/// the context included; none it cannot answer (the census).
#[test]
fn kernel_queries_are_the_fast_kernels() {
    let Some(lean) = lean() else { return };
    let tmp = |what: &str| {
        std::env::temp_dir().join(format!(
            "slean-fast-kernel-{what}-{}.log",
            std::process::id()
        ))
    };
    let census = tmp("queries");
    let _ = std::fs::remove_file(&census);
    let nbe = run(
        &lean,
        QUERIES,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", census.display()))],
    );
    let reference = expected(QUERIES);
    assert_eq!(nbe, reference);
    assert!(nbe.contains("Nat → Nat") && nbe.contains("true"), "{nbe}");
    let left = std::fs::read_to_string(&census).unwrap_or_default();
    let _ = std::fs::remove_file(&census);
    let queries: Vec<&str> = census_lines(&left)
        .filter(|l| l.contains("Kernel."))
        .collect();
    assert!(queries.is_empty(), "{left}");
}

/// spec 014 FR31: the fast kernel's rejections are reported by the check that decides, with its
/// message, each at Lean's position and with Lean's verdict (spec 001 DEC-6): every kind of Lean's
/// kernel exception (mismatched declaration, application and `let` types, a projection, a theorem
/// that is not a proposition, a type and a function expected under binders of one name, unknown
/// and declared constants, free variables, an unsafe constant, an undefined universe, an unsafe
/// definition's value, an inductive type, a nested occurrence that is not well-typed). The
/// messages whose Lean words print no term are Lean's, and so is free variables', which prints the
/// declaration's own variable; none is declined (the census). A declaration's
/// type mismatch is Lean's `declTypeMismatch`, with the value's type, for a program that matches on
/// the exception's kind (Lean v4.37's tests/elab/12520_1).
#[test]
fn rejections_are_reported_by_the_check_that_decides() {
    let Some(lean) = lean() else { return };
    let tmp = |what: &str| {
        std::env::temp_dir().join(format!(
            "slean-fast-kernel-{what}-{}.log",
            std::process::id()
        ))
    };
    let census = tmp("exceptions");
    let _ = std::fs::remove_file(&census);
    let nbe = run(
        &lean,
        EXCEPTIONS,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", census.display()))],
    );
    let reference = expected(EXCEPTIONS);
    assert_eq!(verdicts(&nbe), verdicts(&reference), "{nbe}");
    for words in [
        "(kernel) let-declaration type mismatch 'y'",
        "(kernel) type of theorem 'bad5' is not a proposition",
        "(kernel) unknown constant 'NoSuchConstant'",
        "(kernel) constant has already been declared 'Nat.add'",
        // The declaration's own free variable printed, as Lean does (Lean's
        // tests/elab/issue14484.lean).
        "(kernel) declaration has free variables 'bad10', expression: \n  someVar",
        "(kernel) invalid return type for 'BadInd.mk'",
        "declTypeMismatch, the value's type Bool",
    ] {
        assert!(nbe.contains(words), "{words}: {nbe}");
    }
    let left = std::fs::read_to_string(&census).unwrap_or_default();
    let _ = std::fs::remove_file(&census);
    assert!(census_lines(&left).next().is_none(), "{left}");
}

/// `out` with each kernel rejection's message (a diagnostic whose body starts with `(kernel)`)
/// reduced to its position and verdict, its continuation lines dropped: Lean's verdicts, whatever
/// the kernel's words (spec 001 DEC-6, spec 014 FR31).
fn verdicts(out: &str) -> String {
    let mut kept = Vec::new();
    let mut in_kernel = false;
    for l in out.lines() {
        let header = !l.starts_with(char::is_whitespace)
            && [": error: ", ": warning: ", ": info: "]
                .iter()
                .any(|s| l.contains(s));
        if header {
            in_kernel = l.contains(": error: (kernel)");
            if in_kernel {
                kept.push(l[..l.find(": error: (kernel)").expect("a kernel error")].to_string());
                continue;
            }
        } else if in_kernel {
            continue;
        }
        kept.push(l.to_string());
    }
    kept.join("\n")
}

/// spec 014 FR15 (the kernel soundness audit, Dec 14): the fast kernel keeps the imported
/// constants it decoded for the environments of the same imports only: a declaration added to
/// `mkEmptyEnvironment`'s is checked against its constants (it has no `Nat`), not this file's.
#[test]
fn an_environment_of_other_imports_starts_afresh() {
    let Some(out) = the_references_output(OTHER_IMPORTS) else {
        return;
    };
    assert!(out.contains("rejected"), "{out}");
    assert!(!out.contains("accepted"), "{out}");
}

/// spec 014 FR15 (the kernel soundness audit, Dec 14; Lean v4.36.0's `type_checker.cpp` has it
/// too): `Bool.true` is the constant of no universe levels. An export that declares a
/// `Bool.true.{u}` does not prove `Bool.true.{1}` by `Bool.true.mk.{0}`: a kernel whose shortcut
/// for proofs by reflection compared the names alone (as the reference kernel's did) takes
/// `Bool.true.{0}` for `Bool.true.{1}`, which proves `False`; leanchecker's kernel refuses it.
#[test]
fn a_bool_true_with_levels_is_not_bool_true() {
    let Some(lean) = lean() else { return };
    let checker = lean.with_file_name("leanchecker");
    let bin = lean.parent().expect("the toolchain's bin").to_path_buf();
    let path = std::env::join_paths(std::iter::once(bin).chain(std::env::split_paths(
        &std::env::var_os("PATH").unwrap_or_default(),
    )))
    .expect("a PATH");
    let out = users_command(&checker)
        .arg("--from-export")
        .arg(data("kernel_bool_true_levels.ndjson"))
        .env("PATH", path)
        .output()
        .expect("run leanchecker");
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{text}");
    assert!(!text.contains("accepts the solution"), "{text}");
}

/// spec 014 FR16: `leanchecker --from-export` checks an export with slean-kernel (its parallel
/// reader and workers, the arena's `slean-kcheck`'s): stock's line and exit code for an accepted
/// and a rejected export (the declaration named as stock's replay names it), nothing printed with
/// `--silent`. It replayed the export's constants one by one through `addDecl`, from the ported
/// LeanExport reader's Lean objects: 1,795 s for the arena's 244 tests against 38 s now.
#[test]
#[ignore = "stock Lean 4.34.1's leanchecker has no --from-export"]
fn leanchecker_checks_an_export_on_the_fast_kernel() {
    let Some(lean) = lean() else { return };
    let checker = lean.with_file_name("leanchecker");
    // Axioms `T : Prop` and `t : T`, and a theorem `th : T` whose value is `t` (accepted) or `T`
    // (of type `Prop`: rejected).
    let export = |value: u32| {
        format!(
            r#"{{"meta":{{}}}}
{{"in":1,"str":{{"pre":0,"str":"T"}}}}
{{"in":2,"str":{{"pre":0,"str":"t"}}}}
{{"in":3,"str":{{"pre":0,"str":"th"}}}}
{{"ie":0,"sort":0}}
{{"const":{{"name":1,"us":[]}},"ie":1}}
{{"const":{{"name":2,"us":[]}},"ie":2}}
{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}}}
{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}}}
{{"thm":{{"all":[3],"levelParams":[],"name":3,"type":1,"value":{value}}}}}
"#
        )
    };
    let dir = std::env::temp_dir().join(format!("slean-lchk-export-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a temporary directory");
    let (good, bad) = (dir.join("good.ndjson"), dir.join("bad.ndjson"));
    std::fs::write(&good, export(2)).expect("the good export");
    std::fs::write(&bad, export(1)).expect("the bad export");
    let run = |args: &[&std::ffi::OsStr]| {
        let out = users_command(&checker)
            .arg("--from-export")
            .args(args)
            .output()
            .expect("run leanchecker");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
        )
    };
    let accepted = run(&[good.as_os_str()]);
    let rejected = run(&[bad.as_os_str()]);
    let silent = run(&["--silent".as_ref(), bad.as_os_str()]);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(
        accepted,
        (
            Some(0),
            "Lean default kernel accepts the solution\n".to_string()
        )
    );
    assert_eq!(rejected.0, Some(1), "{}", rejected.1);
    assert!(
        rejected.1.starts_with(
            "Lean default kernel rejects the solution: while replaying declaration 'th':\n(kernel) declaration type mismatch, 'th'"
        ),
        "{}",
        rejected.1
    );
    assert_eq!(silent, (Some(1), String::new()));
}

/// spec 014 FR20: a declaration of the anonymous name (one the parser recovered without its
/// name, which Lean's kernel declares) and one that names it are the fast kernel's, with Lean's
/// output, and so is a constant whose name begins with a NUL.
#[test]
fn a_declaration_of_the_anonymous_name_is_the_fast_kernels() {
    let Some(lean) = lean() else { return };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-anonymous-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        ANONYMOUS_NAME,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    // Lean's output, and no declaration left unchecked (`.anonymous` and `\x00anonymous` among them).
    let lean_out = expected(ANONYMOUS_NAME);
    assert_eq!(nbe, lean_out, "{nbe}");
    assert!(nbe.contains("expected identifier"), "{nbe}");
    for n in ["after_the_anonymous_one", "names_the_anonymous_one"] {
        let line = format!("'{n}' does not depend on any axioms");
        assert!(nbe.contains(&line), "{nbe}");
    }
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    let left: Vec<&str> = census_lines(&census).collect();
    assert!(left.is_empty(), "{census}");
}

/// spec 014 FR15 (the kernel soundness audit, Dec 14): a literal from 2^63 to 2^64 (a big number
/// object in Lean) is the store's small literal, the term the kernel's arithmetic makes: the
/// fast kernel accepts what the reference does, with no disagreement.
#[test]
fn literals_below_two_to_the_sixty_four_are_small() {
    let Some(out) = the_references_output(WORD_LITERALS) else {
        return;
    };
    assert!(!out.contains("error"), "{out}");
}

/// spec 014 FR15: the constants a check loads come without their definitions' values, which the
/// fast kernel asks the loader for when it unfolds one: a theorem that unfolds a definition of the
/// file asks for its value, one that needs only another's type asks for none, and both kernels
/// accept both.
#[test]
fn a_definition_value_is_decoded_when_a_check_unfolds_it() {
    let Some(lean) = lean() else { return };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-values-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let out = run(
        &lean,
        LAZY_VALUES,
        &[(
            "SLEAN_LOG",
            format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
        )],
    );
    let text = std::fs::read_to_string(&log).unwrap_or_else(|e| panic!("the log: {e}\n{out}"));
    let _ = std::fs::remove_file(&log);
    assert!(out.trim().is_empty(), "{out}");
    let values = |name: &str| -> usize {
        let line = text
            .lines()
            .find(|l| l.starts_with(&format!("slean-kernel: {name} ")))
            .unwrap_or_else(|| panic!("no {name} line in the log:\n{text}"));
        assert!(line.contains("fast=accept"), "{line}");
        line.split(' ')
            .find_map(|w| w.strip_prefix("values="))
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(|| panic!("no values= in {line}"))
    };
    assert!(values("fkUnfolds") >= 1, "{text}");
    assert_eq!(values("fkTypeOnly"), 0, "{text}");
}

/// spec 014 FR15: a check decodes its declaration's own terms into its checker's overlay, where
/// they go with the check: two theorems whose statements are lists of 1,500 different numerals
/// (some 4,500 expressions each) leave their thread's store with the constants they loaded only
/// (it held each theorem's list too, for the rest of the process).
#[test]
fn a_checks_own_terms_go_with_it() {
    let Some(lean) = lean() else { return };
    let log =
        std::env::temp_dir().join(format!("slean-fast-kernel-own-{}.log", std::process::id()));
    let _ = std::fs::remove_file(&log);
    let out = run(
        &lean,
        OWN_TERMS,
        &[(
            "SLEAN_LOG",
            format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
        )],
    );
    let text = std::fs::read_to_string(&log).unwrap_or_else(|e| panic!("the log: {e}\n{out}"));
    let _ = std::fs::remove_file(&log);
    assert!(out.trim().is_empty(), "{out}");
    for name in ["fkOwn1", "fkOwn2"] {
        let line = text
            .lines()
            .find(|l| l.starts_with(&format!("slean-kernel: {name} ")))
            .unwrap_or_else(|| panic!("no {name} line in the log:\n{text}"));
        assert!(line.contains("fast=accept"), "{line}");
        let store: usize = line
            .split(' ')
            .find_map(|w| w.strip_prefix("store="))
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(|| panic!("no store= in {line}"));
        // The constants a check of `[…].length = 1500` loads take one or two blocks of 1,024
        // expressions; the statement's list alone would take five.
        assert!(store <= 2048, "{line}");
    }
}

/// The census lines of a `SLEAN_LOG=fast-kernel-all` log: what slean-kernel could not decide as Lean
/// does.
fn census_lines(log: &str) -> impl Iterator<Item = &str> {
    log.lines()
        .filter(|l| l.starts_with("slean-kernel census:"))
}

fn data(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/data")
        .join(name)
}

/// `lean`'s output on the test file, with `env` set.
/// The output Lean's test suite expects of its test at `path`: its `.out.expected`, else none.
fn lean_test_expected(path: &std::path::Path) -> String {
    let mut p = path.as_os_str().to_owned();
    // Lean v4.36.0's tests keep their expected output in `<file>.out.expected`.
    p.push(".out.expected");
    std::fs::read_to_string(p).unwrap_or_default()
}

/// Lean's own output on the test file `file`: `<stem>.expected` beside it, stock Lean v4.36.0's, run
/// as [`run`] runs slean (from the file's directory, on its name), with the test's environment.
fn expected(file: &str) -> String {
    let p = data(file).with_extension("expected");
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

fn run(lean: &PathBuf, file: &str, env: &[(&str, String)]) -> String {
    run_path(lean, &data(file), env)
}

/// `lean`'s output on the file at `path`, with `env` set, run from the file's directory on its name
/// (so its messages name the file as Lean's expected outputs do).
/// What `lean` prints on the test's `file` in at most `secs` seconds and `gib` GiB of memory; past
/// either, it is killed and the test fails. (The memory is read where the system tells it: Linux.)
fn run_within(lean: &PathBuf, file: &str, secs: u64, gib: u64) -> String {
    let out = std::env::temp_dir().join(format!("slean-fk-{}-{file}.out", std::process::id()));
    let to = std::fs::File::create(&out).expect("the output's file");
    let start = std::time::Instant::now();
    let mut child = users_command(lean)
        .env("SLEAN_PROOF_CACHE", "0")
        .arg(file)
        .current_dir(data(file).parent().expect("the test's directory"))
        .stderr(to.try_clone().expect("the output's file"))
        .stdout(to)
        .spawn()
        .expect("run lean");
    let status = format!("/proc/{}/status", child.id());
    let peak_kib = || -> Option<u64> {
        let s = std::fs::read_to_string(&status).ok()?;
        let l = s.lines().find(|l| l.starts_with("VmHWM:"))?;
        l.split_whitespace().nth(1)?.parse().ok()
    };
    let over = loop {
        if peak_kib().is_some_and(|k| k > gib << 20) {
            break Some(format!("more than {gib} GiB"));
        }
        if start.elapsed().as_secs() >= secs {
            break Some(format!("more than {secs} s"));
        }
        if child.try_wait().expect("wait for lean").is_some() {
            break None;
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    };
    if over.is_some() {
        let _ = child.kill();
        let _ = child.wait();
    }
    let text = std::fs::read_to_string(&out).expect("the output");
    let _ = std::fs::remove_file(&out);
    if let Some(over) = over {
        panic!("{file}: {over}: {text}");
    }
    text
}

fn run_path(lean: &PathBuf, path: &std::path::Path, env: &[(&str, String)]) -> String {
    run_path_with(lean, path, &[], env)
}

/// The flags Lean's elab test runner passes `lean` (tests/elab/run_test.sh), whose output its
/// `.out.expected` files hold.
const LEAN_TEST_ARGS: &[&str] = &[
    "--root=..",
    "-DprintMessageEndPos=true",
    "-Dlinter.all=false",
    "-DElab.inServer=true",
    "-Dcompiler.postponeCompile=false",
];

/// [`run_path`] with `args` before the file. The proof-term cache is off (spec 017 FR48) unless
/// `env` turns it on: a hit is kernel-checked again on a scratch environment, so a test that counts
/// what the kernel's checks load (`a_check_loads_only_the_constants_it_needs`) saw more from its
/// second run on a machine on, the first run's entries having made hits.
fn run_path_with(
    lean: &PathBuf,
    path: &std::path::Path,
    args: &[&str],
    env: &[(&str, String)],
) -> String {
    let mut c = users_command(lean);
    c.env("SLEAN_PROOF_CACHE", "0");
    c.args(args);
    if let (Some(dir), Some(name)) = (path.parent(), path.file_name()) {
        c.current_dir(dir).arg(name);
    } else {
        c.arg(path);
    }
    for (k, v) in env {
        c.env(k, v);
    }
    let out = c.output().expect("run lean");
    String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
}

/// spec 014 FR15: a mutual block that declares a name twice is the reference kernel's to reject
/// (`add_mutual`'s duplicate check, with its message): with the fast kernel deciding, Lean's test
/// gives the reference's output (it was accepted, and Lean's `AsyncConsts.add` panicked on the
/// duplicate).
#[test]
fn a_block_that_declares_a_name_twice_is_the_references() {
    let Some(lean) = lean() else { return };
    let Some(sources) = slean_test_env::lean_sources() else {
        return;
    };
    let path = sources.join("tests/elab/kernelMutualDupName.lean");
    let reference = lean_test_expected(&path);
    // Every `#guard_msgs` of the test passes: nothing is printed.
    assert!(reference.trim().is_empty(), "{reference}");
    let nbe = run_path(&lean, &path, &[]);
    assert_eq!(nbe, reference);
}

/// spec 014 FR74: each of 12,288 imported constants, three for each place of the cache a check finds them through,
/// is found as itself, before and after the others of its place: a theorem gives every one to a function on its
/// type, twice.
#[test]
fn a_constant_is_never_found_as_another_of_its_place() {
    the_references_output(MANY_CONSTANTS);
}

/// spec 014 FR43: `Lean.reduceBool c` and `Lean.reduceNat c` are what `c`'s compiled code computes, on `addDecl`
/// and in the kernel's queries, as in the kernel of Lean v4.34.1.
#[test]
fn native_reduction_runs_the_constant_s_compiled_code() {
    the_references_output(NATIVE);
}

/// spec 014 FR87: a proposition under 30,000 `∀`s whose body names all their variables, taken for itself
/// and for another one, gets Lean's verdicts in seconds: a key asked for at each `∀` read the rest of the
/// proposition, for some two minutes.
#[test]
fn a_chain_of_binders_is_walked_once() {
    let Some(lean) = lean() else { return };
    assert_eq!(
        run_within(&lean, MANY_BINDERS, 60, 6),
        expected(MANY_BINDERS)
    );
}

/// spec 014 FR15: with the fast kernel deciding, no declaration of Lean's tests that build
/// structures over a file's own classes and projections is rejected where the reference accepts
/// it (Dec 16: an inductive block, closed over constants earlier checks had decoded one
/// level deep, was rejected for an unknown `Quiver` and an unknown `RingHom.toFun`). Skipped when
/// Lean's sources are not in `target/lean4`.
#[test]
fn structures_over_the_files_own_constants_are_not_rejected() {
    let Some(lean) = lean() else { return };
    let Some(sources) = slean_test_env::lean_sources() else {
        return;
    };
    let tests = sources.join("tests/elab");
    for file in [
        "6123_cat_adjunction.lean",
        "projWithNestedIrrelevantFields.lean",
    ] {
        let path = tests.join(file);
        let reference = lean_test_expected(&path);
        let log = std::env::temp_dir().join(format!(
            "slean-fast-kernel-structures-{}.log",
            std::process::id()
        ));
        let _ = std::fs::remove_file(&log);
        let out = run_path_with(
            &lean,
            &path,
            LEAN_TEST_ARGS,
            &[(
                "SLEAN_LOG",
                format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
            )],
        );
        let text = std::fs::read_to_string(&log).unwrap_or_default();
        let _ = std::fs::remove_file(&log);
        assert!(!text.contains("disagreement"), "{file}:\n{text}");
        assert_eq!(out, reference, "{file}");
    }
}

/// The positions (`line:column`) of the kernel's rejections in `lean`'s output.
fn kernel_errors(out: &str) -> Vec<String> {
    out.lines()
        .filter(|l| l.contains(": error: (kernel)"))
        .filter_map(|l| {
            let rest = l.split(".lean:").nth(1)?;
            let mut it = rest.split(':');
            Some(format!("{}:{}", it.next()?, it.next()?))
        })
        .collect()
}

/// spec 014 FR15: slean-kernel decides the declarations the elaborator adds (accepted and rejected
/// ones alike, `SLEAN_LOG=fast-kernel-all` logging each), with no disagreement or panic logged,
/// inductive blocks added with the constants it generates: the output, messages included, is
/// Lean's.
#[test]
fn the_fast_kernel_checks_add_decl() {
    let Some(lean) = lean() else { return };
    let log = std::env::temp_dir().join(format!("slean-fast-kernel-{}.log", std::process::id()));
    let _ = std::fs::remove_file(&log);
    let out = run(
        &lean,
        ADD_DECL,
        &[(
            "SLEAN_LOG",
            format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
        )],
    );
    let text = std::fs::read_to_string(&log).expect("the log");
    let _ = std::fs::remove_file(&log);
    assert!(
        !text.contains("disagreement") && !text.contains("panic"),
        "{text}"
    );
    for line in [
        "slean-kernel: fkDouble fast=accept",
        "slean-kernel: fkDouble_two fast=accept",
        "slean-kernel: FkTree fast=accept",
        "slean-kernel: FkTree.size fast=accept",
        "slean-kernel: fkPair_eta fast=accept",
        "slean-kernel: FkList fast=accept",
        "slean-kernel: FkList.len fast=accept",
        "slean-kernel: fkGoodThm fast=accept",
        "slean-kernel: fkBadThm fast=reject",
        "slean-kernel: fkBadDef fast=reject",
        "slean-kernel: fkUnknown fast=reject",
    ] {
        assert!(text.contains(line), "no `{line}` in the log:\n{text}");
    }
    let lean_out = expected(ADD_DECL);
    assert_eq!(kernel_errors(&lean_out).len(), 4, "{lean_out}");
    // spec 014 FR31: Lean's verdicts at Lean's positions, in the fast kernel's words.
    assert_eq!(verdicts(&out), verdicts(&lean_out), "{out}");
}

/// spec 014 FR15: a check decodes the constants it needs when it first needs one, not the ones
/// their values name. Checking `Nat.gcd 4 6 = Nat.gcd 4 6` by `rfl` loads a few constants, and
/// the thread's store then holds little more than those slean-kernel builds terms with: decoding
/// `Nat.gcd`'s value, transitively, reaches well-founded recursion and `Nat.mod`'s.
#[test]
fn a_check_loads_only_the_constants_it_needs() {
    let Some(lean) = lean() else { return };
    let log =
        std::env::temp_dir().join(format!("slean-fast-kernel-lazy-{}.log", std::process::id()));
    let _ = std::fs::remove_file(&log);
    let out = run(
        &lean,
        LAZY,
        &[(
            "SLEAN_LOG",
            format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
        )],
    );
    let text = std::fs::read_to_string(&log).expect("the log");
    let _ = std::fs::remove_file(&log);
    assert!(out.trim().is_empty(), "{out}");
    let line = text
        .lines()
        .find(|l| l.starts_with("slean-kernel: fkLazy "))
        .unwrap_or_else(|| panic!("no fkLazy line in the log:\n{text}"));
    assert!(line.contains("fast=accept"), "{line}");
    let field = |key: &str| -> usize {
        line.split(' ')
            .find_map(|w| w.strip_prefix(key))
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(|| panic!("no {key} in {line}"))
    };
    let (loaded, held) = (field("loaded="), field("held="));
    // Besides the few the check needs, the built-ins whose shapes a literal's check reads (spec
    // 014 FR20: `Nat`, its constructors and operations, `Bool`, `String`, `Char`, `List`: 27
    // names), loaded once.
    assert!((1..=12 + 27).contains(&loaded), "{line}");
    assert!(held <= 40, "{line}");
}

/// spec 014 FR15: the quotient package: the four constants slean-kernel declares for `init_quot` are
/// added, and declarations that use them (including the reduction of `Quot.lift` on `Quot.mk`) are
/// accepted.
#[test]
fn the_fast_kernel_declares_the_quotient_package() {
    let Some(lean) = lean() else { return };
    let log =
        std::env::temp_dir().join(format!("slean-fast-kernel-quot-{}.log", std::process::id()));
    let _ = std::fs::remove_file(&log);
    let out = run(
        &lean,
        QUOT,
        &[(
            "SLEAN_LOG",
            format!("fast-kernel={0},fast-kernel-all={0}", log.display()),
        )],
    );
    let text = std::fs::read_to_string(&log).expect("the log");
    let _ = std::fs::remove_file(&log);
    assert!(
        !text.contains("disagreement") && !text.contains("panic"),
        "{text}"
    );
    for line in [
        "slean-kernel: Quot fast=accept",
        "slean-kernel: fkInd fast=accept",
        "slean-kernel: fkLift fast=accept",
    ] {
        assert!(text.contains(line), "no `{line}` in the log:\n{text}");
    }
    assert!(!out.contains("error"), "{out}");
}

/// spec 014 FR15: the fast kernel's decoding cache holds Lean objects across declarations;
/// once the imports' regions are freed (`Environment.freeRegions`, which leanchecker runs
/// between modules) none of them is touched again. `leanchecker Init` on the fast kernel crashed
/// in the cache's drop (a release read an object in an unmapped region).
#[test]
fn the_fast_kernel_forgets_freed_regions() {
    let Some(lean) = lean() else { return };
    let checker = lean.with_file_name("leanchecker");
    // (Lean's leanchecker finds its library by running `lean --print-prefix`: the toolchain's `lean` goes first on PATH.)
    let bin = lean.parent().expect("the toolchain's bin").to_path_buf();
    let path = std::env::join_paths(std::iter::once(bin).chain(std::env::split_paths(
        &std::env::var_os("PATH").unwrap_or_default(),
    )))
    .expect("a PATH");
    for module in ["Init.Prelude", "Init.Core"] {
        let out = users_command(&checker)
            .arg(module)
            .env("PATH", &path)
            .output()
            .expect("run leanchecker");
        assert!(
            out.status.success(),
            "leanchecker {module}: {:?}\n{}{}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// spec 014 FR31: a declaration or an inductive block whose check runs past the heartbeat limit is a
/// deterministic timeout, as Lean's kernel reports it (`fib_big`, and a field's type that reduces `fib
/// 10000`; Lean's tests/elab/kernel_maxheartbeats), and one that ends in time its rejection
/// (`fib_small`). The two kernels count other steps (FR39); these are far on either side.
#[test]
fn a_report_past_the_heartbeat_limit_is_a_deterministic_timeout() {
    let Some(lean) = lean() else { return };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-heartbeats-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        HEARTBEATS,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    assert_eq!(nbe, expected(HEARTBEATS));
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census_lines(&census) {
        assert!(!l.contains("fib_") && !l.contains("census: T "), "{census}");
    }
}

/// spec 014 FR15: under `diagnostics`, the evaluation-based kernel checks a declaration and counts
/// the definitions it unfolds, which `[kernel]` counters report (its own counts, spec 001 DEC-6:
/// Lean's tests/elab/ack and structuralNamedF), and a rejection is reported by the check that
/// decides (FR31); the elaborator's counters are the reference's, and no declaration is left
/// undecided.
#[test]
fn diagnostics_count_the_kernel_s_unfoldings() {
    let Some(lean) = lean() else { return };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-diagnostics-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        DIAGNOSTICS,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    let simp = |s: &str| -> Vec<String> {
        s.lines()
            .filter(|l| l.contains("[simp]"))
            .map(str::to_string)
            .collect()
    };
    assert_eq!(simp(&nbe), simp(&expected(DIAGNOSTICS)), "{nbe}");
    for line in [
        "[kernel] OfNat.ofNat ↦ ",
        "[kernel] fib._f ↦ ",
        "(kernel) declaration type mismatch, 'fib_bad'",
    ] {
        assert!(nbe.contains(line), "{nbe}");
    }
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census_lines(&census) {
        assert!(!l.contains("diagnostics"), "{census}");
    }
}

/// spec 014 FR15, FR29, FR78: a projection index past any structure's fields is an invalid projection, as Lean reports
/// it, in the queries and in the declaration, however large it is, and one that a reduction makes is given back: Lean's
/// output, and no query left to it.
#[test]
fn projection_indices_past_32_bits_are_invalid_projections() {
    let Some(lean) = lean() else { return };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-big-projections-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        BIG_PROJECTIONS,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    assert_eq!(nbe, expected(BIG_PROJECTIONS));
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    assert_eq!(census_lines(&census).count(), 0, "{census}");
}

/// spec 014 FR9, FR31: an inductive block whose constructor's type is ill-typed is rejected by
/// the check that decides, the block checker (Aeneas' Data/ListN.lean's case: the type names the
/// block's own type, which the check declares), where Lean's kernel rejects it and with Lean's
/// exception, its terms included: the reference's diagnostics.
#[test]
fn an_inductive_blocks_rejection_is_the_deciding_checks() {
    let Some(lean) = lean() else { return };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-exception-env-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        EXCEPTION_ENV,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    let reference = expected(EXCEPTION_ENV);
    assert_eq!(nbe.trim_end(), reference.trim_end(), "{nbe}");
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census_lines(&census) {
        assert!(!l.contains("reject"), "{census}");
    }
}

/// spec 014 FR29, FR31: with LEAN_NAT_MAX_SIZE=16, the numerals a `Kernel.whnf` computes are
/// bounded as Lean's kernel bounds them, refused with its messages, and a numeral past a machine
/// word is given back: the reference's output, and no query left to it.
#[test]
fn numerals_are_bounded_as_lean_bounds_them() {
    let Some(lean) = lean() else { return };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-nat-size-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        NAT_SIZE,
        &[
            ("LEAN_NAT_MAX_SIZE", "16".into()),
            ("SLEAN_LOG", format!("fast-kernel-all={}", log.display())),
        ],
    );
    let reference = expected(NAT_SIZE);
    assert_eq!(nbe, reference);
    for line in [
        "18446744073709551616",
        "refused a `Nat` numeral because its size exceeds the maximum",
        "refused to evaluate `Nat.pow` because the result would exceed",
        "does not fit in a 32-bit unsigned integer",
    ] {
        assert!(nbe.contains(line), "{nbe}");
    }
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census_lines(&census) {
        assert!(!l.contains("Kernel."), "{census}");
    }
}

/// spec 014 FR31: with LEAN_NAT_MAX_SIZE below a machine word, the evaluation-based kernel refuses
/// every numeral as Lean's kernel does, a small one included (one written in a declaration, the
/// results of `Nat.succ`, `Nat.add`, `Nat.sub` and `Nat.mul`), and the variable is read as Lean
/// reads it (`strtoull`): white space and a sign before the digits are taken, anything after them
/// leaves the default, a negative number wraps around. A power and a shift are refused by their operands'
/// sizes, whatever the result's. Stock Lean v4.36.0's output under each value.
#[test]
fn small_numerals_are_bounded_as_lean_bounds_them() {
    let Some(lean) = lean() else { return };
    let refused = expected(NAT_TINY);
    assert_eq!(refused.lines().count(), 5, "{refused}");
    for (value, out) in [
        ("4", refused.as_str()),
        (" 4", refused.as_str()),
        ("+4", refused.as_str()),
        ("4 ", ""),
        ("x", ""),
        ("-1", ""),
        ("99999999999999999999", ""),
    ] {
        let got = run(&lean, NAT_TINY, &[("LEAN_NAT_MAX_SIZE", value.into())]);
        assert_eq!(got, out, "LEAN_NAT_MAX_SIZE={value:?}");
    }
    let got = run(&lean, NAT_OPERANDS, &[("LEAN_NAT_MAX_SIZE", "9".into())]);
    assert_eq!(got, expected(NAT_OPERANDS));
}

/// spec 014 FR15, FR31: a declaration with a term nested past the scope's recursion depth is
/// `deepRecursion`, and one within it accepted, as the reference does (Lean's
/// tests/elab/kernelMaxRecDepth), from the evaluation-based kernel's check: none left to another.
#[test]
fn a_declaration_past_the_recursion_depth_is_deep_recursion() {
    let Some(lean) = lean() else { return };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-depth-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        DEPTH,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    let reference = expected(DEPTH);
    assert_eq!(nbe, reference);
    assert!(nbe.contains("(kernel) deep recursion detected"), "{nbe}");
    assert!(
        nbe.contains("'deepEnough' does not depend on any axioms"),
        "{nbe}"
    );
    let census = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    for l in census_lines(&census) {
        assert!(
            !l.contains("tooDeep") && !l.contains("deepEnough"),
            "{census}"
        );
    }
}

/// spec 014 FR31: a term is `deepRecursion` where Lean's kernel's own calls are past the limit, not
/// where it is only nested as deep: chains of 100,000 `let`s, lambdas and function types, which
/// Lean checks in one call each, are accepted, and nested arguments and functions, and terms met
/// before, one step under the limit are accepted and at it refused, for two values of
/// `maxRecDepth`: Lean's output. The count ends at the limit: on 6,000 `let`s and lambdas, each
/// under one of the other kind, going on to the end took 90 s and 12 GB, Lean's kernel 14 s. (The memory
/// tells: the time depends on what else the machine does.)
#[test]
fn deep_recursion_is_counted_as_lean_counts_it() {
    let Some(lean) = lean() else { return };
    assert_eq!(
        run_within(&lean, DEPTH_COUNT, 900, 10),
        expected(DEPTH_COUNT)
    );
}

/// spec 014 FR31: the calls that reduce, compare and infer are counted as Lean's kernel counts them: for
/// 28 ways to get them inside one another, the largest size that it accepts at two values of
/// `maxRecDepth` is Lean's, to the last one. And a partial or an unsafe definition: one whose check has
/// no end is refused by the count, and one whose parts are shared is checked once for each part. (In
/// 1.17.0 the second didn't finish in a minute: what was found of a term that names the definition itself
/// wasn't kept. The first was refused there too, after 4 to 6 s and with 4.8 GB.)
#[test]
fn deep_recursion_is_raised_at_lean_s_own_edge() {
    let Some(lean) = lean() else { return };
    assert_eq!(
        run_within(&lean, DEPTH_EDGES, 300, 10),
        expected(DEPTH_EDGES)
    );
}

/// spec 014 FR94: how much stack the threads have, which `lean --tstack` and `LEAN_STACK_SIZE_KB` say,
/// changes no answer of the kernel's: with 8 MiB and with 64 MiB, `Meta`'s questions, declarations and
/// inductive types, those that recurse deeper than that too, get what stock Lean says of them, its
/// exceptions with their terms. (`Kernel.check` of `1 + 2` was "deep recursion" on 64 MiB, and with it
/// `grind` on a goal with a decimal number, in a project that builds with `--tstack=65536`.)
#[test]
fn the_answers_do_not_depend_on_the_threads_stack() {
    let Some(lean) = lean() else { return };
    for file in [
        SMALL_STACK,
        QUERIES,
        EXCEPTIONS,
        EXCEPTION_ENV,
        INNER_EXCEPTIONS,
        MUTUAL_BLOCK,
        UNSAFE_BLOCKS,
        UNCHECKED_INDUCTIVES,
        DEPTH,
    ] {
        let reference = expected(file);
        assert_eq!(run(&lean, file, &[]), reference, "{file}");
        for kib in ["8192", "65536"] {
            let got = run(&lean, file, &[("LEAN_STACK_SIZE_KB", kib.into())]);
            assert_eq!(got, reference, "{file} with {kib} KiB");
        }
    }
}

/// spec 014 FR41: a theorem that computes with a definition its own check rejects gives Lean's two
/// errors, in seconds and under 6 GiB: no check computes with the definition. (The theorem's was made
/// ahead of time on another thread, against an environment that held the definition once it was
/// submitted, while both waited behind a slow theorem: it took 20 GB, and the process ended.)
#[test]
fn a_check_never_computes_with_a_definition_no_check_accepted() {
    let Some(lean) = lean() else { return };
    assert_eq!(
        run_within(&lean, WRONG_RECURSION, 60, 6),
        expected(WRONG_RECURSION)
    );
}

/// spec 014 FR88: a check of an axiom applied to 300,000 arguments, one whose stuck term takes 100,000
/// arguments, one after another, and one that extends each of 60,000 such terms in two ways answer as
/// Lean's kernel does, in seconds and under 6 GiB: with each environment and each term's arguments
/// copied whole, they took over 250 GB, 20 GB and 14 GB.
#[test]
fn arguments_and_environments_are_shared_not_copied() {
    let Some(lean) = lean() else { return };
    assert_eq!(
        run_within(&lean, MANY_ARGUMENTS, 60, 6),
        expected(MANY_ARGUMENTS)
    );
}

/// spec 014 FR31: a declaration that names a constant added with a `sorry` type (after its own
/// rejection) is rejected with an exception that holds that `sorry`, as Lean's does, so the
/// elaborator leaves the error out: Lean's output (Lean's tests/elab/issue14484), not the fast
/// kernel's message for `fromOpq` and `fromOpqThm`, which both kernels reject. A numeral refusal (Lean's `other`, which holds no
/// term) is reported beside an earlier error's `sorry`, as Lean reports it (`refusedBesideSorry`).
#[test]
fn a_rejection_after_an_earlier_errors_sorry_is_left_out() {
    let Some(lean) = lean() else { return };
    let log = std::env::temp_dir().join(format!(
        "slean-fast-kernel-sorry-{}.log",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&log);
    let nbe = run(
        &lean,
        SORRY,
        &[("SLEAN_LOG", format!("fast-kernel-all={}", log.display()))],
    );
    let text = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    assert_eq!(verdicts(&nbe), verdicts(&expected(SORRY)), "{nbe}");
    assert!(
        nbe.contains("(kernel) the kernel refused to evaluate `Nat.pow`"),
        "{nbe}"
    );
    for name in ["fromOpq", "fromOpqThm"] {
        assert!(
            text.contains(&format!("slean-kernel: {name} fast=reject")),
            "{name}: {text}"
        );
    }
}

/// spec 014 FR31: the exceptions Lean's kernel throws on the terms it checks carry its terms and
/// local context on `addDecl`. This covers an argument of another type (closed, under a binder, under
/// a `let`, a dependent function's type, a shadowed variable's `x✝`), an application of a
/// non-function, a binder's and a `let`'s type that is not a type, a projection past the fields and a
/// `let` value of another type. Each prints as stock Lean v4.36.0 prints it, and a program sees the
/// exception's kind. Until this, those rejections printed only the header line (`(kernel) application
/// type mismatch`).
#[test]
fn an_exception_on_the_checked_terms_prints_lean_s_terms() {
    let Some(lean) = lean() else { return };
    assert_eq!(
        run(&lean, INNER_EXCEPTIONS, &[]),
        expected(INNER_EXCEPTIONS)
    );
}

/// spec 014 FR31, FR29: what a `Kernel.Exception` holds is Lean's: its kind (`unknownConstant` and
/// `alreadyDeclared` for every declaration), its message, its environment and its local context, for
/// declarations, blocks of definitions, inductive types and questions; and `Kernel.whnf`, `Kernel.check`
/// and `Kernel.isDefEq` answer about metavariables and variables of no binder as Lean's.
#[test]
fn the_kernel_s_exceptions_hold_what_lean_s_hold() {
    output_is_lean_s("kernel_exceptions.lean");
}

/// spec 014 FR31: a refusal is the kind of exception Lean's kernel throws, whichever part of slean's
/// kernel finds it: 48 declarations and questions, the names each exception carries among them.
#[test]
fn a_refusal_is_the_kind_of_exception_lean_throws() {
    output_is_lean_s("fast_kernel_refusal_kinds.lean");
}

/// spec 014 FR29: the bound variables of `Kernel.whnf`'s answer have the names Lean's have: of two terms
/// that differ in them alone, the first one reduced decides the names of both.
#[test]
fn the_bound_variables_of_an_answer_have_lean_s_names() {
    output_is_lean_s("kernel_query_names.lean");
}

/// spec 014 FR29: a recursor of `K`'s kind takes a proof for its type's constructor, but not where an index of that type has a metavariable, which can
/// be any term: 15 questions, with a metavariable as an index, in one, as a parameter, as a level, as the proof itself. (adversarial-tests, Dec 29, 2026: three of
/// them were answered as if it weren't there.)
#[test]
fn k_leaves_a_proof_whose_type_has_a_metavariable() {
    output_is_lean_s("kernel_query_k.lean");
}

/// spec 014 FR29: the same in a block of `unsafe` definitions, where the check of one unfolds a later one, whose value has a metavariable that nobody has looked at yet: ten
/// cases, some with it in a function's body or domain, a `let` or metadata. The block is refused in each, but by which exception goes by this. (kernel-perf, Dec 29, 2026.)
#[test]
fn k_leaves_such_a_proof_in_a_block_too() {
    output_is_lean_s("kernel_query_k_in_a_block.lean");
}

/// spec 014 FR29: a metavariable and a variable of no binder are no free variables to Lean's kernel, which
/// computes the numbers of a comparison that holds one. Taken for free variables, they had the numbers
/// counted up one by one instead (10,000,000,000 is never reached), and another part of the terms refused
/// first. The variables of an exception's local context are Lean's too, around a variable of no binder.
#[test]
fn numbers_are_computed_around_a_metavariable() {
    const FILE: &str = "kernel_query_numbers.lean";
    let Some(lean) = lean() else { return };
    assert_eq!(run_within(&lean, FILE, 300, 6), expected(FILE));
}

/// The test files of spec 014 FR83, `conversion_<name>.lean`: each prints one line a declaration, its
/// label and the kernel's verdict, and `<file>.expected` holds what stock Lean v4.36.0 prints.
const CONVERSIONS: [&str; 8] = [
    "recursors",
    "remembered",
    "projections",
    "closed",
    "lazy_delta",
    "shared",
    "turned",
    "left",
];

/// The verdict (`accept` or `reject`) `lean`'s kernel gives declaration `label` of `conversion_<name>.lean`.
fn conversion_verdict(lean: &PathBuf, name: &str, label: &str) -> String {
    let out = run(lean, &format!("conversion_{name}.lean"), &[]);
    out.lines()
        .find_map(|l| l.strip_prefix(label)?.strip_prefix(": "))
        .unwrap_or_else(|| panic!("no verdict on {label}:\n{out}"))
        .to_string()
}

/// spec 014 FR83: on declarations whose verdict depends on the order in which definitional equality
/// compares two terms (a proof that reduces on one side and is stuck on the other), the kernel's
/// verdicts are stock Lean's, what it accepts and what it rejects alike.
#[test]
fn conversion_verdicts_are_lean_s() {
    let Some(lean) = lean() else { return };
    let mut differs = String::new();
    let mut seen = 0;
    for name in CONVERSIONS {
        let file = format!("conversion_{name}.lean");
        let (lean_s, ours) = (expected(&file), run(&lean, &file, &[]));
        assert_eq!(
            lean_s.lines().count(),
            ours.lines().count(),
            "{file}:\n{ours}"
        );
        for (want, got) in lean_s.lines().zip(ours.lines()) {
            seen += 1;
            if want != got {
                differs.push_str(&format!("{name} {want}\n"));
            }
        }
    }
    assert_eq!(seen, 806);
    assert_eq!(
        differs, "",
        "Lean's verdicts on the declarations that differ"
    );
}

/// `lean`'s verdicts on `conversion_<name>.lean` are Lean's.
fn verdicts_are_lean_s(name: &str) {
    let Some(lean) = lean() else { return };
    let file = format!("conversion_{name}.lean");
    assert_eq!(run(&lean, &file, &[]), expected(&file), "{file}");
}

/// What `lean` prints on the test's `file` is what Lean prints.
fn output_is_lean_s(file: &str) {
    let Some(lean) = lean() else { return };
    assert_eq!(run(&lean, file, &[]), expected(file), "{file}");
}

/// spec 014 FR101: a chain of successors that has no end ends as in Lean's kernel, `deep recursion` where nothing else bounds
/// it and `deterministic timeout` where heartbeats do: a term that is the successor of itself, a constant that is, and one
/// that goes on with another value each time.
#[test]
fn a_chain_of_successors_without_an_end_ends() {
    output_is_lean_s("endless_successors.lean");
}

/// spec 014 FR101: a comparison in which a definition unfolds to itself, by itself or through another one, ends as in Lean's kernel: where the heartbeats are
/// used up, and where it's cancelled. (Without the step that each unfolding counts, this test would not end, so it's stopped after a minute.)
#[test]
fn a_definition_that_unfolds_to_itself_ends() {
    let Some(lean) = lean() else { return };
    let file = "endless_unfolding.lean";
    assert_eq!(run_within(&lean, file, 60, 4), expected(file), "{file}");
}

/// spec 014 FR87: two terms that end in one part are one, as in Lean's kernel: a constant that isn't there is the same twice,
/// 30,000 terms deep as well, and another number is another one.
#[test]
fn a_part_that_terms_share_is_not_looked_into() {
    output_is_lean_s("shared_tails.lean");
}

/// spec 014 FR84, FR29: metadata is part of a term, as in Lean's kernel, which looks through it at the
/// head of a term it reduces: 14 declarations whose verdict depends on it, and what `Kernel.whnf`,
/// `Kernel.check` and `Kernel.isDefEq` answer, their metadata included.
#[test]
fn metadata_is_part_of_a_term() {
    output_is_lean_s("kernel_metadata.lean");
}

/// spec 014 FR9, FR84: inductive declarations get Lean's verdicts, its messages and its recursors, to
/// the names and the metadata: fields and types that compute by a theorem, `unsafe` blocks, nested
/// occurrences that differ in metadata alone, names declared already or twice.
#[test]
fn inductive_declarations_get_lean_s_answers() {
    output_is_lean_s("inductive_fields.lean");
}

/// spec 014 FR85: what a declaration compared before decides what it compares after, as in Lean's
/// kernel, whose `whnf_core` answers from its cache in both its forms, and nothing another declaration
/// compared does: the declarations of conversion_history.lean get Lean's verdicts all in one file and
/// one file each.
#[test]
fn a_verdict_depends_on_the_declaration_s_own_history_alone() {
    verdicts_are_lean_s("history");
    let Some(lean) = lean() else { return };
    let file = "conversion_history.lean";
    let want = expected(file);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let lines: Vec<&str> = want.lines().collect();
    std::thread::scope(|s| {
        for _ in 0..8 {
            s.spawn(|| {
                while let Some(line) =
                    lines.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                {
                    let (label, _) = line.split_once(':').expect("a label and its verdict");
                    let ours = run(&lean, file, &[("PROBE_ONLY", label.to_string())]);
                    assert_eq!(ours.trim_end(), *line, "alone in its file");
                }
            });
        }
    });
}

/// spec 014 FR85: a binder entered again has a new variable, as in Lean's kernel: what was found about
/// the body under the last one (a pair equal, a projection reduced in full) does not answer for it.
#[test]
fn a_binder_entered_again_has_a_new_variable() {
    verdicts_are_lean_s("binders");
}

/// spec 014 FR85: a variable is no other binder's once it is closed: a line for each place of slean's
/// kernel that closes one and goes on, and issue #30's proof of `False` in all its forms. Stock Lean 4.33.1
/// to 4.37.0 print the same.
#[test]
fn a_closed_variable_is_no_other_binder_s() {
    output_is_lean_s("closed_variables.lean");
}

/// spec 014 FR86: an argument's whole type is inferred before it is compared with its function's domain,
/// as in Lean's kernel: what the argument's body reduced decides that comparison.
#[test]
fn an_argument_is_inferred_before_its_type_is_compared() {
    verdicts_are_lean_s("infer");
}

/// spec 014 FR86: the steps of Lean's kernel that change nothing by themselves are taken all the same,
/// where it takes them: a comparison after them sees what they found.
#[test]
fn a_step_that_settles_nothing_is_taken_as_lean_s_kernel_takes_it() {
    verdicts_are_lean_s("order");
}

/// spec 014 FR87: what was found about a term, reduced or equal to another, is found again where the
/// term stands under other binders, with its binders named otherwise, or with a part of it come from an
/// argument.
#[test]
fn what_was_found_about_a_term_is_found_wherever_it_stands() {
    verdicts_are_lean_s("terms");
}

/// spec 014 FR85: one theorem given to the kernel again and again gets one verdict, though it names a
/// constant whose value takes thousands of steps (kept from the third check on, the value's fields
/// were no longer as the constant's definition writes them, and the comparison failed).
#[test]
fn a_theorem_checked_again_gets_the_same_verdict() {
    verdicts_are_lean_s("kept");
}

/// spec 014 FR83: a definition unfolded 0 to 100 times in one declaration gives its last comparison
/// Lean's verdict each time (past 31, a rule derived for it lost how its argument was written, and
/// the comparison failed).
#[test]
fn a_definition_means_the_same_however_often_it_unfolds() {
    verdicts_are_lean_s("hot");
}

/// spec 014 FR83: a pair one comparison found equal is equal under `eagerReduce` too, as Lean's
/// `quick_is_def_eq` reads `succeeded_before` in every mode: `⟨Eq.refl t, eagerReduce _ (Eq.refl
/// t)⟩ : t = s ∧ t = s` is accepted (rejected before: a comparison under `eagerReduce` read none of
/// what was found before), and `⟨eagerReduce _ (Eq.refl t), Eq.refl t⟩`, whose first comparison is
/// made under `eagerReduce`, is rejected.
#[test]
fn a_pair_found_equal_answers_under_eager_reduce() {
    let Some(lean) = lean() else { return };
    let verdict = |label| conversion_verdict(&lean, "projections", label);
    assert_eq!(verdict("plain_then_eager"), "accept");
    assert_eq!(verdict("eager_then_plain"), "reject");
}

/// spec 014 FR83: lazy delta reduction compares the arguments of a common head before it unfolds only
/// for a regular definition, as Lean's (`d_t->get_hints().is_regular()`): `go p =?= go q`, `go` a
/// definition of opaque hints that recurses on a proof, unfolds and differs (accepted before, by its
/// arguments), where the same definition of regular hints is equal by them.
#[test]
fn the_arguments_of_a_head_of_opaque_hints_are_not_compared_first() {
    let Some(lean) = lean() else { return };
    let verdict = |label| conversion_verdict(&lean, "recursors", label);
    assert_eq!(verdict("same_opaque_hints"), "reject");
    assert_eq!(verdict("same_regular_def"), "accept");
}
