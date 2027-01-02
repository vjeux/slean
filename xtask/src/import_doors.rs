//! spec 043 FR34: who reaches what an environment has of its imports.
//!
//! A module's record has what its run asked its imports (`proofs/ChangedNames.lean`). It's right only while each
//! function that gets at the imports' constants, at a module's data or at its part of a table does what the proof says
//! of it: it notes the name that it asks for, it asks for one module's part as a whole, or it looks at what no edit
//! changes for a module that stays. So each such function stands in the proof's table of the code, with the digits that it was read with (spec
//! 003 FR35), and this check is red for one that doesn't.
//!
//! The same holds for each function that notes a question ([`NOTES`]): with its digits in the table, nobody takes a
//! note out unseen.
//!
//! It goes by the names of the accessors ([`ACCESSORS`], [`FUNCTIONS`], [`TABLES`]) in the crates' sources, tests left
//! out. A type can't do that alone: an object of Lean's is a constructor with fields for whoever takes it apart. Who
//! does that by hand isn't seen here.

use crate::one_answer::only_for_tests;
use crate::proof_check::{Tie, ties};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use syn::visit::{self, Visit};

/// The proof whose table has them.
const PROOF: &str = "proofs/ChangedNames.lean";

/// The accessors of what an environment has of its imports: every constant, the module of each name, a module's data,
/// what its files are, each module's part of a table; and of a theorem's constant the proof, without a note.
const ACCESSORS: &[&str] = &[
    "constants_unrecorded",
    "update_constants_unrecorded",
    "with_constants_unrecorded",
    "imported_extra_consts",
    "with_imported_extra_consts",
    "update_imported_extra_consts",
    "module_data",
    "regions",
    "imported_entries",
    "imported_module_entries",
    "value_unrecorded",
];

/// The functions that hand it on as it is. (Whoever calls one says what it asked for.)
const FUNCTIONS: &[&str] = &[
    "all_constants",
    "constants_up_to",
    "imported_module_entries",
    "imported_module_ir_entries",
    "imported_ir_entries",
    "imported_olean_entries",
    "is_tagged_in",
    "reducibility_status_in",
    "decl_of_entries",
    "names_taken",
    "read_ir_parts_of_mod",
    "package_modules",
];

/// The tables whose state has every module's entries, by the ends of their paths.
const TABLES: &[&str] = &[
    "NAMESPACES_EXT",
    "CLASS_EXTENSION",
    "matcher_info::EXTENSION",
    "EXPORTED_AXIOMS_EXT",
];

/// What looks a name up in the imports' trees of constants (Lean 4.37), or goes through them, by the ends of their paths.
const TREES: &[&str] = &[
    "const_trie::find",
    "const_trie::find_val",
    "const_trie::find_cached",
    "const_trie::find_entry",
    "const_trie::find_mod_idx",
    "const_trie::fold",
    "const_trie::fold_entries",
];

/// Whose a read of modules' files is, where it isn't a program's (`Whose`): nobody says that of one without being in the table. A program's says itself to those who hold what a
/// run has seen, and who imports has to give one of the three (`fs_view::begin_import`).
///
/// (Until Dec 30, 2026 each of Lean's functions that import said it for itself, or forgot to, and this check knew nothing of it.)
const READERS: &[&str] = &[
    "Whose::Sleans",
    "Whose::TheFiles",
    // (these read what somebody else has asked for, and say nothing of it)
    "read_module_data_parts_own",
    "region::read",
    "pack_read::find",
    "pack_read::read",
    "find_olean_own",
    "find_olean_on",
    "root_on",
    "find_root_seen",
    "open_pack",
    "fs_view::begin_import_in",
    "fs_view::begins_once_more",
];

/// What notes a question, by the ends of their paths; in the source of `asked` itself ([`ASKED`]) by their names alone.
const NOTES: &[&str] = &[
    "asked::name",
    "asked::code_of",
    "asked::proof_of",
    "asked::constant_given",
    "looks_into_a_proof",
    "asked::by_code",
    "asked::for_all_runs",
    "asked::space",
    "asked::place_of",
    "asked::all_ending_as",
    "asked::all_ending_in",
    "asked::table_of",
    "asked::everything",
    "asked::met_the_limit",
    "asked::counted",
    "asked::count_read",
    "asked::count_taken",
    "asked::outside",
    "asked::as_well",
    "asked::so_far",
    "asked::take",
    "Run::begins",
    "observe::own",
    "observe::for_lean",
    "observe::for_nobody",
    "raw_fields::given_a_tree",
    "observe::counted",
    "observe::goes_through",
    "observe::is_told_of",
    "observe::set_whole",
    "given_state",
    "given_whole",
    "asked_table",
    "asked_for_table",
];

const ASKED: &str = "engines/slean-rt/src/containers/asked.rs";

/// What makes no module, so that none of its questions is one of a module's run, and where that is.
const NO_RUN: &[(&str, &str)] = &[
    ("the REPL", "engines/slean-driver/src/repl"),
    ("`leanchecker`", "ports/slean-frontend/src/leanchecker"),
    // (it makes the code that a module's `lean` left to it, whose record says so)
    ("`leanir`", "ports/slean-frontend/src/leanir"),
    ("`lake`'s own commands", "ports/slean-lake/src/cli"),
    ("`lean4export`", "ports/slean-leanexport/src"),
    (
        "`SLEAN_LOG=import-census`",
        "ports/slean-lean/src/env/import_census.rs",
    ),
];

/// What's asked right behind `constants_unrecorded` about one name: `ConstMapExt` notes itself what it doesn't find
/// (the proof has it).
const BY_NAME: &[&str] = &["imported_get", "imports", "find", "find_prime", "contains"];

/// It has methods of the same names for the same map that note nothing: where a source has it, nobody sees here whose
/// they are.
const NOTES_NOTHING: &str = "SMapExt";

/// What's asked right behind an accessor and is no question to the imports: the file's own constants, or the address
/// alone.
const FREE: &[(&str, &[&str])] = &[
    ("constants_unrecorded", &["insert"]),
    ("constants_unrecorded", &["local"]),
    ("constants_unrecorded", &["map2"]),
    ("constants_unrecorded", &["imported_obj", "addr"]),
    ("constants_unrecorded", &["as_obj", "addr"]),
    ("imported_extra_consts", &["as_obj", "addr"]),
    ("module_data", &["as_obj", "addr"]),
];

/// Where a function goes through a door.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Through {
    /// `name`, or `Type::name` for one of a type's: the function, the outermost one, or the static whose value has it.
    of: String,
    door: String,
    line: usize,
}

#[derive(Default)]
struct Find {
    /// Whether a question by name notes itself in this source ([`NOTES_NOTHING`]).
    notes: bool,
    /// Whether it's [`ASKED`].
    is_asked: bool,
    within: Vec<String>,
    of: Option<String>,
    at: BTreeSet<Through>,
}

impl Find {
    fn note(&mut self, door: &str, at: &syn::Ident) {
        let of = (self.of.clone()).unwrap_or_else(|| "outside any function".to_string());
        let (door, line) = (door.to_string(), at.span().start().line);
        self.at.insert(Through { of, door, line });
    }

    /// `name` is one of `of`, if it is.
    fn door(&mut self, name: &syn::Ident, of: &[&str]) {
        if let Some(door) = of.iter().find(|d| name == **d) {
            self.note(door, name);
        }
    }

    /// A path of these parts: the last is what's named. (One part alone can be a variable.)
    fn path(&mut self, parts: &[&syn::Ident], alone: bool) {
        let Some(last) = parts.last() else {
            return;
        };
        self.door(last, FUNCTIONS);
        if parts.len() > 1 || alone {
            self.door(last, ACCESSORS);
        }
        let texts: Vec<String> = parts.iter().map(|i| i.to_string()).collect();
        let path = format!("::{}", texts.join("::"));
        let is_it = |end: &&&str| {
            let own = end.strip_prefix("asked").filter(|_| self.is_asked);
            path.ends_with(&format!("::{end}")) || own.is_some_and(|own| path == own)
        };
        let all = TABLES.iter().chain(READERS).chain(TREES).chain(NOTES);
        if let Some(end) = all.into_iter().find(is_it) {
            self.note(end, last);
        }
    }

    /// The tokens of a macro's call, which nobody reads as an expression.
    fn in_tokens(&mut self, tokens: proc_macro2::TokenStream) {
        use proc_macro2::TokenTree::{Group, Ident, Punct};
        let mut parts = Vec::new();
        let mut colons = 0;
        // (`static X`, as a macro declares it, is nobody's question)
        let mut declares = false;
        for t in tokens {
            let goes_on = colons == 2;
            colons = match &t {
                Punct(p) if p.as_char() == ':' => colons + 1,
                _ => 0,
            };
            if colons == 0 && !goes_on {
                self.path(&parts.iter().collect::<Vec<_>>(), true);
                parts.clear();
            }
            let was = std::mem::take(&mut declares);
            match t {
                Ident(i) if i == "static" => declares = true,
                Ident(i) if !was => parts.push(i),
                Group(g) => self.in_tokens(g.stream()),
                _ => {}
            }
        }
        self.path(&parts.iter().collect::<Vec<_>>(), true);
    }

    /// Goes through the function `name`, unless it's only for tests.
    fn function(&mut self, name: &syn::Ident, attrs: &[syn::Attribute], go: impl Fn(&mut Find)) {
        if only_for_tests(attrs) {
            return;
        }
        let ty = self.within.last().filter(|ty| !ty.is_empty());
        let of = ty.map_or(name.to_string(), |ty| format!("{ty}::{name}"));
        let is_outer = self.of.is_none();
        self.of.get_or_insert(of);
        go(self);
        if is_outer {
            self.of = None;
        }
    }

    /// Where `e` is one of [`FREE`] or [`BY_NAME`]: the call of the accessor in it, and what's called behind that.
    fn free<'e>(
        &self,
        mut e: &'e syn::Expr,
    ) -> Option<(&'e syn::Expr, Vec<&'e syn::ExprMethodCall>)> {
        let whole = e;
        let by_name = BY_NAME.iter().filter(|_| self.notes);
        let by_name = by_name.map(|m| ("constants_unrecorded", std::slice::from_ref(m)));
        FREE.iter()
            .copied()
            .chain(by_name)
            .find_map(|(door, then)| {
                e = whole;
                let mut behind = Vec::new();
                for name in then.iter().rev() {
                    let syn::Expr::MethodCall(m) = e else {
                        return None;
                    };
                    if m.method != name {
                        return None;
                    }
                    behind.push(m);
                    e = &m.receiver;
                }
                let is_door = matches!(e, syn::Expr::MethodCall(m) if m.method == door);
                is_door.then_some((e, behind))
            })
    }
}

impl<'a> Visit<'a> for Find {
    fn visit_item_impl(&mut self, i: &'a syn::ItemImpl) {
        if only_for_tests(&i.attrs) {
            return;
        }
        let ty = match &*i.self_ty {
            syn::Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
            _ => None,
        };
        self.within.push(ty.unwrap_or_default());
        visit::visit_item_impl(self, i);
        self.within.pop();
    }

    fn visit_item_mod(&mut self, m: &'a syn::ItemMod) {
        if !only_for_tests(&m.attrs) {
            visit::visit_item_mod(self, m);
        }
    }

    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        self.function(&f.sig.ident, &f.attrs, |find| visit::visit_item_fn(find, f));
    }

    fn visit_item_static(&mut self, s: &'a syn::ItemStatic) {
        self.function(&s.ident, &s.attrs, |find| visit::visit_item_static(find, s));
    }

    fn visit_item_const(&mut self, c: &'a syn::ItemConst) {
        self.function(&c.ident, &c.attrs, |find| visit::visit_item_const(find, c));
    }

    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        self.function(&f.sig.ident, &f.attrs, |find| {
            visit::visit_impl_item_fn(find, f)
        });
    }

    fn visit_expr(&mut self, e: &'a syn::Expr) {
        match self.free(e) {
            // (whom it's asked of, and with what, is gone through as ever)
            Some((syn::Expr::MethodCall(door), behind)) => {
                let args = behind.iter().flat_map(|m| &m.args).chain(&door.args);
                args.for_each(|a| self.visit_expr(a));
                self.visit_expr(&door.receiver);
            }
            _ => visit::visit_expr(self, e),
        }
    }

    fn visit_expr_method_call(&mut self, m: &'a syn::ExprMethodCall) {
        self.door(&m.method, ACCESSORS);
        visit::visit_expr_method_call(self, m);
    }

    fn visit_field_pat(&mut self, f: &'a syn::FieldPat) {
        // (`{ module_data, .. }` of anybody's structure is as good as that: one of Lean's objects' views has the same
        // names. `{ x: _, .. }` leaves it.)
        if let (syn::Member::Named(name), false) = (&f.member, matches!(*f.pat, syn::Pat::Wild(_)))
        {
            self.door(name, ACCESSORS);
        }
        visit::visit_field_pat(self, f);
    }

    fn visit_path(&mut self, p: &'a syn::Path) {
        let parts: Vec<&syn::Ident> = p.segments.iter().map(|s| &s.ident).collect();
        self.path(&parts, false);
        visit::visit_path(self, p);
    }

    fn visit_macro(&mut self, m: &'a syn::Macro) {
        self.in_tokens(m.tokens.clone());
    }

    /// What Lean's own callers of a port give it stands in its attribute (`given(whose = ..)`).
    fn visit_attribute(&mut self, a: &'a syn::Attribute) {
        if let syn::Meta::List(its) = &a.meta {
            self.in_tokens(its.tokens.clone());
        }
    }

    fn visit_item_use(&mut self, _: &'a syn::ItemUse) {}
}

/// Where the functions of `text`, the source of Rust's at `file`, go through a door.
fn through_doors(file: &str, text: &str) -> Result<BTreeSet<Through>, String> {
    let is_asked = file == ASKED;
    let file =
        syn::parse_file(text).map_err(|e| format!("not Rust: {e} ({:?})", e.span().start()))?;
    let mut find = Find {
        notes: !text.contains(NOTES_NOTHING),
        is_asked,
        ..Find::default()
    };
    find.visit_file(&file);
    Ok(find.at)
}

/// Every crate's sources, without tests and [`NO_RUN`].
fn sources(root: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    for dir in ["engines", "ports", "crates"] {
        crate::util::walk(&root.join(dir), &mut files);
    }
    files.retain(|f| {
        let within = |what: &str| f.components().any(|c| c.as_os_str() == what);
        let is_rust = f.extension().is_some_and(|e| e == "rs");
        let runs = !NO_RUN.iter().any(|(_, at)| f.starts_with(root.join(at)));
        let no_test = !["target", "tests", "benches", "examples"]
            .into_iter()
            .any(within);
        is_rust && runs && no_test
    });
    files.sort();
    files
}

/// How many functions of the source `text` at `file` go through a door, and which of them aren't in the table `known`.
fn unknown(file: &str, text: &str, known: &[Tie]) -> Result<(usize, Vec<String>), String> {
    // (most files name none)
    let names = |d: &&str| text.contains(d.rsplit("::").next().unwrap_or(d));
    let all = [ACCESSORS, FUNCTIONS, TABLES, READERS, TREES, NOTES];
    if !all.into_iter().flatten().any(|d| names(d)) {
        return Ok((0, Vec::new()));
    }
    let found = through_doors(file, text).map_err(|e| format!("{file}: {e}"))?;
    let functions: BTreeSet<&str> = found.iter().map(|t| t.of.as_str()).collect();
    let is_known = |of: &str| known.iter().any(|t| t.file == file && t.function == of);
    let missing = found.iter().filter(|t| !is_known(&t.of));
    let missing =
        missing.map(|Through { of, door, line }| format!("{file}:{line}: `{of}`, by `{door}`"));
    Ok((functions.len(), missing.collect()))
}

/// An error for each function that gets at what an environment has of its imports, or notes a question to them, and
/// isn't in [`PROOF`]'s table; how many there are otherwise.
pub fn check(root: &Path) -> Result<usize, String> {
    let proof = std::fs::read_to_string(root.join(PROOF)).map_err(|e| format!("{PROOF}: {e}"))?;
    let known = ties(&proof).map_err(|e| format!("{PROOF}: {e}"))?;
    if let Some((what, at)) = NO_RUN.iter().find(|(_, at)| !root.join(at).exists()) {
        return Err(format!("import-doors: {what} isn't at {at} any more"));
    }
    let of = |f: &PathBuf| {
        let file = f.strip_prefix(root).unwrap_or(f).display().to_string();
        let text = std::fs::read_to_string(f).map_err(|e| format!("{file}: {e}"))?;
        unknown(&file, &text, &known)
    };
    let jobs = slean_oracle::room::at_once(1 << 28, usize::MAX);
    let (mut there, mut missing) = (0, Vec::new());
    for found in crate::util::par_map(&sources(root), jobs, of) {
        let (n, more) = found?;
        there += n;
        missing.extend(more);
    }
    match missing.is_empty() {
        true => Ok(there),
        false => Err(format!(
            "spec 043 FR34: what an environment has of its imports is reached, or a question to them noted, in functions that {PROOF} says nothing of. Read there which questions a \
             run's record has to have, have the function note them (`slean_rt::containers::asked`), and put it into the proof's table with its digits \
             (`cargo xtask proof-check --digest FILE FUNCTION`):\n  {}",
            missing.join("\n  ")
        )),
    }
}

pub const USAGE: &str = "  import-doors
      spec 043 FR34: every function that gets at what an environment has of its imports, or notes a question to
      them, is one that the proof of skipping modules (proofs/ChangedNames.lean) was read against. Pre-push runs it.
";

pub fn run_cmd(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    if let Some(a) = args.next() {
        return Err(format!("import-doors: unknown argument {a}"));
    }
    let n = check(&crate::util::repo_root())?;
    println!(
        "import-doors: {n} functions reach what the imports have or note a question to them, each in {PROOF}'s table"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Which functions of `text` the check is red for, where the proof's table has `known`.
    fn red(text: &str, known: &[&str]) -> Vec<String> {
        let tie = |function: &&str| Tie {
            models: "`noted`".into(),
            file: "a.rs".into(),
            function: function.to_string(),
            digits: "00000000".into(),
        };
        let known: Vec<Tie> = known.iter().map(tie).collect();
        unknown("a.rs", text, &known).unwrap().1
    }

    /// spec 043 FR34: a function that gets at the imports' constants, a module's data or its part of a table, and that
    /// nobody put into the proof's table, is red, whichever way it gets there; with its row it isn't.
    #[test]
    fn a_function_that_nobody_entered_is_red() {
        for (body, door) in [
            (
                "env.base().private().constants_unrecorded().fold(0, f)",
                "constants_unrecorded",
            ),
            (
                "KernelEnvironmentApi::imported_extra_consts(env).tree()",
                "imported_extra_consts",
            ),
            ("header.module_data().get(3).cloned()", "module_data"),
            ("s.imported_entries()[3].len()", "imported_entries"),
            (
                "crate::env::environment::constants_up_to(env, part).map1().len()",
                "constants_up_to",
            ),
            ("all_constants(env.clone()).map1().len()", "all_constants"),
            (
                "crate::env::environment::imported_module_entries(inst, ext, env, m, level)",
                "imported_module_entries",
            ),
            (
                "let KernelEnvironmentView { constants_unrecorded, .. } = env.view(); 0",
                "constants_unrecorded",
            ),
            (
                "let KernelEnvironmentView { constants_unrecorded: all, .. } = env.view(); 0",
                "constants_unrecorded",
            ),
            (
                "state(crate::lean_globals::lean::namespace::NAMESPACES_EXT.get())",
                "NAMESPACES_EXT",
            ),
            ("format!(\"{}\", header.module_data().len())", "module_data"),
            (
                "m!(a::Api::module_data(h), regions::Kept::empty())",
                "module_data",
            ),
            ("asked::everything(\"it\"); 0", "asked::everything"),
            (
                "containers::const_trie::find_val(tree, n).is_some()",
                "const_trie::find_val",
            ),
            // (whose an import is, and a read that says nothing)
            ("begin_import(Whose::Sleans)", "Whose::Sleans"),
            (
                "crate::elab::import::process_header(h, slean_lean::env::fs_view::Whose::TheFiles)",
                "Whose::TheFiles",
            ),
            ("crate::env::pack_read::find(&m)?", "pack_read::find"),
            ("let run = asked::Run::begins(); 0", "Run::begins"),
            ("slean_rt::observe::own(|| lock(h))", "observe::own"),
            ("m! { slean_rt::containers::asked::name(n) }", "asked::name"),
            ("if a { given_state(ext); }; 0", "given_state"),
            ("(|| header.module_data().len())()", "module_data"),
            // what comes behind one that's free is another question
            (
                "env.constants_unrecorded().imported_obj().clone()",
                "constants_unrecorded",
            ),
            (
                "other(env.constants_unrecorded().contains(n), header.module_data())",
                "module_data",
            ),
        ] {
            let text =
                format!("mod a {{ impl B {{ fn new_one(env: &E) -> usize {{ {body} }} }} }}");
            let want = format!("a.rs:1: `B::new_one`, by `{door}`");
            assert_eq!(red(&text, &[]), [want], "{body}");
            assert_eq!(red(&text, &["B::new_one"]), [""; 0], "{body}");
            // (a row of another function of the name is none of this one's)
            assert_eq!(red(&text, &["new_one", "C::new_one"]).len(), 1);
        }
    }

    /// spec 043 FR34: what a port's attribute gives it for its callers in Lean is a word of the port's.
    #[test]
    fn what_an_attribute_gives_is_seen() {
        let port = |whose: &str| {
            format!(
                "#[lean_export(\"Lean.f\", io, given(whose = a::Whose::{whose}))] fn f(whose: Whose) {{}}"
            )
        };
        let want = "a.rs:1: `f`, by `Whose::TheFiles`";
        assert_eq!(red(&port("TheFiles"), &[]), [want]);
        assert_eq!(red(&port("TheFiles"), &["f"]), [""; 0]);
        assert_eq!(red(&port("Programs"), &[]), [""; 0]);
    }

    /// spec 043 FR34: what the value of a static or a constant has is entered by the name of that.
    #[test]
    fn a_static_that_has_a_question_is_entered_by_its_name() {
        for text in [
            "static LIST: [Field; 1] = [of(asked::count_read)];",
            "const LIST: fn(&Obj) = asked::count_read;",
        ] {
            let want = "a.rs:1: `LIST`, by `asked::count_read`";
            assert_eq!(red(text, &[]), [want], "{text}");
            assert_eq!(red(text, &["LIST"]), [""; 0], "{text}");
        }
    }

    /// spec 043 FR34: a question about one name is noted where all ask it, the file's own constants and an address are
    /// no question to the imports, and a test asks nothing for a module.
    #[test]
    fn a_question_about_one_name_is_free() {
        for body in [
            "env.constants_unrecorded().find(n).is_some()",
            "env.checked().get().constants_unrecorded().imported_get(n).cloned()",
            "env.constants_unrecorded().local().len()",
            "env.constants_unrecorded().imported_obj().addr()",
            "env.update(|cs| cs.insert(n, info))",
            // (a program's import says itself what it is)
            "begin_import(Whose::Programs)",
            "let KernelEnvironmentView { constants_unrecorded: _, .. } = env.view(); 0",
            "let module_data = 3; module_data",
            // (a module that has the name of one)
            "thread_local!(static M: regions::Kept<u8> = regions::Kept::empty())",
            "global! { pub static NAMESPACES_EXT: Obj = \"l_it\"; }",
            "constants(env)",
        ] {
            assert_eq!(red(&format!("fn f() {{ {body} }}"), &[]), [""; 0], "{body}");
        }
        // (the same question by a method that notes nothing)
        let other = "use a::SMapExt as _; fn f() { env.constants_unrecorded().find_prime(n); }";
        assert_eq!(red(other, &[]), ["a.rs:1: `f`, by `constants_unrecorded`"]);
        let test = "#[cfg(test)] mod tests { fn f(h: &H) -> usize { h.module_data().len() } }";
        assert_eq!(red(test, &[]), [""; 0]);
    }
}
