//! `cargo xtask grammar-gen` (runtime track, SAFETY.md §4, spec 023 FR62): Lean's built-in
//! grammars as safe calls to the ported combinators, generated from the grammar definitions in
//! the .olean files (never from the IR).
//!
//! This first part reads the definitions: a module's parsers, formatters and parenthesizers, with
//! their values decoded into a small expression tree, and reports the combinators they call (the
//! inventory a generator needs: the ports it calls).

use slean_base::names::{ANONYMOUS_HASH, BIG_NUMBER_HASH};
use slean_olean::decode::{DataValue, Decoder, TermSink};
use slean_olean::image::Image;
use slean_olean::module::ModuleData;
use slean_term::BinderInfo;
use slean_term::hash::{lean_mix_hash, lean_string_hash};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  grammar-gen [--lib <lib/lean>] (<module>... | --inventory <module>... | --emit <module> --out <file.rs> [--ports <rust::module>] | --check | --again)
      spec 023 FR62: reads the grammar definitions of each module from its .olean (parsers,
      formatters, parenthesizers: values built from combinators). By default it prints each
      definition as calls with explicit arguments, and which are code (to port by hand).
      --inventory prints, per kind, the constants the values apply, with counts and defining
      modules. --emit writes the module's parsers as safe Rust calling the ported combinators
      (definitions whose callees don't all resolve are left out, and listed);
      --ports prints the crate's ports.txt lines for them (`Lean.Name = <rust::module>::fn`).
      --emit-pp <module> writes the module's formatters and parenthesizers instead (a formatter
      argument a closure over its own generated code).
      --check: every file that says that it's generated is what the generator makes of Lean's
      definitions now, and what it can't write is ported by hand (`full-check` asks it).
      --again makes them all again, for another version of Lean or after a change here, and says what
      a file had and has no more.
      --lib defaults to the Lean build's (target/lean4/build/release/stage1/lib/lean).";

/// An expression, decoded into an arena (`Expr` is an index).
#[derive(Clone, Debug)]
pub enum Node {
    BVar(u32),
    Const(u32),
    App(u32, u32),
    /// A lambda: its binder name, type and body.
    Lam(u32, u32, u32),
    /// A function type: its binder name, binder info, domain and body.
    Pi(u32, BinderInfo, u32, u32),
    /// A `let`: its value and body.
    Let(u32, u32),
    Nat(String),
    Str(String),
    /// A projection of the expression.
    Proj(u32),
    Other,
}

/// Names and expressions of one module, as [`Decoder`] produces them.
#[derive(Default)]
pub struct Arena {
    /// The prefix, the last component and Lean's hash of each; index 0 is the anonymous name.
    names: Vec<(u32, String, u64)>,
    pub exprs: Vec<Node>,
}

impl Arena {
    pub(crate) fn new() -> Arena {
        Arena {
            names: vec![(0, String::new(), ANONYMOUS_HASH)],
            exprs: Vec::new(),
        }
    }

    pub fn name(&self, n: u32) -> String {
        let mut parts = Vec::new();
        let mut i = n;
        while i != 0 {
            let (pre, s, _) = &self.names[i as usize];
            parts.push(s.as_str());
            i = *pre;
        }
        parts.reverse();
        parts.join(".")
    }

    /// The name of `s`, whose hash is `of`, behind `pre`.
    fn push_name(&mut self, pre: u32, s: String, of: u64) -> u32 {
        let hash = lean_mix_hash(self.names[pre as usize].2, of);
        self.names.push((pre, s, hash));
        (self.names.len() - 1) as u32
    }

    fn push(&mut self, n: Node) -> u32 {
        self.exprs.push(n);
        (self.exprs.len() - 1) as u32
    }

    /// The head of an application spine and its arguments, in order.
    pub fn spine(&self, mut e: u32) -> (u32, Vec<u32>) {
        let mut args = Vec::new();
        while let Node::App(f, a) = self.exprs[e as usize] {
            args.push(a);
            e = f;
        }
        args.reverse();
        (e, args)
    }
}

impl TermSink for Arena {
    type Name = u32;
    type Level = ();
    type Levels = ();
    type Expr = u32;
    type MData = ();

    fn name_anon(&mut self) -> u32 {
        0
    }
    fn name_str(&mut self, pre: u32, s: &str) -> u32 {
        self.push_name(pre, s.to_string(), lean_string_hash(s))
    }
    fn name_num(&mut self, pre: u32, n: &slean_base::number::Natural) -> u32 {
        self.push_name(pre, n.to_string(), n.to_u64().unwrap_or(BIG_NUMBER_HASH))
    }
    fn name_hash(&self, n: u32) -> u64 {
        self.names[n as usize].2
    }
    fn level_zero(&mut self) {}
    fn level_succ(&mut self, _: ()) {}
    fn level_max(&mut self, _: (), _: ()) {}
    fn level_imax(&mut self, _: (), _: ()) {}
    fn level_param(&mut self, _: u32) {}
    fn level_mvar(&mut self, _: u32) {}
    fn levels(&mut self, _: &[()]) {}
    fn expr_bvar(&mut self, idx: u32) -> u32 {
        self.push(Node::BVar(idx))
    }
    fn expr_fvar(&mut self, _: u32) -> u32 {
        self.push(Node::Other)
    }
    fn expr_mvar(&mut self, _: u32) -> u32 {
        self.push(Node::Other)
    }
    fn expr_sort(&mut self, _: ()) -> u32 {
        self.push(Node::Other)
    }
    fn expr_const(&mut self, n: u32, _: ()) -> u32 {
        self.push(Node::Const(n))
    }
    fn expr_app(&mut self, f: u32, a: u32) -> u32 {
        self.push(Node::App(f, a))
    }
    fn expr_lam(&mut self, n: u32, _: BinderInfo, ty: u32, body: u32) -> u32 {
        self.push(Node::Lam(n, ty, body))
    }
    fn expr_forall(&mut self, n: u32, bi: BinderInfo, dom: u32, body: u32) -> u32 {
        self.push(Node::Pi(n, bi, dom, body))
    }
    fn expr_let(&mut self, _: u32, _: u32, val: u32, body: u32, _: bool) -> u32 {
        self.push(Node::Let(val, body))
    }
    fn expr_lit_nat(&mut self, n: &slean_base::number::Natural) -> u32 {
        self.push(Node::Nat(n.to_string()))
    }
    fn expr_lit_str(&mut self, s: &str) -> u32 {
        self.push(Node::Str(s.to_string()))
    }
    fn expr_mdata(&mut self, _: (), e: u32) -> u32 {
        e
    }
    fn expr_proj(&mut self, _: u32, _: u32, e: u32) -> u32 {
        self.push(Node::Proj(e))
    }
    fn mdata(&mut self, _: Vec<(u32, DataValue<u32>)>) {}
}

/// What a grammar definition defines.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum GrammarKind {
    Parser,
    Formatter,
    Parenthesizer,
}

/// A grammar definition: its name, kind, type and value.
pub struct Grammar {
    pub name: String,
    pub kind: GrammarKind,
    pub ty: u32,
    pub value: u32,
}

/// A module's grammar definitions, in the module's order.
pub struct Module {
    pub arena: Arena,
    pub grammars: Vec<Grammar>,
    /// Every constant the module defines (names).
    pub defined: BTreeSet<String>,
}

/// The result type of a (possibly dependent) function type.
fn result_head(a: &Arena, mut ty: u32) -> Option<String> {
    while let Node::Pi(_, _, _, body) = a.exprs[ty as usize] {
        ty = body;
    }
    let (h, _) = a.spine(ty);
    match a.exprs[h as usize] {
        Node::Const(n) => Some(a.name(n)),
        _ => None,
    }
}

/// Reads `module`'s grammar definitions from its .olean in `lib`.
pub fn read_module(lib: &Path, module: &str) -> Result<Module, String> {
    let olean = lib.join(module.replace('.', "/")).with_extension("olean");
    let img = Image::open_module(&olean).map_err(|e| format!("{}: {e}", olean.display()))?;
    let md = ModuleData::read(&img, img.root()).map_err(|e| format!("{}: {e}", olean.display()))?;
    let mut arena = Arena::new();
    let mut decoded = Vec::new();
    {
        let mut dec = Decoder::new(&img, &mut arena);
        for &c in &md.constants {
            decoded.push(dec.constant(c).map_err(|e| format!("{module}: {e}"))?);
        }
    }
    let mut grammars = Vec::new();
    let mut defined = BTreeSet::new();
    for c in &decoded {
        let name = arena.name(c.name());
        defined.insert(name.clone());
        let Some(value) = c.value() else {
            continue;
        };
        if name.starts_with("_private") || name.contains("._regBuiltin") {
            continue;
        }
        let kind = match result_head(&arena, c.cval().ty).as_deref() {
            Some("Lean.Parser.Parser" | "Lean.Parser.TrailingParser") => GrammarKind::Parser,
            Some("Lean.PrettyPrinter.Formatter") => GrammarKind::Formatter,
            Some("Lean.PrettyPrinter.Parenthesizer") => GrammarKind::Parenthesizer,
            _ => continue,
        };
        let ty = c.cval().ty;
        grammars.push(Grammar {
            name,
            kind,
            ty,
            value,
        });
    }
    Ok(Module {
        arena,
        grammars,
        defined,
    })
}

/// A module's `builtin_initialize` blocks: its `initFn` declarations (`<ns>.initFn._@.<module>.
/// <hash>._hygCtx._hyg.<n>`, private) with their values, in the module's order.
pub fn read_init_fns(lib: &Path, module: &str) -> Result<(Arena, Vec<(String, u32)>), String> {
    let olean = lib.join(module.replace('.', "/")).with_extension("olean");
    let img = Image::open_module(&olean).map_err(|e| format!("{}: {e}", olean.display()))?;
    let md = ModuleData::read(&img, img.root()).map_err(|e| format!("{}: {e}", olean.display()))?;
    let mut arena = Arena::new();
    let mut decoded = Vec::new();
    {
        let mut dec = Decoder::new(&img, &mut arena);
        for &c in &md.constants {
            decoded.push(dec.constant(c).map_err(|e| format!("{module}: {e}"))?);
        }
    }
    let mut out = Vec::new();
    for c in &decoded {
        let name = arena.name(c.name());
        if !name.contains(".initFn._@.") {
            continue;
        }
        if let Some(value) = c.value() {
            out.push((name, value));
        }
    }
    Ok((arena, out))
}

/// The constants applied (or referred to) in `e`, with how often.
fn heads(a: &Arena, e: u32, out: &mut BTreeMap<String, usize>) {
    match &a.exprs[e as usize] {
        Node::App(..) => {
            let (h, args) = a.spine(e);
            if let Node::Const(n) = a.exprs[h as usize] {
                *out.entry(a.name(n)).or_default() += 1;
            } else {
                heads(a, h, out);
            }
            for x in args {
                heads(a, x, out);
            }
        }
        Node::Const(n) => *out.entry(a.name(*n)).or_default() += 1,
        Node::Lam(_, _, b) => heads(a, *b, out),
        Node::Let(v, b) => {
            heads(a, *v, out);
            heads(a, *b, out);
        }
        Node::Proj(x) => heads(a, *x, out),
        _ => {}
    }
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut lib = PathBuf::from("target/lean4/build/release/stage1/lib/lean");
    let mut modules = Vec::new();
    let mut inventory = false;
    let mut emit_to: Option<String> = None;
    let mut out: Option<PathBuf> = None;
    let mut ports: Option<String> = None;
    let mut pp = false;
    let mut init = false;
    let mut all = None;
    let mut args = args;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--lib" => lib = PathBuf::from(args.next().ok_or("--lib needs a directory")?),
            "--inventory" => inventory = true,
            "--check" | "--again" => all = Some(a == "--again"),
            "--emit" => emit_to = Some(args.next().ok_or("--emit needs a module")?),
            "--emit-pp" => {
                emit_to = Some(args.next().ok_or("--emit-pp needs a module")?);
                pp = true;
            }
            "--emit-init" => {
                emit_to = Some(args.next().ok_or("--emit-init needs a module")?);
                init = true;
            }
            "--out" => out = Some(PathBuf::from(args.next().ok_or("--out needs a file")?)),
            "--ports" => ports = Some(args.next().ok_or("--ports needs a Rust module path")?),
            m if !m.starts_with('-') => modules.push(m.to_string()),
            _ => return Err(format!("unknown argument {a}\n{USAGE}")),
        }
    }
    if modules.is_empty() && emit_to.is_none() && all.is_none() {
        return Err(USAGE.into());
    }
    let lib = lib_or_toolchain(lib, crate::util::lean_sysroot().ok());
    match all {
        Some(true) => return make_all_again(&lib),
        Some(false) => return check(&lib),
        None => {}
    }
    if let Some(module) = emit_to {
        let of = match (pp, init) {
            (_, true) => Of::Initializers,
            (true, _) => Of::Printers,
            _ => Of::Parsers,
        };
        let out = out.ok_or_else(|| format!("{} needs --out <file.rs>", of.option()))?;
        let out = std::path::absolute(&out).map_err(|e| format!("{}: {e}", out.display()))?;
        let made = make_all(&lib, &[(out.clone(), of, module.clone())]).pop();
        let made = made.expect("the one that was asked for")?;
        write(&out, &made.text)?;
        eprintln!(
            "grammar-gen: {module} -> {}; left out: {:?}",
            out.display(),
            made.left_out
        );
        if let Some(path) = ports {
            // the crate's ports.txt lines for the generated definitions
            println!(
                "# {module}, generated by `cargo xtask grammar-gen {} {module}`:",
                of.option()
            );
            for (lean, rust) in &made.ports {
                println!("{lean} = {path}::{rust}");
            }
        }
        return Ok(());
    }
    if !inventory {
        for m in &modules {
            let md = read_module(&lib, m)?;
            let index = Index::load(&lib, m)?;
            let (mut ok, mut code) = (0, Vec::new());
            for g in &md.grammars {
                let (params, t) = translate(&md.arena, &index, g.ty, g.value);
                let params: Vec<String> = params.into_iter().map(|(n, _)| n).collect();
                if t.is_supported() {
                    ok += 1;
                } else {
                    code.push(g.name.clone());
                }
                println!(
                    "{} {:?}({}) = {}",
                    g.name,
                    g.kind,
                    params.join(", "),
                    show(&t, &params)
                );
            }
            println!(
                "{m}: {ok} of {} definitions translate; code: {code:?}",
                md.grammars.len()
            );
        }
        return Ok(());
    }
    let mut by_kind: BTreeMap<GrammarKind, BTreeMap<String, usize>> = BTreeMap::new();
    let mut all_defined = BTreeSet::new();
    let mut defining: BTreeMap<String, String> = BTreeMap::new();
    for m in &modules {
        let md = read_module(&lib, m)?;
        let index = Index::load(&lib, m)?;
        let counts: BTreeMap<GrammarKind, usize> =
            md.grammars.iter().fold(BTreeMap::new(), |mut acc, g| {
                *acc.entry(g.kind).or_default() += 1;
                acc
            });
        println!("{m}: {counts:?}");
        for g in &md.grammars {
            heads(&md.arena, g.value, by_kind.entry(g.kind).or_default());
        }
        for heads in by_kind.values() {
            for n in heads.keys() {
                if let Some(d) = index.module_of(n) {
                    defining.entry(n.clone()).or_insert_with(|| d.to_string());
                }
            }
        }
        all_defined.extend(md.defined);
    }
    for (kind, heads) in &by_kind {
        let mut v: Vec<_> = heads
            .iter()
            .filter(|(n, _)| !all_defined.contains(*n))
            .collect();
        v.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
        println!("\n{kind:?}: {} constants from other modules", v.len());
        for (n, c) in v {
            let d = defining.get(n).map_or("?", String::as_str);
            println!("  {c:6} {n} ({d})");
        }
    }
    Ok(())
}

/// Which of a module's definitions a generated file is made of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Of {
    Parsers,
    /// Its formatters and parenthesizers.
    Printers,
    /// Its `builtin_initialize` blocks.
    Initializers,
}

impl Of {
    fn option(self) -> &'static str {
        match self {
            Of::Parsers => "--emit",
            Of::Printers => "--emit-pp",
            Of::Initializers => "--emit-init",
        }
    }
}

/// A generated file.
struct Made {
    text: String,
    /// The definitions that it hasn't, each with what the generator can't write of it: nothing where it's ported by hand.
    left_out: Vec<(String, String)>,
    /// Each definition's declaration and function.
    ports: Vec<(String, String)>,
}

/// The file `out` as it's made of `of` in `module`, with the `#[lean_export]`s that its functions have there (spec 016).
fn make(lib: &Path, of: Of, module: &str, out: &Path) -> Result<Made, String> {
    let krate = out_crate(Some(out));
    let here = module_of_file(out);
    let split = |said: Vec<String>| {
        let parts = said.iter().map(|l| l.split_once(": ").unwrap_or((l, "")));
        parts
            .map(|(d, why)| (d.to_string(), why.to_string()))
            .collect()
    };
    let (text, left_out, ports) = match of {
        Of::Initializers => {
            let (text, lines, left_out) =
                crate::grammar_gen_init::emit_init_module(lib, module, &krate)?;
            let line = |l: &String| {
                let (lean, rust) = l.split_once(" = ").expect("a ports line");
                (lean.to_string(), rust.to_string())
            };
            (text, left_out, lines.iter().map(line).collect())
        }
        Of::Printers => {
            let made = crate::grammar_gen_pp::emit_pp_module(lib, module, &krate, &here)?;
            (made.0, split(made.1), made.2)
        }
        Of::Parsers => {
            let made = emit_module(lib, module, &krate, &here)?;
            (made.0, split(made.1), made.2)
        }
    };
    let text = match std::fs::read_to_string(out) {
        Ok(old) => crate::lean_export::carry_attributes(&old, &text),
        Err(_) => text,
    };
    Ok(Made {
        text,
        left_out,
        ports,
    })
}

/// The path of the module in `file` as its crate says it (`crate::grammar::term`).
fn module_of_file(file: &Path) -> String {
    let names = file.iter().map(|n| n.to_string_lossy().into_owned());
    let mut names: Vec<String> = names.skip_while(|n| n != "src").collect();
    if let Some(first) = names.first_mut() {
        *first = "crate".to_string();
    }
    if let Some(last) = names.last_mut() {
        *last = last.trim_end_matches(".rs").to_string();
    }
    names.join("::")
}

/// Whether `decl` is ported by hand, in another module than `here`, the one being written: a second one of it here would be
/// one too many.
pub(crate) fn by_hand(calls: &BTreeMap<String, Callee>, decl: &str, here: &str) -> bool {
    let port = calls.get(decl).filter(|c| !c.is_static);
    port.is_some_and(|c| c.path.rsplit_once("::").map(|(m, _)| m) != Some(here))
}

/// spec 023 FR62: each file that says it's generated is what the generator makes of Lean's definitions now, token by token:
/// neither did somebody change it by hand, nor did what it calls get another name, nor the generator another rule. And what the
/// generator can't write, somebody ported.
fn check(lib: &Path) -> Result<(), String> {
    let root = crate::util::repo_root();
    let files = generated(&root)?;
    let is_right = |(file, of, module): &(PathBuf, Of, String), made: Result<Made, String>| {
        let rel = file.strip_prefix(&root).unwrap_or(file).display();
        let calls = callees(&root, &out_crate(Some(file)))?;
        let why = made.map(|made| {
            let nobody = made.left_out.iter().find(|(d, _)| !calls.contains_key(d));
            match nobody {
                Some((d, why)) => Some(format!("{d} is neither made nor ported by hand: {why}")),
                None => differs(
                    &std::fs::read_to_string(file).unwrap_or_default(),
                    &made.text,
                ),
            }
        });
        match why.unwrap_or_else(Some) {
            Some(why) => Err(format!(
                "  {rel} (grammar-gen {} {module}): {why}",
                of.option()
            )),
            None => Ok(()),
        }
    };
    let made = make_all(lib, &files);
    let wrong: Vec<String> = files
        .iter()
        .zip(made)
        .filter_map(|(file, made)| is_right(file, made).err())
        .collect();
    if files.is_empty() || !wrong.is_empty() {
        return Err(format!(
            "grammar-gen --check (spec 023 FR62): {} of {} generated files aren't what Lean's definitions make \
             (`--again` makes them again):\n{}",
            wrong.len(),
            files.len(),
            wrong.join("\n")
        ));
    }
    println!(
        "grammar-gen: {} files are what the generator makes of Lean's definitions",
        files.len()
    );
    Ok(())
}

/// Makes every generated file again, until none changes: they call each other.
fn make_all_again(lib: &Path) -> Result<(), String> {
    let root = crate::util::repo_root();
    for _ in 0..5 {
        let files = generated(&root)?;
        let mut changed = 0;
        for ((file, ..), made) in files.iter().zip(make_all(lib, &files)) {
            let made = made.map_err(|e| format!("{}: {e}", file.display()))?;
            let is = std::fs::read_to_string(file).unwrap_or_default();
            if differs(&is, &made.text).is_some() {
                let gone = gone(&is, &made.text);
                if !gone.is_empty() {
                    let rel = file.strip_prefix(&root).unwrap_or(file).display();
                    println!("  {rel} no longer has {}", gone.join(", "));
                }
                write(file, &made.text)?;
                changed += 1;
            }
        }
        println!("grammar-gen: {changed} of {} files made again", files.len());
        if changed == 0 {
            return Ok(());
        }
    }
    Err("grammar-gen --again: the files change each time they're made".into())
}

/// The files that say that they're generated, with what each is made of.
fn generated(root: &Path) -> Result<Vec<(PathBuf, Of, String)>, String> {
    let mut files = Vec::new();
    crate::util::walk_crates(root, &mut files);
    let files: Vec<_> = files.into_iter().filter_map(command_of).collect();
    // (the table of what each crate's files call is made once, and kept)
    let crates: BTreeSet<String> = files.iter().map(|f| out_crate(Some(&f.0))).collect();
    for krate in crates {
        callees(root, &krate)?;
    }
    Ok(files)
}

/// `files` as they're made, each without the functions that nothing reaches.
fn make_all(lib: &Path, files: &[(PathBuf, Of, String)]) -> Vec<Result<Made, String>> {
    use rayon::prelude::*;
    let made = files
        .par_iter()
        .map(|(file, of, module)| make(lib, *of, module, file));
    let mut made: Vec<Result<Made, String>> = made.collect();
    let mut others = Vec::new();
    crate::util::walk_crates(&crate::util::repo_root(), &mut others);
    others.retain(|other| !files.iter().any(|(file, ..)| file == other));
    let of_file = |file: &PathBuf| names_used(&std::fs::read_to_string(file).unwrap_or_default());
    let by_hand: BTreeSet<String> = others.par_iter().flat_map_iter(of_file).collect();
    leave_out_idle(&mut made.iter_mut().flatten().collect::<Vec<_>>(), &by_hand);
    made
}

/// Takes out of the files `made` each function that nothing reaches: it has no attribute, by which Lean's code or a registry finds one, and its name stands neither
/// among `by_hand`, the names in all other files, nor in a function here that stays. (There were 29, with 146 lines, on Dec 29, 2026.) Whoever needs one writes its
/// call and makes the files again.
fn leave_out_idle(made: &mut [&mut Made], by_hand: &BTreeSet<String>) {
    loop {
        let here: Vec<BTreeSet<String>> = made.iter().map(|m| names_used(&m.text)).collect();
        let reached =
            |name: &String| by_hand.contains(name) || here.iter().any(|h| h.contains(name));
        let mut gone = false;
        for m in made.iter_mut() {
            let idle: Vec<Function> = functions(&m.text)
                .into_iter()
                .filter(|f| !f.has_attribute && !reached(&f.name))
                .collect();
            if idle.is_empty() {
                continue;
            }
            gone = true;
            let stays = |line: usize| !idle.iter().any(|f| f.lines.contains(&line));
            let lines = m.text.lines().enumerate();
            let text = lines
                .filter(|(i, _)| stays(i + 1))
                .map(|(_, l)| format!("{l}\n"));
            m.text = text.collect();
            m.ports
                .retain(|(_, rust)| !idle.iter().any(|f| f.name == *rust));
        }
        if !gone {
            return;
        }
    }
}

/// A function of a generated file.
struct Function {
    name: String,
    /// Whether it has an attribute beside its documentation.
    has_attribute: bool,
    /// Its lines with what stands above it, counted from 1.
    lines: std::ops::RangeInclusive<usize>,
}

/// The functions in the generated file `text`, each an item of a macro's invocation.
fn functions(text: &str) -> Vec<Function> {
    use proc_macro2::{Delimiter, TokenTree};
    let mut found = Vec::new();
    let mut open: Vec<Vec<TokenTree>> = Vec::new();
    open.extend(
        text.parse()
            .ok()
            .map(|code: proc_macro2::TokenStream| code.into_iter().collect()),
    );
    while let Some(trees) = open.pop() {
        // (what stands above a function begins behind the braces or the semicolon before it)
        let mut from = 0;
        for (i, tree) in trees.iter().enumerate() {
            match tree {
                TokenTree::Punct(p) if p.as_char() == ';' => from = i + 1,
                TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => {
                    let item = &trees[from..i];
                    let is_fn = |t: &TokenTree| matches!(t, TokenTree::Ident(w) if *w == "fn");
                    match item.iter().position(is_fn).and_then(|at| item.get(at + 1)) {
                        Some(name) => {
                            let above = item.iter().take_while(|t| !is_fn(t));
                            let attribute = |t: &TokenTree| match t {
                                TokenTree::Group(a) if a.delimiter() == Delimiter::Bracket => {
                                    !a.stream().to_string().starts_with("doc")
                                }
                                _ => false,
                            };
                            found.push(Function {
                                name: name.to_string(),
                                has_attribute: above.clone().any(attribute),
                                lines: item[0].span().start().line..=g.span_close().end().line,
                            });
                        }
                        None => open.push(g.stream().into_iter().collect()),
                    }
                    from = i + 1;
                }
                _ => {}
            }
        }
    }
    found
}

/// The names that stand in the code `text`, but for those of the functions that it has.
fn names_used(text: &str) -> BTreeSet<String> {
    let mut all = Vec::new();
    if let Ok(code) = text.parse() {
        leaves(code, &mut all);
    }
    let names = all.windows(2).filter(|t| t[0].1 != "fn").map(|t| &t[1].1);
    let is_name = |n: &&String| n.starts_with(|c: char| c.is_alphabetic() || c == '_');
    names.filter(is_name).cloned().collect()
}

fn write(file: &Path, text: &str) -> Result<(), String> {
    std::fs::write(file, text).map_err(|e| format!("{}: {e}", file.display()))?;
    let status = std::process::Command::new("rustfmt")
        .args(["--edition", "2024"])
        .arg(file)
        .status()
        .map_err(|e| format!("rustfmt: {e}"))?;
    if !status.success() {
        return Err(format!("rustfmt failed on {}", file.display()));
    }
    Ok(())
}

/// The command that a generated file says in its first lines that it's made by.
fn command_of(file: PathBuf) -> Option<(PathBuf, Of, String)> {
    let text = std::fs::read_to_string(&file).ok()?;
    let head: Vec<&str> = text
        .lines()
        .take_while(|l| l.starts_with("//!"))
        .map(|l| l.trim_start_matches("//!").trim())
        .collect();
    let head = head.join(" ");
    let command = head
        .split("generated by `cargo xtask grammar-gen ")
        .nth(1)?;
    let (option, module) = command.split('`').next()?.split_once(' ')?;
    let of = [Of::Parsers, Of::Printers, Of::Initializers];
    let of = of.into_iter().find(|of| of.option() == option)?;
    // (a directory's `mod.rs` says of all its files how they're made: `<module>`)
    let one = !module.contains('<');
    one.then(|| (file, of, module.trim().to_string()))
}

/// Where the code `is` first differs from the code `made`, but for its layout and its comments.
fn differs(is: &str, made: &str) -> Option<String> {
    let tokens = |text: &str| {
        let mut out = Vec::new();
        match text.parse::<proc_macro2::TokenStream>() {
            Ok(code) => leaves(code, &mut out),
            Err(e) => out.push((0, format!("{e}"))),
        }
        out
    };
    let (is, made) = (tokens(is), tokens(made));
    let at = (0..is.len().max(made.len()))
        .find(|&i| is.get(i).map(|t| &t.1) != made.get(i).map(|t| &t.1))?;
    let some = |of: &[(usize, String)]| {
        let text: Vec<&str> = of.iter().skip(at).take(12).map(|t| t.1.as_str()).collect();
        text.join(" ")
    };
    let line = is.get(at).or(is.last()).map_or(0, |t| t.0);
    Some(format!(
        "line {line} has `{}`, and the generator `{}`",
        some(&is),
        some(&made)
    ))
}

/// What the code `is` declares and the code `made` doesn't: what somebody put there by hand, or what another version of
/// Lean has no more.
fn gone(is: &str, made: &str) -> Vec<String> {
    let declared = |text: &str| {
        let mut all = Vec::new();
        if let Ok(code) = text.parse() {
            leaves(code, &mut all);
        }
        let words = ["fn", "static", "const", "mod", "struct", "type"];
        let named = all.windows(2).filter(|t| words.contains(&t[0].1.as_str()));
        named.map(|t| format!("{} {}", t[0].1, t[1].1)).collect()
    };
    let (is, made): (BTreeSet<String>, BTreeSet<String>) = (declared(is), declared(made));
    is.difference(&made).cloned().collect()
}

/// The tokens of `code` in a row, each with its line.
fn leaves(code: proc_macro2::TokenStream, out: &mut Vec<(usize, String)>) {
    for tree in code {
        let line = tree.span().start().line;
        match tree {
            proc_macro2::TokenTree::Group(g) => {
                let (open, close) = match g.delimiter() {
                    proc_macro2::Delimiter::Parenthesis => ("(", ")"),
                    proc_macro2::Delimiter::Brace => ("{", "}"),
                    proc_macro2::Delimiter::Bracket => ("[", "]"),
                    proc_macro2::Delimiter::None => ("", ""),
                };
                out.push((line, open.to_string()));
                leaves(g.stream(), out);
                // (a last comma is the formatter's)
                if out.last().is_some_and(|t| t.1 == ",") {
                    out.pop();
                }
                out.push((g.span_close().start().line, close.to_string()));
            }
            leaf => out.push((line, leaf.to_string())),
        }
    }
}

/// A module of the import closure, mapped.
struct Loaded {
    img: Image,
    md: ModuleData,
}

/// The constants of a module and everything it imports, by name, with their binder infos
/// decoded on demand (to tell a combinator's explicit arguments from its implicit ones).
pub struct Index {
    modules: Vec<(String, Loaded)>,
    /// name -> (module index, constant index)
    consts: BTreeMap<String, (usize, usize)>,
    binders: std::cell::RefCell<BTreeMap<String, Vec<BinderInfo>>>,
}

impl Index {
    /// Loads `root` and its import closure from `lib`.
    pub fn load(lib: &Path, root: &str) -> Result<Index, String> {
        let mut modules = Vec::new();
        let mut consts = BTreeMap::new();
        let mut seen = BTreeSet::new();
        let mut todo = vec![root.to_string()];
        while let Some(m) = todo.pop() {
            if !seen.insert(m.clone()) {
                continue;
            }
            let olean = lib.join(m.replace('.', "/")).with_extension("olean");
            let img =
                Image::open_module(&olean).map_err(|e| format!("{}: {e}", olean.display()))?;
            let md = ModuleData::read(&img, img.root())
                .map_err(|e| format!("{}: {e}", olean.display()))?;
            let mut arena = Arena::new();
            let (imports, names) = {
                let mut dec = Decoder::new(&img, &mut arena);
                let imports: Vec<u32> = md
                    .imports
                    .iter()
                    .map(|i| dec.name(i.module))
                    .collect::<Result<_, _>>()
                    .map_err(|e| format!("{m}: {e}"))?;
                let names: Vec<u32> = md
                    .const_names
                    .iter()
                    .map(|&p| dec.name(p))
                    .collect::<Result<_, _>>()
                    .map_err(|e| format!("{m}: {e}"))?;
                (imports, names)
            };
            todo.extend(imports.into_iter().map(|n| arena.name(n)));
            for (ci, n) in names.into_iter().enumerate() {
                consts.insert(arena.name(n), (modules.len(), ci));
            }
            modules.push((m, Loaded { img, md }));
        }
        Ok(Index {
            modules,
            consts,
            binders: Default::default(),
        })
    }

    /// The module defining `name`.
    pub fn module_of(&self, name: &str) -> Option<&str> {
        self.consts
            .get(name)
            .map(|&(m, _)| self.modules[m].0.as_str())
    }

    /// The `Name` literal `name`'s definition is (`abbrev textKind := ``text`: its value a
    /// `Lean.Name.mkStr*` chain of string literals), as its components; `None` for another value.
    pub fn name_literal(&self, name: &str) -> Option<Vec<String>> {
        let &(m, ci) = self.consts.get(name)?;
        // only the root module's own abbreviations: imported ones are globals, read through their
        // readers
        if m != 0 {
            return None;
        }
        let Loaded { img, md } = &self.modules[m].1;
        let mut arena = Arena::new();
        let c = {
            let mut dec = Decoder::new(img, &mut arena);
            dec.constant(md.constants[ci]).ok()?
        };
        let v = c.value()?;
        let (h, args) = arena.spine(v);
        let Node::Const(f) = arena.exprs[h as usize] else {
            return None;
        };
        let f = arena.name(f);
        let lit = |x: u32| match &arena.exprs[x as usize] {
            Node::Str(s) => Some(s.clone()),
            _ => None,
        };
        if f.starts_with("Lean.Name.mkStr") && f != "Lean.Name.mkStr" {
            return args.iter().map(|&x| lit(x)).collect();
        }
        None
    }
    /// The binder infos of `name`'s type, outermost first.
    pub fn binder_infos(&self, name: &str) -> Result<Vec<BinderInfo>, String> {
        if let Some(b) = self.binders.borrow().get(name) {
            return Ok(b.clone());
        }
        let &(m, ci) = self
            .consts
            .get(name)
            .ok_or_else(|| format!("{name}: not in the import closure"))?;
        let Loaded { img, md } = &self.modules[m].1;
        let mut arena = Arena::new();
        let c = {
            let mut dec = Decoder::new(img, &mut arena);
            dec.constant(md.constants[ci])
                .map_err(|e| format!("{name}: {e}"))?
        };
        let mut out = Vec::new();
        let mut ty = c.cval().ty;
        while let Node::Pi(_, bi, _, body) = arena.exprs[ty as usize] {
            out.push(bi);
            ty = body;
        }
        self.binders
            .borrow_mut()
            .insert(name.to_string(), out.clone());
        Ok(out)
    }
}

/// A grammar definition's value as calls: combinators applied to their explicit arguments.
#[derive(Clone, Debug)]
pub enum Term {
    /// A constant applied to its explicit arguments.
    Call(String, Vec<Term>),
    /// A constant used without explicit arguments.
    Ref(String),
    /// A `Name` literal (`Lean.Name.mkStr4 "Lean" "Parser" ...`).
    Name(Vec<String>),
    Nat(String),
    Str(String),
    Bool(bool),
    /// The definition's parameter `i`.
    Param(usize),
    /// A `List` literal.
    List(Vec<Term>),
    /// An `Array` literal (`List.toArray` of a list literal).
    Array(Vec<Term>),
    /// `if c then t else e` on a `Bool` (`ite (c = true) t e`).
    If(Box<Term>, Box<Term>, Box<Term>),
    /// The negation of a `Bool` condition (`c = false`).
    Not(Box<Term>),
    /// Something the generator does not translate (a lambda, a `match`, ...): the definition is
    /// code, to be ported by hand.
    Unsupported(String),
}

impl Term {
    /// Whether the term translates entirely.
    pub fn is_supported(&self) -> bool {
        match self {
            Term::Unsupported(_) => false,
            Term::Call(_, args) | Term::List(args) | Term::Array(args) => {
                args.iter().all(Term::is_supported)
            }
            Term::If(c, t, e) => c.is_supported() && t.is_supported() && e.is_supported(),
            Term::Not(c) => c.is_supported(),
            _ => true,
        }
    }
}

/// Translates a grammar definition's value: its leading lambdas are the parameters (names).
pub fn translate(a: &Arena, index: &Index, ty: u32, value: u32) -> (Vec<(String, String)>, Term) {
    // A parameter's type: its constant, `→` for a function type, `?` otherwise.
    let const_name = |t: u32| match a.exprs[t as usize] {
        Node::Const(c) => a.name(c),
        Node::Pi(..) => "→".to_string(),
        // `List String` (setExpected's expected tokens)
        Node::App(f, x) => match (&a.exprs[f as usize], &a.exprs[x as usize]) {
            (Node::Const(f), Node::Const(x)) if a.name(*f) == "List" && a.name(*x) == "String" => {
                "List String".to_string()
            }
            _ => "?".to_string(),
        },
        _ => "?".to_string(),
    };
    let mut params = Vec::new();
    let mut e = value;
    while let Node::Lam(n, ty, body) = a.exprs[e as usize] {
        params.push((a.name(n), const_name(ty)));
        e = body;
    }
    let lambdas = params.len();
    let t = term(a, index, e, lambdas);
    // A point-free definition (`def ppIndent : Parser → Parser := id`, `patternIgnore := node k`)
    // takes its type's remaining explicit parameters: eta-expand it.
    let mut ty = ty;
    for _ in 0..lambdas {
        let Node::Pi(_, _, _, body) = a.exprs[ty as usize] else {
            break;
        };
        ty = body;
    }
    let mut extra = Vec::new();
    while let Node::Pi(n, bi, dom, body) = a.exprs[ty as usize] {
        if bi == BinderInfo::Default {
            extra.push(Term::Param(params.len()));
            params.push((a.name(n), const_name(dom)));
        }
        ty = body;
    }
    let t = match (t, extra.is_empty()) {
        (t, true) => t,
        (Term::Call(c, _), false) if c == "id" => extra.into_iter().next().expect("one argument"),
        (Term::Call(c, mut args), false) => {
            args.extend(extra);
            Term::Call(c, args)
        }
        (Term::Ref(c), false) if c == "id" => extra.into_iter().next().expect("one argument"),
        (Term::Ref(c), false) => Term::Call(c, extra),
        (_, false) => Term::Unsupported("a point-free definition of another shape".into()),
    };
    (params, t)
}

/// `e` under `depth` binders, all of them the definition's parameters.
fn term(a: &Arena, index: &Index, e: u32, depth: usize) -> Term {
    match &a.exprs[e as usize] {
        Node::BVar(i) => match depth.checked_sub(1 + *i as usize) {
            Some(p) => Term::Param(p),
            None => Term::Unsupported(format!("bound variable {i}")),
        },
        Node::Nat(n) => Term::Nat(n.clone()),
        Node::Str(s) => Term::Str(s.clone()),
        Node::Const(n) => match a.name(*n).as_str() {
            "Bool.true" => Term::Bool(true),
            "Bool.false" => Term::Bool(false),
            "Lean.Name.anonymous" => Term::Name(Vec::new()),
            // a `Name` abbreviation (a syntax kind) is its literal
            c => match index.name_literal(c) {
                Some(parts) => Term::Name(parts),
                None => Term::Ref(c.to_string()),
            },
        },
        Node::App(..) => {
            let (h, args) = a.spine(e);
            let Node::Const(c) = a.exprs[h as usize] else {
                return Term::Unsupported("application of a non-constant".into());
            };
            let c = a.name(c);
            let arg = |i: usize| term(a, index, args[i], depth);
            match c.as_str() {
                n if n.starts_with("Lean.Name.mkStr") && n != "Lean.Name.mkStr" => {
                    let parts: Option<Vec<String>> = args
                        .iter()
                        .map(|&x| match &a.exprs[x as usize] {
                            Node::Str(s) => Some(s.clone()),
                            _ => None,
                        })
                        .collect();
                    parts.map_or_else(
                        || Term::Unsupported(format!("{n} of non-literals")),
                        Term::Name,
                    )
                }
                "Lean.Name.mkStr" if args.len() == 2 => {
                    match (arg(0), &a.exprs[args[1] as usize]) {
                        (Term::Name(mut p), Node::Str(s)) => {
                            p.push(s.clone());
                            Term::Name(p)
                        }
                        _ => Term::Unsupported("Lean.Name.mkStr of non-literals".into()),
                    }
                }
                "OfNat.ofNat" if args.len() == 3 => arg(1),
                "List.nil" if args.len() == 1 => Term::List(Vec::new()),
                "List.cons" if args.len() == 3 => match arg(2) {
                    Term::List(mut xs) => {
                        xs.insert(0, arg(1));
                        Term::List(xs)
                    }
                    _ => Term::Unsupported("List.cons onto a non-literal".into()),
                },
                "List.toArray" if args.len() == 2 => match arg(1) {
                    Term::List(xs) => Term::Array(xs),
                    _ => Term::Unsupported("List.toArray of a non-literal".into()),
                },
                "ite"
                | "Lean.PrettyPrinter.Formatter.ite"
                | "Lean.PrettyPrinter.Parenthesizer.ite"
                    if args.len() == 5 =>
                {
                    // `ite (c = true) t e` (`if c then t else e` on a `Bool`)
                    let (eh, eargs) = a.spine(args[1]);
                    let cond = match (&a.exprs[eh as usize], eargs.len()) {
                        (Node::Const(n), 3) if a.name(*n) == "Eq" => {
                            match term(a, index, eargs[2], depth) {
                                Term::Bool(true) => term(a, index, eargs[1], depth),
                                Term::Bool(false) => {
                                    Term::Not(Box::new(term(a, index, eargs[1], depth)))
                                }
                                _ => Term::Unsupported("ite on a non-Bool condition".into()),
                            }
                        }
                        _ => Term::Unsupported("ite on a non-Bool condition".into()),
                    };
                    Term::If(Box::new(cond), Box::new(arg(3)), Box::new(arg(4)))
                }
                "HAndThen.hAndThen" | "HOrElse.hOrElse" if args.len() == 6 => {
                    let f = if c == "HAndThen.hAndThen" {
                        "Lean.Parser.andthen"
                    } else {
                        "Lean.Parser.orelse"
                    };
                    // the second operand is a thunk, `fun _ => q`
                    let q = match a.exprs[args[5] as usize] {
                        Node::Lam(_, _, body) => term(a, index, body, depth + 1),
                        _ => arg(5),
                    };
                    // `q` is under the thunk's binder, which it never uses: shift its parameters
                    Term::Call(f.into(), vec![arg(4), unshift(q, depth)])
                }
                _ => match index.binder_infos(&c) {
                    Ok(bis) => {
                        let kept: Vec<Term> = args
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| bis.get(*i).is_none_or(|b| *b == BinderInfo::Default))
                            // proofs are erased: ports take no argument for them
                            .filter(|(_, x)| !is_proof(a, **x))
                            .map(|(i, _)| arg(i))
                            .collect();
                        Term::Call(c, kept)
                    }
                    Err(e) => Term::Unsupported(e),
                },
            }
        }
        Node::Lam(..) => Term::Unsupported("a lambda".into()),
        // `let x := v; b`: `b` with `x` replaced by `v` (a value is pure: computing it twice is
        // the same value)
        Node::Let(v, b) => {
            let value = term(a, index, *v, depth);
            subst(term(a, index, *b, depth + 1), depth, &value)
        }
        Node::Proj(..) => Term::Unsupported("a projection".into()),
        Node::Pi(..) | Node::Other => Term::Unsupported("a type".into()),
    }
}

/// Whether `e` is a proof the compiler made into an auxiliary constant (`..._proof_1`).
fn is_proof(a: &Arena, e: u32) -> bool {
    match a.exprs[e as usize] {
        Node::Const(n) => a
            .name(n)
            .rsplit('.')
            .next()
            .is_some_and(|l| l.starts_with("_proof_")),
        _ => false,
    }
}

/// `t` was translated under one more binder than the definition's parameters (a thunk's):
/// parameters at or above `depth` don't occur in it, the rest keep their index.
/// `t`, under a `let`'s binder at `depth`, with its variable replaced by `v`.
fn subst(t: Term, depth: usize, v: &Term) -> Term {
    match t {
        Term::Param(p) if p == depth => v.clone(),
        Term::Param(p) if p > depth => Term::Unsupported("a variable bound inside a let".into()),
        Term::Call(f, args) => {
            Term::Call(f, args.into_iter().map(|x| subst(x, depth, v)).collect())
        }
        Term::List(xs) => Term::List(xs.into_iter().map(|x| subst(x, depth, v)).collect()),
        Term::Array(xs) => Term::Array(xs.into_iter().map(|x| subst(x, depth, v)).collect()),
        Term::If(c, t, e) => Term::If(
            Box::new(subst(*c, depth, v)),
            Box::new(subst(*t, depth, v)),
            Box::new(subst(*e, depth, v)),
        ),
        Term::Not(c) => Term::Not(Box::new(subst(*c, depth, v))),
        t => t,
    }
}

fn unshift(t: Term, depth: usize) -> Term {
    match t {
        Term::Param(p) if p >= depth => Term::Unsupported("a thunk's argument".into()),
        Term::Call(f, args) => Term::Call(f, args.into_iter().map(|x| unshift(x, depth)).collect()),
        Term::List(xs) => Term::List(xs.into_iter().map(|x| unshift(x, depth)).collect()),
        Term::Array(xs) => Term::Array(xs.into_iter().map(|x| unshift(x, depth)).collect()),
        Term::If(c, t, e) => Term::If(
            Box::new(unshift(*c, depth)),
            Box::new(unshift(*t, depth)),
            Box::new(unshift(*e, depth)),
        ),
        Term::Not(c) => Term::Not(Box::new(unshift(*c, depth))),
        t => t,
    }
}

/// `t`, compactly.
pub fn show(t: &Term, params: &[String]) -> String {
    match t {
        Term::Call(f, args) => format!(
            "{}({})",
            f.strip_prefix("Lean.Parser.").unwrap_or(f),
            args.iter()
                .map(|x| show(x, params))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Term::Ref(c) => c.strip_prefix("Lean.Parser.").unwrap_or(c).to_string(),
        Term::Name(p) => format!("`{}", p.join(".")),
        Term::Nat(n) => n.clone(),
        Term::Str(s) => format!("{s:?}"),
        Term::Bool(b) => b.to_string(),
        Term::Param(i) => params.get(*i).cloned().unwrap_or_else(|| format!("#{i}")),
        Term::List(xs) => format!(
            "[{}]",
            xs.iter()
                .map(|x| show(x, params))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Term::Array(xs) => format!(
            "#[{}]",
            xs.iter()
                .map(|x| show(x, params))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Term::If(c, t, e) => format!(
            "if {} then {} else {}",
            show(c, params),
            show(t, params),
            show(e, params)
        ),
        Term::Not(c) => format!("!{}", show(c, params)),
        Term::Unsupported(why) => format!("<{why}>"),
    }
}

/// What a module generated into `out_crate` calls, by Lean name (spec 023 FR62): the ports of the
/// crates `out_crate` reaches (spec 016: their `#[lean_export]` functions, `out_crate`'s own
/// as `crate::`, a dependency's by the dependency's name), lean-types' `externs` (a declaration
/// the runtime implements, spec 006 FR11) and those crates' `lean_globals` readers (a global, spec
/// 016 FR59). A declaration two crates port is left out.
///
/// Built from a syntax scan of those crates' sources (seconds for slean-lean), the table is kept
/// under `target/grammar-gen/`, keyed by what it is read from: every grammar module written
/// (each its own process) scans once.
pub fn callees(root: &Path, out_crate: &str) -> Result<BTreeMap<String, Callee>, String> {
    let dir = root.join("target").join("grammar-gen");
    let file = dir.join(format!(
        "callees-{out_crate}-{:016x}.txt",
        callees_key(root, out_crate)
    ));
    if let Ok(text) = std::fs::read_to_string(&file)
        && let Some(table) = callees_from_text(&text)
    {
        return Ok(table);
    }
    let table = callees_table(root, out_crate)?;
    // Best effort: a table not written is scanned again next time.
    if std::fs::create_dir_all(&dir).is_ok() {
        let prefix = format!("callees-{out_crate}-");
        for e in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
            if e.file_name().to_string_lossy().starts_with(&prefix) {
                let _ = std::fs::remove_file(e.path());
            }
        }
        let tmp = file.with_extension(format!("tmp{}", std::process::id()));
        if std::fs::write(&tmp, callees_text(&table)).is_ok() {
            let _ = std::fs::rename(&tmp, &file);
        }
    }
    Ok(table)
}

/// The key of `out_crate`'s callee table: the generator binary, and the name and content of each
/// file [`callees_table`] reads (the sources of `out_crate` and its dependencies, lean-types'
/// externs, every crate's `lean_globals`).
fn callees_key(root: &Path, out_crate: &str) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    if let Ok(m) = std::env::current_exe().and_then(std::fs::metadata) {
        m.len().hash(&mut h);
        m.modified().ok().hash(&mut h);
    }
    let cargo = crate::util::crate_dir(&root, out_crate).join("Cargo.toml");
    let deps = std::fs::read_to_string(&cargo)
        .map(|t| crate::util::workspace_deps(&t))
        .unwrap_or_default();
    let mut files = vec![cargo];
    for krate in std::iter::once(out_crate).chain(deps.keys().map(String::as_str)) {
        let dir = crate::util::crate_dir(&root, krate);
        if crate::lean_export::is_attributed(&dir) {
            crate::util::walk(&dir.join("src"), &mut files);
        }
    }
    crate::util::walk(&root.join("ports/lean-types/src/externs"), &mut files);
    for e in crate::util::read_crate_dirs(&root)
        .into_iter()
        .flatten()
        .flatten()
    {
        files.push(e.path().join("src/lean_globals.rs"));
    }
    files.sort();
    files.dedup();
    for f in files {
        f.hash(&mut h);
        std::fs::read(&f).ok().hash(&mut h);
    }
    h.finish()
}

/// A callee table as the cache stores it: one line per declaration, its fields tab-separated
/// (types `\u{1f}`-separated, `borrowed` as `0`/`1`).
fn callees_text(table: &BTreeMap<String, Callee>) -> String {
    let mut out = String::new();
    for (decl, c) in table {
        let borrowed: String = c
            .borrowed
            .iter()
            .map(|b| if *b { '1' } else { '0' })
            .collect();
        out.push_str(&format!(
            "{decl}\t{}\t{}\t{}\t{}\t{borrowed}\n",
            c.path,
            if c.is_static { "s" } else { "f" },
            c.monad.as_deref().unwrap_or(""),
            c.types.join("\u{1f}"),
        ));
    }
    out
}

/// The table [`callees_text`] wrote; `None` for a malformed one.
fn callees_from_text(text: &str) -> Option<BTreeMap<String, Callee>> {
    let mut out = BTreeMap::new();
    for line in text.lines() {
        let f: Vec<&str> = line.split('\t').collect();
        let [decl, path, kind, monad, types, borrowed] = f[..] else {
            return None;
        };
        out.insert(
            decl.to_string(),
            Callee {
                path: path.to_string(),
                is_static: kind == "s",
                monad: (!monad.is_empty()).then(|| monad.to_string()),
                types: if types.is_empty() {
                    Vec::new()
                } else {
                    types.split('\u{1f}').map(String::from).collect()
                },
                borrowed: borrowed.chars().map(|c| c == '1').collect(),
            },
        );
    }
    Some(out)
}

/// [`callees`], scanned.
fn callees_table(root: &Path, out_crate: &str) -> Result<BTreeMap<String, Callee>, String> {
    let deps = std::fs::read_to_string(crate::util::crate_dir(&root, out_crate).join("Cargo.toml"))
        .map(|t| crate::util::workspace_deps(&t))
        .unwrap_or_default();
    // The path `out_crate` names a crate's items by, when it reaches that crate.
    let base = |krate: &str| -> Option<String> {
        if krate == out_crate {
            Some("crate".to_string())
        } else {
            deps.get(krate).cloned()
        }
    };
    let mut reached: Vec<&str> = std::iter::once(out_crate)
        .chain(deps.keys().map(String::as_str))
        .collect();
    reached.sort_unstable();
    reached.dedup();
    let mut out: BTreeMap<String, Callee> = BTreeMap::new();
    let mut owner: BTreeMap<String, String> = BTreeMap::new();
    let mut twice = BTreeSet::new();
    let mut said: BTreeMap<String, (bool, Callee)> = BTreeMap::new();
    for krate in reached {
        let dir = crate::util::crate_dir(&root, krate);
        if !crate::lean_export::is_attributed(&dir) {
            continue;
        }
        let source = crate::lean_export::scan(&dir)?;
        if let Some(b) = base(krate) {
            ports_by_doc(&source, &b, &mut said);
        }
        for f in source.exports() {
            // A function another crate's table exports is that crate's port, at its own path.
            let home = crate_of_file(root, &f.file).unwrap_or_else(|| krate.to_string());
            let decl = &f.args().lean;
            match owner.get(decl) {
                Some(o) if *o != home => {
                    twice.insert(decl.clone());
                    continue;
                }
                Some(_) => continue,
                None => {}
            }
            owner.insert(decl.clone(), home.clone());
            if let Some(b) = base(&home) {
                out.insert(
                    decl.clone(),
                    port_callee(format!("{b}::{}", f.rust), &f.sig, f.args().monad.clone()),
                );
            }
        }
    }
    for d in twice {
        out.remove(&d);
    }
    for (decl, (_, callee)) in said {
        out.entry(decl).or_insert(callee);
    }
    if let Some(b) = base("lean-types") {
        let externs = root.join("ports/lean-types/src/externs");
        for (decl, c) in import_items(&externs, &format!("{b}::externs"))? {
            out.entry(decl).or_insert(c);
        }
    }
    // A constant with a global is read from it, never recomputed through the port computing it
    // (Lean computes each grammar once and shares it; the export stores the value there).
    for (_, (owner, path, decl)) in readers(root) {
        let Some(b) = base(&owner) else {
            continue;
        };
        out.insert(
            decl,
            Callee {
                path: format!("{b}::lean_globals::{path}"),
                is_static: true,
                monad: None,
                types: vec![],
                borrowed: vec![],
            },
        );
    }
    Ok(out)
}

/// The functions of a crate that nothing compiled calls, and so export nothing, by the declaration that their
/// documentation begins with. Of two, the one that takes what compiled Lean's does (its port entry).
fn ports_by_doc(
    source: &crate::lean_export::CrateSource,
    base: &str,
    said: &mut BTreeMap<String, (bool, Callee)>,
) {
    let mut texts: BTreeMap<&Path, Vec<String>> = BTreeMap::new();
    for f in source.fns.iter().filter(|f| f.attr.is_none()) {
        let lines = texts.entry(&f.file).or_insert_with(|| {
            let text = std::fs::read_to_string(&f.file).unwrap_or_default();
            text.lines().map(str::to_string).collect()
        });
        let above = lines[..(f.line - 1).min(lines.len())].iter().rev();
        let doc = above
            .map(|l| l.trim())
            .take_while(|l| l.starts_with("///") || l.starts_with("#["))
            .filter(|l| l.starts_with("///"))
            .last();
        let decl = doc.and_then(|l| l.strip_prefix("/// `")?.split(['`', ' ']).next());
        let Some(decl) = decl else { continue };
        let entry = f.rust.ends_with("_entry");
        if said.get(decl).is_some_and(|(had, _)| *had || !entry) {
            continue;
        }
        let callee = port_callee(format!("{base}::{}", f.rust), &f.sig, None);
        said.insert(decl.to_string(), (entry, callee));
    }
}

/// The crate directory a source file is in (`crates/<it>/src/..`).
fn crate_of_file(root: &Path, file: &Path) -> Option<String> {
    let rel = crate::util::CRATE_ROOTS
        .iter()
        .find_map(|r| file.strip_prefix(root.join(r)).ok())?;
    Some(
        rel.components()
            .next()?
            .as_os_str()
            .to_string_lossy()
            .into_owned(),
    )
}

/// A port as generated code calls it: its parameters' types as its source writes them
/// (`&mut MetaM<'_>`, `Obj`), whether each is borrowed (`&T`), and the monad handle it runs in
/// (its attribute's `monad =`, else its first parameter's, `&mut FormatterM<'_>`).
fn port_callee(path: String, sig: &syn::Signature, monad: Option<String>) -> Callee {
    let tys: Vec<&syn::Type> = sig
        .inputs
        .iter()
        .filter_map(|i| match i {
            syn::FnArg::Typed(p) => Some(&*p.ty),
            syn::FnArg::Receiver(_) => None,
        })
        .collect();
    let types: Vec<String> = tys.iter().map(|t| type_text(t)).collect();
    Callee {
        path,
        is_static: false,
        monad: monad.or_else(|| tys.first().and_then(|t| handle_of(t))),
        borrowed: types.iter().map(|t| t.starts_with('&')).collect(),
        types,
    }
}

/// `ty` as its source writes it, a space kept only between two identifier characters
/// (`&mut MetaM<'_>`, `impl Borrow<Name>`).
fn type_text(ty: &syn::Type) -> String {
    let text = quote::ToTokens::to_token_stream(ty).to_string();
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::new();
    for (i, &c) in chars.iter().enumerate() {
        if c != ' ' {
            out.push(c);
        } else if out.chars().last().is_some_and(word) && chars.get(i + 1).is_some_and(|&n| word(n))
        {
            out.push(' ');
        }
    }
    out
}

/// The monad handle a port's first parameter `ty` is: a mutable reference to a type with a
/// lifetime argument (`&mut FormatterM<'_>`: `FormatterM`).
fn handle_of(ty: &syn::Type) -> Option<String> {
    let syn::Type::Reference(r) = ty else {
        return None;
    };
    r.mutability?;
    let syn::Type::Path(p) = &*r.elem else {
        return None;
    };
    let seg = p.path.segments.last()?;
    let syn::PathArguments::AngleBracketed(a) = &seg.arguments else {
        return None;
    };
    matches!(a.args.first(), Some(syn::GenericArgument::Lifetime(_))).then(|| seg.ident.to_string())
}

/// The functions and statics of the `import!` blocks under `dir` (lean-types' `externs`), by Lean
/// name (each item's doc line names it), at `<prefix>::<module>::<name>`; a module named by a
/// keyword is written raw (`r#match`).
fn import_items(dir: &Path, prefix: &str) -> Result<BTreeMap<String, Callee>, String> {
    const KEYWORDS: [&str; 7] = ["match", "type", "fn", "impl", "macro", "use", "do"];
    fn walk(dir: &Path, path: &str, out: &mut BTreeMap<String, Callee>) -> Result<(), String> {
        let mut entries: Vec<_> = std::fs::read_dir(dir)
            .map_err(|e| format!("{}: {e}", dir.display()))?
            .flatten()
            .map(|e| e.path())
            .collect();
        entries.sort();
        for p in entries {
            let stem = p.file_stem().unwrap().to_string_lossy().to_string();
            let module = if KEYWORDS.contains(&stem.as_str()) {
                format!("r#{stem}")
            } else {
                stem.clone()
            };
            if p.is_dir() {
                walk(&p, &format!("{path}::{module}"), out)?;
                continue;
            }
            if p.extension().is_none_or(|e| e != "rs") || stem == "lib" {
                continue;
            }
            let here = if stem == "mod" {
                path.to_string()
            } else {
                format!("{path}::{module}")
            };
            let text = std::fs::read_to_string(&p).map_err(|e| e.to_string())?;
            let mut lean = None;
            for line in text.lines() {
                let l = line.trim();
                if let Some(n) = l.strip_prefix("/// `").and_then(|r| r.strip_suffix('`')) {
                    lean = Some(n.to_string());
                } else if let Some((rest, is_static)) = l
                    .strip_prefix("pub fn ")
                    .map(|r| (r, false))
                    .or_else(|| l.strip_prefix("pub static ").map(|r| (r, true)))
                {
                    let name: String = rest
                        .chars()
                        .take_while(|c| c.is_alphanumeric() || *c == '_')
                        .collect();
                    if let Some(n) = lean.take() {
                        let (borrowed, types) = if is_static {
                            (Vec::new(), Vec::new())
                        } else {
                            (borrowed_params(rest), param_types(rest))
                        };
                        out.insert(
                            n,
                            Callee {
                                path: format!("{here}::{name}"),
                                is_static,
                                monad: None,
                                types,
                                borrowed,
                            },
                        );
                    }
                }
            }
        }
        Ok(())
    }
    let mut out = BTreeMap::new();
    if dir.is_dir() {
        walk(dir, prefix, &mut out)?;
    }
    Ok(out)
}

/// The crate a generated file at `out` belongs to (`crates/<crate>/...`), slean-grammar by default.
pub fn out_crate(out: Option<&Path>) -> String {
    out.and_then(|p| {
        let mut it = p
            .components()
            .map(|c| c.as_os_str().to_string_lossy().to_string());
        while let Some(c) = it.next() {
            if c == "crates" || c == "engines" || c == "ports" {
                return it.next();
            }
        }
        None
    })
    .unwrap_or_else(|| "slean-lean".to_string())
}

/// The Rust name of a grammar definition of the generated module (its last component, snake
/// case, `_formatter`/`_parenthesizer` kept).
pub fn rust_fn_name(lean: &str, module_prefix: &str) -> String {
    let rest = lean
        .strip_prefix(module_prefix)
        .unwrap_or(lean)
        .trim_start_matches('.');
    let joined = rest
        .split('.')
        .map(|c| {
            crate::abi::types::snake(c)
                .trim_start_matches("r#")
                .to_string()
        })
        .collect::<Vec<_>>()
        .join("_");
    // a keyword (`extern`) becomes a raw identifier again
    crate::abi::types::snake(&joined)
}

/// Emits a Rust expression for `t`: calls go to the module's own generated functions (`local`)
/// or to the ports (`calls`); `params` name the definition's parameters.
pub fn emit(
    t: &Term,
    params: &[String],
    calls: &BTreeMap<String, Callee>,
    local: &BTreeMap<String, String>,
    missing: &mut BTreeSet<String>,
) -> String {
    match t {
        Term::Call(f, args) => {
            let borrowed: Vec<bool> = match (local.get(f), calls.get(f)) {
                (None, Some(c)) => c.borrowed.clone(),
                _ => Vec::new(),
            };
            let xs: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(i, x)| {
                    let e = emit(x, params, calls, local, missing);
                    if borrowed.get(i).copied().unwrap_or(false) {
                        format!("&{e}")
                    } else {
                        e
                    }
                })
                .collect();
            let c = match (local.get(f), calls.get(f)) {
                (Some(l), _) => l.clone(),
                (None, Some(c)) if !c.is_static => c.path.clone(),
                _ => {
                    missing.insert(f.clone());
                    format!("missing_{}", f.replace('.', "_"))
                }
            };
            format!("{c}({})", xs.join(", "))
        }
        // A constant is read from its global, never recomputed: Lean computes each grammar once
        // and shares it, and the export stores the generated value there (in initialization
        // order), so a definition of this module is read back the same way.
        Term::Ref(c) => match (calls.get(c), local.get(c)) {
            (Some(g), _) if g.is_static => format!("{}.get().clone()", g.path),
            (_, Some(l)) => format!("{l}()"),
            (Some(f), None) if f.borrowed.is_empty() => format!("{}()", f.path),
            (Some(_), None) => {
                // a function as a value: a closure, which needs import!'s partial applications
                missing.insert(format!("{c} (a function as a value)"));
                format!("missing_{}()", c.replace('.', "_"))
            }
            _ => {
                missing.insert(c.clone());
                format!("missing_{}()", c.replace('.', "_"))
            }
        },
        Term::Name(parts) => format!(
            "name(&[{}])",
            parts
                .iter()
                .map(|p| format!("{p:?}"))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Term::Nat(n) => format!("Nat::small({n})"),
        Term::Str(s) => format!("LString::new({s:?})"),
        Term::Bool(b) => b.to_string(),
        Term::Param(i) => format!("{}.clone()", params[*i]),
        Term::List(xs) => format!(
            "lean_types::List::from_vec(vec![{}])",
            xs.iter()
                .map(|x| emit(x, params, calls, local, missing))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Term::Array(xs) => format!(
            "lean_obj::LArray::from_vec(vec![{}])",
            xs.iter()
                .map(|x| emit(x, params, calls, local, missing))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Term::If(c, t, e) => format!(
            "if {} {{ {} }} else {{ {} }}",
            emit(c, params, calls, local, missing),
            emit(t, params, calls, local, missing),
            emit(e, params, calls, local, missing)
        ),
        Term::Not(c) => format!("!{}", emit(c, params, calls, local, missing)),
        Term::Unsupported(why) => {
            missing.insert(format!("<{why}>"));
            "unreachable!()".into()
        }
    }
}

/// The Rust type of a grammar definition's parameter.
fn param_type(lean: &str) -> Option<&'static str> {
    Some(match lean {
        "Nat" => "Nat",
        "Bool" => "bool",
        "String" => "LString",
        "Lean.Name" => "Name",
        "Lean.Parser.Parser" => "Parser",
        _ => return None,
    })
}

/// The generated Rust file of `module`'s parsers, the definitions left out with why, and the generated
/// ones with their Rust functions (for the crate's ports.txt).
pub type Emitted = (String, Vec<String>, Vec<(String, String)>);

/// See [`Emitted`].
pub fn emit_module(
    lib: &Path,
    module: &str,
    out_crate: &str,
    here: &str,
) -> Result<Emitted, String> {
    let md = read_module(lib, module)?;
    // The parameters compiled Lean borrows (`@&`, from the module's IR): a port taking one gets
    // an entry taking it by reference.
    let borrowed: BTreeMap<String, Vec<bool>> =
        match crate::abi::calls::module_ir(&[lib.to_path_buf()], module) {
            Ok(ir) => ir
                .decls
                .iter()
                .filter_map(|d| match d {
                    slean_ir::types::Decl::Fdecl { name, params, .. } => {
                        Some((name.to_string(), params.iter().map(|p| p.borrow).collect()))
                    }
                    _ => None,
                })
                .collect(),
            Err(_) => BTreeMap::new(),
        };
    let index = Index::load(lib, module)?;
    // spec 002 FR19: what the module's `_regBuiltin` entries register for each parser (category,
    // priority, doc string, ranges), written as the attribute of its generated constant.
    let (registrations, src_rel) =
        crate::builtin_attrs::fr19_module(&[lib.to_path_buf()], module).unwrap_or_default();
    let calls = callees(&crate::util::repo_root(), out_crate)?;
    let parsers: Vec<(&Grammar, Vec<(String, String)>, Term)> = md
        .grammars
        .iter()
        .filter(|g| g.kind == GrammarKind::Parser)
        .map(|g| {
            let (params, t) = translate(&md.arena, &index, g.ty, g.value);
            (g, params, t)
        })
        .collect();
    // The definitions generated: those whose every callee resolves, to a generated definition or
    // to a port. A definition left out is listed (a hand-written port supplies it, and the others
    // call that); drop definitions until every reference resolves.
    let mut local: BTreeMap<String, String> = parsers
        .iter()
        .filter(|(_, params, _)| params.iter().all(|(_, ty)| param_type(ty).is_some()))
        .filter(|(g, _, _)| !by_hand(&calls, &g.name, here))
        .map(|(g, _, _)| (g.name.clone(), rust_fn_name(&g.name, "Lean.Parser")))
        .collect();
    loop {
        let before = local.len();
        for (g, params, t) in &parsers {
            if !local.contains_key(&g.name) {
                continue;
            }
            let names: Vec<String> = params
                .iter()
                .enumerate()
                .map(|(i, (n, _))| param_name(n, i))
                .collect();
            let mut missing = BTreeSet::new();
            emit(t, &names, &calls, &local, &mut missing);
            if !missing.is_empty() {
                local.remove(&g.name);
            }
        }
        if local.len() == before {
            break;
        }
    }
    use slean_base::lean_release::ANSWERS_AS;
    let file = module.replace('.', "/");
    let holder = copyright_holder(&file);
    let mut out = format!(
        "//! Port of Lean v{ANSWERS_AS}'s `src/{file}.lean` (Copyright {holder}, Apache\n//! 2.0): its parsers, generated by `cargo xtask grammar-gen --emit {module}` from their\n//! definitions in {file}.olean (spec 023 FR62), as calls to the ported combinators.\n//! Never changed by hand: `cargo xtask grammar-gen --check` makes it again and compares.\n\n#![forbid(unsafe_code)]\n\nuse lean_obj::{{LString, Nat}};\nuse lean_types::lean::parser::types::Parser;\n#[allow(unused_imports)]\nuse lean_types::prelude::*;\n\nuse slean_lean::core::rt::names::name;\n"
    );
    let mut left_out = Vec::new();
    let mut attr_left_out: Vec<String> = Vec::new();
    let mut emitted = Vec::new();
    for (g, params, t) in &parsers {
        let names: Vec<String> = params
            .iter()
            .enumerate()
            .map(|(i, (n, _))| param_name(n, i))
            .collect();
        let mut missing = BTreeSet::new();
        let body = emit(t, &names, &calls, &local, &mut missing);
        if let Some(f) = local.get(&g.name) {
            let ps: Vec<String> = names
                .iter()
                .zip(params)
                .map(|(n, (_, ty))| format!("{n}: {}", param_type(ty).unwrap_or("?")))
                .collect();
            let attr = registrations
                .get(&g.name.to_string())
                // A parser registration needs the constant itself; a combinator's (a definition with
                // parameters) doc string and ranges go on its function.
                .filter(|d| params.is_empty() || d.parser.is_none())
                .map(|d| {
                    (
                        d.doc.is_some(),
                        crate::builtin_attrs::fr19_attribute(d, &src_rel, 0, "").map(|a| {
                            // An alias of another parser (`def nestedTactic := tacticSeqBracketed`):
                            // its `_regBuiltin` passes that constant's global, which the module
                            // initialized first, not the alias's own.
                            match t {
                                Term::Ref(c) if a.contains("builtin_parser(") => {
                                    let decl_line = format!("    decl = \"{}\",\n", g.name);
                                    a.replacen(
                                        &decl_line,
                                        &format!("{decl_line}    value = \"{c}\",\n"),
                                        1,
                                    )
                                }
                                _ => a,
                            }
                        }),
                    )
                });
            let head = match attr {
                Some((true, Ok(a))) => a,
                Some((false, Ok(a))) => format!("/// `{}`\n{a}", g.name),
                Some((_, Err(e))) => {
                    attr_left_out.push(format!("{}: {e}", g.name));
                    format!("/// `{}`\n", g.name)
                }
                None => format!("/// `{}`\n", g.name),
            };
            out.push_str(&format!(
                "\n{head}pub fn {f}({}) -> Parser {{\n    {body}\n}}\n",
                ps.join(", ")
            ));
            match borrowed.get(&g.name).filter(|b| b.iter().any(|&b| b)) {
                // An entry with compiled Lean's borrowed parameters by reference.
                Some(b) => {
                    let ps: Vec<String> = names
                        .iter()
                        .zip(params)
                        .zip(b.iter().chain(std::iter::repeat(&false)))
                        .map(|((n, (_, ty)), &b)| {
                            let ty = param_type(ty).unwrap_or("?");
                            if b {
                                format!("{n}: &{ty}")
                            } else {
                                format!("{n}: {ty}")
                            }
                        })
                        .collect();
                    let args: Vec<String> = names
                        .iter()
                        .zip(b.iter().chain(std::iter::repeat(&false)))
                        .map(|(n, &b)| if b { format!("{n}.clone()") } else { n.clone() })
                        .collect();
                    out.push_str(&format!(
                        "\n/// `{}` with compiled Lean's borrowed parameters (its port entry).\npub fn {f}_entry({}) -> Parser {{\n    {f}({})\n}}\n",
                        g.name,
                        ps.join(", "),
                        args.join(", ")
                    ));
                    emitted.push((g.name.clone(), format!("{f}_entry")));
                }
                None => emitted.push((g.name.clone(), f.clone())),
            }
        } else {
            left_out.push(format!(
                "{}: {}",
                g.name,
                if missing.is_empty() {
                    format!("parameter types {params:?}")
                } else {
                    format!("{missing:?}")
                }
            ));
        }
    }
    // `Nat` is imported only when a definition uses it.
    if !out.contains("Nat::") && !out.contains(": Nat") {
        out = out.replacen("use lean_obj::{LString, Nat};", "use lean_obj::LString;", 1);
    }
    // spec 023 FR68: the parsers inside one `parser_fns!` invocation (the module's own declarative
    // macro), one line each, broken past 120 columns: rustfmt leaves a macro invocation as written.
    const HEADER_END: &str = "use slean_lean::core::rt::names::name;\n";
    if let Some(at) = out.find(HEADER_END).map(|i| i + HEADER_END.len())
        && at < out.len()
    {
        let fns = out.split_off(at);
        out.push_str(PARSER_FNS_MACRO);
        out.push_str(&format!(
            "\nparser_fns! {{{}}}\n",
            crate::grammar_gen_pp::wrap_long_lines_with(&fns, 120, true)
        ));
    }
    left_out.extend(
        attr_left_out
            .into_iter()
            .map(|s| format!("its FR19 attribute: {s}")),
    );
    Ok((out, left_out, emitted))
}

/// spec 023 FR68: the declarative macro a generated parser module's functions are written in.
const PARSER_FNS_MACRO: &str = "
/// The module's parsers, laid out one line each by the generator.
macro_rules! parser_fns {
    ($($i:item)*) => {
        $($i)*
    };
}
";

/// A Rust name for parameter `i` named `n`: snake case, or `p{i}` for a macro-generated name
/// (`a._@.Lean.Parser._hyg.12`).
fn param_name(n: &str, i: usize) -> String {
    if n.contains('@') || n.contains("_hyg") {
        format!("p{i}")
    } else {
        crate::abi::types::snake(n)
    }
}

/// What generated code calls: a port or an extern (a function), or a global's reader.
#[derive(Clone, Debug)]
pub struct Callee {
    pub path: String,
    pub is_static: bool,
    /// The monad handle the function runs in (`m: &mut lean_types::monad::FormatterM` first:
    /// `FormatterM`), if any.
    pub monad: Option<String>,
    /// Per parameter of a function, its Rust type (`&lean_obj::Nat`).
    pub types: Vec<String>,
    /// Per parameter of a function, whether it takes its argument borrowed (`&T`, Lean's `@&`).
    pub borrowed: Vec<bool>,
}

/// The parameters of an `import!` function item (`name<..>(p0: T, p1: &U) -> R = ...`): whether
/// each is borrowed.
fn borrowed_params(item: &str) -> Vec<bool> {
    param_types(item)
        .iter()
        .map(|ty| ty.starts_with('&'))
        .collect()
}

/// The parameter types of an `import!` function item (`name<..>(p0: T, p1: &U) -> R = ...`).
pub fn param_types(item: &str) -> Vec<String> {
    let Some(open) = item.find('(') else {
        return Vec::new();
    };
    let mut depth = 0i32;
    let mut params = Vec::new();
    let mut cur = String::new();
    for ch in item[open + 1..].chars() {
        match ch {
            '(' | '<' | '[' => depth += 1,
            ')' if depth == 0 => break,
            ')' | '>' | ']' => depth -= 1,
            ',' if depth == 0 => {
                params.push(std::mem::take(&mut cur));
                continue;
            }
            _ => {}
        }
        cur.push(ch);
    }
    if !cur.trim().is_empty() {
        params.push(cur);
    }
    params
        .iter()
        .map(|p| {
            p.split_once(':')
                .map_or(String::new(), |(_, ty)| ty.trim().to_string())
        })
        .collect()
}

/// The readers of one crate's `lean_globals` file: (module path, `r#` kept; name; the declaration its
/// doc line names).
fn readers_of(text: &str) -> Vec<(String, String, String)> {
    let mut out = vec![];
    // The open braces: a module's name, or `None` for a `global!` block.
    let mut stack: Vec<Option<String>> = vec![];
    let mut doc = String::new();
    for line in text.lines() {
        let t = line.trim();
        if let Some(rest) = t
            .strip_prefix("pub mod ")
            .and_then(|r| r.strip_suffix(" {"))
        {
            stack.push(Some(rest.to_string()));
        } else if t.ends_with('{') {
            stack.push(None);
        } else if t == "}" {
            stack.pop();
        } else if let Some(d) = t.strip_prefix("/// `").and_then(|r| r.split('`').next()) {
            doc = d.to_string();
        } else if let Some(rest) = t.strip_prefix("pub static ") {
            let name: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            let module: Vec<&str> = stack.iter().flatten().map(String::as_str).collect();
            out.push((module.join("::"), name, std::mem::take(&mut doc)));
        }
    }
    out
}

/// Every crate's readers: the module path of each (no `r#`: `lean::parser::types::MAX_PREC`) →
/// (the crate directory, the path below its `lean_globals` with `r#` kept, the declaration).
fn readers(root: &std::path::Path) -> BTreeMap<String, (String, String, String)> {
    let mut out = BTreeMap::new();
    for e in crate::util::read_crate_dirs(&root)
        .into_iter()
        .flatten()
        .flatten()
    {
        let krate = e.file_name().to_string_lossy().to_string();
        let Ok(text) = std::fs::read_to_string(e.path().join("src/lean_globals.rs")) else {
            continue;
        };
        for (module, name, decl) in readers_of(&text) {
            let path = format!("{module}::{name}");
            out.insert(path.replace("r#", ""), (krate.clone(), path, decl));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 023 FR62: generated code calls what the crates it reaches port: its own crate's
    /// `#[lean_export]` functions as `crate::`, a dependency's by the dependency's name, an extern
    /// of lean-types and a global's reader; not a crate it does not depend on, nor a declaration two
    /// crates port. A port's types are as its source writes them, its monad handle its first
    /// `&mut H<'_>` parameter; the output's crate comes from `--out` (spec 002 FR32).
    #[test]
    fn callees_follow_the_output_crate() {
        let root = std::env::temp_dir().join(format!("grammar-callees-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let krate = |name: &str, deps: &str, lib: &str| {
            let dir = crate::util::crate_dir(&root, name);
            crate::lean_export::attributed_crate_for_test(&dir, lib);
            let toml = format!("[package]\nname = \"{name}\"\n\n[dependencies]\n{deps}");
            std::fs::write(dir.join("Cargo.toml"), toml).unwrap();
        };
        krate(
            "out",
            "dep = { path = \"../dep\" }\nlean-types = { path = \"../lean-types\" }\n",
            "#[lean_obj::lean_export(\"A.own\")]\n\
             pub fn own(m: &mut FormatterM<'_>, x: &Obj, n: Nat) -> Result<(), Exception> {\n    todo!()\n}\n\
             #[lean_obj::lean_export(\"A.both\")]\npub fn both() {}\n",
        );
        std::fs::create_dir_all(root.join("crates/out/src")).unwrap();
        std::fs::write(
            root.join("crates/out/src/lean_globals.rs"),
            "pub mod lean {\n    pub mod parser {\n        lean_obj::own_global! {\n            /// `Lean.Parser.maxPrec`\n            pub static MAX_PREC: Nat = crate::exports::p::l_Lean_Parser_maxPrec;\n        }\n    }\n}\n",
        )
        .unwrap();
        krate(
            "dep",
            "",
            "/// `A.said`: what nothing compiled calls exports nothing.\npub fn said(x: Obj) -> Obj {\n    x\n}\n\
             /// `A.said` as compiled Lean calls it.\npub fn said_entry(x: &Obj) -> Obj {\n    x.clone()\n}\n\
             /// `A.dep` in words, whose port is another.\npub fn words() {}\n\
             pub mod m {\n    #[lean_obj::lean_export(\"A.dep\")]\n    pub fn f(x: Obj) -> Obj {\n        x\n    }\n}\n\
             #[lean_obj::lean_export(\"A.both\")]\npub fn both() {}\n",
        );
        krate(
            "other",
            "",
            "#[lean_obj::lean_export(\"A.other\")]\npub fn g() {}\n",
        );
        let externs = root.join("ports/lean-types/src/externs/init");
        std::fs::create_dir_all(&externs).unwrap();
        std::fs::write(
            externs.join("io.rs"),
            "lean_obj::import! {\n    /// `IO.sleep`\n    pub fn sleep(ms0: u32, h1: &lean_obj::Obj) -> lean_obj::Obj = \"lean_io_sleep\";\n}\n",
        )
        .unwrap();
        let c = callees(&root, "out").unwrap();
        let own = &c["A.own"];
        assert_eq!(own.path, "crate::own");
        assert_eq!(own.types, ["&mut FormatterM<'_>", "&Obj", "Nat"]);
        assert_eq!(own.borrowed, [true, true, false]);
        assert_eq!(own.monad.as_deref(), Some("FormatterM"));
        let dep = &c["A.dep"];
        assert_eq!(dep.path, "dep::m::f");
        assert_eq!(dep.types, ["Obj"]);
        assert_eq!(dep.monad, None);
        assert!(!c.contains_key("A.both"), "a declaration two crates port");
        assert!(
            !c.contains_key("A.other"),
            "a crate `out` does not depend on"
        );
        // What nothing compiled calls is found by its documentation, as compiled Lean's own calls it where there's one.
        assert_eq!(c["A.said"].path, "dep::said_entry");
        assert_eq!(c["A.said"].borrowed, [true]);
        // What a module has by hand isn't made a second time in another; a global's reader isn't its port.
        assert!(by_hand(&c, "A.own", "crate::grammar::term"));
        assert!(!by_hand(&c, "A.own", "crate"));
        assert!(!by_hand(&c, "Lean.Parser.maxPrec", "crate::grammar::term"));
        assert!(!by_hand(&c, "A.nobody_s", "crate::grammar::term"));
        let sleep = &c["IO.sleep"];
        assert_eq!(sleep.path, "lean_types::externs::init::io::sleep");
        assert_eq!(sleep.borrowed, [false, true]);
        let max_prec = &c["Lean.Parser.maxPrec"];
        assert!(max_prec.is_static);
        assert_eq!(max_prec.path, "crate::lean_globals::lean::parser::MAX_PREC");
        // From `dep`, `out`'s ports are out of reach.
        let from_dep = callees(&root, "dep").unwrap();
        assert_eq!(from_dep["A.dep"].path, "crate::m::f");
        assert!(!from_dep.contains_key("A.own"));
        let _ = std::fs::remove_dir_all(&root);
        assert_eq!(
            out_crate(Some(Path::new("ports/slean-lean/src/elab/term/gen_pp.rs"))),
            "slean-lean"
        );
        assert_eq!(out_crate(Some(Path::new("/tmp/x.rs"))), "slean-lean");
        assert_eq!(out_crate(None), "slean-lean");
    }

    fn callee(path: &str, borrowed: &[bool]) -> Callee {
        Callee {
            path: path.into(),
            is_static: false,
            monad: None,
            types: Vec::new(),
            borrowed: borrowed.to_vec(),
        }
    }

    /// spec 023 FR62: a generated file with another word in it than the generator's is refused, at its line; another
    /// layout, a comment and the formatter's last comma are no difference.
    #[test]
    fn a_generated_file_changed_by_hand_is_refused() {
        let made = "/// `A.b`\npub fn f(x: Obj) -> Obj { g(x.clone(), \"a\") }\n";
        let is = "/// `A.b`\npub fn f(\n    x: Obj,\n) -> Obj {\n    // a note\n    g(x.clone(), \"a\")\n}\n";
        assert_eq!(differs(is, made), None);
        let line = |from: &str, to: &str| {
            let said = differs(&is.replace(from, to), made).unwrap_or_default();
            said.split(' ').nth(1).unwrap_or("").to_string()
        };
        assert_eq!(line("A.b", "A.c"), "1");
        assert_eq!(line("\"a\"", "\"b\""), "6");
        assert_eq!(line("g(x.clone(),", "g(x,"), "6");
        assert_eq!(line("\n}\n", "\n}\npub fn more() {}\n"), "8");
        assert!(differs("", made).is_some());
        // ... and made again it says what it takes away.
        let more = format!("{is}pub mod by_hand {{\n    pub static MINE: u8 = 1;\n}}\n");
        assert_eq!(gone(&more, made), ["mod by_hand", "static MINE"]);
        assert!(gone(is, made).is_empty());
    }

    /// spec 023 FR62: a function that nothing reaches isn't written, and neither is what only such a one calls. What has an attribute stays, and so does what a file
    /// calls that's written by hand, or another generated one.
    #[test]
    fn a_function_that_nothing_reaches_is_left_out() {
        let made = |text: &str, ports: &[&str]| Made {
            text: text.into(),
            left_out: Vec::new(),
            ports: ports
                .iter()
                .map(|p| (p.to_uppercase(), p.to_string()))
                .collect(),
        };
        let mut one = made(
            "use a::b;\n\npp_fns! {\n/// `A.found`\n#[reg(\"A.found\")]\npub fn found(m: &mut M) { near(m); { away(m) } }\n\n\
             /// `A.idle`\npub fn idle(m: &mut M) { only(m) }\n\n/// `A.near`\npub fn near(m: &mut M) { m.go() }\n\n\
             /// `A.only`\npub fn only(\n    m: &mut M,\n) { m.go() }\n\n/// `A.hand`\npub fn hand(m: &mut M) { m.go() }\n}\n\npp_names! { N \"idle\" }\n",
            &["found", "idle", "near", "only", "hand"],
        );
        let mut two = made(
            "/// `B.away`\npub fn away(m: &mut M) { m.go() }\n",
            &["away"],
        );
        let whole = two.text.clone();
        leave_out_idle(
            &mut [&mut one, &mut two],
            &names_used("fn main() { x::hand(m) }"),
        );
        assert_eq!(
            one.text,
            "use a::b;\n\npp_fns! {\n/// `A.found`\n#[reg(\"A.found\")]\npub fn found(m: &mut M) { near(m); { away(m) } }\n\n\
             \n/// `A.near`\npub fn near(m: &mut M) { m.go() }\n\n\n/// `A.hand`\npub fn hand(m: &mut M) { m.go() }\n}\n\npp_names! { N \"idle\" }\n"
        );
        assert_eq!(two.text, whole);
        let ports: Vec<&str> = one.ports.iter().map(|(_, rust)| rust.as_str()).collect();
        assert_eq!(ports, ["found", "near", "hand"]);
    }

    /// spec 023 FR62: a generated file says in its first lines what makes it, over the end of a line as well. What a
    /// directory's `mod.rs` says of all its files is no command.
    #[test]
    fn a_generated_file_says_what_makes_it() {
        let file = std::env::temp_dir().join(format!("grammar-command-{}.rs", std::process::id()));
        let of = |text: &str| {
            std::fs::write(&file, text).unwrap();
            command_of(file.clone()).map(|(_, of, module)| (of, module))
        };
        let head = "//! Its formatters, generated by `cargo xtask grammar-gen --emit-pp\n//! Lean.Parser.Term` from\n";
        assert_eq!(
            of(head),
            Some((Of::Printers, "Lean.Parser.Term".to_string()))
        );
        assert_eq!(
            of("//! Each generated by `cargo xtask grammar-gen --emit <module>`.\n"),
            None
        );
        assert_eq!(
            of("fn f() {}\n// generated by `cargo xtask grammar-gen --emit A`\n"),
            None
        );
        let _ = std::fs::remove_file(&file);
        assert_eq!(
            module_of_file(Path::new("ports/slean-lean/src/grammar/term.rs")),
            "crate::grammar::term"
        );
    }

    /// spec 023 FR62: a grammar becomes calls to the ported combinators, borrowed parameters get
    /// references, globals are read, and a function used as a value is reported (its definition
    /// is left out: a closure over a port needs a partial application).
    #[test]
    fn grammar_terms_become_safe_calls() {
        let mut calls = BTreeMap::new();
        calls.insert(
            "Lean.Parser.andthen".to_string(),
            callee("crate::parser::basic::andthen", &[false, false]),
        );
        calls.insert(
            "Lean.Parser.ppDedent".to_string(),
            callee("crate::parser::extra::pp_dedent", &[true]),
        );
        calls.insert(
            "Lean.Parser.symbol".to_string(),
            callee("crate::parser::basic::symbol", &[false]),
        );
        calls.insert(
            "Lean.Parser.ppLine".to_string(),
            Callee {
                path: "crate::parser::extra::PP_LINE".into(),
                is_static: true,
                monad: None,
                types: Vec::new(),
                borrowed: Vec::new(),
            },
        );
        calls.insert(
            "Lean.Parser.Term.isIdent".to_string(),
            callee("crate::parser::term::is_ident", &[true]),
        );
        let mut local = BTreeMap::new();
        local.insert(
            "Lean.Parser.Level.hole".to_string(),
            "level_hole".to_string(),
        );
        let t = Term::Call(
            "Lean.Parser.andthen".into(),
            vec![
                Term::Call(
                    "Lean.Parser.ppDedent".into(),
                    vec![Term::Ref("Lean.Parser.ppLine".into())],
                ),
                Term::If(
                    Box::new(Term::Param(0)),
                    Box::new(Term::Call(
                        "Lean.Parser.symbol".into(),
                        vec![Term::Str("(".into())],
                    )),
                    Box::new(Term::Ref("Lean.Parser.Level.hole".into())),
                ),
            ],
        );
        let mut missing = BTreeSet::new();
        let e = emit(&t, &["b".to_string()], &calls, &local, &mut missing);
        assert!(missing.is_empty(), "{missing:?}");
        assert_eq!(
            e,
            "crate::parser::basic::andthen(crate::parser::extra::pp_dedent(&crate::parser::extra::PP_LINE.get().clone()), if b.clone() { crate::parser::basic::symbol(LString::new(\"(\")) } else { level_hole() })"
        );
        let mut missing = BTreeSet::new();
        emit(
            &Term::Ref("Lean.Parser.Term.isIdent".into()),
            &[],
            &calls,
            &local,
            &mut missing,
        );
        assert_eq!(
            missing.into_iter().collect::<Vec<_>>(),
            ["Lean.Parser.Term.isIdent (a function as a value)"]
        );
        // a definition of the module that has a global is read from it, not recomputed
        calls.insert(
            "Lean.Parser.Level.hole".to_string(),
            Callee {
                path: "crate::parser::level::HOLE".into(),
                is_static: true,
                monad: None,
                types: Vec::new(),
                borrowed: Vec::new(),
            },
        );
        let mut missing = BTreeSet::new();
        let e = emit(
            &Term::Ref("Lean.Parser.Level.hole".into()),
            &[],
            &calls,
            &local,
            &mut missing,
        );
        assert_eq!(e, "crate::parser::level::HOLE.get().clone()");
    }

    /// spec 023 FR62: the generator reads an import's signature (lean-types' externs) for borrowed
    /// parameters, and
    /// names generated definitions after their Lean names.
    #[test]
    fn signatures_and_names() {
        assert_eq!(
            borrowed_params(
                "set_expected(expected0: lean_types::List<lean_obj::LString>, a1: &lean_types::lean::parser::types::Parser) -> lean_types::lean::parser::types::Parser = \"l_Lean_Parser_setExpected\";"
            ),
            [false, true]
        );
        assert_eq!(
            borrowed_params(
                "f<T0: lean_obj::Value>(a0: &lean_types::init::system::st::Ref<lean_obj::Obj, T0>, b1: bool) -> bool = \"f\"(_, a0, b1);"
            ),
            [true, false]
        );
        assert_eq!(
            rust_fn_name("Lean.Parser.Level.paren", "Lean.Parser"),
            "level_paren"
        );
        assert_eq!(
            rust_fn_name("Lean.Parser.Attr.extern", "Lean.Parser"),
            "attr_extern"
        );
        assert_eq!(
            rust_fn_name("Lean.Parser.levelParser", "Lean.Parser"),
            "level_parser"
        );
    }
}

/// The copyright holder in the header of the Lean source `src/<file>.lean` of the Lean checkout, or
/// else of the branch's release toolchain (`$LEAN_SYSROOT/src/lean`, the same sources: a machine without a Lean
/// checkout regenerates the same header) (`Copyright (c) <year> <holder>. All rights
/// reserved.`, any case); Microsoft Corporation (most of the parsers' files) when neither can be read.
fn copyright_holder(file: &str) -> String {
    let rel = format!("{file}.lean");
    let mut candidates = vec![std::path::Path::new("target/lean4/src").join(&rel)];
    if let Ok(stock) = crate::util::lean_sysroot() {
        candidates.push(stock.join("src/lean").join(&rel));
    }
    let header = candidates
        .iter()
        .find_map(|p| std::fs::read_to_string(p).ok())
        .unwrap_or_default();
    header
        .lines()
        .find_map(|l| l.trim().strip_prefix("Copyright (c) "))
        .and_then(|rest| rest.split_once(' ').map(|(_year, holder)| holder))
        .map(|holder| {
            holder
                .split(". All ")
                .next()
                .unwrap_or(holder)
                .trim_end_matches('.')
                .to_string()
        })
        .unwrap_or_else(|| "Microsoft Corporation".to_string())
}

/// The .olean directory to read: `lib` when it exists, else the branch's release toolchain's own
/// (`$LEAN_SYSROOT/lib/lean`, the same modules' .olean files), so a checkout without a Lean build
/// (a machine without a Lean build) still writes grammars (spec 023 FR62; Dec 11: a regeneration
/// failed on stage1's missing Lean/Parser/Attr.olean).
fn lib_or_toolchain(lib: PathBuf, sysroot: Option<PathBuf>) -> PathBuf {
    // A complete build only: a build still running has the directory but not every module's
    // .olean (Dec 11: a half-built stage1 bounced IR's lake2 on Lean/Parser/Attr.olean).
    if lib.join("Lean/Parser/Attr.olean").is_file() && lib.join("Lean.olean").is_file() {
        return lib;
    }
    match sysroot.map(|s| s.join("lib/lean")) {
        Some(t) if t.is_dir() => t,
        _ => lib,
    }
}

#[cfg(test)]
mod lib_tests {
    /// spec 023 FR62: without the Lean build's .olean directory, grammar-gen reads the
    /// toolchain's (positive control: an existing build directory is kept).
    #[test]
    fn grammar_gen_falls_back_to_the_toolchain_oleans() {
        let base = std::env::temp_dir().join(format!("grammar-lib-{}", std::process::id()));
        let build = base.join("stage1/lib/lean");
        let sysroot = base.join("toolchain");
        std::fs::create_dir_all(sysroot.join("lib/lean")).unwrap();
        assert_eq!(
            super::lib_or_toolchain(build.clone(), Some(sysroot.clone())),
            sysroot.join("lib/lean")
        );
        // A half-built directory (no .olean files yet) still reads the toolchain's.
        std::fs::create_dir_all(&build).unwrap();
        assert_eq!(
            super::lib_or_toolchain(build.clone(), Some(sysroot.clone())),
            sysroot.join("lib/lean")
        );
        std::fs::create_dir_all(build.join("Lean/Parser")).unwrap();
        std::fs::write(build.join("Lean/Parser/Attr.olean"), "").unwrap();
        std::fs::write(build.join("Lean.olean"), "").unwrap();
        assert_eq!(super::lib_or_toolchain(build.clone(), Some(sysroot)), build);
        let _ = std::fs::remove_dir_all(&base);
    }
}
