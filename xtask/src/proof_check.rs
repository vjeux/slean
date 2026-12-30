//! `cargo xtask proof-check` (spec 003 FR24): verifies every Lean 4 formal proof under `proofs/`
//! using `slean` itself (`target/slean-toolchain/bin/lean`), enforcing zero `sorry`/`admit`/custom
//! `axiom` declarations and verifying every `#print axioms` line uses only standard Lean axioms
//! (`propext`, `Classical.choice`, `Quot.sound`). A proof is a file of its own, or a package of Lake's in a
//! directory of its own, whose files have tables of the code too (spec 003 FR35).

use rayon::prelude::*;
use slean_base::lean_text::{self, Kind};
use slean_oracle::toolchain::users_command;
use std::path::{Path, PathBuf};
use std::time::Instant;

pub const USAGE: &str = "  proof-check [--lean BIN] [FILE|DIRECTORY...] | --ties | --digest FILE FUNCTION
      spec 003 FR24: verify proofs/*.lean and the packages in proofs/*/ that have tables of the code (or
      the given ones) with BIN (default target/slean-toolchain/bin/lean, and the lake beside it): zero
      sorry/admit/custom axioms in source, zero errors or warnings, and every #print axioms line uses only
      propext, Classical.choice, and Quot.sound.
      spec 003 FR35: and each function in a proof's table of the code (`| here | in the code | as read |`)
      is the one that the proof was read against: --ties asks that alone, of every proof, and runs no Lean.
      `--digest` prints the row of FUNCTION (`name`, `Type::name` or `module::name`) of FILE as it is now.
";

const ALLOWED_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// spec 003 FR35: the proofs that have no table of the code they're tied to yet. This list may only get shorter: a new proof has its table.
const UNTIED: &[&str] = &[
    "AbiFrameProtocol.lean",
    "AllocPackedProtocol.lean",
    "CompactedRegion.lean",
    "DeclIncrCutoff.lean",
    "IrClosureAbi.lean",
    "IrUniquenessBounds.lean",
    "LspSnapshotProtocol.lean",
    "MetaArenaRollback.lean",
    "SessionRefcount.lean",
    "ShareCommonThunk.lean",
    "TreeMaps.lean",
];

/// One row of a proof's table of the code that it's about (spec 003 FR35): the models, the file and the function, and the first eight
/// digits of [`fingerprint`] of that function as it was when the proof was last read against it.
#[derive(Debug, PartialEq)]
pub struct Tie {
    pub models: String,
    pub file: String,
    /// `name`, `Type::name` for a type's own, or `module::name` for one of a module within the file.
    pub function: String,
    pub digits: String,
}

/// The rows of the table in `text`, a proof's source: lines `| models | path/to/file.rs function | 1a2b3c4d |` after a line that is
/// `| here | in the code | as read |`, up to the first line that isn't a row. One of that form anywhere else is an error: nobody would ask it. (Dec 28: a
/// merge's `<<<<<<<` in the middle of three tables ended them, 52 of their 86 rows weren't asked any more, and all was right.)
pub fn ties(text: &str) -> Result<Vec<Tie>, String> {
    let mut out = Vec::new();
    // (a table goes on to the first line that isn't one of its rows; every head opens one, however many there are)
    let mut within = false;
    let mut rows = 0;
    for (n, l) in text.lines().map(str::trim).enumerate() {
        let n = n + 1;
        if is_head(l) {
            if within && rows == 0 {
                return Err(format!("line {n}: a code's table without a row before it"));
            }
            (within, rows) = (true, 0);
            continue;
        }
        if !within {
            if is_row(l) {
                return Err(format!(
                    "line {n}: a row of the code's table that stands in none: what's above it isn't one, and ended the table: {l}"
                ));
            }
            continue;
        }
        if l.starts_with("|---") || l.starts_with("|:--") {
            continue;
        }
        if !l.starts_with('|') {
            if rows == 0 {
                return Err(format!("line {n}: a code's table without a row"));
            }
            within = false;
            continue;
        }
        let Some(row) = l.strip_prefix('|').and_then(|r| r.strip_suffix('|')) else {
            return Err(format!(
                "line {n}: a row of the code's table that doesn't end with `|`: {l}"
            ));
        };
        let cells: Vec<&str> = row.split('|').map(str::trim).collect();
        let [models, code, digits] = cells[..] else {
            return Err(format!(
                "line {n}: a row of the code's table has {} cells, not 3: {l}",
                cells.len()
            ));
        };
        let unquote = |s: &str| s.trim_matches('`').to_string();
        let (file, function) = code
            .split_once(' ')
            .map(|(f, name)| (unquote(f), unquote(name.trim())))
            .ok_or_else(|| format!("line {n}: no `file function` in the row: {l}"))?;
        let digits = unquote(digits);
        if digits.len() != 8 || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!(
                "line {n}: not eight hexadecimal digits: `{digits}` in {l}"
            ));
        }
        out.push(Tie {
            models: unquote(models),
            file,
            function,
            digits,
        });
        rows += 1;
    }
    if within && rows == 0 {
        return Err("a code's table without a row".into());
    }
    Ok(out)
}

/// Whether `l` is the head of the code's table.
fn is_head(l: &str) -> bool {
    let cells: Vec<&str> = l.trim_matches('|').split('|').map(str::trim).collect();
    cells == ["here", "in the code", "as read"]
}

/// Whether `l` has the form of one of the table's rows: three cells, a Rust file and a function in the second, eight hexadecimal digits in the third.
fn is_row(l: &str) -> bool {
    let row = l.strip_prefix('|').and_then(|r| r.strip_suffix('|'));
    let cells: Vec<&str> = row.unwrap_or_default().split('|').map(str::trim).collect();
    let [_, code, digits] = cells[..] else {
        return false;
    };
    let digits = digits.trim_matches('`');
    let is_code = |(file, function): (&str, &str)| {
        file.trim_matches('`').ends_with(".rs") && !function.trim().is_empty()
    };
    digits.len() == 8
        && digits.bytes().all(|b| b.is_ascii_hexdigit())
        && code.split_once(' ').is_some_and(is_code)
}

/// The digest of the function `function` of the Rust source `text` (`name`, or `Type::name` for the one of a type's
/// `impl`, or `Trait::name` for one that a trait itself has), or of the constant, static, type or module within the file of that name, by its
/// tokens, documentation, comments and what's only for tests left out ([`crate::one_answer::flat`]): what a proof is read against. One of such a
/// module is `module::name` where others have its name. `None` where there is none, and an error where there are two.
pub fn fingerprint(text: &str, function: &str) -> Result<Option<String>, String> {
    use syn::visit::Visit;
    /// What an item is in: a type's `impl`, a trait, or a module within the file.
    #[derive(PartialEq)]
    enum In {
        Type(String),
        Module(String),
    }
    struct Find<'a> {
        name: &'a str,
        within: Option<&'a str>,
        at: Vec<proc_macro2::TokenStream>,
        here: Vec<In>,
    }
    impl Find<'_> {
        /// Notes the item `t` of the name `name`, which is of no type's `impl`, if it's one that's asked for.
        fn item(&mut self, name: &syn::Ident, attrs: &[syn::Attribute], t: &impl quote::ToTokens) {
            let here = match (self.within, self.here.last()) {
                (None, _) => true,
                (Some(within), Some(In::Module(m))) => m == within,
                _ => false,
            };
            if here && name == self.name && !crate::one_answer::only_for_tests(attrs) {
                self.at.push(t.to_token_stream());
            }
        }
        /// The same of a function of a type's `impl` or of a trait.
        fn its(&mut self, name: &syn::Ident, attrs: &[syn::Attribute], t: &impl quote::ToTokens) {
            let is_its = match (self.within, self.here.last()) {
                (Some(within), Some(In::Type(of))) => of == within,
                _ => false,
            };
            if is_its && name == self.name && !crate::one_answer::only_for_tests(attrs) {
                self.at.push(t.to_token_stream());
            }
        }
    }
    impl<'b> Visit<'b> for Find<'_> {
        fn visit_item_impl(&mut self, i: &'b syn::ItemImpl) {
            if crate::one_answer::only_for_tests(&i.attrs) {
                return;
            }
            let ty = match &*i.self_ty {
                syn::Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
                _ => None,
            };
            self.here.push(In::Type(ty.unwrap_or_default()));
            syn::visit::visit_item_impl(self, i);
            self.here.pop();
        }
        fn visit_item_mod(&mut self, m: &'b syn::ItemMod) {
            if !crate::one_answer::only_for_tests(&m.attrs) {
                self.item(&m.ident, &m.attrs, m);
                self.here.push(In::Module(m.ident.to_string()));
                syn::visit::visit_item_mod(self, m);
                self.here.pop();
            }
        }
        fn visit_item_fn(&mut self, f: &'b syn::ItemFn) {
            self.item(&f.sig.ident, &f.attrs, f);
        }
        fn visit_item_const(&mut self, c: &'b syn::ItemConst) {
            self.item(&c.ident, &c.attrs, c);
        }
        fn visit_item_static(&mut self, s: &'b syn::ItemStatic) {
            self.item(&s.ident, &s.attrs, s);
        }
        fn visit_item_struct(&mut self, s: &'b syn::ItemStruct) {
            self.item(&s.ident, &s.attrs, s);
        }
        fn visit_item_enum(&mut self, e: &'b syn::ItemEnum) {
            self.item(&e.ident, &e.attrs, e);
        }
        fn visit_impl_item_fn(&mut self, f: &'b syn::ImplItemFn) {
            self.its(&f.sig.ident, &f.attrs, f);
        }
        fn visit_item_trait(&mut self, t: &'b syn::ItemTrait) {
            if !crate::one_answer::only_for_tests(&t.attrs) {
                self.here.push(In::Type(t.ident.to_string()));
                syn::visit::visit_item_trait(self, t);
                self.here.pop();
            }
        }
        fn visit_trait_item_fn(&mut self, f: &'b syn::TraitItemFn) {
            // (one that has no body is each type's own)
            if f.default.is_some() {
                self.its(&f.sig.ident, &f.attrs, f);
            }
        }
    }
    let file = syn::parse_file(text).map_err(|e| format!("not Rust: {e}"))?;
    let (within, name) = match function.rsplit_once("::") {
        Some((ty, name)) => (Some(ty), name),
        None => (None, function),
    };
    let mut find = Find {
        name,
        within,
        at: Vec::new(),
        here: Vec::new(),
    };
    find.visit_file(&file);
    let code = match &find.at[..] {
        [] => return Ok(None),
        [one] => one.clone(),
        _ => {
            return Err(format!(
                "{} functions are called `{function}`",
                find.at.len()
            ));
        }
    };
    let mut toks = Vec::new();
    crate::one_answer::flat(code, &mut toks);
    let mut words = String::new();
    for t in toks {
        use crate::one_answer::Kind;
        let w = match t.kind {
            Kind::Name(n) | Kind::Literal(n) => n,
            Kind::Mark(c) => c.to_string(),
            Kind::Open(d) => format!("{d:?}("),
            Kind::Close(d) => format!("){d:?}"),
            Kind::Text(t) => format!("{t:?}"),
            Kind::Import(path, name) => format!("use {path} as {name}"),
        };
        words.push_str(&w);
        words.push(' ');
    }
    let digest = slean_base::hash::hex(&slean_base::hash::digest(words.as_bytes()));
    Ok(Some(digest[..8].to_string()))
}

/// spec 003 FR35: an error for each row of `proof`'s table (its source `text`) whose function isn't there any more in the tree at
/// `root`, or isn't what the proof was read against, with the digits that it has now; and for a proof without a table that isn't on
/// [`UNTIED`].
pub fn check_ties(root: &Path, proof: &Path, text: &str) -> Result<usize, String> {
    let name = proof
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or_default();
    let ties = ties(text).map_err(|e| format!("{}: {e}", proof.display()))?;
    if ties.is_empty() {
        return match UNTIED.contains(&name) {
            true => Ok(0),
            false => Err(format!(
                "{}: no table of the code that it's about (`| here | in the code | as read |`, spec 003 FR35)",
                proof.display()
            )),
        };
    }
    if UNTIED.contains(&name) {
        return Err(format!(
            "{}: has its table now: take it off `UNTIED` in xtask/src/proof_check.rs",
            proof.display()
        ));
    }
    let mut wrong = Vec::new();
    for t in &ties {
        let path = root.join(&t.file);
        let Ok(source) = std::fs::read_to_string(&path) else {
            wrong.push(format!("{} {}: there is no such file", t.file, t.function));
            continue;
        };
        match fingerprint(&source, &t.function) {
            Ok(Some(d)) if d == t.digits => {}
            Ok(Some(d)) => wrong.push(format!(
                "{} {} ({}) is another than the proof was read against: it's `{d}` now, the table says `{}`; read the proof against it, then write `{d}`",
                t.file, t.function, t.models, t.digits
            )),
            Ok(None) => wrong.push(format!("{} {}: there is no such function", t.file, t.function)),
            Err(e) => wrong.push(format!("{} {}: {e}", t.file, t.function)),
        }
    }
    match wrong.is_empty() {
        true => Ok(ties.len()),
        false => Err(format!("{}:\n  {}", proof.display(), wrong.join("\n  "))),
    }
}

/// Static source check (spec 003 FR24): refuses any live `sorry`, `admit`, or `axiom` declaration
/// outside comments and strings.
pub fn check_source_clean(text: &str) -> Result<(), String> {
    let (mut line, mut read, mut before) = (1, 0, "");
    for t in lean_text::tokens(text) {
        line += text[read..t.start].matches('\n').count();
        read = t.start;
        if matches!(t.kind, Kind::Str | Kind::Char | Kind::Doc) {
            continue;
        }
        let word = |w: &str| matches!(w, "sorry" | "admit");
        if let Some(word) = t.text.split(['.', '«', '»', '`']).find(|w| word(w)) {
            return Err(format!("line {line}: forbidden `{word}` in proof source"));
        }
        // (`#print axiom` declares none)
        if t.is("axiom") && before != "print" {
            return Err(format!(
                "line {line}: forbidden custom `axiom` declaration in proof source"
            ));
        }
        before = t.text;
    }
    Ok(())
}

/// Validates stdout from running Lean on a proof file with `#print axioms` checks:
/// - refuses any `error:` or `warning:` lines;
/// - requires at least one `'...' depends on axioms: [...]` report (including Lean's multi-line
///   wrapped lists);
/// - refuses `sorryAx` or any axiom outside [`ALLOWED_AXIOMS`].
pub fn check_axioms_output(out: &str) -> Result<usize, String> {
    // (`lean` says `FILE:1:2: warning: …`, `lake build` `warning: FILE:1:2: …`)
    let clean = |line: &str| match ["error", "warning"]
        .iter()
        .find(|w| line.starts_with(&format!("{w}:")) || line.contains(&format!(": {w}")))
    {
        Some(what) => Err(format!("Lean {what}: {line}")),
        None => Ok(()),
    };
    let mut checked = 0usize;
    let mut lines = out.lines();
    while let Some(line) = lines.next() {
        clean(line)?;
        if let Some((_, rest)) = line.split_once("depends on axioms:") {
            checked += 1;
            let mut list = rest.trim().to_string();
            while !list.ends_with(']') {
                let Some(next) = lines.next() else {
                    return Err(format!("unterminated axiom list: {line}"));
                };
                clean(next)?;
                list.push(' ');
                list.push_str(next.trim());
            }
            let inner = list
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .ok_or_else(|| format!("malformed axiom list: {line}"))?;
            for ax in inner.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                if !ALLOWED_AXIOMS.contains(&ax) {
                    return Err(format!("non-standard axiom `{ax}` in: {line}"));
                }
            }
        } else if line.contains("does not depend on any axioms") {
            checked += 1;
        }
    }
    if checked == 0 {
        return Err(
            "no `#print axioms` output found: add `#print axioms` for every main theorem".into(),
        );
    }
    Ok(checked)
}

/// The proofs under `root`, sorted: the files `proofs/*.lean`, and the directories of `proofs` that are packages with a table of the code in one of
/// their files. (The other directories are held to the code by checks of their own.)
pub fn proof_files(root: &Path) -> Result<Vec<PathBuf>, String> {
    let dir = root.join("proofs");
    if !dir.is_dir() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for entry in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
        let path = entry.path();
        if path.is_file() && path.extension().is_some_and(|e| e == "lean") {
            out.push(path);
        } else if path.join("lakefile.toml").is_file() {
            let files = sources(&path)?;
            if files.iter().any(|(_, text)| text.lines().any(is_head)) {
                out.push(path);
            }
        }
    }
    out.sort();
    Ok(out)
}

/// The Lean files of the proof `proof`, a file or a package's directory, each with its text: none of those that a build left there.
fn sources(proof: &Path) -> Result<Vec<(PathBuf, String)>, String> {
    let mut files = vec![proof.to_path_buf()];
    if proof.is_dir() {
        files.clear();
        crate::util::walk(proof, &mut files);
        files.retain(|f| {
            let own = f.strip_prefix(proof).unwrap_or(f);
            f.extension().is_some_and(|e| e == "lean") && !own.starts_with(".lake")
        });
        files.sort();
    }
    let read = |f: PathBuf| match std::fs::read_to_string(&f) {
        Ok(text) => Ok((f, text)),
        Err(e) => Err(format!("{}: {e}", f.display())),
    };
    files.into_iter().map(read).collect()
}

/// [`check_ties`] of a proof's files, of which a package's need a table where they're about the code alone: every one that's there is asked.
fn check_all_ties(root: &Path, proof: &Path) -> Result<usize, String> {
    let files = sources(proof)?;
    if !proof.is_dir() {
        let (file, text) = &files[0];
        return check_ties(root, file, text);
    }
    let (mut rows, mut wrong) = (0, Vec::new());
    for (file, text) in &files {
        if text.lines().any(is_head) {
            match check_ties(root, file, text) {
                Ok(n) => rows += n,
                Err(e) => wrong.push(e),
            }
        }
    }
    match wrong.is_empty() {
        true => Ok(rows),
        false => Err(wrong.join("\n")),
    }
}

/// An error with each of the proofs `files` that the code no longer fits ([`check_all_ties`]).
fn all_tied(root: &Path, files: &[PathBuf]) -> Result<(), String> {
    let untied = files.par_iter().map(|f| check_all_ties(root, f).err());
    let untied: Vec<String> = untied.collect::<Vec<_>>().into_iter().flatten().collect();
    match untied.is_empty() {
        true => Ok(()),
        false => Err(untied.join("\n")),
    }
}

/// The static check of each of a proof's files ([`check_source_clean`]).
fn check_all_clean(proof: &Path) -> Result<(), String> {
    let mut files = sources(proof)?.into_iter();
    files.try_for_each(|(f, text)| {
        check_source_clean(&text).map_err(|e| format!("{}: {e}", f.display()))
    })
}

/// Verify one proof: static source check + execution under `lean`, or a build by the `lake` beside it, + axiom audit.
fn check_one(lean: &Path, proof: &Path) -> Result<(usize, f64), String> {
    check_all_clean(proof)?;
    check_all_ties(&crate::util::repo_root(), proof)?;
    let t0 = Instant::now();
    let out = match proof.is_dir() {
        true => build_package(lean, proof)?,
        false => users_command(lean)
            .arg(proof)
            .output()
            .map_err(|e| format!("running {}: {e}", lean.display()))?,
    };
    let secs = t0.elapsed().as_secs_f64();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() {
        return Err(format!(
            "{} failed ({}):\n{}{}",
            proof.display(),
            out.status,
            stdout,
            stderr
        ));
    }
    let count = check_axioms_output(&stdout).map_err(|e| format!("{}: {e}", proof.display()))?;
    Ok((count, secs))
}

/// [`check_one`] of each proof, several at once: a landing waits for the longest one, and not for all of them after another. (Dec 27: five proofs
/// took 203 s, of which `proofs/big-numbers` 115.) A `lean` or `lake` that checks one holds 2.4 GiB at most.
fn check_each(lean: &Path, files: &[PathBuf]) -> Vec<Result<(usize, f64), String>> {
    let jobs = slean_oracle::room::at_once(3 * slean_oracle::room::GIB, 12);
    crate::util::par_map(files, jobs, |file| check_one(lean, file))
}

/// What `lake build` says of the package `proof`, built by the `lake` beside `lean` in a directory that's gone afterwards.
fn build_package(lean: &Path, proof: &Path) -> Result<std::process::Output, String> {
    let lean = std::path::absolute(lean).map_err(|e| format!("{}: {e}", lean.display()))?;
    let bin = lean.parent().unwrap_or(Path::new("."));
    let name = proof.file_name().unwrap_or_default().to_string_lossy();
    let dir = std::env::temp_dir().join(format!("proof-check-{name}"));
    let dir = slean_base::replace::beside(&dir);
    let copy = || {
        for f in sources(proof)?
            .into_iter()
            .map(|(f, _)| f)
            .chain([proof.join("lakefile.toml")])
        {
            let to = dir.join(f.strip_prefix(proof).unwrap_or(&f));
            std::fs::create_dir_all(to.parent().unwrap_or(&dir))
                .and_then(|()| std::fs::copy(&f, &to))
                .map_err(|e| format!("{}: {e}", to.display()))?;
        }
        let lake = bin.join(format!("lake{}", std::env::consts::EXE_SUFFIX));
        let mut path = vec![bin.to_path_buf()];
        let rest = std::env::var_os("PATH");
        path.extend(rest.iter().flat_map(std::env::split_paths));
        let path = std::env::join_paths(path).map_err(|e| e.to_string())?;
        users_command(&lake)
            .arg("build")
            .current_dir(&dir)
            .env("PATH", path)
            .output()
            .map_err(|e| format!("running {}: {e}", lake.display()))
    };
    let out = copy();
    let _ = std::fs::remove_dir_all(&dir);
    out
}

pub fn run_cmd(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let mut lean = root.join("target/slean-toolchain/bin/lean");
    let mut files = Vec::new();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--lean" => lean = PathBuf::from(args.next().ok_or("--lean: a path")?),
            "--ties" => {
                let files = proof_files(&root)?;
                all_tied(&root, &files)?;
                println!(
                    "proof-check: ok: the code is as {} proofs were read against",
                    files.len()
                );
                return Ok(());
            }
            "--digest" => {
                let file = args.next().ok_or("--digest: a file and a function")?;
                let function = args.next().ok_or("--digest: a file and a function")?;
                let text = std::fs::read_to_string(root.join(&file))
                    .map_err(|e| format!("{file}: {e}"))?;
                let digits = fingerprint(&text, &function)?
                    .ok_or_else(|| format!("{file}: no function `{function}`"))?;
                println!("| | `{file}` `{function}` | `{digits}` |");
                return Ok(());
            }
            other if other.starts_with('-') => {
                return Err(format!("proof-check: unknown argument {other}\n{USAGE}"));
            }
            other => files.push(PathBuf::from(other)),
        }
    }
    if files.is_empty() {
        files = proof_files(&root)?;
    }
    if files.is_empty() {
        return Err("proof-check: no .lean files found under proofs/".into());
    }
    if !lean.is_file() {
        return Err(format!(
            "proof-check: {} is missing: run `cargo xtask slean` first (or pass --lean BIN)",
            lean.display()
        ));
    }
    // (every proof that's wrong is said, not the first alone: one change can touch what several are about)
    let mut wrong = vec![];
    for (file, said) in files.iter().zip(check_each(&lean, &files)) {
        match said {
            Ok((axioms, secs)) => eprintln!(
                "proof-check: ok ({axioms} #print axioms verified, {secs:.2}s)  {}",
                file.display()
            ),
            Err(e) => wrong.push(e),
        }
    }
    match wrong.is_empty() {
        true => Ok(()),
        false => Err(wrong.join("\n")),
    }
}

/// spec 003 FR24, FR35: `pre-push`'s part: that the code is what each proof was read against, and each proof that the commits change, by the toolchain's Lean.
/// Every one that's wrong is said. What did not run and why, where there's no toolchain.
pub fn pre_push(root: &Path, changed: &[&str]) -> Result<Option<String>, String> {
    let files = proof_files(root)?;
    // spec 003 FR35: a change of the code that a proof is about makes it red, whatever else the push touches
    all_tied(root, &files)?;
    let files = changed_of(root, files, changed);
    if files.is_empty() {
        return Ok(None);
    }
    // (Lean is asked for those whose sources are clean)
    let (mut clean, mut wrong) = (Vec::new(), Vec::new());
    for file in &files {
        match check_all_clean(file) {
            Ok(()) => clean.push(file.clone()),
            Err(why) => wrong.push(why),
        }
    }
    let lean = root.join("target/slean-toolchain/bin/lean");
    let mut left = None;
    if !lean.is_file() {
        left = Some(format!(
            "proof-check, but for its scan of the sources of {} proofs: there is no {} (`cargo xtask slean`, then `cargo xtask proof-check`)",
            files.len(),
            lean.display()
        ));
    } else {
        eprintln!("pre-push: proof-check (spec 003 FR24)");
        for (file, said) in clean.iter().zip(check_each(&lean, &clean)) {
            match said {
                Ok((axioms, secs)) => eprintln!(
                    "pre-push: proof-check ok ({axioms} #print axioms verified, {secs:.2}s)  {}",
                    file.display()
                ),
                Err(e) => wrong.push(e),
            }
        }
    }
    match wrong.is_empty() {
        true => Ok(left),
        false => Err(wrong.join("\n")),
    }
}

/// Those of the proofs `files` that `changed` is about: a proof's own file, or one in its package.
fn changed_of(root: &Path, mut files: Vec<PathBuf>, changed: &[&str]) -> Vec<PathBuf> {
    files.retain(|f| changed.iter().any(|c| root.join(c).starts_with(f)));
    files
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR24: a push asks Lean for the proofs that it changes, by a file of theirs, and for no other. None of the proofs reads another one's file.
    #[test]
    fn a_push_asks_for_the_proofs_that_it_changes() {
        let root = crate::util::repo_root();
        let files = proof_files(&root).unwrap();
        let of = |changed: &[&str]| changed_of(&root, files.clone(), changed);
        assert_eq!(
            of(&["proofs/TreeMaps.lean", "engines/slean-base/src/ac.rs"]),
            [root.join("proofs/TreeMaps.lean")]
        );
        let package = root.join("proofs/big-numbers");
        assert_eq!(of(&["proofs/big-numbers/BigNumbers/Gcd.lean"]), [package]);
        assert!(of(&["README.md"]).is_empty());
        for f in &files {
            let imports = sources(f).unwrap();
            let imports = imports.iter().flat_map(|(_, text)| text.lines());
            let imports = imports.filter_map(|l| l.strip_prefix("import "));
            let imports = imports.map(|i| i.trim_start_matches("all "));
            for i in imports.map(|i| i.split('.').next().unwrap()) {
                let own = f.join(i).is_dir() || f.join(format!("{i}.lean")).is_file();
                let leans = ["Init", "Std", "Lean", "Lake"].contains(&i);
                assert!(own || leans, "{} imports {i}", f.display());
            }
        }
    }

    /// spec 003 FR35: the proofs without a table are proofs of the tree, so that the list only gets shorter: one that's gone leaves it.
    #[test]
    fn the_proofs_without_a_table_are_there() {
        let files = proof_files(&crate::util::repo_root()).unwrap();
        let names: Vec<String> = files
            .iter()
            .map(|f| f.file_name().unwrap().to_string_lossy().into_owned())
            .collect();
        for n in UNTIED {
            assert!(
                names.iter().any(|m| m == n),
                "{n} is on `UNTIED` and isn't in proofs/"
            );
        }
    }

    /// spec 015 FR120: a program asks the runtime for what a function of Lean's computes where a theorem says that it's the same. Each of these has its
    /// theorem among the proofs that this check holds to the library of the version at hand: it speaks of that function and of the model of the very one
    /// that is called, and its axioms are asked for. (So a version that defines one of them otherwise turns `proof-check` red until somebody has looked.)
    #[test]
    fn what_a_program_asks_the_runtime_for_has_its_theorem() {
        let read = |file: &str| {
            let text = std::fs::read_to_string(crate::util::repo_root().join(file));
            text.unwrap_or_else(|e| panic!("{file}: {e}"))
        };
        let axioms = read("proofs/big-numbers/BigNumbers.lean");
        let exports = read("engines/slean-rt/src/exports.rs");
        for c in slean_ir::jit::runtime_computes::COMPUTED {
            let (file, name) = c.theorem.split_once(' ').unwrap();
            let text = read(&format!("proofs/big-numbers/BigNumbers/{file}"));
            let theorem = text.split_once(&format!("\ntheorem {name} "));
            let says = theorem.and_then(|(_, t)| Some(t.split_once(" := ")?.0));
            let says = says.unwrap_or_else(|| panic!("{file} has no theorem {name}"));
            // (`s.toNat?`, of `s : String.Slice`, is `String.Slice.toNat? s`)
            let (of, last) = c.declaration.rsplit_once('.').unwrap();
            let of_s = [format!("(s : {of})"), format!(" s.{last}")];
            let is_named = says.contains(c.declaration) || of_s.iter().all(|t| says.contains(t));
            assert!(is_named, "{name} isn't about {}: {says}", c.declaration);
            // The function that's called under that symbol, and its model, by the proof's table of the code.
            let export = exports.split_once(&format!("native fn {}(", c.symbol));
            let export = export.and_then(|(_, e)| e.split_once("= crate::")?.1.split_once(';'));
            let (module, function) = export.unwrap().0.split_once("::").unwrap();
            let code = format!("engines/slean-rt/src/{module}.rs");
            let ties = ties(&text).unwrap();
            let tie = ties
                .iter()
                .find(|t| t.file == code && t.function == function);
            let model = tie.map(|t| t.models.as_str());
            let model = model.unwrap_or_else(|| panic!("{file}: no row of {code} {function}"));
            let mut words = says.split(|c: char| c.is_whitespace() || c == '(');
            assert!(
                words.any(|w| w == model),
                "{name} isn't about {model}: {says}"
            );
            let asked = axioms.contains(&format!("\n#print axioms BigNumbers.{name}\n"));
            assert!(asked, "nothing asks for {name}'s axioms");
        }
    }

    /// spec 003 FR35: a package of proofs with a table in one of its files is a proof of the tree: each table in it is held to the code, a
    /// `sorry` in any of its files is seen, and what a build left there isn't asked; a package without a table is another check's.
    #[test]
    fn a_package_of_proofs_is_read_against_the_code_too() {
        let dir = std::env::temp_dir().join(format!("proof-package-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let write = |name: &str, text: &str| {
            let to = dir.join(name);
            std::fs::create_dir_all(to.parent().unwrap()).unwrap();
            std::fs::write(to, text).unwrap();
        };
        write("a.rs", "fn step(x: u32) -> u32 { x + 1 }");
        let digits = fingerprint("fn step(x: u32) -> u32 { x + 1 }", "step")
            .unwrap()
            .unwrap();
        let table = |digits: &str| {
            format!(
                "/-!\n| here | in the code | as read |\n|---|---|---|\n| `s` | `a.rs` `step` | `{digits}` |\n-/\n"
            )
        };
        write("proofs/one/lakefile.toml", "name = \"one\"");
        write("proofs/one/One.lean", "import One.Part");
        write("proofs/one/One/Part.lean", &table(&digits));
        write("proofs/one/.lake/Left.lean", "theorem t : False := sorry");
        write("proofs/two/lakefile.toml", "name = \"two\"");
        write("proofs/two/Two.lean", "theorem t : True := trivial");
        write("proofs/Three.lean", &table(&digits));
        let (one, three) = (dir.join("proofs/one"), dir.join("proofs/Three.lean"));
        assert_eq!(proof_files(&dir), Ok(vec![three.clone(), one.clone()]));
        assert_eq!(check_all_ties(&dir, &one), Ok(1));
        assert_eq!(check_all_ties(&dir, &three), Ok(1));
        assert_eq!(check_all_clean(&one), Ok(()));
        write("proofs/one/One/Other.lean", &table("00000000"));
        let e = check_all_ties(&dir, &one).unwrap_err();
        assert!(
            e.contains("Other.lean") && e.contains(&format!("it's `{digits}` now")),
            "{e}"
        );
        // (what `lake build` says of a file, which `lean` says in another order)
        let said = "warning: One/Part.lean:1:11: unused variable `x`\ninfo: One.lean:1:0: 't' does not depend on any axioms\n";
        assert!(
            check_axioms_output(said)
                .unwrap_err()
                .contains("Lean warning")
        );
        write("proofs/one/One/Other.lean", "theorem t : False := sorry");
        assert!(
            check_all_clean(&one)
                .unwrap_err()
                .contains("forbidden `sorry`")
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 003 FR35: a proof's table of the code that it's about holds each function to the digits that the proof was read against: the
    /// same function with other comments and documentation keeps them; another body, one gone, a file gone, and a second function of the
    /// name are each an error that says so, with the digits of now where there are some.
    #[test]
    fn a_proof_is_read_against_the_code_by_its_table() {
        let dir = std::env::temp_dir().join(format!("proof-ties-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();
        // a free `step`, one of `S`'s and one of `T`'s, and in `S`'s impl and in a module of tests a `step` that's only there for tests
        let code = "/// Doc.\nfn step(x: u32) -> u32 {\n    // a comment\n    x + 1\n}\nstruct S;\nimpl S {\n    fn step(&self) -> u32 { 2 }\n    #[cfg(test)]\n    fn step(&self) -> u32 { 9 }\n}\nstruct T;\nimpl T {\n    fn step(&self) -> u32 { 3 }\n}\n#[cfg(test)]\nfn step() -> u32 { 7 }\n#[cfg(test)]\nmod tests {\n    fn step() {}\n}\n";
        std::fs::write(dir.join("src/a.rs"), code).unwrap();
        let free = fingerprint(code, "step").unwrap().unwrap();
        let own = fingerprint(code, "S::step").unwrap().unwrap();
        let other = fingerprint(code, "T::step").unwrap().unwrap();
        assert!(free != own && own != other && free != other);
        let other_words = code
            .replace("/// Doc.", "/// Other words.")
            .replace("// a comment", "// another");
        assert_eq!(fingerprint(&other_words, "step").unwrap().unwrap(), free);
        let proof = |digits: &str, what: &str| {
            format!(
                "/-!\n| here | in the code | as read |\n|---|---|---|\n| `step` | `src/a.rs` `{what}` | `{digits}` |\n-/\ntheorem t : True := trivial\n"
            )
        };
        let p = dir.join("Mine.lean");
        assert_eq!(check_ties(&dir, &p, &proof(&free, "step")), Ok(1));
        assert_eq!(check_ties(&dir, &p, &proof(&own, "S::step")), Ok(1));
        // of three modules' functions of one name each is asked by its module's name, and a type and a whole module as a function is, without documentation
        let more = "/// Doc.\n#[repr(u8)]\nenum Kind { A = 0, B = 1 }\npub mod a {\n    pub const N: usize = 1;\n    pub fn walk() -> usize { N }\n    pub struct Walk;\n    impl Walk { pub fn walk(&self) -> u8 { 5 } }\n}\nmod b {\n    const N: usize = 2;\n    fn walk() -> u8 { 4 }\n}\n#[cfg(test)]\nmod c {\n    fn walk() {}\n}\n";
        let digits = |function: &str| fingerprint(more, function).unwrap().unwrap();
        let names = "a::walk b::walk Walk::walk a::N b::N Kind a::Walk a b";
        let each: Vec<String> = names.split(' ').map(digits).collect();
        assert!(
            (0..each.len()).all(|i| !each[..i].contains(&each[i])),
            "{each:?}"
        );
        for two in ["walk", "N"] {
            assert!(fingerprint(more, two).unwrap_err().contains("2 functions"));
        }
        assert_eq!(fingerprint(more, "c::walk"), Ok(None));
        let other = |from: &str, to: &str| {
            fingerprint(&more.replace(from, to), "Kind")
                .unwrap()
                .unwrap()
        };
        assert_eq!(other("Doc.", "Other words."), digits("Kind"));
        assert_ne!(other("B = 1", "B = 2"), digits("Kind"));
        // a function that a trait itself has is asked by the trait's name, and one that it only asks for is each type's own
        let of_a_trait = "trait Asks {\n    fn count(&self) -> u32;\n    /// Doc.\n    fn all(&self) -> u32 { self.count() }\n}\nstruct S;\nimpl Asks for S {\n    fn count(&self) -> u32 { 1 }\n}\n";
        let its = fingerprint(of_a_trait, "Asks::all").unwrap().unwrap();
        let without = of_a_trait.replace("    /// Doc.\n", "");
        assert_eq!(fingerprint(&without, "Asks::all"), Ok(Some(its.clone())));
        let another = of_a_trait.replace("self.count()", "self.count() + 1");
        assert_ne!(fingerprint(&another, "Asks::all"), Ok(Some(its)));
        assert!(fingerprint(of_a_trait, "S::count").unwrap().is_some());
        for none in ["Asks::count", "S::all", "all", "count"] {
            assert_eq!(fingerprint(of_a_trait, none), Ok(None), "{none}");
        }
        // a row without its last bar, and rows after a blank line, are not left out: an error, and the second table is asked too
        let two = |second: &str| {
            format!(
                "{}| here | in the code | as read |\n|---|---|---|\n{second}\n",
                proof(&free, "step")
            )
        };
        let row = |digits: &str| format!("| `S` | `src/a.rs` `S::step` | `{digits}` |");
        assert_eq!(check_ties(&dir, &p, &two(&row(&own))), Ok(2));
        let e = check_ties(&dir, &p, &two(&row("00000000"))).unwrap_err();
        assert!(e.contains(&format!("it's `{own}` now")), "{e}");
        let open = proof(&free, "step").replace(&format!("`{free}` |"), &format!("`{free}`"));
        assert!(
            check_ties(&dir, &p, &open)
                .unwrap_err()
                .contains("doesn't end with `|`")
        );
        // a row behind something that isn't one, as a merge's marks leave it, would be asked by nobody: an error, wherever it stands
        let marked = proof(&free, "step").replace(
            "| `step`",
            "| `step` | `src/a.rs` `step` | `00000000` |\n=======\n| `step`",
        );
        let split = marked.replacen("`00000000`", &format!("`{free}`"), 1);
        for text in [&split, &format!("{}\n{}", proof(&free, "step"), row(&own))] {
            let e = check_ties(&dir, &p, text).unwrap_err();
            assert!(e.contains("stands in none"), "{e}");
        }
        // (a table of something else is none of the code's)
        let others = format!(
            "{}| `S` | `src/a.rs` | 12 |\n| a | `b.rs` c | 1 |\n",
            proof(&free, "step")
        );
        assert_eq!(check_ties(&dir, &p, &others), Ok(1));
        let head_alone =
            "| here | in the code | as read |\n|---|---|---|\n\ntheorem t : True := trivial\n";
        assert!(
            check_ties(&dir, &p, head_alone)
                .unwrap_err()
                .contains("without a row")
        );
        let e = check_ties(&dir, &p, &proof("00000000", "step")).unwrap_err();
        assert!(e.contains(&format!("it's `{free}` now")), "{e}");
        std::fs::write(dir.join("src/a.rs"), code.replace("x + 1", "x + 2")).unwrap();
        let e = check_ties(&dir, &p, &proof(&free, "step")).unwrap_err();
        assert!(
            e.contains("is another than the proof was read against"),
            "{e}"
        );
        assert!(
            check_ties(&dir, &p, &proof(&free, "gone"))
                .unwrap_err()
                .contains("no such function")
        );
        let e = check_ties(
            &dir,
            &p,
            &proof(&free, "step").replace("src/a.rs", "src/b.rs"),
        )
        .unwrap_err();
        assert!(e.contains("no such file"), "{e}");
        std::fs::write(dir.join("src/a.rs"), format!("{code}fn step() {{}}\n")).unwrap();
        assert!(
            check_ties(&dir, &p, &proof(&free, "step"))
                .unwrap_err()
                .contains("2 functions")
        );
        // a proof without a table: right only on the list, which it leaves when it has one
        let untied = "theorem t : True := trivial\n";
        assert!(
            check_ties(&dir, &p, untied)
                .unwrap_err()
                .contains("no table")
        );
        assert_eq!(check_ties(&dir, &dir.join("TreeMaps.lean"), untied), Ok(0));
        let e = check_ties(&dir, &dir.join("TreeMaps.lean"), &proof(&free, "step")).unwrap_err();
        assert!(e.contains("take it off `UNTIED`"), "{e}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 003 FR24: static proof scan accepts clean Lean 4 proofs (even with comments mentioning
    /// `sorry`) and rejects live `sorry`, `admit`, and custom `axiom` declarations.
    #[test]
    fn source_check_rejects_sorry_and_custom_axioms() {
        let clean = "/- zero sorry, zero axiom -/\n-- no sorry here\ntheorem ok : 1 + 1 = 2 := rfl\n#print axioms ok\n";
        assert!(check_source_clean(clean).is_ok());

        let with_sorry = "theorem bad : False := by sorry\n";
        assert!(check_source_clean(with_sorry).is_err());

        let with_admit = "theorem bad : False := by admit\n";
        assert!(check_source_clean(with_admit).is_err());

        let with_axiom = "axiom bogus : False\n";
        assert!(check_source_clean(with_axiom).is_err());
    }

    /// spec 003 FR24: axiom audit accepts only standard Lean axioms (`propext`, `Classical.choice`,
    /// `Quot.sound`) and rejects `sorryAx`, custom axioms, warnings, errors, and empty reports.
    #[test]
    fn axiom_check_accepts_standard_axioms_and_rejects_sorry_or_custom() {
        let ok = "'AllocPackedProtocol.packed_no_page_uaf' depends on axioms: [propext, Classical.choice, Quot.sound]\n\
                  'AllocPackedProtocol.bug_packed_without_claim_guard_cross_heap' depends on axioms: [propext,\n\
                   Classical.choice,\n\
                   Quot.sound]\n\
                  'AllocPackedProtocol.SizeClasses.blockAddr_aligned' depends on axioms: [propext]\n";
        assert_eq!(check_axioms_output(ok), Ok(3));

        let with_sorry =
            "'AllocPackedProtocol.packed_no_page_uaf' depends on axioms: [propext, sorryAx]\n";
        assert!(check_axioms_output(with_sorry).is_err());

        let with_custom =
            "'AllocPackedProtocol.packed_no_page_uaf' depends on axioms: [propext, MyAxiom]\n";
        assert!(check_axioms_output(with_custom).is_err());

        let with_warning = "proofs/AllocPackedProtocol.lean:1:1: warning: declaration uses `sorry`\n\
                            'AllocPackedProtocol.packed_no_page_uaf' depends on axioms: [propext]\n";
        assert!(check_axioms_output(with_warning).is_err());

        assert!(check_axioms_output("").is_err());
    }
}
