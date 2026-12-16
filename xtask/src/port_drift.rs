//! `cargo xtask port-drift`: which ported declarations' Lean source changed between two Lean
//! releases (spec 036 FR4, FR5). A port of a v4.36 declaration whose source v4.37 rewrote stays
//! v4.36's behavior on a v4.37 build until it is re-ported, which no compile error shows; this
//! lists them. For every ports.txt entry (active or held), the declaration it ports is located in
//! each toolchain by its module's `Lean.declRangeExt` (a compiler-made name, such as a lambda,
//! a specialization or a reduced-arity form, takes the declaration it was made from), and its
//! source text (`<sysroot>/src/lean/<Module>.lean`, Lake's under `src/lean/lake/`) is compared.

use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  port-drift [--lean-version V] [--base V] [--crate C] [--diff] [--write-compat]
      For each crate's ports.txt entries (active or held), whether the Lean source of the
      declaration it ports differs between the --base toolchain (default 4.36) and the
      --lean-version one (default 4.37), both elan's as `abi-gen --lean-version` finds them:
      changed, removed in the target, unchanged, or unlocated (no source range). Prints a table
      per crate, then each changed and removed declaration with its module and lines; --crate
      keeps one crate, --diff prints both texts of each change. --write-compat holds each changed
      declaration's ports on the target version (`>=V <decl> = pending`, `<=V` for a target older than
      the base, a generated block at the
      end of each crate's ports-compat.txt), so its compiled original runs there until re-ported.
      --callers lists the held ports whose Rust function Rust code still calls (those keep v4.36's
      behavior there: each must follow the target itself). --route makes each of them call its
      compiled original on the target (a line at the top of the port, the original's import at
      the end of its file), when the original's ABI there is the base's; it lists the others.
";

pub(crate) type Range = (lean_abi_gen::calls::Position, lean_abi_gen::calls::Position);

/// A toolchain's declarations with a source range: name → (module, range), and its sources.
pub(crate) struct Toolchain {
    sysroot: PathBuf,
    pub(crate) decls: HashMap<String, (String, Range)>,
    /// `[init initFn] global` entries: initFn → global, and global → initFn. A release that
    /// changes an initializer's hygiene hash renames its initFn (and its lambdas); abi-gen maps
    /// the ports of the old name onto the new one by the global they initialize.
    init_global: HashMap<String, String>,
    init_fn: HashMap<String, String>,
    /// Each module's initFns that are `IO Unit` actions (no global), in init order: abi-gen maps
    /// a renamed one by its module and position.
    unnamed_inits: HashMap<String, Vec<String>>,
}

impl Toolchain {
    pub(crate) fn load(sysroot: PathBuf) -> Result<Toolchain, String> {
        let lib = sysroot.join("lib/lean");
        let mut modules = Vec::new();
        collect_modules(&lib, &lib, &mut modules);
        if modules.is_empty() {
            return Err(format!("no modules under {}", lib.display()));
        }
        let search = vec![lib];
        let per_module: Vec<(String, BTreeMap<String, Range>)> = modules
            .par_iter()
            .filter_map(|m| {
                lean_abi_gen::calls::decl_ranges(&search, m)
                    .ok()
                    .map(|r| (m.clone(), r))
            })
            .collect();
        let mut decls = HashMap::new();
        for (m, ranges) in per_module {
            for (d, r) in ranges {
                decls.insert(d, (m.clone(), r));
            }
        }
        let inits: Vec<(String, Vec<lean_abi_gen::calls::InitEntry>)> = modules
            .par_iter()
            .map(|m| {
                (
                    m.clone(),
                    lean_abi_gen::calls::init_order(&search, m).unwrap_or_default(),
                )
            })
            .collect();
        let (mut init_global, mut init_fn) = (HashMap::new(), HashMap::new());
        let mut unnamed_inits: HashMap<String, Vec<String>> = HashMap::new();
        for (m, entries) in inits {
            for e in entries {
                match e.init_fn {
                    Some(f) => {
                        init_global.insert(f.to_string(), e.decl.to_string());
                        init_fn.insert(e.decl.to_string(), f.to_string());
                    }
                    None if e.decl.to_string().contains(".initFn.") => {
                        unnamed_inits
                            .entry(m.clone())
                            .or_default()
                            .push(e.decl.to_string());
                    }
                    None => {}
                }
            }
        }
        Ok(Toolchain {
            sysroot,
            decls,
            init_global,
            init_fn,
            unnamed_inits,
        })
    }

    /// The declaration `name` stands for: itself when it has a range, else the nearest prefix
    /// that has one (`f._lam_0`, `f._redArg`, `f.match_1`, `f._at_.g.spec_1` → `f`). A hygienic
    /// name keeps its macro scope at the end (`initFn._lam_0._@.M.123._hygCtx._hyg.2` →
    /// `initFn._@.M.123._hygCtx._hyg.2`): the prefixes are taken before it.
    pub(crate) fn locate(&self, name: &str) -> Option<String> {
        let (base, scope) = name.find("._@.").map_or((name, ""), |i| name.split_at(i));
        let mut n = base;
        loop {
            let candidate = format!("{n}{scope}");
            if self.decls.contains_key(&candidate) {
                return Some(candidate);
            }
            if !scope.is_empty() && self.decls.contains_key(n) {
                return Some(n.to_owned());
            }
            n = &n[..n.rfind('.')?];
        }
    }

    /// The source text of `decl` (located), each line's trailing whitespace dropped.
    pub(crate) fn text(
        &self,
        decl: &str,
        files: &mut HashMap<PathBuf, Vec<String>>,
    ) -> Option<String> {
        let (module, ((l0, c0), (l1, c1))) = self.decls.get(decl)?;
        let rel = module.replace('.', "/") + ".lean";
        let path = [
            self.sysroot.join("src/lean").join(&rel),
            self.sysroot.join("src/lean/lake").join(&rel),
        ]
        .into_iter()
        .find(|p| p.is_file())?;
        let lines = files.entry(path.clone()).or_insert_with(|| {
            std::fs::read_to_string(&path)
                .map(|s| s.lines().map(str::to_owned).collect())
                .unwrap_or_default()
        });
        let (l0, l1) = (l0.checked_sub(1)?, l1.checked_sub(1)?);
        if l1 >= lines.len() || l0 > l1 {
            return None;
        }
        let mut out = String::new();
        for (i, line) in lines[l0..=l1].iter().enumerate() {
            let chars: Vec<char> = line.chars().collect();
            let from = if i == 0 { (*c0).min(chars.len()) } else { 0 };
            let to = if l0 + i == l1 {
                (*c1).min(chars.len())
            } else {
                chars.len()
            };
            let s: String = chars[from..to.max(from)].iter().collect();
            out.push_str(s.trim_end());
            out.push('\n');
        }
        Some(out)
    }

    /// Resolve a declaration `r` from `self` inside `other`, following hygiene-hash renames of
    /// `[init]` functions via their initialized global or per-module unnamed init index.
    pub(crate) fn resolve_in<'a>(&self, r: &'a str, other: &'a Toolchain) -> Option<&'a str> {
        if other.decls.contains_key(r) {
            return Some(r);
        }
        let (module, _) = self.decls.get(r)?;
        self.init_global
            .get(r)
            .and_then(|g| other.init_fn.get(g))
            .or_else(|| {
                let k = self
                    .unnamed_inits
                    .get(module)?
                    .iter()
                    .position(|d| d == r)?;
                other.unnamed_inits.get(module)?.get(k)
            })
            .map(String::as_str)
            .filter(|r2| other.decls.contains_key(*r2))
    }
}

/// The module names of the `.olean` files under `dir` (relative to `lib`).
fn collect_modules(lib: &Path, dir: &Path, out: &mut Vec<String>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            collect_modules(lib, &p, out);
        } else if p.extension().is_some_and(|x| x == "olean")
            && let Ok(rel) = p.with_extension("").strip_prefix(lib)
        {
            out.push(rel.to_string_lossy().replace('/', "."));
        }
    }
}

/// Every crate's ports.txt declarations, active or held (`# pending (…): `, `# compiled (…): `,
/// `# unreferenced (…): `), by crate; `M = module` lines are no declaration. Also the entries
/// abi-gen never exports (`# compiled (` and `# unreferenced (` lines: no port to hold).
fn ported_and_unexported(root: &Path) -> (BTreeMap<String, BTreeSet<String>>, BTreeSet<String>) {
    let mut unexported = BTreeSet::new();
    let mut out = BTreeMap::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return (out, unexported);
    };
    for d in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(d.path().join("ports.txt")) else {
            continue;
        };
        let decls: &mut BTreeSet<String> = out
            .entry(d.file_name().to_string_lossy().into_owned())
            .or_default();
        for l in text.lines().map(str::trim) {
            let held = ["# pending (", "# compiled (", "# unreferenced ("]
                .iter()
                .find_map(|p| l.strip_prefix(p))
                .and_then(|r| r.split_once("): "))
                .map(|(_, e)| e);
            let entry = match held {
                Some(e) => e,
                None if l.is_empty() || l.starts_with('#') => continue,
                None => l,
            };
            let (lean, rust) = match entry.split_once('=') {
                Some((lean, rust)) => (lean.trim(), rust.trim()),
                None => (entry.trim(), ""),
            };
            if rust != "module" && !lean.is_empty() && !lean.contains(' ') {
                decls.insert(lean.to_owned());
                if l.starts_with("# compiled (") || l.starts_with("# unreferenced (") {
                    unexported.insert(lean.to_owned());
                }
            }
        }
    }
    out.retain(|_, d| !d.is_empty());
    (out, unexported)
}

#[derive(Default)]
struct Counts {
    entries: usize,
    decls: usize,
    changed: usize,
    /// Differ only in comments, layout or `public`/`private`/`@[expose]`.
    cosmetic: usize,
    removed: usize,
    unlocated: usize,
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let flag = |f: &str| -> Option<String> {
        let eq = format!("{f}=");
        args.iter().enumerate().find_map(|(i, a)| {
            a.strip_prefix(&eq)
                .map(str::to_owned)
                .or_else(|| (a == f).then(|| args.get(i + 1).cloned()).flatten())
        })
    };
    let target = slean_version::LeanMinor::parse(&flag("--lean-version").unwrap_or("4.37".into()))?;
    let base = slean_version::LeanMinor::parse(&flag("--base").unwrap_or("4.36".into()))?;
    let only = flag("--crate");
    let show_diff = args.iter().any(|a| a == "--diff");
    let show_brief = args.iter().any(|a| a == "--brief");
    let write_compat = args.iter().any(|a| a == "--write-compat");
    if args.iter().any(|a| a == "--route") {
        let held = held_with_rust_callers(&PathBuf::from("."), target, only.as_deref(), false)?;
        return crate::port_route::write_routes(&PathBuf::from("."), base, target, &held);
    }
    if args.iter().any(|a| a == "--callers") {
        return held_with_rust_callers(&PathBuf::from("."), target, only.as_deref(), true)
            .map(drop);
    }
    let (base_root, target_root) = (
        crate::abi_gen::resolve_sysroot(base, true)?,
        crate::abi_gen::resolve_sysroot(target, true)?,
    );
    eprintln!(
        "port-drift: {} ({}) → {} ({})",
        base.minor_str(),
        base_root.display(),
        target.minor_str(),
        target_root.display()
    );
    let (b, t) = rayon::join(
        || Toolchain::load(base_root),
        || Toolchain::load(target_root),
    );
    let (b, t) = (b?, t?);
    let root = PathBuf::from(".");
    let (ports, unexported) = ported_and_unexported(&root);
    let (mut bfiles, mut tfiles) = (HashMap::new(), HashMap::new());
    let mut table = Vec::new();
    let mut details = String::new();
    // A ported declaration whose own source is unchanged still changes through an unported
    // helper of its module that changed (an `@[inline] private def` that gained a guard, as
    // `BitVec.reduceExtend` did): the changed unported declarations of the modules with ports, by
    // module, as the names their uses spell, closed under use by other unported declarations.
    let helpers = changed_helpers(&ports, &b, &t, &mut bfiles, &mut tfiles);
    // The entries of each crate's changed declarations, for --write-compat.
    let mut held: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (krate, decls) in &ports {
        if only.as_ref().is_some_and(|c| c != krate) {
            continue;
        }
        let mut c = Counts {
            entries: decls.len(),
            ..Counts::default()
        };
        // The located declarations of the crate's entries, each with the entries it stands for.
        let mut roots: BTreeMap<String, Vec<&str>> = BTreeMap::new();
        for d in decls {
            match b.locate(d) {
                Some(r) => roots.entry(r).or_default().push(d),
                None => c.unlocated += 1,
            }
        }
        c.decls = roots.len();
        for (r, entries) in &roots {
            let r = r.as_str();
            let (module, ((bl0, _), (bl1, _))) = &b.decls[r];
            let Some(btext) = b.text(r, &mut bfiles) else {
                c.unlocated += 1;
                continue;
            };
            let Some(ttext) = t.decls.get(r).and_then(|_| t.text(r, &mut tfiles)) else {
                // A renamed initFn (a new hygiene hash): abi-gen maps its ports onto the target's
                // initFn of the same global, so compare with that one's source.
                let renamed = b
                    .init_global
                    .get(r)
                    .and_then(|g| t.init_fn.get(g))
                    .or_else(|| {
                        // An `IO Unit` initFn: by its module and position.
                        let k = b.unnamed_inits.get(module)?.iter().position(|d| d == r)?;
                        t.unnamed_inits.get(module)?.get(k)
                    })
                    .filter(|r2| t.decls.contains_key(r2.as_str()));
                if let Some(r2) = renamed {
                    let ttext = t.text(r2, &mut tfiles);
                    if ttext.as_deref() != Some(btext.as_str()) {
                        c.changed += 1;
                        held.entry(krate.clone()).or_default().extend(
                            entries
                                .iter()
                                .filter(|e| !unexported.contains(**e))
                                .map(|e| e.to_string()),
                        );
                        let (tmodule, ((tl0, _), (tl1, _))) = &t.decls[r2.as_str()];
                        details.push_str(&format!(
                            "- {krate}: `{r}` ({module}:{bl0}-{bl1} → {tmodule}:{tl0}-{tl1}, renamed `{r2}`), {} entries\n",
                            entries.len()
                        ));
                        if show_diff {
                            details.push_str(&format!(
                                "```lean\n-- {}\n{btext}-- {}\n{}```\n",
                                base.minor_str(),
                                target.minor_str(),
                                ttext.unwrap_or_default()
                            ));
                        }
                    }
                    continue;
                }
                c.removed += 1;
                details.push_str(&format!(
                    "- {krate}: `{r}` ({module}:{bl0}-{bl1}): removed in {} ({} entries)\n",
                    target.minor_str(),
                    entries.len()
                ));
                continue;
            };
            let via = (btext == ttext)
                .then(|| {
                    helpers
                        .get(module)?
                        .iter()
                        .find(|h| mentions(&strip_comments(&btext), h))
                        .cloned()
                })
                .flatten();
            if let Some(h) = &via {
                c.changed += 1;
                held.entry(krate.clone()).or_default().extend(
                    entries
                        .iter()
                        .filter(|e| !unexported.contains(**e))
                        .map(|e| e.to_string()),
                );
                details.push_str(&format!(
                    "- {krate}: `{r}` ({module}:{bl0}-{bl1}): unchanged, but it uses `{h}`, a helper of its module that changed, {} entries\n",
                    entries.len()
                ));
            } else if btext != ttext && cosmetic(&btext) == cosmetic(&ttext) {
                // Only comments, layout or `public`/`private`/`@[expose]` differ: nothing to port.
                c.cosmetic += 1;
            } else if btext != ttext {
                c.changed += 1;
                held.entry(krate.clone()).or_default().extend(
                    entries
                        .iter()
                        .filter(|e| !unexported.contains(**e))
                        .map(|e| e.to_string()),
                );
                let (tmodule, ((tl0, _), (tl1, _))) = &t.decls[r];
                details.push_str(&format!(
                    "- {krate}: `{r}` ({module}:{bl0}-{bl1} → {tmodule}:{tl0}-{tl1}), {} entries\n",
                    entries.len()
                ));
                if show_brief {
                    details.push_str(&line_diff(
                        &btext,
                        &ttext,
                        base.minor_str(),
                        target.minor_str(),
                    ));
                } else if show_diff {
                    details.push_str(&format!(
                        "```lean\n-- {}\n{btext}-- {}\n{ttext}```\n",
                        base.minor_str(),
                        target.minor_str()
                    ));
                }
            }
        }
        table.push((krate.clone(), c));
    }
    println!(
        "Ported declarations whose Lean source differs between {} and {}:\n\n| crate | entries | declarations | changed | cosmetic | removed | unlocated |\n|---|--:|--:|--:|--:|--:|--:|",
        base.minor_str(),
        target.minor_str()
    );
    let mut total = Counts::default();
    for (krate, c) in &table {
        println!(
            "| {krate} | {} | {} | {} | {} | {} | {} |",
            c.entries, c.decls, c.changed, c.cosmetic, c.removed, c.unlocated
        );
        total.entries += c.entries;
        total.decls += c.decls;
        total.changed += c.changed;
        total.cosmetic += c.cosmetic;
        total.removed += c.removed;
        total.unlocated += c.unlocated;
    }
    println!(
        "| total | {} | {} | {} | {} | {} | {} |\n",
        total.entries, total.decls, total.changed, total.cosmetic, total.removed, total.unlocated
    );
    print!("{details}");
    // An `# unreferenced` declaration has no port entry, but Rust may still stand in for it (a
    // whole pass ported as one Rust function, like ToMono's `Code.toMono` in `lcnf::to_mono`): its
    // source changing is worth a look by the crate that lists it.
    let mut unref = String::new();
    let mut unref_count = 0;
    for krate in ports.keys() {
        if only.as_ref().is_some_and(|c| c != krate) {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(root.join("crates").join(krate).join("ports.txt"))
        else {
            continue;
        };
        for l in text.lines() {
            let Some(d) = l
                .strip_prefix("# unreferenced")
                .and_then(|r| r.rsplit_once("): "))
                .map(|(_, d)| d.trim())
            else {
                continue;
            };
            let Some(r) = b.locate(d) else {
                continue;
            };
            let Some(bt) = b.text(&r, &mut bfiles) else {
                continue;
            };
            let tt = t.decls.get(&r).and_then(|_| t.text(&r, &mut tfiles));
            if tt.as_deref() != Some(bt.as_str()) {
                unref_count += 1;
                let (module, ((l0, _), (l1, _))) = &b.decls[&r];
                unref.push_str(&format!(
                    "- {krate}: `{r}` ({module}:{l0}-{l1}){}\n",
                    if tt.is_none() { ", removed" } else { "" }
                ));
            }
        }
    }
    if unref_count > 0 {
        println!(
            "\n{unref_count} `# unreferenced` declarations (no port entry) whose source changed: check whether a Rust pass stands in for them.\n\n{unref}"
        );
    }
    if write_compat {
        write_compat_blocks(&root, &held, base, target, only.as_deref())?;
    }
    Ok(())
}

/// spec 036 FR2: holds each changed declaration's ports on the target version and later ones (a
/// target older than the base: on it and earlier ones): a generated block of
/// `>=<target> <decl> = pending` (`<=<target>`) lines at the end of each crate's ports-compat.txt, replacing the block a previous run wrote (the lines outside it stay).
/// When `only` is `Some(c)`, only crate `c` is updated; other crates' files stay untouched.
fn write_compat_blocks(
    root: &Path,
    held: &BTreeMap<String, Vec<String>>,
    base: slean_version::LeanMinor,
    target: slean_version::LeanMinor,
    only: Option<&str>,
) -> Result<(), String> {
    let begin = format!(
        "# ---- port-drift {} → {}: ports whose Lean source {} changed, held there until re-ported (cargo xtask port-drift --write-compat) ----",
        base.minor_str(),
        target.minor_str(),
        target.minor_str()
    );
    let end = format!("# ---- end of port-drift {} ----", target.minor_str());
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return Ok(());
    };
    for d in dirs.flatten() {
        let krate = d.file_name().to_string_lossy().into_owned();
        if only.is_some_and(|c| c != krate) {
            continue;
        }
        let path = d.path().join("ports-compat.txt");
        let old = std::fs::read_to_string(&path).unwrap_or_default();
        // The file without a previous run's block.
        let mut kept = String::new();
        let mut inside = false;
        for l in old.lines() {
            if l == begin {
                inside = true;
            } else if inside && l == end {
                inside = false;
            } else if !inside {
                kept.push_str(l);
                kept.push('\n');
            }
        }
        let entries = held.get(&krate);
        // A declaration the lines outside the block retarget on the target version (its port
        // redone for it: `>=4.37 <decl> = <rust path>`) is not held.
        let redone: BTreeSet<String> = crate::abi_gen::parse_ports_compat(&kept, &path, target)?
            .into_iter()
            .filter(|(_, rust)| rust != "pending")
            .map(|(lean, _)| lean)
            .collect();
        let entries: Option<Vec<&String>> =
            entries.map(|e| e.iter().filter(|d| !redone.contains(d.as_str())).collect());
        if entries.as_ref().is_none_or(|e| e.is_empty()) && kept == old {
            continue;
        }
        let mut text = kept.clone();
        if let Some(entries) = entries.filter(|e| !e.is_empty()) {
            text.push_str(&begin);
            text.push('\n');
            let mut sorted: Vec<&String> = entries;
            sorted.sort();
            sorted.dedup();
            // a newer target holds there and after it; an older one there and before it
            let op = if target < base { "<=" } else { ">=" };
            for e in sorted {
                text.push_str(&format!("{op}{} {e} = pending\n", target.minor_str()));
            }
            text.push_str(&end);
            text.push('\n');
        }
        if text.trim().is_empty() {
            let _ = std::fs::remove_file(&path);
        } else if text != old {
            std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    Ok(())
}

/// spec 036 FR2: the held ports (`>=<target> <decl> = pending` in ports-compat.txt) whose Rust
/// function Rust code still calls. Holding a port drops only its export: Lean's callers then run
/// the compiled original, but a Rust caller still runs the v4.36 port, so each of these must follow
/// the target itself (re-ported, or delegating to the compiled original, held there). Call sites
/// are found by name (`name(`, not after `fn `) in crates/*/src outside `src/gen/`, so a common
/// function name can show sites of another function.
fn held_with_rust_callers(
    root: &Path,
    target: slean_version::LeanMinor,
    only: Option<&str>,
    print: bool,
) -> Result<Vec<crate::port_route::Held>, String> {
    let mut sources: Vec<(PathBuf, String)> = Vec::new();
    let mut stack = vec![root.join("crates")];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                if p.file_name().is_some_and(|n| n != "gen" && n != "target") {
                    stack.push(p);
                }
            } else if p.extension().is_some_and(|x| x == "rs")
                && p.components().any(|c| c.as_os_str() == "src")
                && let Ok(t) = std::fs::read_to_string(&p)
            {
                sources.push((p, t));
            }
        }
    }
    // Every `ident(` call site, by identifier (not after `fn`), indexed once, with the function it
    // is in (the nearest `fn name` line before it).
    // Code a target build leaves out (a gated module, an `if_lt_4_m!` block) calls nothing there.
    let minor = target.minor() as u32;
    // A site reaches a port of crate Y from Y itself, through a `y::` path, or in a file that `use`s
    // y (each file's crate and the crates its `use`s name): the bare name alone would match every
    // same-named function (`of_nat`, `to_json` …).
    let mut files: Vec<(String, BTreeSet<String>)> = Vec::new();
    let version_tokens = [
        format!("_4_{minor}!"),
        format!("minor() >= {minor}"),
        format!("V4_{minor}"),
        format!("LEAN_MINOR >= {minor}"),
    ];
    let mut follows: BTreeSet<(String, String)> = BTreeSet::new();
    let mut calls: HashMap<String, Vec<(String, String, usize, String)>> = HashMap::new();
    // Each function's callees and the functions each crate defines, for the thin wrappers below.
    let mut callees_of: HashMap<(String, String), BTreeSet<String>> = HashMap::new();
    let mut defined: BTreeSet<(String, String)> = BTreeSet::new();
    for (p, text) in &sources {
        let krate_dir = p
            .strip_prefix(root.join("crates"))
            .ok()
            .and_then(|r| r.components().next())
            .map(|c| c.as_os_str().to_string_lossy().into_owned());
        let src = krate_dir
            .as_ref()
            .map(|c| root.join("crates").join(c).join("src"));
        let used: BTreeSet<String> = text
            .lines()
            .filter_map(|l| {
                l.trim_start()
                    .strip_prefix("use ")
                    .or_else(|| l.trim_start().strip_prefix("pub use "))
            })
            .filter_map(|l| l.split("::").next())
            .map(|c| c.trim_start_matches('{').trim().to_owned())
            .collect();
        files.push((krate_dir.clone().unwrap_or_default(), used));
        let file_idx = files.len() - 1;
        if let Some(src) = &src
            && !crate::import_drift::compiled_for(&crate::import_drift::module_gates(p, src), minor)
        {
            continue;
        }
        let gates = crate::import_drift::line_gates(text);
        let mut enclosing = String::new();
        // A block of --route's imports (at the end of a file) is no code of the function before it.
        let mut in_routes = false;
        for (i, line) in text.lines().enumerate() {
            if line.starts_with("// ---- port-drift --route v4.") {
                in_routes = true;
                continue;
            }
            if in_routes {
                in_routes = !line.starts_with("// ---- end of port-drift --route v4.");
                continue;
            }
            // A function with code for the target version (a gate, a `TARGET.minor()` test) follows it
            // itself, forwarding to the compiled original or re-ported: its callers are not listed.
            // (--route's own lines, `// port-drift --route:`, do not count for --route: it rewrites them.)
            if !enclosing.is_empty()
                && !(!print && line.contains("// port-drift --route:"))
                && version_tokens.iter().any(|t| line.contains(t.as_str()))
            {
                follows.insert((files[file_idx].0.clone(), enclosing.clone()));
            }
            if gates
                .get(i)
                .is_some_and(|g| !crate::import_drift::compiled_for(g, minor))
            {
                continue;
            }
            if let Some(rest) = line.trim_start().split("fn ").nth(1)
                && (line.trim_start().starts_with("fn ")
                    || line.trim_start().starts_with("pub fn ")
                    || line.trim_start().starts_with("pub(crate) fn ")
                    || line.trim_start().starts_with("pub(super) fn "))
            {
                enclosing = rest
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect();
                defined.insert((files[file_idx].0.clone(), enclosing.clone()));
            }
            let b = line.as_bytes();
            let mut j = 0;
            while j < b.len() {
                if b[j].is_ascii_alphabetic() || b[j] == b'_' {
                    let s = j;
                    while j < b.len() && (b[j].is_ascii_alphanumeric() || b[j] == b'_') {
                        j += 1;
                    }
                    if j < b.len() && b[j] == b'(' && !line[..s].trim_end().ends_with("fn") {
                        let prefix = line[..s]
                            .rsplit([' ', '(', ',', '!', '&'])
                            .next()
                            .unwrap_or("");
                        callees_of
                            .entry((files[file_idx].0.clone(), enclosing.clone()))
                            .or_default()
                            .insert(line[s..j].to_owned());
                        calls.entry(line[s..j].to_owned()).or_default().push((
                            format!("{}:{}", p.display(), i + 1),
                            enclosing.clone(),
                            file_idx,
                            prefix.to_owned(),
                        ));
                    }
                } else {
                    j += 1;
                }
            }
        }
    }
    let crates = std::fs::read_dir(root.join("crates")).map_err(|e| e.to_string())?;
    let mut names: Vec<String> = crates
        .flatten()
        .map(|d| d.file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    // Every crate's held ports: (crate, declaration, Rust path, Rust function name).
    let mut held_ports: Vec<(String, String, String, String)> = Vec::new();
    for krate in &names {
        let dir = root.join("crates").join(krate);
        let (Ok(ports), Ok(compat)) = (
            std::fs::read_to_string(dir.join("ports.txt")),
            std::fs::read_to_string(dir.join("ports-compat.txt")),
        ) else {
            continue;
        };
        // abi-gen's reading (a later line for a declaration wins: a hand `>=4.37 X = path` after the
        // block's `>=4.37 X = pending` redoes the port).
        let compat_map =
            crate::abi_gen::parse_ports_compat(&compat, &dir.join("ports-compat.txt"), target)?;
        let held: BTreeSet<&str> = compat_map
            .iter()
            .filter(|(_, v)| v.as_str() == "pending")
            .map(|(k, _)| k.as_str())
            .collect();
        for l in ports.lines() {
            let l = l.trim();
            if l.starts_with('#') {
                continue;
            }
            let Some((lean, rust)) = l.split_once(" = ") else {
                continue;
            };
            if !held.contains(lean.trim()) {
                continue;
            }
            let rust = rust.split_whitespace().next().unwrap_or("");
            if let Some(f) = rust.rsplit("::").next().filter(|f| !f.is_empty()) {
                held_ports.push((
                    krate.clone(),
                    lean.trim().to_owned(),
                    rust.to_owned(),
                    f.to_owned(),
                ));
            }
        }
    }
    // A call from inside another held port's function is no caller on the target (that function
    // only runs through its export, which the target drops).
    let held_fns: BTreeSet<&str> = held_ports.iter().map(|p| p.3.as_str()).collect();
    let mut by_crate: BTreeMap<&str, Vec<(&str, &str, Vec<&str>)>> = BTreeMap::new();
    for (krate, lean, rust, f) in &held_ports {
        if only.is_some_and(|c| c != krate) || follows.contains(&(krate.clone(), f.clone())) {
            continue;
        }
        let ident = krate.replace('-', "_");
        let path = format!("{ident}::");
        let outside = |g: &str, skip: &str| -> Vec<&str> {
            calls
                .get(g)
                .map(|v| {
                    v.iter()
                        .filter(|(_, encl, _, _)| encl != skip && !held_fns.contains(encl.as_str()))
                        .filter(|(_, _, fi, prefix)| {
                            let (own, used) = &files[*fi];
                            own == krate || prefix.contains(&path) || used.contains(&ident)
                        })
                        .map(|(site, _, _, _)| site.as_str())
                        .collect()
                })
                .unwrap_or_default()
        };
        let mut sites: Vec<&str> = outside(f, "");
        // A thin export wrapper (`exports::f`, `f_e`, `f_entry`, calling one function of its crate)
        // holds its body too: Rust that calls the body directly still runs the base version's code.
        let wrapper = rust.contains("::exports::") || f.ends_with("_e") || f.ends_with("_entry");
        if wrapper && let Some(callees) = callees_of.get(&(krate.clone(), f.clone())) {
            let inner: Vec<&String> = callees
                .iter()
                .filter(|g| *g != f && defined.contains(&(krate.clone(), (*g).clone())))
                .filter(|g| !held_fns.contains(g.as_str()))
                .collect();
            if inner.len() == 1 {
                for g in inner {
                    if !follows.contains(&(krate.clone(), g.clone())) {
                        sites.extend(outside(g, f));
                    }
                }
            }
        }
        if !sites.is_empty() {
            by_crate.entry(krate).or_default().push((lean, rust, sites));
        }
    }
    let mut total = 0;
    let mut held = Vec::new();
    for (krate, out) in &by_crate {
        if print {
            println!("{krate} ({}):", out.len());
        }
        for (lean, rust, sites) in out {
            held.push(crate::port_route::Held {
                krate: (*krate).to_owned(),
                lean: (*lean).to_owned(),
                rust: (*rust).to_owned(),
            });
            if !print {
                continue;
            }
            let shown: Vec<&str> = sites.iter().take(3).copied().collect();
            println!(
                "  `{lean}` = {rust}: {} call site(s): {}{}",
                sites.len(),
                shown.join(", "),
                if sites.len() > 3 { ", …" } else { "" }
            );
        }
        total += out.len();
    }
    if print {
        println!(
            "port-drift --callers: {total} ports held on {} that Rust code outside held ports still calls",
            target.minor_str()
        );
    }
    Ok(held)
}

/// The last component of `decl` as its uses spell it (no private prefix, no macro scope).
fn helper_token(decl: &str) -> &str {
    let base = decl.find("._@.").map_or(decl, |i| &decl[..i]);
    base.rsplit('.').next().unwrap_or(base)
}

/// `text` without its comments: `--` to the end of the line, and `/- … -/` blocks (docstrings
/// included, nested as Lean nests them). String literals are kept whole, so `"--"` starts no
/// comment.
fn strip_comments(text: &str) -> String {
    let b = text.as_bytes();
    let (mut out, mut i, mut depth) = (Vec::with_capacity(b.len()), 0, 0usize);
    while i < b.len() {
        if depth > 0 {
            if b[i..].starts_with(b"-/") {
                depth -= 1;
                i += 2;
            } else if b[i..].starts_with(b"/-") {
                depth += 1;
                i += 2;
            } else {
                i += 1;
            }
        } else if b[i..].starts_with(b"/-") {
            depth = 1;
            i += 2;
        } else if b[i..].starts_with(b"--") {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if b[i] == b'\''
            && (b.get(i + 2) == Some(&b'\'')
                || (b.get(i + 1) == Some(&b'\\') && b.get(i + 3) == Some(&b'\'')))
        {
            // A character literal (`'"'`, `'\n'`); a `'` in a name (`h'`) is copied below.
            let n = if b[i + 1] == b'\\' { 4 } else { 3 };
            out.extend_from_slice(&b[i..i + n]);
            i += n;
        } else if b[i] == b'"' {
            out.push(b[i]);
            i += 1;
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' && i + 1 < b.len() {
                    out.push(b[i]);
                    i += 1;
                }
                out.push(b[i]);
                i += 1;
            }
            if i < b.len() {
                out.push(b[i]);
                i += 1;
            }
        } else {
            out.push(b[i]);
            i += 1;
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// Whether `text` mentions the identifier `name` as a whole word (not inside a longer name).
fn mentions(text: &str, name: &str) -> bool {
    let ident = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '?' | '!');
    text.match_indices(name).any(|(i, _)| {
        let before = text[..i].chars().next_back();
        let after = text[i + name.len()..].chars().next();
        !before.is_some_and(ident) && !after.is_some_and(ident)
    })
}

/// The changed unported functions of the modules that have ports, by module: the names their uses
/// spell (lower-case, so no type, structure or class: a changed type already shows in the version's
/// generated types; four characters or more, so that `go` or `aux` names no helper), closed under use
/// by the module's other unported declarations (three rounds).
fn changed_helpers(
    ports: &BTreeMap<String, BTreeSet<String>>,
    b: &Toolchain,
    t: &Toolchain,
    bfiles: &mut HashMap<PathBuf, Vec<String>>,
    tfiles: &mut HashMap<PathBuf, Vec<String>>,
) -> HashMap<String, Vec<String>> {
    let roots: BTreeSet<String> = ports
        .values()
        .flatten()
        .filter_map(|d| b.locate(d))
        .collect();
    let modules: BTreeSet<&str> = roots
        .iter()
        .filter_map(|r| b.decls.get(r).map(|(m, _)| m.as_str()))
        .collect();
    // The module's unported declarations: (name, base text without comments, changed).
    let mut by_module: HashMap<String, Vec<(String, String, bool)>> = HashMap::new();
    for (d, (m, _)) in &b.decls {
        if !modules.contains(m.as_str()) || roots.contains(d) || is_local_helper(d, &b.decls) {
            continue;
        }
        let Some(bt) = b.text(d, bfiles) else {
            continue;
        };
        let tt = t.decls.get(d).and_then(|_| t.text(d, tfiles));
        // Only functions (the words after its doc comment declare one): a structure field's
        // projection (its text the field's line) or an inductive type changes with its type,
        // which the version's generated types already carry.
        let code = bt
            .trim_start()
            .strip_prefix("/--")
            .and_then(|s| s.split_once("-/"))
            .map_or(bt.as_str(), |(_, rest)| rest);
        let is_def = code
            .split_whitespace()
            .take(12)
            .any(|w| matches!(w, "def" | "abbrev" | "theorem" | "opaque"));
        let changed = is_def && tt.as_deref().map(cosmetic) != Some(cosmetic(&bt));
        by_module
            .entry(m.clone())
            .or_default()
            .push((d.clone(), strip_comments(&bt), changed));
    }
    let mut out = HashMap::new();
    for (m, mut decls) in by_module {
        for _ in 0..3 {
            let tokens: Vec<&str> = decls
                .iter()
                .filter(|(_, _, c)| *c)
                .map(|(d, _, _)| helper_token(d))
                .filter(|t| is_helper_name(t))
                .collect();
            let newly: Vec<usize> = decls
                .iter()
                .enumerate()
                .filter(|(_, (_, text, c))| !*c && tokens.iter().any(|t| mentions(text, t)))
                .map(|(i, _)| i)
                .collect();
            if newly.is_empty() {
                break;
            }
            for i in newly {
                decls[i].2 = true;
            }
        }
        // Sorted, so that a port using several changed helpers always names the same one.
        let tokens: Vec<String> = decls
            .iter()
            .filter(|(_, _, c)| *c)
            .map(|(d, _, _)| helper_token(d).to_owned())
            .filter(|t| is_helper_name(t))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        if !tokens.is_empty() {
            out.insert(m, tokens);
        }
    }
    out
}

#[cfg(test)]
mod helper_tests {
    use super::*;

    /// spec 036 FR2: a helper's name is matched as a whole word only, and named by its last
    /// component without a private prefix or macro scope.
    #[test]
    fn helpers_are_matched_by_whole_name() {
        assert_eq!(
            helper_token("_private.Lean.Meta.BitVec.0.Lean.Meta.reduceExtend"),
            "reduceExtend"
        );
        assert_eq!(
            helper_token("Lean.initFn._@.Lean.M.123._hygCtx._hyg.2"),
            "initFn"
        );
        assert!(mentions("  reduceExtend declName e", "reduceExtend"));
        assert!(mentions("(reduceExtend)", "reduceExtend"));
        assert!(!mentions("reduceExtend' e", "reduceExtend"));
        assert!(!mentions("BitVec.reduceExtendAux", "reduceExtend"));
        assert!(mentions("BitVec.reduceExtend x", "reduceExtend"));
        let code = strip_comments(
            "/-- uses `reduceExtend` -/ def f := g /- /- reduceExtend -/ -/ x -- reduceExtend\n  \"--\" '\"' h' reduceExtend",
        );
        assert_eq!(code.matches("reduceExtend").count(), 1);
        assert!(code.contains("\"--\""), "{code}");
        assert!(code.contains("h' reduceExtend"), "{code}");
        let decls: HashMap<String, (String, Range)> = [
            ("Lean.Tactic.FunInd.deriveCases", "M", ((10, 0), (50, 0))),
            (
                "Lean.Tactic.FunInd.deriveCases.doRealize",
                "M",
                ((40, 2), (45, 0)),
            ),
            ("Lean.Meta.reduceExtend", "M", ((60, 0), (70, 0))),
            ("Lean.Compiler.LCNF.Code", "M", ((1, 0), (5, 0))),
            ("Lean.Compiler.LCNF.Code.toMono", "M", ((100, 0), (120, 0))),
        ]
        .into_iter()
        .map(|(n, m, r)| (n.to_owned(), (m.to_owned(), r)))
        .collect();
        assert!(is_local_helper(
            "Lean.Tactic.FunInd.deriveCases.doRealize",
            &decls
        ));
        assert!(!is_local_helper("Lean.Meta.reduceExtend", &decls));
        assert!(!is_local_helper("Lean.Compiler.LCNF.Code.toMono", &decls));
    }

    /// spec 036 FR2: `port-drift --crate C --write-compat` only updates crate `C`'s
    /// `ports-compat.txt` and leaves every other crate's generated hold block untouched.
    #[test]
    fn write_compat_blocks_respects_crate_filter() {
        use slean_version::LeanMinor;
        let tmp =
            std::env::temp_dir().join(format!("slean-port-drift-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let init_dir = tmp.join("crates/slean-init");
        let meta_dir = tmp.join("crates/slean-meta");
        std::fs::create_dir_all(&init_dir).unwrap();
        std::fs::create_dir_all(&meta_dir).unwrap();

        let other_before = "\
# ---- port-drift 4.36 → 4.37: ports whose Lean source 4.37 changed, held there until re-ported (cargo xtask port-drift --write-compat) ----
>=4.37 Lean.Meta.existingHold = pending
# ---- end of port-drift 4.37 ----
";
        std::fs::write(meta_dir.join("ports-compat.txt"), other_before).unwrap();

        let mut held = BTreeMap::new();
        held.insert("slean-init".to_owned(), vec!["Init.NewDrift".to_owned()]);
        write_compat_blocks(
            &tmp,
            &held,
            LeanMinor::V4_36,
            LeanMinor::V4_37,
            Some("slean-init"),
        )
        .unwrap();

        let init_after = std::fs::read_to_string(init_dir.join("ports-compat.txt")).unwrap();
        assert!(init_after.contains(">=4.37 Init.NewDrift = pending"));
        let other_after = std::fs::read_to_string(meta_dir.join("ports-compat.txt")).unwrap();
        assert_eq!(other_after, other_before);

        // spec 036 FR2: a target older than the base holds on it and earlier versions (`<=`): a
        // `>=4.35` hold would also apply to 4.37
        write_compat_blocks(
            &tmp,
            &held,
            LeanMinor::V4_36,
            LeanMinor::V4_35,
            Some("slean-init"),
        )
        .unwrap();
        let init_after = std::fs::read_to_string(init_dir.join("ports-compat.txt")).unwrap();
        assert!(
            init_after.contains("<=4.35 Init.NewDrift = pending"),
            "{init_after}"
        );
        assert!(!init_after.contains(">=4.35"), "{init_after}");
        assert!(
            init_after.contains(">=4.37 Init.NewDrift = pending"),
            "the 4.37 block stays"
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }
}

/// Whether `decl` is a local helper of another declaration (a `where` or `let rec` function,
/// `f.go` of `f`): its name's prefix is a declaration whose source contains its own. The parent's
/// comparison already covers it, and other declarations' bare uses of its last component name
/// their own helpers (FunInd has three `where doRealize`). A function in a type's namespace
/// (`Code.toMono` after `inductive Code`) is no local helper.
fn is_local_helper(decl: &str, decls: &HashMap<String, (String, Range)>) -> bool {
    let base = decl.find("._@.").map_or(decl, |i| &decl[..i]);
    let Some((m, (s, e))) = decls.get(decl) else {
        return false;
    };
    base.rsplit_once('.').is_some_and(|(parent, _)| {
        decls
            .get(parent)
            .is_some_and(|(pm, (ps, pe))| pm == m && ps <= s && e <= pe)
    })
}

/// A name a changed helper function may have: lower-case first (not a type, structure or class)
/// and four characters or more (not a local `go` or `aux`).
fn is_helper_name(t: &str) -> bool {
    t.len() >= 4 && t.chars().next().is_some_and(|c| c.is_lowercase())
}

/// A declaration's source with what does not change its behavior left out (spec 036 FR4): its
/// comments, blank lines, runs of spaces after a line's indentation (kept: Lean's layout is
/// indentation-sensitive) and the `public`, `private` and `@[expose]` markers, which change its
/// visibility, not what it does. Two versions equal here have nothing to port.
fn cosmetic(text: &str) -> String {
    let mut out = String::new();
    for line in strip_comments(text).lines() {
        let indent = line.len() - line.trim_start().len();
        let words: Vec<&str> = line
            .split_whitespace()
            .filter(|w| !matches!(*w, "public" | "private" | "@[expose]"))
            .collect();
        if words.is_empty() {
            continue;
        }
        out.push_str(&" ".repeat(indent));
        out.push_str(
            &words
                .join(" ")
                .replace("@[expose, ", "@[")
                .replace(", expose]", "]"),
        );
        out.push('\n');
    }
    out
}

/// The lines that differ between a declaration's two sources, as a unified diff without context
/// (`-` the base's, `+` the target's), from their longest common subsequence of lines.
fn line_diff(a: &str, b: &str, base: &str, target: &str) -> String {
    let (x, y): (Vec<&str>, Vec<&str>) = (a.lines().collect(), b.lines().collect());
    // lcs[i][j]: the longest common subsequence of x[i..] and y[j..].
    let mut lcs = vec![vec![0u32; y.len() + 1]; x.len() + 1];
    for i in (0..x.len()).rev() {
        for j in (0..y.len()).rev() {
            lcs[i][j] = if x[i] == y[j] {
                lcs[i + 1][j + 1] + 1
            } else {
                lcs[i + 1][j].max(lcs[i][j + 1])
            };
        }
    }
    let mut out = format!("```diff\n--- {base}\n+++ {target}\n");
    let (mut i, mut j) = (0, 0);
    while i < x.len() || j < y.len() {
        if i < x.len() && j < y.len() && x[i] == y[j] {
            i += 1;
            j += 1;
        } else if i < x.len() && (j == y.len() || lcs[i + 1][j] >= lcs[i][j + 1]) {
            out.push_str(&format!("-{}\n", x[i]));
            i += 1;
        } else {
            out.push_str(&format!("+{}\n", y[j]));
            j += 1;
        }
    }
    out.push_str("```\n");
    out
}

#[cfg(test)]
mod cosmetic_tests {
    /// spec 036 FR4: a declaration whose versions differ only in comments, layout or visibility
    /// markers has nothing to port; one with a changed argument does.
    #[test]
    fn a_visibility_or_comment_change_is_no_change_to_port() {
        let a = "/-- doc -/\ndef f (x : Nat) : Nat :=\n  x  +  1 -- note\n";
        let b = "@[expose] public def f (x : Nat) : Nat :=\n\n  x + 1\n";
        assert_eq!(super::cosmetic(a), super::cosmetic(b));
        let c = "def f (x : Nat) : Nat :=\n  x + 2\n";
        assert_ne!(super::cosmetic(a), super::cosmetic(c));
        // Indentation is kept: Lean's layout is indentation-sensitive.
        let d = "def f (x : Nat) : Nat :=\nx + 1\n";
        assert_ne!(super::cosmetic(b), super::cosmetic(d));
    }

    /// spec 036 FR4: `--brief` shows only the lines that differ.
    #[test]
    fn a_brief_diff_shows_only_the_lines_that_differ() {
        let d = super::line_diff("a\nb\nc\n", "a\nB\nc\n", "4.36", "4.35");
        assert_eq!(d, "```diff\n--- 4.36\n+++ 4.35\n-b\n+B\n```\n");
    }
}
