//! `cargo xtask port-drift [--base V] [--crate C] [--diff] [--strict]` (spec 036 FR5): the ported
//! declarations whose Lean source changed between the previous release and this branch's.
//!
//! A branch is cut with the previous release's ports, and a port of a declaration whose source the
//! new release rewrote keeps the old behavior: nothing fails to compile. This tool lists those
//! declarations. Every `#[lean_export("<decl>")]` of `ports/` is located in each toolchain by its
//! module's `Lean.declRangeExt`. A compiler-made name, such as a lambda, a specialization or a
//! reduced-arity form, takes the declaration it was made from. Each declaration's source text
//! (`<sysroot>/src/lean/<Module>.lean`, Lake's under `src/lean/lake/`) is then compared between
//! the two toolchains.
//!
//! A declaration the branch has re-ported, or checked to compute as before, is accounted for in a
//! lane's file of the transition's `upstream-audit/<base>-<target>.ports/` (`<lane>.txt`, lines
//! `<decl>  # <how>`: one file per lane, so that lanes never conflict). The report leaves those
//! out, and `--strict` fails while any change or removal is not accounted for, or a declaration
//! is accounted for twice.

use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  port-drift [--base V] [--crate C] [--diff] [--strict] [--blame REV]
      The ported declarations (#[lean_export] in ports/) whose Lean source differs between
      the previous release (--base, default: the upstream-audit manifest's `<base>-<this
      branch's version>`) and this branch's (elan's toolchains, $LEAN_SYSROOT for this branch's):
      changed, removed, unchanged or unlocated (no source range). It prints a table per crate,
      then each change and removal not yet accounted for in a lane's file of
      specs/036-multi-version-compat/upstream-audit/<base>-<target>.ports/ (`<decl>  # <how>`
      lines). --crate keeps one crate, --diff prints both texts of each change, and --strict
      fails on any change or removal not accounted for, or one accounted for twice. --blame REV
      ends with a draft line for each of them: the
      latest commit after REV (the branch point, e.g. `git merge-base origin/main HEAD`) that
      touched the Rust of its exports (each export's function, and the function of its file it
      delegates to), or `NOT TOUCHED` with the export's position. Check each line before
      adding it.
";

pub(crate) type Range = (crate::abi::calls::Position, crate::abi::calls::Position);

/// A toolchain's declarations with a source range: name → (module, range), and its sources.
pub(crate) struct Toolchain {
    sysroot: PathBuf,
    pub(crate) decls: HashMap<String, (String, Range)>,
    /// `[init initFn] global` entries: initFn → global, and global → initFn. A release that
    /// changes an initializer's hygiene hash renames its initFn (and its lambdas): they map by the
    /// global they initialize.
    init_global: HashMap<String, String>,
    init_fn: HashMap<String, String>,
    /// Each module's initFns that are `IO Unit` actions (no global), in init order: a renamed one
    /// maps by its module and position.
    unnamed_inits: HashMap<String, Vec<String>>,
    /// The private declarations by their user-facing names (`Lean.F.Score` →
    /// `_private.Lean.Data.F.0.Lean.F.Score`): a module-system file's declarations are private
    /// unless `public`, while what is derived from them (an instance) may not be.
    private_by_user: HashMap<String, String>,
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
                crate::abi::calls::decl_ranges(&search, m)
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
        let inits: Vec<(String, Vec<crate::abi::calls::InitEntry>)> = modules
            .par_iter()
            .map(|m| {
                (
                    m.clone(),
                    crate::abi::calls::init_order(&search, m).unwrap_or_default(),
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
        let private_by_user = decls
            .keys()
            .filter_map(|k| user_name(k).map(|u| (u, k.clone())))
            .collect();
        Ok(Toolchain {
            sysroot,
            decls,
            init_global,
            init_fn,
            unnamed_inits,
            private_by_user,
        })
    }

    /// The declaration `name` stands for: itself when it has a range, else the nearest prefix
    /// that has one (`f._lam_0`, `f._redArg`, `f.match_1`, `f._at_.g.spec_1` → `f`). A hygienic
    /// name keeps its macro scope at the end (`initFn._lam_0._@.M.123._hygCtx._hyg.2` →
    /// `initFn._@.M.123._hygCtx._hyg.2`): the prefixes are taken before it.
    pub(crate) fn locate(&self, name: &str) -> Option<String> {
        self.locate_as(name)
            .or_else(|| self.locate_as(&escaped(name)))
            .or_else(|| user_name(name).and_then(|n| self.locate(&n)))
            .or_else(|| self.private_by_user.get(name).cloned())
            .or_else(|| {
                let ty = derived_type(name)?;
                self.locate_as(&ty)
                    .or_else(|| self.private_by_user.get(&ty).cloned())
            })
    }

    /// [`Self::locate`] of the name as written.
    fn locate_as(&self, name: &str) -> Option<String> {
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

    /// The target's declaration for a base declaration `r` that the target does not have under
    /// that name: a renamed initFn (a new hygiene hash), found by the global it initializes or,
    /// for an `IO Unit` initFn, by its module and position.
    fn renamed_in<'a>(&self, r: &str, target: &'a Toolchain) -> Option<&'a str> {
        let (module, _) = self.decls.get(r)?;
        self.init_global
            .get(r)
            .and_then(|g| target.init_fn.get(g))
            .or_else(|| {
                let k = self
                    .unnamed_inits
                    .get(module)?
                    .iter()
                    .position(|d| d == r)?;
                target.unnamed_inits.get(module)?.get(k)
            })
            .map(String::as_str)
            .filter(|r2| target.decls.contains_key(*r2))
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

/// The declarations each crate of `ports/` exports (`#[lean_export("<decl>", …)]`), by crate.
fn ported(root: &Path) -> BTreeMap<String, BTreeSet<String>> {
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let Ok(dirs) = std::fs::read_dir(root.join("ports")) else {
        return out;
    };
    for d in dirs.flatten() {
        let krate = d.file_name().to_string_lossy().into_owned();
        let mut files = Vec::new();
        rust_files(&d.path().join("src"), &mut files);
        let decls = out.entry(krate).or_default();
        for f in files {
            if let Ok(text) = std::fs::read_to_string(&f) {
                decls.extend(export_names(&text));
            }
        }
    }
    out.retain(|_, d| !d.is_empty());
    out
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            rust_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

/// `name` (an export's, components joined by `.`) as Lean prints it, as the release's declaration
/// ranges are keyed: a component that is no identifier in `«…»` (`«term-_»`), a numeric one bare.
fn escaped(name: &str) -> String {
    use slean_ir::name::{Comp, Name};
    Name::from_comps(
        name.split('.')
            .map(|c| match c.parse::<u64>() {
                Ok(n) if !c.starts_with('0') || c == "0" => Comp::Num(n),
                _ => Comp::Str(c.into()),
            })
            .collect(),
    )
    .to_string()
}

/// The user-facing name of a private one (`_private.M.0.f.unsafe_1` → `f.unsafe_1`): a private
/// declaration's auxiliaries (an `unsafe` block's, a matcher's, a builtin registration's) of a
/// public declaration carry the private prefix.
fn user_name(name: &str) -> Option<String> {
    let rest = name.strip_prefix("_private.")?;
    let i = rest.find(".0.")?;
    Some(rest[i + 3..].to_string())
}

/// The type a derived instance (`instInhabitedScore`, `instReprFoo.default`), which has no range,
/// is derived from (`Score`, `Foo`), in its namespace: its source is the type's.
fn derived_type(name: &str) -> Option<String> {
    const CLASSES: &[&str] = &[
        "Inhabited",
        "Nonempty",
        "Repr",
        "BEq",
        "Hashable",
        "DecidableEq",
        "Ord",
        "ToJson",
        "FromJson",
        "ToExpr",
        "TypeName",
    ];
    let comps: Vec<&str> = name.split('.').collect();
    let (i, ty) = comps.iter().enumerate().find_map(|(i, c)| {
        let rest = c.strip_prefix("inst")?;
        CLASSES
            .iter()
            .find_map(|k| rest.strip_prefix(k).filter(|t| !t.is_empty()))
            .map(|t| (i, t))
    })?;
    let mut out: Vec<&str> = comps[..i].to_vec();
    out.push(ty);
    Some(out.join("."))
}

/// Where each crate's exports are (crate, declaration) → (file relative to `root`, line, whether
/// a `lean_const!` defines it): the first `lean_export("<decl>"` of the declaration in the crate's
/// sources.
fn export_sites(root: &Path) -> HashMap<(String, String), (String, usize, bool)> {
    let mut out = HashMap::new();
    let Ok(dirs) = std::fs::read_dir(root.join("ports")) else {
        return out;
    };
    for d in dirs.flatten() {
        let krate = d.file_name().to_string_lossy().into_owned();
        let mut files = Vec::new();
        rust_files(&d.path().join("src"), &mut files);
        files.sort();
        for f in files {
            let Ok(text) = std::fs::read_to_string(&f) else {
                continue;
            };
            let rel = f.strip_prefix(root).unwrap_or(&f).display().to_string();
            // Each export with the line its attribute starts on (it may span lines).
            let lines: Vec<&str> = text.lines().collect();
            for (i, line) in lines.iter().enumerate() {
                if !line.contains("lean_export(") {
                    continue;
                }
                let window = lines[i..lines.len().min(i + 4)].join("\n");
                if let Some(name) = export_names(&window).into_iter().next() {
                    out.entry((krate.clone(), name)).or_insert_with(|| {
                        let constant = lines[i.saturating_sub(1)..=i]
                            .iter()
                            .any(|l| l.contains("lean_const!"));
                        (rel.clone(), i + 1, constant)
                    });
                }
            }
        }
    }
    out
}

/// The declaration names of a Rust file's `lean_export("<decl>", …)` attributes (not those a
/// comment shows).
fn export_names(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut at = 0;
    while let Some(i) = text[at..].find("lean_export(") {
        let start = at + i;
        at = start + "lean_export(".len();
        let line_start = text[..start].rfind('\n').map_or(0, |p| p + 1);
        if text[line_start..start].trim_start().starts_with("//") {
            continue;
        }
        let r = text[at..].trim_start();
        if let Some(s) = r.strip_prefix('"')
            && let Some(end) = s.find('"')
        {
            out.push(s[..end].to_string());
        }
    }
    out
}

/// The transition's accounted-for declarations, each with the places that list it (`file:line`):
/// the `<decl>  # <how>` lines of the files of `dir` (`<base>-<target>.ports/<lane>.txt`, one per
/// lane, so that lanes appending never conflict) and of `single` (`<base>-<target>.ports.txt`)
/// if present. `#` comments and blank lines are skipped; a declaration listed twice is an overlap.
fn accounted(dir: &Path, single: &Path) -> Result<BTreeMap<String, Vec<String>>, String> {
    let mut files: Vec<PathBuf> = std::fs::read_dir(dir)
        .map(|rd| {
            rd.flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().is_some_and(|x| x == "txt"))
                .collect()
        })
        .unwrap_or_default();
    files.sort();
    if single.is_file() {
        files.push(single.to_path_buf());
    }
    let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for path in files {
        let text =
            std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        for (k, line) in text.lines().enumerate() {
            let entry = line.split('#').next().unwrap_or("").trim();
            if entry.is_empty() {
                continue;
            }
            if entry.contains(char::is_whitespace) {
                return Err(format!(
                    "{}:{}: expected `<decl>  # <how it is accounted for>`, got `{line}`",
                    path.display(),
                    k + 1
                ));
            }
            let name = path.file_name().unwrap_or_default().to_string_lossy();
            out.entry(entry.to_string())
                .or_default()
                .push(format!("{name}:{}", k + 1));
        }
    }
    Ok(out)
}

#[derive(Default)]
struct Counts {
    entries: usize,
    decls: usize,
    changed: usize,
    removed: usize,
    accounted: usize,
    unlocated: usize,
}

/// The audit directory of spec 036's transitions.
const AUDIT_DIR: &str = "specs/036-multi-version-compat/upstream-audit";

/// The release before this branch's: the `<base>` of the upstream-audit manifest
/// `<base>-<this branch's version>.txt`.
fn default_base(root: &Path) -> Result<String, String> {
    let target = crate::lean_src::DEFAULT_LEAN_VERSION;
    let suffix = format!("-{target}.txt");
    let rd = std::fs::read_dir(root.join(AUDIT_DIR)).map_err(|e| format!("{AUDIT_DIR}: {e}"))?;
    rd.flatten()
        .filter_map(|e| {
            let n = e.file_name().to_string_lossy().into_owned();
            n.strip_suffix(&suffix).map(str::to_string)
        })
        .next()
        .ok_or_else(|| format!("no {AUDIT_DIR}/<base>{suffix}: pass --base"))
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
    let root = crate::util::repo_root();
    let target = crate::lean_src::DEFAULT_LEAN_VERSION.to_string();
    let base = match flag("--base") {
        Some(b) => b,
        None => default_base(&root)?,
    };
    let only = flag("--crate");
    let show_diff = args.iter().any(|a| a == "--diff");
    let strict = args.iter().any(|a| a == "--strict");
    let blame_rev = flag("--blame");
    let mut drafts = String::new();
    let home = std::env::var_os("HOME").ok_or("HOME is not set")?;
    let base_root =
        PathBuf::from(&home).join(format!(".elan/toolchains/leanprover--lean4---v{base}"));
    if !base_root.join("lib/lean").is_dir() {
        return Err(format!(
            "no Lean {base} toolchain at {} (`elan toolchain install leanprover/lean4:v{base}`)",
            base_root.display()
        ));
    }
    let target_root = crate::abi_gen::resolve_sysroot()?;
    eprintln!(
        "port-drift: {base} ({}) → {target} ({})",
        base_root.display(),
        target_root.display()
    );
    let (b, t) = rayon::join(
        || Toolchain::load(base_root),
        || Toolchain::load(target_root),
    );
    let (b, t) = (b?, t?);
    let accounted_path = root.join(AUDIT_DIR).join(format!("{base}-{target}.ports"));
    let done = accounted(
        &accounted_path,
        &root
            .join(AUDIT_DIR)
            .join(format!("{base}-{target}.ports.txt")),
    )?;
    let ports = ported(&root);
    let (mut bfiles, mut tfiles) = (HashMap::new(), HashMap::new());
    let mut table = Vec::new();
    let mut details = String::new();
    // A ported declaration whose own source is unchanged still changes through an unported
    // helper of its module that changed (an `@[inline] private def` that gained a guard, as
    // `BitVec.reduceExtend` did): the changed unported declarations of the modules with ports, by
    // module, as the names their uses spell, closed under use by other unported declarations.
    let helpers = changed_helpers(&ports, &b, &t, &mut bfiles, &mut tfiles);
    let mut open = 0usize;
    // The exports located in neither release (crate, declaration, why), and how many of them no
    // other check covers.
    let mut unlocated: Vec<(String, String, &'static str)> = Vec::new();
    let mut unexplained = 0usize;
    for (krate, decls) in &ports {
        if only.as_ref().is_some_and(|c| c != krate) {
            continue;
        }
        let mut c = Counts {
            entries: decls.len(),
            ..Counts::default()
        };
        // The located declarations of the crate's exports, each with the exports it stands for.
        let mut roots: BTreeMap<String, Vec<&str>> = BTreeMap::new();
        for d in decls {
            match b.locate(d) {
                Some(r) => roots.entry(r).or_default().push(d),
                // A declaration new in the target (or no declaration of the base at all) is a
                // port of the target's: nothing to compare.
                None => {
                    if t.locate(d).is_none() {
                        c.unlocated += 1;
                        unlocated.push((
                            krate.clone(),
                            d.clone(),
                            "no declaration range in either release",
                        ));
                    }
                }
            }
        }
        c.decls = roots.len();
        for (r, entries) in &roots {
            let r = r.as_str();
            let (module, ((bl0, _), (bl1, _))) = &b.decls[r];
            let Some(btext) = b.text(r, &mut bfiles) else {
                c.unlocated += 1;
                for e in entries {
                    unlocated.push((
                        krate.clone(),
                        e.to_string(),
                        "its range's source file is not in the release",
                    ));
                }
                continue;
            };
            // The target's declaration: the same name, or a renamed initFn's.
            let (r2, ttext) = match t.decls.get(r).and_then(|_| t.text(r, &mut tfiles)) {
                Some(tt) => (r.to_string(), Some(tt)),
                // A renamed initFn, else what the target locates an export as (a private
                // declaration moved to another module is renamed with it).
                None => match b
                    .renamed_in(r, &t)
                    .map(str::to_string)
                    .or_else(|| entries.iter().find_map(|e| t.locate(e)))
                {
                    Some(r2) => {
                        let tt = t.text(&r2, &mut tfiles);
                        (r2, tt)
                    }
                    None => (r.to_string(), None),
                },
            };
            let via = (ttext.as_deref() == Some(btext.as_str()))
                .then(|| {
                    helpers
                        .get(module)?
                        .iter()
                        .find(|h| mentions(&strip_comments(&btext), h))
                        .cloned()
                })
                .flatten();
            let changed = ttext.as_deref() != Some(btext.as_str()) || via.is_some();
            if !changed {
                continue;
            }
            if done.contains_key(r) || done.contains_key(&r2) {
                c.accounted += 1;
                continue;
            }
            open += 1;
            if let Some(rev) = &blame_rev {
                // Only comments (docstrings included) changed: the Rust computes the same.
                let comment_only = via.is_none()
                    && ttext.as_deref().is_some_and(|tt| {
                        strip_comments(tt)
                            .split_whitespace()
                            .eq(strip_comments(&btext).split_whitespace())
                    });
                drafts.push_str(&if comment_only {
                    format!("{r}  # computes as before: only its comments changed in {target}\n")
                } else {
                    blame_draft(&root, krate, r, entries, via.as_deref(), rev)
                });
            }
            let Some(ttext) = ttext else {
                c.removed += 1;
                details.push_str(&format!(
                    "- {krate}: `{r}` ({module}:{bl0}-{bl1}): removed in {target} ({} exports)\n",
                    entries.len()
                ));
                continue;
            };
            c.changed += 1;
            let (tmodule, ((tl0, _), (tl1, _))) = &t.decls[r2.as_str()];
            let renamed = if r2 != r {
                format!(", renamed `{r2}`")
            } else {
                String::new()
            };
            match &via {
                Some(h) => details.push_str(&format!(
                    "- {krate}: `{r}` ({module}:{bl0}-{bl1}): unchanged, but it uses `{h}`, a helper of its module that changed, {} exports\n",
                    entries.len()
                )),
                None => details.push_str(&format!(
                    "- {krate}: `{r}` ({module}:{bl0}-{bl1} → {tmodule}:{tl0}-{tl1}{renamed}), {} exports\n",
                    entries.len()
                )),
            }
            if show_diff && via.is_none() {
                details.push_str(&format!(
                    "```lean\n-- {base}\n{btext}-- {target}\n{ttext}```\n"
                ));
            }
        }
        table.push((krate.clone(), c));
    }
    println!(
        "Ported declarations whose Lean source differs between {base} and {target}, not yet accounted for in {}/:\n\n| crate | exports | declarations | changed | removed | accounted for | unlocated |\n|---|--:|--:|--:|--:|--:|--:|",
        accounted_path
            .strip_prefix(&root)
            .unwrap_or(&accounted_path)
            .display()
    );
    let mut total = Counts::default();
    for (krate, c) in &table {
        println!(
            "| {krate} | {} | {} | {} | {} | {} | {} |",
            c.entries, c.decls, c.changed, c.removed, c.accounted, c.unlocated
        );
        total.entries += c.entries;
        total.decls += c.decls;
        total.changed += c.changed;
        total.removed += c.removed;
        total.accounted += c.accounted;
        total.unlocated += c.unlocated;
    }
    println!(
        "| total | {} | {} | {} | {} | {} | {} |\n",
        total.entries, total.decls, total.changed, total.removed, total.accounted, total.unlocated
    );
    print!("{details}");
    if !unlocated.is_empty() {
        let sites = export_sites(&root);
        println!(
            "\n{} export(s) located in neither release (port-drift compares no source):",
            unlocated.len()
        );
        for (krate, d, why) in &unlocated {
            let site = sites.get(&(krate.clone(), d.clone()));
            let at = site.map(|(f, l, _)| format!("{f}:{l}")).unwrap_or_default();
            // A closed constant's value is compared with the release's IR by const-check.
            let checked = site.is_some_and(|s| s.2);
            if !checked {
                unexplained += 1;
            }
            println!(
                "- {krate}: `{d}` ({at}): {why}; {}",
                if checked {
                    "a lean_const!, whose value const-check compares with the release's IR"
                } else {
                    "UNEXPLAINED"
                }
            );
        }
    }
    if let Some(rev) = &blame_rev {
        println!(
            "\n--blame {rev}: a draft accounting line for each declaration above (check each):\n"
        );
        print!("{drafts}");
    }
    // A declaration two lanes (or one twice) account for: whose is it?
    let twice: Vec<String> = done
        .iter()
        .filter(|(_, places)| places.len() > 1)
        .map(|(d, places)| format!("`{d}` ({})", places.join(", ")))
        .collect();
    if !twice.is_empty() {
        println!(
            "\n{} declaration(s) accounted for more than once:\n- {}",
            twice.len(),
            twice.join("\n- ")
        );
    }
    if strict && (open > 0 || !twice.is_empty() || unexplained > 0) {
        return Err(format!(
            "port-drift (spec 036 FR5): {open} changed or removed ported declaration(s) not accounted for, {} accounted for more than once, {unexplained} export(s) located in neither release and unexplained",
            twice.len()
        ));
    }
    Ok(())
}

/// `--blame`'s draft line for the declaration `decl` of `krate`, whose exports are `entries` and
/// whose changed helper (an unchanged declaration's) is `via`: the latest commit after `rev` that
/// touched their Rust (`git log -L` over each export's function, the functions of its file it
/// delegates to, and the helper's Rust), else `NOT TOUCHED` with the exports' positions.
fn blame_draft(
    root: &Path,
    krate: &str,
    decl: &str,
    entries: &[&str],
    via: Option<&str>,
    rev: &str,
) -> String {
    let mut files = Vec::new();
    rust_files(&root.join("ports").join(krate).join("src"), &mut files);
    let mut ranges: Vec<(String, usize, usize)> = Vec::new();
    let mut sites = Vec::new();
    for f in &files {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        let quoted: Vec<String> = entries.iter().map(|e| format!("\"{e}\"")).collect();
        if !quoted.iter().any(|q| text.contains(q.as_str())) {
            continue;
        }
        let rel = f.strip_prefix(root).unwrap_or(f).display().to_string();
        let lines: Vec<&str> = text.lines().collect();
        for (i, l) in lines.iter().enumerate() {
            // `lean_export("<decl>"` on one line, or `lean_export(` ending the line before.
            let Some(attr) = quoted.iter().find_map(|q| {
                if l.contains(&format!("lean_export({q}")) {
                    Some(i)
                } else if l.trim_start().starts_with(q.as_str())
                    && i > 0
                    && lines[i - 1].trim_end().ends_with("lean_export(")
                {
                    Some(i - 1)
                } else {
                    None
                }
            }) else {
                continue;
            };
            sites.push(format!("{rel}:{}", attr + 1));
            let Some((fn_line, end)) = item_extent(&lines, attr) else {
                continue;
            };
            ranges.push((rel.clone(), attr + 1, end + 1));
            // The functions of the file the export delegates to (`super::f(…)`, `m::f(…)`, `f(…)`,
            // followed through three calls) and the Rust of the changed helper it uses
            // (`assertAt` → `assert_at`), each when the file defines exactly one function of that
            // name.
            let mut todo: Vec<(usize, usize, usize)> = vec![(fn_line, end, 0)];
            let mut seen = vec![fn_line];
            let helper = via.map(snake_case);
            while let Some((from, to, depth)) = todo.pop() {
                let body = lines[from..=to].join("\n");
                let mut callees = called_names(&body);
                if depth == 0
                    && let Some(h) = &helper
                {
                    callees.push(h.as_str());
                }
                for callee in callees {
                    // A C entry often shares its port's name (`exports::f` calls `super::f`): the
                    // definitions not yet followed, when exactly one is left.
                    let mut defs = lines
                        .iter()
                        .enumerate()
                        .filter(|(k, l)| fn_def_name(l) == Some(callee) && !seen.contains(k))
                        .map(|(k, _)| k);
                    if let (Some(start), None) = (defs.next(), defs.next())
                        && let Some((_, cend)) = item_extent(&lines, start)
                    {
                        seen.push(start);
                        ranges.push((rel.clone(), start + 1, cend + 1));
                        if depth < 2 {
                            todo.push((start, cend, depth + 1));
                        }
                    }
                }
            }
        }
    }
    if ranges.is_empty() {
        return format!("{decl}  # NOT FOUND: no export site of {entries:?}\n");
    }
    let latest_commit = |range: &str| {
        let mut cmd = std::process::Command::new("git");
        cmd.current_dir(root)
            .args(["log", "-s", "--format=%h%x09%ad%x09%s", "--date=short"])
            .arg(range);
        for (f, a, b) in &ranges {
            cmd.arg(format!("-L{a},{b}:{f}"));
        }
        cmd.output().ok().and_then(|o| {
            // The latest commit, preferring one that is not a tool's sweep (`xtask …`: e.g. the
            // panic positions every port's messages were checked against).
            let commits: Vec<(String, String, String)> = String::from_utf8_lossy(&o.stdout)
                .lines()
                .filter(|l| l.matches('\t').count() >= 2)
                .map(|l| {
                    let mut parts = l.splitn(3, '\t');
                    let hash = parts.next().unwrap_or("").to_string();
                    let date = parts.next().unwrap_or("").to_string();
                    let subject: String = parts.next().unwrap_or("").chars().take(72).collect();
                    (hash, date, subject)
                })
                .collect();
            let pick = commits
                .iter()
                .find(|(_, _, s)| !s.starts_with("xtask "))
                .or(commits.first());
            pick.cloned()
        })
    };
    match latest_commit(&format!("{rev}..HEAD")) {
        Some((hash, _, subject)) => format!("{decl}  # re-ported in {hash} ({subject})\n"),
        // The port may predate the branch point (a release's behavior ported early, behind a
        // version gate since removed): name the last commit that touched it.
        None => {
            let last = latest_commit(rev)
                .map(|(h, d, s)| format!("; last touched in {h} ({d}: {s})"))
                .unwrap_or_default();
            format!(
                "{decl}  # NOT TOUCHED since {rev}: {}{last}\n",
                sites.join(", ")
            )
        }
    }
}

/// The name of the function a line defines (`fn f`, `pub fn f`, `pub(crate) fn f`, `pub(super) fn
/// f`, at any indentation).
fn fn_def_name(line: &str) -> Option<&str> {
    let t = line.trim_start();
    let rest = t
        .strip_prefix("pub(crate) fn ")
        .or_else(|| t.strip_prefix("pub(super) fn "))
        .or_else(|| t.strip_prefix("pub fn "))
        .or_else(|| t.strip_prefix("fn "))?;
    let end = rest
        .find(|c: char| !(c.is_alphanumeric() || c == '_'))
        .unwrap_or(rest.len());
    Some(&rest[..end])
}

/// The Rust name of a Lean declaration's last component: `assertAt` → `assert_at`, `shiftBV` →
/// `shift_bv`, `applyCases?` → `apply_cases_q`, `get!` → `get_bang`, `go'` → `go_prime`.
fn snake_case(lean: &str) -> String {
    let mut out = String::new();
    let mut prev_upper = false;
    for c in lean.chars() {
        match c {
            '?' => out.push_str("_q"),
            '!' => out.push_str("_bang"),
            '\'' => out.push_str("_prime"),
            c if c.is_uppercase() => {
                if !out.is_empty() && !out.ends_with('_') && !prev_upper {
                    out.push('_');
                }
                out.extend(c.to_lowercase());
            }
            c => out.push(c),
        }
        prev_upper = c.is_uppercase();
    }
    out
}

/// The names `body` calls: the last path segment directly before each `(` (`super::f(`, `m::f(`,
/// `f(`), not a method call (`.f(`) or a definition (`fn f(`).
fn called_names(body: &str) -> Vec<&str> {
    let b = body.as_bytes();
    let mut out = Vec::new();
    for (i, _) in body.match_indices('(') {
        let mut j = i;
        while j > 0 && (b[j - 1].is_ascii_alphanumeric() || b[j - 1] == b'_') {
            j -= 1;
        }
        if j == i {
            continue;
        }
        let before = &body[..j];
        if !before.ends_with('.') && !before.ends_with("fn ") {
            out.push(&body[j..i]);
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// The item an attribute at line `attr` annotates: the line of its `fn`, and the line of the
/// brace closing its body (string literals, character literals and `//` comments skipped).
fn item_extent(lines: &[&str], attr: usize) -> Option<(usize, usize)> {
    let fn_line = (attr..lines.len().min(attr + 40)).find(|&k| {
        let t = lines[k].trim_start();
        t.starts_with("fn ")
            || t.starts_with("pub fn ")
            || t.starts_with("pub(crate) fn ")
            || t.starts_with("pub(super) fn ")
    })?;
    let mut depth = 0usize;
    let mut opened = false;
    for (k, line) in lines.iter().enumerate().skip(fn_line) {
        let b = line.as_bytes();
        let mut i = 0;
        while i < b.len() {
            match b[i] {
                b'/' if b.get(i + 1) == Some(&b'/') => break,
                b'"' => {
                    i += 1;
                    while i < b.len() && b[i] != b'"' {
                        i += if b[i] == b'\\' { 2 } else { 1 };
                    }
                }
                b'\'' if b.get(i + 2) == Some(&b'\'') => i += 2,
                b'\'' if b.get(i + 1) == Some(&b'\\') && b.get(i + 3) == Some(&b'\'') => i += 3,
                b'{' => {
                    depth += 1;
                    opened = true;
                }
                b'}' => {
                    depth = depth.saturating_sub(1);
                    if opened && depth == 0 {
                        return Some((fn_line, k));
                    }
                }
                _ => {}
            }
            i += 1;
        }
    }
    None
}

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
        // The first declaration keyword decides: a theorem computes nothing (its proof is
        // erased), whatever words follow it.
        let keyword = code.split_whitespace().take(12).find(|w| {
            matches!(
                *w,
                "def"
                    | "abbrev"
                    | "opaque"
                    | "theorem"
                    | "lemma"
                    | "instance"
                    | "structure"
                    | "inductive"
                    | "class"
                    | "axiom"
            )
        });
        // A theorem or a type is no helper, and passes no change on: only functions are kept.
        if !matches!(keyword, Some("def" | "abbrev" | "opaque")) {
            continue;
        }
        let changed = tt.as_deref() != Some(bt.as_str());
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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 036 FR5: a helper's name is matched as a whole word only, and named by its last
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

    /// spec 036 FR5: an export the releases' declaration ranges do not key as written is located
    /// as Lean prints it (`«term-_»`), by its user-facing name when private (an `unsafe` block's
    /// auxiliary of a public declaration), or as the type a derived instance comes from; a
    /// comment's `lean_export("…"` is no export.
    #[test]
    fn unlocated_exports_map_to_their_release_declarations() {
        assert_eq!(escaped("term-_"), "«term-_»");
        assert_eq!(
            escaped("_private.Lean.M.0.Lean.f"),
            "_private.Lean.M.0.Lean.f"
        );
        assert_eq!(
            escaped("Lean.Parser.Tactic.Grind.grind_filterGen<=_"),
            "Lean.Parser.Tactic.Grind.«grind_filterGen<=_»"
        );
        assert_eq!(
            user_name("_private.Lean.Elab.Frontend.0.Lean.Elab.runFrontend.unsafe_1").as_deref(),
            Some("Lean.Elab.runFrontend.unsafe_1")
        );
        assert_eq!(user_name("Lean.f"), None);
        assert_eq!(
            derived_type("Lean.FuzzyMatching.instInhabitedScore.default").as_deref(),
            Some("Lean.FuzzyMatching.Score")
        );
        assert_eq!(derived_type("Lean.instance"), None);
        assert_eq!(
            export_names(
                "//! carries `#[lean_obj::lean_export(\"D\", ..)]`\n#[lean_obj::lean_export(\n    \"A.b\",\n)]\n"
            ),
            ["A.b"]
        );
    }

    /// spec 036 FR5: the ported declarations are the `lean_export` attributes' names, on one line
    /// or split over two; an accounted-for line is a declaration and a comment, read from every
    /// lane's file and the single file, and a declaration two files list is found twice.
    #[test]
    fn exports_and_accounted_lines_are_read() {
        let text = "#[lean_obj::lean_export(\"A.b\", boxed)]\nfn f() {}\n#[lean_obj::lean_export(\n    \"_private.M.0.c._lam_0\",\n    io\n)]\n// lean_export(x) is not a name\n";
        assert_eq!(export_names(text), vec!["A.b", "_private.M.0.c._lam_0"]);
        let tmp = std::env::temp_dir().join(format!("port-drift-accounted-{}", std::process::id()));
        let dir = tmp.join("4.36.0-4.37.0.ports");
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("ir.txt"),
            "# header\nA.b  # re-ported in abc\n\nC.d\n",
        )
        .unwrap();
        std::fs::write(dir.join("frontend.txt"), "E.f  # computes as before\nA.b\n").unwrap();
        std::fs::write(dir.join("notes.md"), "Z.z\n").unwrap();
        let single = tmp.join("4.36.0-4.37.0.ports.txt");
        std::fs::write(&single, "G.h\n").unwrap();
        let done = accounted(&dir, &single).unwrap();
        assert_eq!(
            done.keys().map(String::as_str).collect::<Vec<_>>(),
            vec!["A.b", "C.d", "E.f", "G.h"]
        );
        assert_eq!(done["A.b"], vec!["frontend.txt:2", "ir.txt:2"]);
        std::fs::write(dir.join("ir.txt"), "A.b re-ported\n").unwrap();
        assert!(accounted(&dir, &single).is_err());
        let _ = std::fs::remove_dir_all(&tmp);
    }
}
