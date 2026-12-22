//! `cargo xtask unsafe-report --check`'s check of manual `Send`/`Sync` implementations (spec 003
//! FR21): a struct holding Lean objects crosses threads only as `lean-obj`'s `Shared<T>` or
//! `Persistent<T>`, so that handing a single-threaded object to another thread fails to compile.
//! Every `unsafe impl Send`/`unsafe impl Sync` of a crate's sources (not tests, not `#[test]` or
//! `#[cfg(test)]` items) must be listed in `specs/003-memory-safety/send-sync.tsv`, one line per
//! implementation, `file<TAB>type<TAB>trait<TAB>class<TAB>reason`, the class one of:
//! - `core`: `lean-obj`'s `Shared`/`Persistent`, the types every other one uses;
//! - `static-object`: a persistent object in static memory, laid out as Lean's compiled C lays
//!   its closed terms (count 0, never written), or a pointer to one;
//! - `no-lean-object`: holds no Lean object of one thread's (code addresses, the allocator's own
//!   memory, a C library's handles, arena rows, or Lean values already typed `Shared`,
//!   `Persistent` or `SharedEnv`);
//! - `runtime`: the runtime's own task and thread machinery, below the object API;
//! - `TODO`: holds counted Lean objects, still to move onto `Shared`/`Persistent` (FR21's list,
//!   which only shrinks).
//!
//! A line that lists no implementation fails too, so the file stays exact.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use syn::visit::{self, Visit};

/// The allowlist, under the repository root.
pub const TSV: &str = "specs/003-memory-safety/send-sync.tsv";

/// The classes a line may give.
const CLASSES: &[&str] = &["core", "static-object", "no-lean-object", "runtime", "TODO"];

/// A manual implementation: its file (relative to the root), the type's name and the trait.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Impl {
    file: String,
    ty: String,
    tr: &'static str,
}

/// The check's failures over the tree at `root` (none: every implementation listed, every line
/// listing one).
pub fn check(root: &Path) -> Result<Vec<String>, String> {
    let found = scan(root)?;
    let text = std::fs::read_to_string(root.join(TSV)).unwrap_or_default();
    let mut failures = Vec::new();
    let mut listed: BTreeMap<(String, String, String), Vec<usize>> = BTreeMap::new();
    for (i, line) in text.lines().enumerate() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() != 5 {
            failures.push(format!(
                "{TSV}:{}: a line is file<TAB>type<TAB>trait<TAB>class<TAB>reason",
                i + 1
            ));
            continue;
        }
        if !matches!(f[2], "Send" | "Sync") {
            failures.push(format!(
                "{TSV}:{}: the trait is Send or Sync, not {}",
                i + 1,
                f[2]
            ));
        }
        if !CLASSES.contains(&f[3]) {
            failures.push(format!(
                "{TSV}:{}: the class is one of {}, not {}",
                i + 1,
                CLASSES.join(", "),
                f[3]
            ));
        } else if f[3] != "TODO" && f[4].trim().is_empty() {
            failures.push(format!("{TSV}:{}: a class needs its reason", i + 1));
        }
        listed
            .entry((f[0].to_string(), f[1].to_string(), f[2].to_string()))
            .or_default()
            .push(i + 1);
    }
    let mut declared: BTreeMap<(String, String, String), usize> = BTreeMap::new();
    for i in &found {
        *declared
            .entry((i.file.clone(), i.ty.clone(), i.tr.to_string()))
            .or_default() += 1;
    }
    for (k, n) in &declared {
        let lines = listed.get(k).map_or(0, |l| l.len());
        if lines < *n {
            failures.push(format!(
                "{}: `unsafe impl {} for {}`: a struct holding Lean objects crosses threads as \
                 lean-obj's Shared<T> or Persistent<T> (spec 003 FR21); any other manual \
                 implementation is listed in {TSV} with its class and reason",
                k.0, k.2, k.1
            ));
        }
    }
    for (k, lines) in &listed {
        let n = declared.get(k).copied().unwrap_or(0);
        for l in lines.iter().skip(n) {
            failures.push(format!(
                "{TSV}:{l}: lists no implementation: {}\t{}\t{}",
                k.0, k.1, k.2
            ));
        }
    }
    Ok(failures)
}

/// Every manual `Send`/`Sync` implementation of the crates' sources.
fn scan(root: &Path) -> Result<Vec<Impl>, String> {
    let mut files = Vec::new();
    for e in crate::util::read_crate_dirs(root)
        .map_err(|e| format!("crates: {e}"))?
        .flatten()
    {
        if e.path().join("Cargo.toml").exists() {
            rust_files(&e.path().join("src"), &mut files);
        }
    }
    files.sort();
    let mut out = Vec::new();
    for f in files {
        let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
        if !text.contains("unsafe impl") {
            continue;
        }
        let parsed =
            syn::parse_file(&text).map_err(|e| format!("{}: does not parse: {e}", f.display()))?;
        let file = f
            .strip_prefix(root)
            .unwrap_or(&f)
            .to_string_lossy()
            .replace('\\', "/");
        let mut v = Visitor {
            file: &file,
            out: &mut out,
        };
        v.visit_file(&parsed);
    }
    out.sort();
    Ok(out)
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

/// Whether `attrs` make an item test-only (`#[test]`, `#[cfg(test)]`).
fn is_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("test")
            || a.path().is_ident("cfg")
                && matches!(&a.meta, syn::Meta::List(l) if l.tokens.to_string() == "test")
    })
}

struct Visitor<'a> {
    file: &'a str,
    out: &'a mut Vec<Impl>,
}

impl<'ast> Visit<'ast> for Visitor<'_> {
    fn visit_item_mod(&mut self, m: &'ast syn::ItemMod) {
        if !is_test(&m.attrs) {
            visit::visit_item_mod(self, m);
        }
    }

    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        if !is_test(&f.attrs) {
            visit::visit_item_fn(self, f);
        }
    }

    fn visit_item_impl(&mut self, i: &'ast syn::ItemImpl) {
        if is_test(&i.attrs) {
            return;
        }
        let tr = i
            .trait_
            .as_ref()
            .and_then(|(p, _)| p.segments.last())
            .map(|s| s.ident.to_string());
        let tr = match tr.as_deref() {
            Some("Send") => Some("Send"),
            Some("Sync") => Some("Sync"),
            _ => None,
        };
        if let (Some(tr), Some(_)) = (tr, i.unsafety) {
            let ty = match &*i.self_ty {
                syn::Type::Path(p) => p
                    .path
                    .segments
                    .last()
                    .map_or_else(String::new, |s| s.ident.to_string()),
                t => quote::ToTokens::to_token_stream(t).to_string(),
            };
            self.out.push(Impl {
                file: self.file.to_string(),
                ty,
                tr,
            });
        }
        visit::visit_item_impl(self, i);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tree(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("slean-send-sync-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (p, text) in files {
            let p = dir.join(p);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, text).unwrap();
        }
        dir
    }

    /// spec 003 FR21: a manual `Send`/`Sync` implementation no line lists fails the check, and so
    /// do a line listing none, an unknown class and a class without its reason; a test's
    /// implementation needs no line; a `TODO` line passes (positive control: every one listed).
    #[test]
    fn an_unlisted_send_or_sync_implementation_fails_the_check() {
        let lib = "pub struct Env(*mut u8);\n\
                   unsafe impl Send for Env {}\n\
                   unsafe impl Sync for Env {}\n\
                   #[cfg(test)]\n\
                   mod tests {\n    struct T(*mut u8);\n    unsafe impl Send for T {}\n}\n";
        let dir = tree(
            "unlisted",
            &[("engines/a/Cargo.toml", ""), ("engines/a/src/lib.rs", lib)],
        );
        let f = check(&dir).unwrap();
        assert_eq!(f.len(), 2, "{f:?}");
        assert!(
            f[0].starts_with("engines/a/src/lib.rs: `unsafe impl Send for Env`"),
            "{f:?}"
        );
        assert!(
            f[1].starts_with("engines/a/src/lib.rs: `unsafe impl Sync for Env`"),
            "{f:?}"
        );
        let tsv = dir.join(TSV);
        std::fs::create_dir_all(tsv.parent().unwrap()).unwrap();
        std::fs::write(
            &tsv,
            "engines/a/src/lib.rs\tEnv\tSend\tTODO\t\n\
             engines/a/src/lib.rs\tEnv\tSync\tlean-object\tsomething\n\
             engines/a/src/lib.rs\tGone\tSend\tcore\t\n",
        )
        .unwrap();
        let f = check(&dir).unwrap();
        assert_eq!(f.len(), 3, "{f:?}");
        assert!(f[0].contains(":2: the class is one of"), "{f:?}");
        assert!(f[1].contains(":3: a class needs its reason"), "{f:?}");
        assert!(f[2].contains(":3: lists no implementation"), "{f:?}");
        std::fs::write(
            &tsv,
            "engines/a/src/lib.rs\tEnv\tSend\tTODO\t\n\
             engines/a/src/lib.rs\tEnv\tSync\tno-lean-object\ta byte buffer of its own\n",
        )
        .unwrap();
        assert_eq!(check(&dir).unwrap(), Vec::<String>::new());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
