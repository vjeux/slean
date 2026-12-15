//! spec 002 FR30: Init and Std functions that no port defines, compiled just in time at their
//! first call, for a slean built with no Init/Std C and no cold tail (`xtask bootstrap`'s B0): a
//! link-time stub per such function calls [`resolve_symbol`] once and jumps to the address it
//! returns.
//!
//! The IR comes from the process's search path (`LEAN_PATH`, then the toolchain's `lib/lean`),
//! whose modules may be `.slean` files (the IR reader holds them natively). The first call indexes
//! every Init/Std declaration by its C symbol; resolving a symbol compiles the whole module that
//! defines it (every function of it, through the JIT's batch path, so its own calls are inlined
//! and the module compiles once), binding calls of ported declarations to Rust as the interpreter
//! does. The constants the compiled code reads are loaded by the interpreter at their first read;
//! data symbols are not resolved here (FR30: the closure ported to Rust covers what start-up
//! reads).

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock};

use crate::fileenv::FileEnv;
use crate::name::Name;
use crate::types::Decl;

use super::{Jit, JitEnv};

/// The packages whose functions a stub resolves.
const PACKAGES: [&str; 2] = ["Init", "Std"];

struct Resolver {
    jit: Jit,
    /// C symbol of each function of the packages, and the index of its module.
    index: HashMap<String, usize>,
    /// The modules' functions (with parameters), by module index.
    modules: Vec<(Name, Vec<Name>)>,
    compiled: HashSet<usize>,
    addresses: HashMap<String, usize>,
}

fn resolver(search: &[PathBuf]) -> &'static Mutex<Result<Resolver, String>> {
    static R: OnceLock<Mutex<Result<Resolver, String>>> = OnceLock::new();
    R.get_or_init(|| Mutex::new(Resolver::open(search)))
}

/// The modules of the packages on `search`: `.ir`, `.olean` or `.slean` files, or a store's.
fn package_modules(search: &[PathBuf]) -> Vec<Name> {
    let mut out = std::collections::BTreeSet::new();
    for dir in search {
        for m in slean_db::native::store_modules(&dir.to_string_lossy()) {
            if PACKAGES
                .iter()
                .any(|p| m == *p || m.starts_with(&format!("{p}.")))
            {
                out.insert(m);
            }
        }
        for pkg in PACKAGES {
            let mut stack = vec![dir.join(pkg)];
            while let Some(d) = stack.pop() {
                let Ok(rd) = std::fs::read_dir(&d) else {
                    continue;
                };
                for e in rd.flatten() {
                    let p = e.path();
                    if p.is_dir() {
                        stack.push(p);
                        continue;
                    }
                    let Ok(rel) = p.strip_prefix(dir) else {
                        continue;
                    };
                    let rel = rel.to_string_lossy();
                    let stem = [".ir", ".olean", ".slean"]
                        .iter()
                        .find_map(|s| rel.strip_suffix(s));
                    if let Some(m) = stem {
                        out.insert(m.replace('/', "."));
                    }
                }
            }
        }
    }
    out.into_iter().map(|m| Name::from_dotted(&m)).collect()
}

impl Resolver {
    fn open(search: &[PathBuf]) -> Result<Resolver, String> {
        let roots = package_modules(search);
        if roots.is_empty() {
            return Err("resolve_symbol: no Init or Std module on the search path".into());
        }
        let env = Arc::new(FileEnv::open_modules(&roots, search)?);
        let mut index = HashMap::new();
        let mut modules = Vec::new();
        for info in env.module_infos() {
            let mname = info.name.to_string();
            if !PACKAGES
                .iter()
                .any(|p| mname == *p || mname.starts_with(&format!("{p}.")))
            {
                continue;
            }
            let i = modules.len();
            let mut fns = Vec::new();
            for d in &info.decls {
                let Some(decl) = JitEnv::decl(&*env, d) else {
                    continue;
                };
                if !matches!(&*decl, Decl::Fdecl { .. }) || decl.params().is_empty() {
                    continue;
                }
                index.insert(super::c_name_of(&*env, &decl), i);
                fns.push(d.clone());
            }
            modules.push((info.name.clone(), fns));
        }
        let jit = Jit::new(env.clone(), env.clone())?;
        Ok(Resolver {
            jit,
            index,
            modules,
            compiled: HashSet::new(),
            addresses: HashMap::new(),
        })
    }

    fn resolve(&mut self, symbol: &str) -> Result<usize, String> {
        if let Some(&a) = self.addresses.get(symbol) {
            return Ok(a);
        }
        let &m = self
            .index
            .get(symbol)
            .ok_or_else(|| format!("{symbol}: no Init or Std function defines it"))?;
        if self.compiled.insert(m) {
            let names = self.modules[m].1.clone();
            let compiled = crate::interp::catch(|| self.jit.compile_addresses(&names))
                .and_then(|r| r)
                .map_err(|e| format!("{}: {e}", self.modules[m].0))?;
            for (sym, addr) in compiled {
                self.addresses.insert(sym, addr);
            }
        }
        self.addresses
            .get(symbol)
            .copied()
            .ok_or_else(|| format!("{symbol}: module {} compiled without it", self.modules[m].0))
    }
}

/// spec 002 FR30: the address of the Init/Std function whose C symbol is `symbol`, compiled just
/// in time with its whole module at the first request (later requests return the same address).
/// The IR is the process's search path's (`LEAN_PATH`, then the toolchain's `lib/lean`).
pub fn resolve_symbol(symbol: &str) -> Result<usize, String> {
    resolve_symbol_in(&super::shim::search_path(), symbol)
}

/// [`resolve_symbol`] with the IR on `search` (the first call's search path is the process's for
/// good).
pub fn resolve_symbol_in(search: &[PathBuf], symbol: &str) -> Result<usize, String> {
    let mut g = resolver(search).lock().unwrap_or_else(|e| e.into_inner());
    match &mut *g {
        Ok(r) => r.resolve(symbol),
        Err(e) => Err(e.clone()),
    }
}
