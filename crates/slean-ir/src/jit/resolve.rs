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
use std::sync::{Mutex, OnceLock};

use crate::fileenv::FileEnv;
use crate::name::Name;
use crate::types::Decl;

use super::{Jit, JitEnv};

/// The packages whose functions a stub resolves.
const PACKAGES: [&str; 2] = ["Init", "Std"];

struct Resolver {
    /// The IR of the packages' modules (registered: the closures its constants make find it).
    env: std::sync::Arc<FileEnv>,
    jit: Jit,
    /// C symbol of each function of the packages, and the index of its module.
    index: HashMap<String, usize>,
    /// The modules' functions (with parameters), by module index.
    modules: Vec<(Name, Vec<Name>)>,
    /// C symbol of each constant (nullary declaration) of the packages: its module index and name.
    constants: HashMap<String, (usize, Name)>,
    /// Constants computed for a binary with no compiled original (persistent values).
    values: HashMap<String, usize>,
    /// The modules compiled (each once, whichever request came first), and why one failed.
    compiled: HashMap<usize, Result<(), String>>,
    /// The address of every function of the compiled modules, by C symbol.
    addresses: HashMap<String, usize>,
    /// The symbols registered for the interpreter: the unported functions stubs asked for.
    registered: HashSet<String>,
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
        let env = FileEnv::open_modules(&roots, search)?.into_env();
        let mut index = HashMap::new();
        let mut modules = Vec::new();
        let mut constants = HashMap::new();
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
                if !matches!(&*decl, Decl::Fdecl { .. }) {
                    continue;
                }
                if decl.params().is_empty() {
                    constants.insert(super::c_name_of(&*env, &decl), (modules.len(), d.clone()));
                    continue;
                }
                index.insert(super::c_name_of(&*env, &decl), i);
                fns.push(d.clone());
            }
            modules.push((info.name.clone(), fns));
        }
        let mut jit = Jit::new(env.clone(), env.clone())?;
        jit.compile_extern_boxed();
        Ok(Resolver {
            env: env.clone(),
            jit,
            index,
            modules,
            constants,
            values: HashMap::new(),
            compiled: HashMap::new(),
            addresses: HashMap::new(),
            registered: HashSet::new(),
        })
    }

    /// The address of the function `symbol`, its module compiled (once, every function of it,
    /// through the JIT's batch path; without registering its symbols, so that a ported module's
    /// stay Rust's for the interpreter).
    fn address(&mut self, symbol: &str) -> Result<usize, String> {
        if let Some(&a) = self.addresses.get(symbol) {
            return Ok(a);
        }
        let &m = self
            .index
            .get(symbol)
            .ok_or_else(|| format!("{symbol}: no Init or Std function defines it"))?;
        if !self.compiled.contains_key(&m) {
            let names = self.modules[m].1.clone();
            let r = crate::interp::catch(|| Ok(self.jit.compile_addresses_unregistered(&names)))
                .and_then(|r| r)
                .map(|compiled| self.addresses.extend(compiled))
                .map_err(|e| format!("{}: {e}", self.modules[m].0));
            self.compiled.insert(m, r);
        }
        if let Some(Err(e)) = self.compiled.get(&m) {
            return Err(e.clone());
        }
        self.addresses
            .get(symbol)
            .copied()
            .ok_or_else(|| format!("{symbol}: module {} compiled without it", self.modules[m].0))
    }

    /// A stub's function (no port defines it): its address, registered for the interpreter.
    fn resolve(&mut self, symbol: &str) -> Result<usize, String> {
        let a = self.address(symbol)?;
        if self.registered.insert(symbol.to_string()) {
            crate::abi::register_symbol(symbol, a);
        }
        Ok(a)
    }

    /// spec 002 FR30: for a binary with no compiled original of an Init/Std module (B0): the
    /// address of the function `symbol` compiled from its IR, not registered (the ported module's
    /// symbols stay Rust's for the interpreter).
    fn resolve_original(&mut self, symbol: &str) -> Result<usize, String> {
        self.address(symbol)
    }
}

/// spec 002 FR30: `slean_leanobj::port::set_symbol_resolver`'s resolver: the original of `symbol`
/// (a function, or with `data` a constant's value, persistent) from the IR, for a binary that
/// links no compiled original of Init and Std (B0). A constant is computed by the interpreter
/// without the resolver's lock held: computing it may compile other functions.
pub fn resolve_for_original(symbol: &str, data: bool) -> Result<usize, String> {
    let search = resolver_search();
    let lock = resolver(&search);
    if !data {
        let mut g = lock.lock().unwrap_or_else(|e| e.into_inner());
        return match &mut *g {
            Ok(r) => r.resolve_original(symbol).inspect(|_| log_resolved(symbol)),
            Err(e) => Err(e.clone()),
        };
    }
    let (env, decl) = {
        let g = lock.lock().unwrap_or_else(|e| e.into_inner());
        let r = g.as_ref().map_err(|e| e.clone())?;
        if let Some(&v) = r.values.get(symbol) {
            return Ok(v);
        }
        let (_, d) = r
            .constants
            .get(symbol)
            .ok_or_else(|| format!("{symbol}: no Init or Std constant defines it"))?;
        (r.env.clone(), d.clone())
    };
    // Computed from the IR on the resolver's own search path (`SLEAN_INTERNAL_B0_IR` included),
    // by the thread's interpreter over its environment.
    crate::abi::load_process()?;
    let env: std::sync::Arc<dyn crate::interp::Env> = env;
    let f = crate::code::intern(&decl);
    let v = crate::interp::with_interpreter(env, None, |i| i.catch(|| i.eval_body(f)))? as usize;
    log_resolved(symbol);
    let mut g = lock.lock().unwrap_or_else(|e| e.into_inner());
    let r = g.as_mut().map_err(|e| e.clone())?;
    let published = r.values.get(symbol).copied();
    if !crate::abi::lean_is_scalar(v as crate::abi::Obj) {
        // Published for every thread (a lazily filled global, read anywhere): marked
        // multi-threaded, its reference kept for good. Never persistent: marking a graph
        // persistent writes the reference counts of the objects it shares with other threads (a
        // constant compiled code caches, multi-threaded) non-atomically, racing with their atomic
        // updates, which freed an object still in use (elaborator core's parallel B0 build, Dec
        // 15). Another thread's value published first: ours, ours alone, is released.
        // SAFETY: `v` is the owned value this thread computed, reachable from nothing else yet.
        unsafe {
            if published.is_some() {
                crate::abi::lean_dec(v as crate::abi::Obj);
            } else {
                crate::abi::lean_mark_mt(v as crate::abi::Obj);
            }
        }
    }
    Ok(*r.values.entry(symbol.to_string()).or_insert(v))
}

/// spec 002 FR30: the address of the Init/Std function whose C symbol is `symbol`, compiled just
/// in time with its whole module at the first request (later requests return the same address).
/// The IR is the process's search path's (`LEAN_PATH`, then the toolchain's `lib/lean`).
pub fn resolve_symbol(symbol: &str) -> Result<usize, String> {
    resolve_symbol_in(&resolver_search(), symbol)
}

/// [`resolve_symbol`] with the IR on `search` (the first call's search path is the process's for
/// good).
pub fn resolve_symbol_in(search: &[PathBuf], symbol: &str) -> Result<usize, String> {
    let mut g = resolver(search).lock().unwrap_or_else(|e| e.into_inner());
    match &mut *g {
        Ok(r) => r.resolve(symbol).inspect(|_| log_resolved(symbol)),
        Err(e) => Err(e.clone()),
    }
}

/// spec 002 FR30: whether this binary is B0, linked without Init's and Std's compiled code (its
/// stub object defines `slean_b0_stubs`, `xtask link-check --init-std --b0`).
pub fn is_b0() -> bool {
    static B0: OnceLock<bool> = OnceLock::new();
    *B0.get_or_init(|| !crate::abi::lookup_native("slean_b0_stubs").is_null())
}

/// spec 002 FR30: B0's filler for a Lean global read while still null
/// (`lean_obj::ffi::set_null_global_filler`): when `slot` is one of the stub object's data words
/// (its table `slean_b0_data`), the constant of that symbol computed from the IR is stored there.
/// Anything else is left alone (the read then reports the global uninitialized).
pub fn b0_fill_global(slot: usize) {
    if !is_b0() {
        return;
    }
    static TABLE: OnceLock<HashMap<usize, String>> = OnceLock::new();
    let table = TABLE.get_or_init(|| {
        let mut m = HashMap::new();
        let len = crate::abi::lookup_native("slean_b0_data_len");
        let data = crate::abi::lookup_native("slean_b0_data");
        if len.is_null() || data.is_null() {
            return m;
        }
        // SAFETY: the stub object's table: `slean_b0_data_len` entries of a NUL-terminated name
        // and the address of that symbol's data word, both static.
        unsafe {
            let n = *(len as *const usize);
            for e in std::slice::from_raw_parts(data as *const [usize; 2], n) {
                let name = std::ffi::CStr::from_ptr(e[0] as *const std::ffi::c_char);
                m.insert(e[1], name.to_string_lossy().into_owned());
            }
        }
        m
    });
    let Some(name) = table.get(&slot) else {
        return;
    };
    match resolve_for_original(name, true) {
        // SAFETY: `slot` is the stub object's data word for `name`, a `lean_object*` global.
        Ok(v) => unsafe { *(slot as *mut usize) = v },
        Err(e) => eprintln!("slean: {name} (a global no port defines) from its IR: {e}"),
    }
}

/// spec 002 FR30: the resolver's search path: the process's (`LEAN_PATH`, then the toolchain's
/// `lib/lean`), then `SLEAN_INTERNAL_B0_IR`'s directories, an extra IR source the resolver alone
/// reads (never imports): with the release's `lib/lean` there, a B0 run completes and
/// `SLEAN_LOG=b0-resolve` lists everything it needed before its module existed.
fn resolver_search() -> Vec<PathBuf> {
    search_with(
        super::shim::search_path(),
        std::env::var_os("SLEAN_INTERNAL_B0_IR"),
    )
}

/// `base`, then the directories of the path list `extra`.
fn search_with(mut base: Vec<PathBuf>, extra: Option<std::ffi::OsString>) -> Vec<PathBuf> {
    if let Some(extra) = extra {
        base.extend(std::env::split_paths(&extra));
    }
    base
}

/// spec 002 FR30: `SLEAN_LOG=b0-resolve=<file>`: each symbol B0 resolves (a stub's function, a
/// data word, an original), once per process, as the cold-tail trace writes its hits
/// (`symbol<TAB>CLOCK_REALTIME ns<TAB>pid<TAB>-`, after a `#<pid><TAB><argv>` header), so that
/// `xtask link-check --hits` reads it.
fn log_resolved(symbol: &str) {
    static LOG: OnceLock<Option<slean_config::env::LogTarget>> = OnceLock::new();
    static SEEN: Mutex<Option<HashSet<String>>> = Mutex::new(None);
    let Some(log) = LOG.get_or_init(|| {
        let log = slean_config::env::log("b0-resolve");
        if let Some(l) = &log {
            let argv: Vec<String> = std::env::args().collect();
            l.write(&format!("#{}\t{}\n", std::process::id(), argv.join(" ")));
        }
        log
    }) else {
        return;
    };
    {
        let mut seen = SEEN.lock().unwrap_or_else(|e| e.into_inner());
        if !seen
            .get_or_insert_with(HashSet::new)
            .insert(symbol.to_string())
        {
            return;
        }
    }
    let ns = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    log.write(&format!("{symbol}\t{ns}\t{}\t-\n", std::process::id()));
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    /// spec 002 FR30: `SLEAN_INTERNAL_B0_IR`'s directories come after the process's search path,
    /// so a module the library build has made is read from there first.
    #[test]
    fn b0_ir_directories_come_last() {
        let s = super::search_with(vec![PathBuf::from("/a")], Some("/x:/y".into()));
        assert_eq!(s, ["/a", "/x", "/y"].map(PathBuf::from));
        assert_eq!(
            super::search_with(vec![PathBuf::from("/a")], None),
            [PathBuf::from("/a")]
        );
    }
}
