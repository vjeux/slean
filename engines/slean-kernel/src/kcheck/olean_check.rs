//! `slean check --olean (--roots=A,B <search dir>... | --db=PATH | --pack=PATH) [--modules=X,Y] [-j THREADS] [--cold-proofs] [--progress SECS] [--stats]`:
//! re-verify every declaration of the .olean files of an import closure with slean's kernel
//! (with `--modules`, only the declarations of those modules; the others are trusted). With
//! `--db`, the declarations are a slean-db database's: its mapped store, and its proofs loaded
//! one theorem at a time (spec 014 FR12), so the check holds only the proofs in flight. With
//! `--pack`, the declarations are a self-contained pack's (spec 017 DEC-9): its expression rows
//! read in place as the store's expressions, neither copied nor interned.
//!
//! The constants are decoded from the .olean files (slean-olean), grouped into declaration
//! records in an order where each refers only to earlier ones, and checked in parallel. Unlike
//! `slean check FILE.ndjson`, every declaration is checked even after a failure, and all
//! failures are reported. Exit codes as for exports: 0 accepted, 1 rejected, 2 declined.

use crate::Failure;
use slean_olean::closure::ClosureModule;
use slean_olean::closure::{mod_name, open_closure};
use slean_olean::decls::{
    ClosureInfos, OrderedDecls, closure_decls, closure_infos_lazy, order_decls,
};
use slean_term::Terms;
use slean_term::decl::ExportDecl;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// The values the fast kernel's workers keep together when they check an `.olean` closure's
/// declarations (spec 014 FR17): many small declarations, checked as fast with sessions of
/// 2^12 to 2^14 values as with 2^16, in far less memory.
const OLEAN_SESSION_BUDGET: usize = 1 << 20;

/// The `.olean` bytes of a closure past which `--olean` leaves its theorems' proofs out of the
/// store as with `--cold-proofs` (spec 014 FR26): decoded whole, their expressions overflowed the
/// store's 2^31 ids (the CFSG closure, 180 GB of `.olean` files, gruszka-verify, Dec 15).
const COLD_PROOFS_BYTES: u64 = 48 << 30;

/// The threads that decode a closure for `--cold-proofs`, at most: on more, each decoding a
/// module at once, the decode is no faster and holds more (as `leanchecker`'s, spec 014 FR17).
const DECODE_THREADS: usize = 32;

/// The proofs of a closure's theorems that `--cold-proofs` leaves out of the store, decoded from
/// their modules' images into the overlay of the checker that needs them (spec 014 FR12, FR26).
struct ClosureProofs {
    closure: std::sync::Arc<Vec<ClosureModule>>,
    /// Each such theorem's module and proof object, by name.
    at: rustc_hash::FxHashMap<slean_term::NameId, (u32, slean_olean::Ptr)>,
}

impl crate::TheoremValues for ClosureProofs {
    fn value(
        &self,
        name: slean_term::NameId,
        local: &mut slean_term::Local<'_>,
    ) -> Result<slean_term::ExprId, String> {
        let &(m, p) = self.at.get(&name).ok_or("no proof of that name")?;
        let mut sink = slean_olean::term::TermsSink(&mut *local);
        let mut dec = slean_olean::decode::Decoder::new(&self.closure[m as usize].image, &mut sink);
        dec.expr(p).map_err(|e| e.to_string())
    }
}

/// The kernel input of `closure` with its theorems' proofs left out of the store
/// ([`closure_infos_lazy`]: but the copies of a theorem several modules declare), and where
/// they come from when a check needs one.
fn closure_decls_cold(
    closure: &std::sync::Arc<Vec<ClosureModule>>,
    threads: usize,
) -> Result<(slean_olean::decls::ClosureDecls, crate::TheoremSource), String> {
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads.clamp(1, DECODE_THREADS))
        .build()
        .map_err(|e| format!("starting the decoding threads: {e}"))?;
    let ClosureInfos {
        store,
        infos,
        proofs,
        proof_refs,
    } = pool
        .install(|| closure_infos_lazy(closure))
        .map_err(|e| e.to_string())?;
    drop(pool);
    let OrderedDecls {
        decls,
        module_of,
        duplicates,
    } = order_decls(&store, &infos, &|m, i, out| {
        if let Some(rs) = proof_refs[m as usize].get(&(i as u32)) {
            out.extend(rs.iter().copied());
        }
    })
    .map_err(|e| e.to_string())?;
    let mut at = rustc_hash::FxHashMap::default();
    for (m, ps) in proofs.iter().enumerate() {
        for &(i, p) in ps {
            at.entry(infos[m][i as usize].name())
                .or_insert((m as u32, p));
        }
    }
    let values = crate::TheoremSource(std::sync::Arc::new(ClosureProofs {
        closure: closure.clone(),
        at,
    }));
    Ok((
        slean_olean::decls::ClosureDecls {
            store,
            decls,
            module_of,
            duplicates,
        },
        values,
    ))
}

fn usage(msg: &str) -> i32 {
    eprintln!(
        "usage: slean check --olean (--roots=A,B <search dir>... | --db=PATH) [--modules=X,Y] [-j THREADS] [--cold-proofs] [--progress SECS] [--stats]"
    );
    eprintln!("slean: unsupported: {msg}");
    2
}

fn decl_name(store: &slean_term::Frozen, d: &ExportDecl) -> String {
    match d {
        ExportDecl::Constant(c) => store.name_to_string(c.name()),
        ExportDecl::Inductive { types, .. } => types
            .first()
            .map_or_else(String::new, |t| store.name_to_string(t.cval.name)),
    }
}

/// The evaluation-based kernel's failures on records `only` of a closure's kernel input,
/// every one (`keep_going`), checked on `threads` threads: `leanchecker`'s checks on the fast
/// kernel (spec 014 FR16). The environment holds the theorems named in `opaque` without their
/// values, so a check that would unfold one declines (spec 014 FR12); the records checked keep
/// theirs. A theorem value left out of the store (`ExprId::NONE`) comes from `values`. `Err` when
/// the environment cannot be built (two records declare one name).
pub fn check_records(
    store: &slean_term::Frozen,
    decls: &[ExportDecl],
    only: Vec<usize>,
    threads: usize,
    opaque: &rustc_hash::FxHashSet<slean_term::NameId>,
    values: Option<crate::TheoremSource>,
) -> Result<Vec<crate::CheckError>, crate::CheckError> {
    check_records_loading::<crate::NoLoader, fn() -> crate::NoLoader>(
        store, decls, only, threads, opaque, values, None,
    )
}

/// [`check_records`], the constants `decls` lack loaded by each worker's loader (`make()`) the
/// first time a check names one (spec 014 FR16: a few modules of a large closure,
/// `crate::nbe::check_nbe_with_loader`).
pub fn check_records_loading<L: crate::EnvLoader, F: Fn() -> L + Sync>(
    store: &slean_term::Frozen,
    decls: &[ExportDecl],
    only: Vec<usize>,
    threads: usize,
    opaque: &rustc_hash::FxHashSet<slean_term::NameId>,
    values: Option<crate::TheoremSource>,
    make: Option<&F>,
) -> Result<Vec<crate::CheckError>, crate::CheckError> {
    let env = if opaque.is_empty() {
        crate::build_env(store, decls)?
    } else {
        let blanked: Vec<ExportDecl> = decls
            .iter()
            .map(|d| match d {
                ExportDecl::Constant(slean_term::decl::ConstantInfo::Thm(t))
                    if opaque.contains(&t.cval.name) =>
                {
                    let mut t = t.clone();
                    t.value = slean_term::ExprId::NONE;
                    ExportDecl::Constant(slean_term::decl::ConstantInfo::Thm(t))
                }
                d => d.clone(),
            })
            .collect();
        crate::build_env(store, &blanked)?
    };
    let opts = crate::CheckOptions {
        threads: threads.clamp(1, 1024),
        only: Some(only),
        slowest: 0,
        progress: None,
        keep_going: true,
        theorem_values: values,
        session_budget: Some(OLEAN_SESSION_BUDGET),
    };
    Ok(match make {
        Some(make) => crate::nbe::check_nbe_with_loader(store, &env, decls, &opts, make),
        None => crate::nbe::check_nbe_with_env(store, &env, decls, &opts),
    }
    .errors)
}

/// Runs the command; returns the exit code.
pub fn main(args: &[String]) -> i32 {
    let mut roots = Vec::new();
    let mut dirs = Vec::new();
    let mut threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    let mut stats = false;
    let mut only: Option<Vec<slean_olean::closure::ModName>> = None;
    let mut db_path: Option<PathBuf> = None;
    let mut pack_path: Option<PathBuf> = None;
    let mut cold_proofs = false;
    let mut progress: Option<u64> = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--olean" => {}
            "--progress" => match it.next().and_then(|v| v.parse().ok()) {
                Some(s) => progress = Some(s),
                None => return usage("--progress needs a period in seconds"),
            },
            "-j" | "--threads" => {
                let Some(v) = it.next() else {
                    return usage("-j needs a value");
                };
                match v.parse() {
                    Ok(n) => threads = n,
                    Err(_) => return usage(&format!("bad thread count {v:?}")),
                }
            }
            "--stats" => stats = true,
            "--cold-proofs" => cold_proofs = true,
            s if s.starts_with("--roots=") => {
                roots.extend(s["--roots=".len()..].split(',').map(mod_name));
            }
            s if s.starts_with("--db=") => db_path = Some(PathBuf::from(&s["--db=".len()..])),
            s if s.starts_with("--pack=") => {
                pack_path = Some(PathBuf::from(&s["--pack=".len()..]));
            }
            s if s.starts_with("--modules=") => {
                only = Some(s["--modules=".len()..].split(',').map(mod_name).collect());
            }
            s if s.starts_with('-') => return usage(&format!("unknown option {s}")),
            s => dirs.push(PathBuf::from(s)),
        }
    }
    let threads = threads.clamp(1, 1024);

    let t0 = Instant::now();
    // The declarations, their store, their modules' names and where theorem values left out
    // of the store come from: decoded from the closure's .olean files, or read from a
    // slean-db database (spec 014 FR12).
    let closure;
    let input;
    let db;
    let db_decls;
    let pack_decls;
    let (store, decls, module_of, module_names, duplicates, values): (
        &slean_term::Frozen,
        &[ExportDecl],
        &[u32],
        Vec<String>,
        usize,
        Option<crate::TheoremSource>,
    );
    let (t_open, t_decode);
    if let Some(path) = &pack_path {
        t_open = t0.elapsed();
        let t1 = Instant::now();
        pack_decls = match pack_input(path, threads) {
            Ok(p) => p,
            Err(e) => {
                println!("rejected: {e}");
                return 1;
            }
        };
        t_decode = t1.elapsed();
        store = &pack_decls.store;
        decls = &pack_decls.decls;
        module_of = &pack_decls.module_of;
        module_names = pack_decls.module_names.clone();
        duplicates = pack_decls.duplicates;
        values = None;
    } else if let Some(path) = &db_path {
        let mut d = match slean_db::Db::open(path) {
            Ok(d) => d,
            Err(e) => {
                println!("rejected: {}: {e}", path.display());
                return 1;
            }
        };
        let companion = slean_db::Db::companion_path(path);
        if d.proof_store().is_none()
            && companion.exists()
            && let Err(e) = d.attach_proofs(&companion)
        {
            println!("rejected: {}: {e}", companion.display());
            return 1;
        }
        db = std::sync::Arc::new(d);
        t_open = t0.elapsed();
        let t1 = Instant::now();
        db_decls = match db_input(&db) {
            Ok(d) => d,
            Err(e) => {
                println!("rejected: {e}");
                return 1;
            }
        };
        t_decode = t1.elapsed();
        store = db.terms();
        decls = &db_decls.decls;
        module_of = &db_decls.module_of;
        module_names = (0..db.modules().len() as u32)
            .map(|m| db.module_name(m))
            .collect();
        duplicates = db_decls.duplicates;
        values = Some(db_decls.values.clone());
    } else {
        if roots.is_empty() || dirs.is_empty() {
            return usage(
                "--roots and at least one search directory, or --db, or --pack, are required",
            );
        }
        closure = std::sync::Arc::new(
            match open_closure(&slean_db::native::search_path(dirs), &roots) {
                Ok(c) => c,
                Err(e) => {
                    println!("rejected: {e}");
                    return 1;
                }
            },
        );
        t_open = t0.elapsed();
        let t1 = Instant::now();
        // spec 014 FR26: with `--cold-proofs`, or for a closure too large for the store whole,
        // the theorems' proofs stay in the `.olean` files until a check needs one.
        let bytes: u64 = closure
            .iter()
            .flat_map(|m| m.image.parts())
            .map(|p| p.len() as u64)
            .sum();
        let cold = cold_proofs || bytes >= COLD_PROOFS_BYTES;
        if cold && !cold_proofs {
            eprintln!(
                "note: the closure's .olean files hold {} GiB: its theorems' proofs stay out of the store (as with --cold-proofs)",
                bytes >> 30
            );
        }
        let mut cold_values = None;
        input = if cold {
            match closure_decls_cold(&closure, threads) {
                Ok((d, v)) => {
                    cold_values = Some(v);
                    d
                }
                Err(e) => {
                    println!("rejected: {e}");
                    return 1;
                }
            }
        } else {
            match closure_decls(&closure) {
                Ok(d) => d,
                Err(e) => {
                    println!("rejected: {e}");
                    return 1;
                }
            }
        };
        t_decode = t1.elapsed();
        store = &input.store;
        decls = &input.decls;
        module_of = &input.module_of;
        module_names = closure
            .iter()
            .map(|m| slean_olean::closure::mod_name_string(&m.name))
            .collect();
        duplicates = input.duplicates.len();
        values = cold_values;
    }
    let t2 = Instant::now();
    let env = match crate::build_env(store, decls) {
        Ok(env) => env,
        Err(e) => {
            println!("rejected: declaration #{} {e}", e.decl);
            return 1;
        }
    };
    let t_env = t2.elapsed();
    if stats {
        eprintln!(
            "{} modules opened in {t_open:.2?}; {} declarations ({duplicates} repeated constants skipped), {} expression ids decoded and ordered in {t_decode:.2?}; environment in {t_env:.2?}",
            module_names.len(),
            decls.len(),
            store.expr_capacity(),
        );
    }

    // The records to check: all, or those of the `--modules`.
    let todo: Vec<usize> = match &only {
        None => (0..decls.len()).collect(),
        Some(ms) => {
            let ms: Vec<String> = ms
                .iter()
                .map(slean_olean::closure::mod_name_string)
                .collect();
            let wanted: Vec<u32> = module_names
                .iter()
                .enumerate()
                .filter(|(_, m)| ms.contains(m))
                .map(|(i, _)| i as u32)
                .collect();
            if wanted.len() != ms.len() {
                return usage("a --modules entry is not in the closure");
            }
            (0..decls.len())
                .filter(|&k| wanted.contains(&module_of[k]))
                .collect()
        }
    };
    let todo = &todo;
    let t3 = Instant::now();
    // The evaluation-based checker's own schedule: namespace order, a part of the declarations
    // per worker.
    let opts = crate::CheckOptions {
        threads,
        only: Some(todo.to_vec()),
        slowest: 10,
        progress,
        keep_going: true,
        theorem_values: values.clone(),
        session_budget: Some(OLEAN_SESSION_BUDGET),
    };
    let report = crate::nbe::check_nbe_with_env(store, &env, decls, &opts);
    let mut failures: Vec<(usize, Failure, String)> = report
        .errors
        .into_iter()
        .map(|e| (e.decl, e.error.failure, e.error.msg))
        .collect();
    let mut slowest: Vec<(Duration, usize)> = report
        .slowest
        .into_iter()
        .map(|(secs, k)| (Duration::from_secs_f64(secs), k))
        .collect();
    let t_check = t3.elapsed();
    failures.sort_by_key(|f| f.0);
    let rejected = failures.iter().filter(|f| f.1 == Failure::Reject).count();
    let declined = failures.len() - rejected;
    let limit = slean_base::tune::<usize>("check-show").unwrap_or(50);
    for (k, f, msg) in failures.iter().take(limit) {
        let name = decls
            .get(*k)
            .map_or_else(String::new, |d| decl_name(store, d));
        let module = module_of
            .get(*k)
            .map_or_else(String::new, |&m| module_names[m as usize].clone());
        let what = if *f == Failure::Reject {
            "rejected"
        } else {
            "declined"
        };
        println!("{what}: declaration #{k} {name} (in {module}): {msg}");
    }
    if stats {
        slowest.sort_unstable_by(|a, b| b.cmp(a));
        for (d, k) in slowest.iter().take(10) {
            eprintln!("  {d:.2?} {}", decl_name(store, &decls[*k]));
        }
        eprintln!(
            "checked {} declarations on {threads} threads in {t_check:.2?} (total {:.2?})",
            todo.len(),
            t0.elapsed()
        );
    }
    if rejected > 0 {
        println!(
            "rejected {rejected} of {} declarations ({declined} declined)",
            decls.len()
        );
        1
    } else if declined > 0 {
        println!("declined {declined} of {} declarations", todo.len());
        2
    } else {
        println!("accepted {} declarations", todo.len());
        0
    }
}

/// The kernel input of a slean-db database (spec 014 FR12): the declarations of every module,
/// whose terms are the database's mapped store, and the theorem values it keeps apart.
/// spec 017 DEC-9 (`xtask pack-bench` row 10): a self-contained pack's declarations: its
/// expression rows read in place as the store's expressions (neither copied nor interned:
/// slean-term's `Store::freeze_over_expr_rows`), its other term tables interned in id order, and
/// each module's constants (its last data part's, which declares every one) grouped in an order
/// where each module comes after the modules it imports.
struct PackInput {
    store: slean_term::Frozen,
    decls: Vec<ExportDecl>,
    module_of: Vec<u32>,
    module_names: Vec<String>,
    duplicates: usize,
}

/// A mapped pack file, as the pack's bytes.
struct Mapped(slean_olean::archive::ReadOnlyMap);

impl AsRef<[u8]> for Mapped {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

fn pack_input(path: &std::path::Path, threads: usize) -> Result<PackInput, String> {
    use rayon::prelude::*;
    use slean_pack::format::{Ref, SectionKind};
    use slean_term::Terms as _;
    let e = |x: &dyn std::fmt::Display| format!("{}: {x}", path.display());
    let map = slean_olean::archive::map_readonly(path).ok_or_else(|| e(&"cannot be mapped"))?;
    let bytes: slean_pack::raw::Backing = std::sync::Arc::new(Mapped(map));
    let pack = slean_pack::raw::Pack::open(bytes.clone()).map_err(|x| e(&x))?;
    let tt = slean_pack::terms::TermTables::of(&pack).map_err(|x| e(&x))?;
    let side = slean_term::Store::new();
    tt.thaw_side(&mut side.builder()).map_err(|x| e(&x))?;
    let (rows, n) = pack.section(SectionKind::Expr).map_err(|x| e(&x))?;
    let at = rows.as_ptr() as usize - pack.bytes().as_ptr() as usize;
    let n = u32::try_from(n).map_err(|_| e(&"too many expressions"))?;
    let store = side
        .freeze_over_expr_rows(bytes.clone(), at..at + rows.len(), n, threads)
        .map_err(|x| e(&x))?;

    let parts = slean_pack::adapter::part_infos(&pack).map_err(|x| e(&x))?;
    let modules = pack.modules().map_err(|x| e(&x))?;
    let values = pack.values().map_err(|x| e(&x))?;
    let nm = modules.len() as usize;
    let mut names = Vec::with_capacity(nm);
    let mut row_of: rustc_hash::FxHashMap<u32, u32> = Default::default();
    for row in 0..nm as u32 {
        let name = modules.get(row).map_err(|x| e(&x))?.name;
        row_of.insert(name, row);
        names.push(name);
    }
    // Each module's last data part: its private level, or its only part.
    let mut last: Vec<Option<&slean_pack::adapter::PartInfo>> = vec![None; nm];
    for p in parts.iter().filter(|p| p.level < 3) {
        let slot = last
            .get_mut(p.module as usize)
            .ok_or_else(|| e(&"a part of no module"))?;
        if slot.is_none_or(|q| q.level < p.level) {
            *slot = Some(p);
        }
    }
    let imports = |m: usize| -> Result<Vec<u32>, String> {
        let Some(p) = last[m] else {
            return Ok(Vec::new());
        };
        let arr = values.get(p.imports).map_err(|x| e(&x))?;
        let mut out = Vec::new();
        for f in arr.fields() {
            let Ref::Value(v) = f.map_err(|x| e(&x))? else {
                return Err(e(&"an import that is not an `Import`"));
            };
            let Ref::Name(n) = values.get(v).and_then(|i| i.field(0)).map_err(|x| e(&x))? else {
                return Err(e(&"an import without a module name"));
            };
            match row_of.get(&n) {
                Some(&r) => out.push(r),
                None => {
                    return Err(e(&format!(
                        "not self-contained: {} imports {}, which the pack does not hold",
                        store.name_to_string(slean_term::NameId(names[m])),
                        store.name_to_string(slean_term::NameId(n))
                    )));
                }
            }
        }
        Ok(out)
    };
    // The modules after the modules they import.
    let mut order = Vec::with_capacity(nm);
    let mut state = vec![0u8; nm];
    for root in 0..nm {
        if state[root] != 0 {
            continue;
        }
        state[root] = 1;
        let mut stack = vec![(root, imports(root)?, 0usize)];
        while let Some((m, deps, i)) = stack.last_mut() {
            if let Some(&d) = deps.get(*i) {
                *i += 1;
                match state[d as usize] {
                    0 => {
                        state[d as usize] = 1;
                        let ds = imports(d as usize)?;
                        stack.push((d as usize, ds, 0));
                    }
                    1 => return Err(e(&"an import cycle")),
                    _ => {}
                }
            } else {
                state[*m] = 2;
                order.push(*m);
                stack.pop();
            }
        }
    }
    let consts = pack.consts().map_err(|x| e(&x))?;
    let lists = pack.lists().map_err(|x| e(&x))?;
    let infos: Vec<Vec<slean_term::decl::ConstantInfo>> = order
        .par_iter()
        .map(|&m| {
            let Some(p) = last[m] else {
                return Ok(Vec::new());
            };
            (p.consts.0..p.consts.1)
                .map(|i| {
                    let row = consts.get(i).map_err(|x| e(&x))?;
                    let ci = slean_pack::adapter::const_info(&row, &lists, &values)
                        .map_err(|x| e(&x))?;
                    slean_olean::decls::to_kernel(&ci).map_err(|x| e(&x))
                })
                .collect()
        })
        .collect::<Result<_, String>>()?;
    let slean_olean::decls::OrderedDecls {
        decls,
        module_of,
        duplicates,
    } = slean_olean::decls::order_decls(&store, &infos, &|_, _, _| {}).map_err(|x| e(&x))?;
    let module_names = order
        .iter()
        .map(|&m| store.name_to_string(slean_term::NameId(names[m])))
        .collect();
    Ok(PackInput {
        store,
        decls,
        module_of,
        module_names,
        duplicates: duplicates.len(),
    })
}

struct DbInput {
    decls: Vec<ExportDecl>,
    module_of: Vec<u32>,
    duplicates: usize,
    values: crate::TheoremSource,
}

/// The proofs of a database's theorems, decoded on demand into the overlay of the checker
/// that needs them.
struct DbProofs {
    db: std::sync::Arc<slean_db::Db>,
    /// The record of each theorem, by name (the first record of a name, as the declarations).
    record: rustc_hash::FxHashMap<slean_term::NameId, u32>,
    /// Proofs loaded so far: every 4096 the stored proof pages are dropped, so that memory
    /// holds only the proofs in flight.
    loaded: AtomicUsize,
}

impl crate::TheoremValues for DbProofs {
    fn value(
        &self,
        name: slean_term::NameId,
        local: &mut slean_term::Local<'_>,
    ) -> Result<slean_term::ExprId, String> {
        let &c = self
            .record
            .get(&name)
            .ok_or_else(|| "no theorem record of that name".to_string())?;
        let e = self.db.load_proof(c, local).map_err(|e| e.to_string())?;
        if self.loaded.fetch_add(1, Ordering::Relaxed) % 4096 == 4095
            && let Some(s) = self.db.proof_store()
        {
            s.release_pages();
        }
        Ok(e)
    }
}

/// Reads the declarations of database `db` in the kernel's order. A theorem's proof is
/// decoded once here, into a scratch overlay, for the constants it refers to (records are
/// ordered by references), and again when it is checked.
fn db_input(db: &std::sync::Arc<slean_db::Db>) -> Result<DbInput, String> {
    let terms = db.terms();
    let mut infos: Vec<Vec<slean_term::decl::ConstantInfo>> = Vec::new();
    let mut records: Vec<Vec<u32>> = Vec::new();
    for m in db.modules() {
        let range = m.consts_off..m.consts_off + m.consts_len;
        let mut ks = Vec::with_capacity(range.len());
        for c in range.clone() {
            let ci = db.constant(c).map_err(|e| e.to_string())?;
            ks.push(slean_olean::decls::to_kernel(&ci).map_err(|e| e.to_string())?);
        }
        infos.push(ks);
        records.push(range.collect());
    }
    let refs = |m: u32, i: usize, out: &mut rustc_hash::FxHashSet<slean_term::NameId>| {
        if !matches!(infos[m as usize][i], slean_term::decl::ConstantInfo::Thm(_)) {
            return;
        }
        let mut local = terms.local();
        if let Ok(e) = db.load_proof(records[m as usize][i], &mut local) {
            let mut visited = rustc_hash::FxHashSet::default();
            slean_olean::decls::collect_consts(&local, e, &mut visited, out);
        }
    };
    let o = slean_olean::decls::order_decls(terms, &infos, &refs).map_err(|e| e.to_string())?;
    let mut record = rustc_hash::FxHashMap::default();
    for (m, ks) in infos.iter().enumerate() {
        for (i, k) in ks.iter().enumerate() {
            if matches!(k, slean_term::decl::ConstantInfo::Thm(_)) {
                record.entry(k.name()).or_insert(records[m][i]);
            }
        }
    }
    Ok(DbInput {
        decls: o.decls,
        module_of: o.module_of,
        duplicates: o.duplicates.len(),
        values: crate::TheoremSource(std::sync::Arc::new(DbProofs {
            db: db.clone(),
            record,
            loaded: AtomicUsize::new(0),
        })),
    })
}
