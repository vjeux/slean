//! `slean-kcheck --olean (--roots=A,B <search dir>... | --pack=PATH) [--modules=X,Y] [-j THREADS] [--progress SECS] [--stats]`:
//! re-verify every declaration of the .olean files of an import closure with slean's kernel
//! (with `--modules`, only the declarations of those modules; the others are trusted). With
//! `--pack`, the declarations are a self-contained pack's (spec 017 DEC-9): its expression rows
//! read in place as the store's expressions, neither copied nor interned.
//!
//! The constants are decoded from the .olean files (slean-olean), but for the theorems' proofs, each
//! of which is decoded when a check needs it (spec 014 FR26); they are grouped into declaration
//! records in an order where each refers only to earlier ones, and checked in parallel. Unlike
//! an export's check, every declaration is checked even after a failure, and all failures are
//! reported. Exit codes as for exports: 0 accepted, 1 rejected, 2 declined.

use crate::Failure;
use slean_base::names::{self, Name};
use slean_olean::closure::ClosureModule;
use slean_olean::closure::open_closure;
use slean_olean::decls::{
    ClosureInfos, DeclsOfModules, OrderedDecls, closure_infos_lazy, order_decls,
};
use slean_pack::held::{Now, SearchPath};
use slean_term::Terms;
use slean_term::decl::ExportDecl;
use std::path::PathBuf;
use std::time::{Duration, Instant};

/// The values the fast kernel's workers keep together when they check an `.olean` closure's
/// declarations (spec 014 FR17): many small declarations, checked as fast with sessions of
/// 2^12 to 2^14 values as with 2^16, in far less memory.
const OLEAN_SESSION_BUDGET: usize = 1 << 20;

/// The proofs of a closure's theorems, decoded from their modules' images into the overlay of the
/// checker that needs them (spec 014 FR12, FR26).
struct ClosureProofs {
    closure: std::sync::Arc<Vec<ClosureModule>>,
    /// Each such theorem's module and proof object, by name.
    at: slean_base::hash::table::FxHashMap<slean_term::NameId, (u32, slean_olean::Ptr)>,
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

/// The kernel input of `closure`, its theorems' proofs left out of the store
/// ([`closure_infos_lazy`]: but the copies of a theorem several modules declare), and where
/// they come from when a check needs one.
fn closure_decls(
    closure: &std::sync::Arc<Vec<ClosureModule>>,
) -> Result<(slean_term::Frozen, OrderedDecls, crate::TheoremSource), String> {
    let ClosureInfos {
        store,
        infos,
        proofs,
        proof_refs,
    } = closure_infos_lazy(closure).map_err(|e| e.to_string())?;
    let named = |m: u32, i: usize, out: &mut slean_base::hash::table::FxHashSet<_>| {
        if let Some(rs) = proof_refs[m as usize].get(&(i as u32)) {
            out.extend(rs.iter().copied());
        }
    };
    let ordered = order_decls(&store, &infos, &named, &|_| true).map_err(|e| e.to_string())?;
    let mut at = slean_base::hash::table::FxHashMap::default();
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
    Ok((store, ordered, values))
}

fn usage(msg: &str) -> i32 {
    eprintln!(
        "usage: slean-kcheck --olean (--roots=A,B <search dir>... | --pack=PATH) [--modules=X,Y] [-j THREADS] [--progress SECS] [--stats]"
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
/// every one (`keep_going`) but of what rests on another one or on one that's `not_accepted`, checked on `threads` threads, those of `no_texts` without
/// a look into a text ([`crate::CheckOptions::no_texts`]): `leanchecker`'s checks on the fast
/// kernel (spec 014 FR16). The environment holds the theorems named in `opaque` without their
/// values, so a check that would unfold one declines (spec 014 FR12); the records checked keep
/// theirs. A theorem value left out of the store (`ExprId::NONE`) comes from `values`. `Err` when
/// the environment cannot be built (two records declare one name).
pub fn check_records(
    store: &slean_term::Frozen,
    decls: &[ExportDecl],
    only: Vec<usize>,
    threads: usize,
    opaque: &slean_base::hash::table::FxHashSet<slean_term::NameId>,
    values: Option<crate::TheoremSource>,
    not_accepted: Vec<usize>,
) -> Result<Vec<crate::CheckError>, crate::CheckError> {
    check_records_loading::<crate::NoLoader, fn() -> crate::NoLoader>(
        store,
        decls,
        only,
        threads,
        opaque,
        values,
        [not_accepted, Vec::new()],
        None,
    )
}

/// [`check_records`], the constants `decls` lack loaded by each worker's loader (`make()`) the
/// first time a check names one (spec 014 FR16: a few modules of a large closure,
/// `crate::nbe::check_nbe_with_loader`).
#[allow(clippy::too_many_arguments)] // `leanchecker`'s one way in, each of another type
pub fn check_records_loading<L: crate::EnvLoader, F: Fn() -> L + Sync>(
    store: &slean_term::Frozen,
    decls: &[ExportDecl],
    only: Vec<usize>,
    threads: usize,
    opaque: &slean_base::hash::table::FxHashSet<slean_term::NameId>,
    values: Option<crate::TheoremSource>,
    [not_accepted, no_texts]: [Vec<usize>; 2],
    make: Option<&F>,
) -> Result<Vec<crate::CheckError>, crate::CheckError> {
    // The environment reads its constants from the declarations it is built from: those with
    // the opaque theorems' values blanked, when there are some.
    let blanked: Vec<ExportDecl>;
    let env = if opaque.is_empty() {
        crate::build_env(store, decls)?
    } else {
        blanked = decls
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
        threads: threads.max(1),
        only: Some(only),
        slowest: 0,
        progress: None,
        keep_going: true,
        not_accepted,
        no_texts,
        theorem_values: values,
        session_budget: Some(OLEAN_SESSION_BUDGET),
        ..crate::CheckOptions::default()
    };
    Ok(match make {
        Some(make) => crate::nbe::check_nbe_with_loader(store, &env, decls, &opts, make),
        None => crate::nbe::check_nbe_with_env(store, &env, decls, &opts),
    }
    .errors)
}

/// The modules that `list` names, with commas between them.
fn modules(list: &str) -> Result<Vec<Name>, String> {
    let read = |text: &str| {
        let parts = names::read(text).ok_or_else(|| format!("no module's name: {text:?}"))?;
        Ok(parts.into_iter().collect())
    };
    list.split(',').map(read).collect()
}

/// Runs the command; returns the exit code.
pub fn main(args: &[String]) -> i32 {
    let mut roots = Vec::new();
    let mut dirs = Vec::new();
    let mut threads = slean_base::concurrency::budget();
    let mut stats = false;
    let mut only: Option<Vec<Name>> = None;
    let mut pack_path: Option<PathBuf> = None;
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
                    Ok(n) => {
                        // spec 010 FR58: the process's thread budget, its decoding's too.
                        slean_base::concurrency::set_budget(n);
                        threads = n;
                    }
                    Err(_) => return usage(&format!("bad thread count {v:?}")),
                }
            }
            "--stats" => stats = true,
            s if s.starts_with("--roots=") => match modules(&s["--roots=".len()..]) {
                Ok(named) => roots.extend(named),
                Err(e) => return usage(&e),
            },
            s if s.starts_with("--pack=") => {
                pack_path = Some(PathBuf::from(&s["--pack=".len()..]));
            }
            s if s.starts_with("--modules=") => match modules(&s["--modules=".len()..]) {
                Ok(named) => only = Some(named),
                Err(e) => return usage(&e),
            },
            s if s.starts_with('-') => return usage(&format!("unknown option {s}")),
            s => dirs.push(PathBuf::from(s)),
        }
    }
    let threads = threads.max(1);

    let t0 = Instant::now();
    // The declarations, their store, their modules' names and where theorem values left out
    // of the store come from (spec 014 FR26): decoded from the closure's .olean files, or read
    // from a pack's rows (spec 017 FR55).
    let closure;
    let input;
    let pack_decls;
    let (store, decls, module_names, duplicates, values): (
        &slean_term::Frozen,
        &DeclsOfModules,
        Vec<Name>,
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
        module_names = pack_decls.module_names.clone();
        duplicates = pack_decls.duplicates;
        values = None;
    } else {
        if roots.is_empty() || dirs.is_empty() {
            return usage("--roots and at least one search directory, or --pack, are required");
        }
        let path = SearchPath::new(&Now, dirs);
        closure = std::sync::Arc::new(
            match open_closure(&|m| path.module(m).ok()??.files(), &roots) {
                Ok(c) => c,
                Err(e) => {
                    println!("rejected: {e}");
                    return 1;
                }
            },
        );
        t_open = t0.elapsed();
        let t1 = Instant::now();
        input = match closure_decls(&closure) {
            Ok(d) => d,
            Err(e) => {
                println!("rejected: {e}");
                return 1;
            }
        };
        t_decode = t1.elapsed();
        store = &input.0;
        decls = &input.1.decls;
        module_names = closure.iter().map(|m| m.name.clone()).collect();
        duplicates = input.1.duplicates.len();
        values = Some(input.2);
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
            let wanted: Vec<u32> = module_names
                .iter()
                .enumerate()
                .filter(|(_, m)| ms.contains(m))
                .map(|(i, _)| i as u32)
                .collect();
            if wanted.len() != ms.len() {
                return usage("a --modules entry is not in the closure");
            }
            let is_wanted = |(k, (_, m))| wanted.contains(&m).then_some(k);
            (decls.with_modules().enumerate())
                .filter_map(is_wanted)
                .collect()
        }
    };
    let todo = &todo;
    let t3 = Instant::now();
    let opts = crate::CheckOptions {
        threads,
        only: Some(todo.to_vec()),
        slowest: 10,
        progress,
        keep_going: true,
        theorem_values: values.clone(),
        session_budget: Some(OLEAN_SESSION_BUDGET),
        ..crate::CheckOptions::default()
    };
    let report = crate::nbe::check_nbe_with_env(store, &env, decls, &opts);
    let mut failures: Vec<(usize, Failure, String)> = report
        .errors
        .into_iter()
        .map(|e| (e.decl, e.error.failure(), e.error.to_string()))
        .collect();
    let mut slowest: Vec<(Duration, usize)> = report
        .slowest
        .into_iter()
        .map(|(secs, k)| (Duration::from_secs_f64(secs), k))
        .collect();
    let t_check = t3.elapsed();
    // order: a declaration has one error
    failures.sort_by_key(|f| f.0);
    let declined = failures.iter().filter(|f| f.1 == Failure::Decline).count();
    let rejected = failures.len() - declined;
    let limit = slean_base::tune::<usize>("check-show").unwrap_or(50);
    for (k, f, msg) in failures.iter().take(limit) {
        let name = decls
            .get(*k)
            .map_or_else(String::new, |d| decl_name(store, d));
        let module = (*k < decls.len())
            .then(|| decls.at(*k).1)
            .and_then(|m| module_names.get(m as usize))
            .map_or_else(String::new, |m| m.to_string());
        let what = if *f == Failure::Decline {
            "declined"
        } else {
            "rejected"
        };
        println!("{what}: declaration #{k} {name} (in {module}): {msg}");
    }
    if stats {
        // order: the pairs themselves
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

/// spec 017 FR55: a self-contained pack's declarations: its
/// expression rows read in place as the store's expressions (neither copied nor interned:
/// slean-term's `Store::freeze_over_expr_rows`), its other term tables interned in id order, and
/// each module's constants (its last data part's, which declares every one) grouped in an order
/// where each module comes after the modules it imports.
struct PackInput {
    store: slean_term::Frozen,
    decls: DeclsOfModules,
    module_names: Vec<Name>,
    duplicates: usize,
}

fn pack_input(path: &std::path::Path, threads: usize) -> Result<PackInput, String> {
    use slean_pack::format::{Ref, SectionKind};
    use slean_term::Terms as _;
    let e = |x: &dyn std::fmt::Display| format!("{}: {x}", path.display());
    let pack = slean_pack::install::open(path).map_err(|e| e.to_string())?;
    let tt = slean_pack::terms::TermTables::of(&pack).map_err(|x| e(&x))?;
    let side = slean_term::Store::new();
    tt.thaw_side(&mut side.builder()).map_err(|x| e(&x))?;
    let (rows, n) = pack.section(SectionKind::Expr).map_err(|x| e(&x))?;
    let at = rows.as_ptr() as usize - pack.bytes().as_ptr() as usize;
    let n = u32::try_from(n).map_err(|_| e(&"too many expressions"))?;
    let store = side
        .freeze_over_expr_rows(pack.backing(), at..at + rows.len(), n, threads)
        .map_err(|x| e(&x))?;

    let parts = slean_pack::adapter::part_infos(&pack).map_err(|x| e(&x))?;
    let modules = pack.modules().map_err(|x| e(&x))?;
    let values = pack.values().map_err(|x| e(&x))?;
    let nm = modules.len() as usize;
    let mut names = Vec::with_capacity(nm);
    let mut row_of: slean_base::hash::table::FxHashMap<u32, u32> = Default::default();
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
    let infos: Vec<Vec<slean_term::decl::ConstantInfo>> =
        slean_base::concurrency::par_map(order.len(), |j| {
            let m = order[j];
            let Some(p) = last[m] else {
                return Ok(Vec::new());
            };
            (p.consts.0..p.consts.1)
                .map(|i| {
                    let row = consts.get(i).map_err(|x| e(&x))?;
                    let ci = slean_pack::adapter::const_info(&row, &lists, &values)
                        .map_err(|x| e(&x))?;
                    slean_olean::decls::to_kernel(ci).map_err(|x| e(&x))
                })
                .collect()
        })
        .into_iter()
        .collect::<Result<_, String>>()?;
    let OrderedDecls { decls, duplicates } =
        order_decls(&store, &infos, &|_, _, _| {}, &|_| true).map_err(|x| e(&x))?;
    let module_names = order
        .iter()
        .map(|&m| store.kept_name(slean_term::NameId(names[m])))
        .collect();
    Ok(PackInput {
        store,
        decls,
        module_names,
        duplicates: duplicates.len(),
    })
}
