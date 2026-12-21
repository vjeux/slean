//! spec 014 FR16: `leanchecker`'s checks on the evaluation-based kernel.
//!
//! The reference (lean4 `src/LeanChecker.lean`, v4.36.0) imports, for every target module, the
//! environment of its imports and replays the module's own constants into it through Lean's
//! kernel (`replayFromImports`, `Lean.Kernel.Environment.replay`, lean4 `src/Lean/Replay.lean`),
//! or with `--fresh` replays every constant of the one target's closure into an empty
//! environment (`replayFromFresh`). Here the closure of the targets is opened once
//! (slean-olean), with `--fresh` decoded whole and without it only the targets' modules
//! ([`closure_infos_targets`]: the other constants are decoded when a check first names one,
//! [`ClosureLoader`]), and the declarations the reference would check are checked in parallel by
//! slean's evaluation-based kernel (slean-kcheck).
//!
//! The answer is used only when it must be the reference's: the fast kernel accepts every
//! declaration the reference would check, and nothing the reference reads or resolves
//! differently from this path is in play ([`check`] lists what it compares). Otherwise the
//! caller replays as the reference does, so a failure, its message included, is always the
//! reference's own.

use super::pack::Package;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_olean::closure::{ClosureModule, ModName, imports_of, mod_name_string};
use slean_olean::decls::{
    ClosureInfos, OrderedDecls, closure_infos_lazy_in, lazy_exprs_estimate, order_decls,
};
use slean_olean::image::{Image, Part, add_extension};
use slean_olean::module::ModuleData;
use slean_term::decl::{ConstantInfo, ExportDecl};
use slean_term::{ExprId, ExprView, Frozen, NameId, Terms};
use std::path::PathBuf;
use std::sync::Arc;
use std::time::{Duration, Instant};

/// `SLEAN_LOG=leanchecker`: what the fast path did (spec 007 FR4).
pub fn stats() -> bool {
    slean_base::log("leanchecker").is_some()
}

/// What an accepted fast check covered.
#[derive(Debug)]
pub struct Checked {
    /// Modules of the closure.
    pub modules: usize,
    /// Declaration records the fast kernel checked.
    pub records: usize,
    /// Theorems several modules declare: with one proof, and with different proofs.
    pub copies: (usize, usize),
    /// Opening, reading and decoding the closure, and the comparisons of [`check`].
    pub prepare: Duration,
    /// The fast kernel's checks.
    pub check: Duration,
    /// The constants of the closure decoded before the checks, of all its constants: every one
    /// with `--fresh`; without, the targets' and the copies of the theorems several modules
    /// declare, the others when a check names one.
    pub decoded: (usize, usize),
}

/// The threads that read and decode the closure (spec 014 FR17): `leanchecker --fresh
/// Mathlib.Logic.Relation` takes as long with 40 as with 174, and 480 MiB less memory.
const DECODE_THREADS: usize = 32;

/// Checks `targets` on the fast kernel: each target's own declarations in the environment of
/// its imports, or with `fresh` every declaration of the one target's closure. `Ok` means the
/// reference's replay accepts too; `Err` says why that is not known (the caller replays).
///
/// Besides the fast kernel's verdicts, it compares what the reference reads and resolves:
/// - every module is the file Lean's search path finds (`findOLean`: the first directory
///   holding the module's package), its parts have the header slean's reader accepts, and its
///   IR parts (`.ir.sig`, then `.ir`, which `importModulesCore` reads at the private level) open;
/// - a constant that several modules declare is a theorem with one name, type, universe
///   parameters and block in each, as `finalizeImport` requires ([`Owners`]). Which copy an
///   environment holds then decides only the value a check could unfold: when the proofs
///   differ, the fast kernel's environment holds the theorem without one, so such a check
///   declines; and every copy the reference checks is checked, a copy with another proof in a
///   check of its own ([`extra_copies`]);
/// - without `fresh`: a target's parts are those `replayFromImports` reads and its first part
///   names the same imports; no target with imports declares a quotient constant; every declaration
///   the checks read (a target's, or one a check loads: [`ClosureLoader`]) refers only to
///   constants its module's environment holds (of its own module and
///   its imports), and one with a literal only in a module that imports `Init.Prelude`;
/// - with `fresh`: the closure holds `Init.Prelude`.
///
/// A theorem's proof is decoded only when a check needs it (its own check, or one that unfolds
/// it), and then, without `fresh`, compared as the records' terms are ([`OleanProofs`]); the
/// copies of a theorem several modules declare keep their proofs, for their comparison.
pub fn check(
    search: &[PathBuf],
    targets: &[ModName],
    fresh: bool,
    threads: usize,
) -> Result<Checked, String> {
    let t0 = Instant::now();
    // spec 017 FR46: modules held in `.slean` files and stores found as `lean` finds them; spec 017
    // FR53: those a package pack holds, from its rows ([`Package`]).
    let Mixed {
        mods,
        closure,
        packages: mut packs,
    } = open_mixed(search, targets)?;
    let closure = Arc::new(closure);
    let index: FxHashMap<&ModName, u32> = mods
        .iter()
        .enumerate()
        .map(|(i, m)| (&m.name, i as u32))
        .collect();
    let mut is_target = vec![false; mods.len()];
    for t in targets {
        let &i = index
            .get(t)
            .ok_or_else(|| format!("{} is not in its closure", mod_name_string(t)))?;
        is_target[i as usize] = true;
    }
    // Each package's search directory, as `findOLean` picks it.
    let mut packages: FxHashMap<&str, Option<&PathBuf>> = FxHashMap::default();
    for m in mods.iter() {
        if let Some(pkg) = m.name.first() {
            packages
                .entry(pkg)
                .or_insert_with(|| package_dir(search, pkg));
        }
    }
    // The closure is read and decoded on at most `DECODE_THREADS` threads: on more, each
    // decoding a module at once, the run is no faster and holds more (spec 014 FR17).
    let decode_pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads.clamp(1, DECODE_THREADS))
        .build()
        .map_err(|e| format!("starting the decoding threads: {e}"))?;
    decode_pool.install(|| {
        mods.par_iter().enumerate().try_for_each(|(i, m)| {
            let dir = m.name.first().and_then(|p| packages[p.as_str()]);
            match m.held {
                Held::Olean(k) => read_as_lean_does(dir, &closure[k], !fresh && is_target[i]),
                Held::Pack(p, row) => {
                    let pkg = &packs[p];
                    if !dir.is_some_and(|d| held_where_lean_reads(d, &m.name, pkg)) {
                        return Err(format!(
                            "Lean's search path does not find {} in {}",
                            mod_name_string(&m.name),
                            pkg.path.display()
                        ));
                    }
                    // A target of `replayFromImports` names the same imports in its first part as
                    // in its last, as for its `.olean` files (`read_as_lean_does`).
                    if !fresh && is_target[i] && pkg.first_imports(row)? != pkg.imports(row)? {
                        return Err(format!(
                            "{}'s parts name different imports",
                            mod_name_string(&m.name)
                        ));
                    }
                    pkg.check_headers(row)
                }
            }
        })
    })?;
    let imports: Vec<Vec<u32>> = mods
        .iter()
        .map(|m| -> Result<Vec<u32>, String> {
            m.imports
                .iter()
                .map(|n| {
                    index
                        .get(n)
                        .copied()
                        .ok_or_else(|| format!("{} is not in the closure", mod_name_string(n)))
                })
                .collect()
        })
        .collect::<Result<_, _>>()?;
    let reach = Reach::new(&imports)?;
    let prelude = mods
        .iter()
        .position(|m| m.name == ["Init", "Prelude"])
        .map(|p| p as u32);
    // The closure's module of each image, and the image of each module (`u32::MAX`: none, its
    // package pack holds it).
    let olean_at: Vec<u32> = mods
        .iter()
        .enumerate()
        .filter(|(_, m)| matches!(m.held, Held::Olean(_)))
        .map(|(i, _)| i as u32)
        .collect();
    let olean_of: Arc<Vec<u32>> = Arc::new(
        mods.iter()
            .map(|m| match m.held {
                Held::Olean(k) => k as u32,
                Held::Pack(..) => u32::MAX,
            })
            .collect(),
    );
    let olean_target: Vec<bool> = olean_at.iter().map(|&m| is_target[m as usize]).collect();

    // Without `fresh`, the proofs of the imports' theorems are decoded only if a check unfolds one
    // ([`OleanProofs`]), and of the other modules only what the targets' checks name
    // ([`ClosureLoader`]). A pack's modules are decoded whole, before the images: the first pack's
    // names and levels take the store's first ids, as its rows name them, and the other packs' get
    // the ids the store gives them ([`Package::thaw_mapped`]).
    let (
        ClosureInfos {
            store,
            infos,
            proofs,
            proof_refs,
        },
        index,
    ) = decode_pool.install(|| -> Result<_, String> {
        let store = slean_term::Store::new();
        let estimate = lazy_exprs_estimate(&closure);
        // The infos of the modules packs hold, in the closure's order.
        let mut pack_infos: Vec<Vec<ConstantInfo>> = Vec::new();
        let mut declared: FxHashSet<NameId> = FxHashSet::default();
        if packs.is_empty() {
            store.reserve_exprs(estimate);
        } else {
            // Each pack's rows, in the closure's order.
            let mut rows_of: Vec<Vec<u32>> = vec![Vec::new(); packs.len()];
            for m in mods.iter() {
                if let Held::Pack(p, row) = m.held {
                    rows_of[p].push(row);
                }
            }
            packs[0].thaw_side(&mut store.builder())?;
            // spec 014 FR16: the other packs, and then every pack's modules, on the decode pool's
            // process's budget lends. A workspace of modules' own `.slean` files has a pack for
            // each module, each of one row, which a pack's own decoding cannot share out: the
            // 23,617 of OpenAI's BSD workspace were mapped and decoded one after another, on one
            // core, for minutes (its `.olean` files: 41.6 s on 174 threads).
            use rayon::prelude::{IntoParallelIterator as _, ParallelIterator as _};
            let maps: Vec<_> = (1..packs.len())
                .into_par_iter()
                .map_init(|| store.builder(), |b, i| packs[i].thaw_mapped(b))
                .collect();
            for (pkg, map) in packs[1..].iter_mut().zip(maps) {
                pkg.set_map(map?);
            }
            let exprs = packs
                .iter()
                .fold(estimate, |n, pkg| n.saturating_add(pkg.exprs()));
            store.reserve_exprs(exprs);
            let mut decoded: Vec<std::vec::IntoIter<Vec<ConstantInfo>>> = (0..packs.len())
                .into_par_iter()
                .map(|p| packs[p].decode(&store, &rows_of[p]).map(Vec::into_iter))
                .collect::<Result<_, String>>()?;
            for m in mods.iter() {
                if let Held::Pack(p, _) = m.held {
                    pack_infos.push(decoded[p].next().ok_or("a pack module's infos")?);
                }
            }
            declared.extend(pack_infos.iter().flatten().map(ConstantInfo::name));
        }
        let (images, index) = if fresh {
            (
                closure_infos_lazy_in(store, &closure, &declared)
                    .map_err(|e| format!("decoding the closure: {e}"))?,
                None,
            )
        } else {
            let (infos, index) = closure_infos_targets(store, &closure, &olean_target, &declared)
                .map_err(|e| format!("decoding the closure: {e}"))?;
            (infos, Some(index))
        };
        Ok(merge(&mods, images, pack_infos, index))
    })?;
    drop(decode_pool);
    let name = |n: NameId| store.name_to_string(n);
    let module = |m: u32| mod_name_string(&mods[m as usize].name);
    let unseen = |decls: &[ExportDecl], module_of: &[u32], k: usize, n: NameId, from: u32| {
        let what = if n == NameId::ANONYMOUS {
            "a literal (whose type is Init.Prelude's)".to_string()
        } else {
            name(n)
        };
        format!(
            "{} (in {}) refers to {what}, which the environment of {} does not hold",
            record_name(&store, &decls[k]),
            module(module_of[k]),
            module(from)
        )
    };
    // A package pack's modules are decoded whole: their constants are all counted as decoded.
    let decoded = (
        infos.iter().map(Vec::len).sum::<usize>(),
        match &index {
            Some(index) => mods
                .iter()
                .enumerate()
                .map(|(m, module)| match module.held {
                    Held::Olean(_) => index.names[m].len(),
                    Held::Pack(..) => infos[m].len(),
                })
                .sum(),
            None => infos.iter().map(Vec::len).sum(),
        },
    );
    let mut owners = Owners::of(&store, &infos, |n, m, first| {
        format!(
            "{} declares {} again, not as the same theorem as {}",
            module(m),
            name(n),
            module(first)
        )
    })?;
    // The constants not decoded (the loader's): each name's module, for [`Owners::visible`].
    if let Some(index) = &index {
        for (&n, &(m, _)) in &index.first {
            owners.first.entry(n).or_insert((m, u32::MAX));
        }
    }
    if !fresh {
        for (t, _) in is_target.iter().enumerate().filter(|(_, t)| **t) {
            let t = t as u32;
            // `finalizeImport` takes the quotient package as declared when there are imports
            // (`quotInit`), so `Replay`'s `quotDecl` declares nothing in a module that has some.
            if !imports[t as usize].is_empty()
                && infos[t as usize]
                    .iter()
                    .any(|c| matches!(c, ConstantInfo::Quot(_)))
            {
                return Err(format!(
                    "{} declares the quotient constants and has imports",
                    module(t)
                ));
            }
        }
    } else if prelude.is_none() {
        return Err("the closure does not hold Init.Prelude".into());
    }
    // The theorems held without their proofs, and the copies the reference checks that the
    // first check does not.
    let opaque: FxHashSet<NameId> = owners
        .copies
        .iter()
        .filter(|(_, c)| !c.same_proof)
        .map(|(&n, _)| n)
        .collect();
    let (extra, first_too) = extra_copies(&owners, &reach, &is_target, fresh);
    let opaque = Arc::new(opaque);
    let owners = Arc::new(owners);
    let reach = Arc::new(reach);
    let values = Some({
        let mut at: FxHashMap<NameId, (u32, slean_olean::Ptr)> = FxHashMap::default();
        match &index {
            // Every theorem of the closure the targets' checks may unfold, the copy the
            // environment holds: the loader leaves the imports' proofs out.
            Some(index) => {
                for (m, cs) in index.names.iter().enumerate() {
                    for (i, &(n, _, _, proof)) in cs.iter().enumerate() {
                        if let Some(p) = proof
                            && index.first.get(&n) == Some(&(m as u32, i as u32))
                        {
                            at.insert(n, (m as u32, p));
                        }
                    }
                }
            }
            None => {
                for (m, ps) in proofs.iter().enumerate() {
                    for &(i, p) in ps {
                        let n = infos[m][i as usize].name();
                        if owners.first.get(&n) == Some(&(m as u32, i)) {
                            at.insert(n, (m as u32, p));
                        }
                    }
                }
            }
        }
        slean_kernel::TheoremSource(Arc::new(OleanProofs {
            closure: closure.clone(),
            olean_of: olean_of.clone(),
            at,
            opaque: opaque.clone(),
            owners: owners.clone(),
            reach: reach.clone(),
            prelude,
            fresh,
        }))
    });

    let OrderedDecls {
        decls, module_of, ..
    } = order_decls(&store, &infos, &|m, i, out| {
        if let Some(rs) = proof_refs[m as usize].get(&(i as u32)) {
            out.extend(rs.iter().copied());
        }
    })
    .map_err(|e| format!("ordering the declarations: {e}"))?;
    if !fresh {
        visibility(&store, &decls, &module_of, &owners, &reach, prelude, None)
            .map_err(|(k, n, from)| unseen(&decls, &module_of, k, n, from))?;
    }
    let only: Vec<usize> = (0..decls.len())
        .filter(|&k| {
            fresh
                || is_target[module_of[k] as usize]
                || matches!(&decls[k], ExportDecl::Constant(c) if first_too.contains(&c.name()))
        })
        .collect();
    let mut records = only.len();
    let prepare = t0.elapsed();
    let t1 = Instant::now();
    let rejected = |module_of: &[u32], e: &slean_kernel::CheckError| {
        format!(
            "the fast kernel does not accept {} (in {}): {}",
            e.name,
            module(module_of.get(e.decl).copied().unwrap_or(0)),
            e.error.msg
        )
        .replace('\n', " ")
    };
    // The fast kernel's verdicts on records `only` of `decls`: without `fresh`, the constants the
    // records do not declare come from the closure's images when a check names one.
    let check = |decls: &[ExportDecl], only: Vec<usize>| match &index {
        None => slean_kernel::kcheck::olean_check::check_records(
            &store,
            decls,
            only,
            threads,
            &opaque,
            values.clone(),
        ),
        Some(index) => {
            let held: Arc<FxHashSet<NameId>> =
                Arc::new(decls.iter().flat_map(record_names).collect());
            let make = || ClosureLoader {
                closure: closure.clone(),
                olean_of: olean_of.clone(),
                index: index.clone(),
                held: held.clone(),
                owners: owners.clone(),
                reach: reach.clone(),
                prelude,
            };
            slean_kernel::kcheck::olean_check::check_records_loading(
                &store,
                decls,
                only,
                threads,
                &opaque,
                values.clone(),
                Some(&make),
            )
        }
    };
    let errors = check(&decls, only).map_err(|e| format!("the environment: {e}"))?;
    if let Some(e) = errors.first() {
        return Err(rejected(&module_of, e));
    }
    drop(decls);
    // Each later pass checks one more copy of some theorems: the copies before it are left out,
    // so that it is the record of its name.
    for pass in &extra {
        let drop_before: FxHashMap<NameId, usize> = pass.iter().copied().collect();
        let dropped: FxHashSet<(u32, u32)> = drop_before
            .iter()
            .flat_map(|(n, &j)| owners.copies[n].at[..j].iter().copied())
            .collect();
        // Each module's constants but the dropped copies, with their indices in `infos`.
        let kept: Vec<Vec<u32>> = infos
            .iter()
            .enumerate()
            .map(|(m, cs)| {
                (0..cs.len() as u32)
                    .filter(|&i| !dropped.contains(&(m as u32, i)))
                    .collect()
            })
            .collect();
        let left: Vec<Vec<ConstantInfo>> = kept
            .iter()
            .enumerate()
            .map(|(m, is)| is.iter().map(|&i| infos[m][i as usize].clone()).collect())
            .collect();
        let OrderedDecls {
            decls, module_of, ..
        } = order_decls(&store, &left, &|m, k, out| {
            let i = kept[m as usize][k];
            if let Some(rs) = proof_refs[m as usize].get(&i) {
                out.extend(rs.iter().copied());
            }
        })
        .map_err(|e| format!("ordering the declarations: {e}"))?;
        let only: Vec<usize> = (0..decls.len())
            .filter(|&k| {
                matches!(&decls[k], ExportDecl::Constant(c) if drop_before.contains_key(&c.name()))
            })
            .collect();
        if !fresh {
            visibility(
                &store,
                &decls,
                &module_of,
                &owners,
                &reach,
                prelude,
                Some(&only),
            )
            .map_err(|(k, n, from)| unseen(&decls, &module_of, k, n, from))?;
        }
        records += only.len();
        let errors = check(&decls, only).map_err(|e| format!("the environment: {e}"))?;
        if let Some(e) = errors.first() {
            return Err(rejected(&module_of, e));
        }
    }
    let same = owners.copies.values().filter(|c| c.same_proof).count();
    Ok(Checked {
        modules: mods.len(),
        records,
        copies: (same, owners.copies.len() - same),
        prepare,
        check: t1.elapsed(),
        decoded,
    })
}

/// Where a module of the closure is held: as `.olean` files (its image, by index in
/// [`Mixed::closure`]) or in a pack (its index in [`Mixed::packages`], its row there).
#[derive(Clone, Copy)]
enum Held {
    Olean(usize),
    Pack(usize, u32),
}

/// A module of the closure.
struct Module {
    name: ModName,
    held: Held,
    /// The modules it imports, in order.
    imports: Vec<ModName>,
}

/// The closure of the targets, each module after the modules it imports
/// (`importModulesCore`'s order).
struct Mixed {
    mods: Vec<Module>,
    /// The images of the modules held as `.olean` files, in the same order.
    closure: Vec<ClosureModule>,
    /// The packs that hold the others: package packs (a release's `core.slean`, a CDN install's,
    /// a package's own compacted one) and modules' own `.slean` files.
    packages: Vec<Package>,
}

/// The closure of `targets` (slean-olean's `open_closure`, a module a pack holds read from the
/// pack: spec 017 FR53, DEC-9 P2, DEC-12), from as many packs as hold its modules.
fn open_mixed(search: &[PathBuf], targets: &[ModName]) -> Result<Mixed, String> {
    let sp = slean_olean::closure::SearchPath::new(search.to_vec());
    let mut packages: Vec<Package> = Vec::new();
    let mut mods: Vec<Module> = Vec::new();
    let mut closure: Vec<ClosureModule> = Vec::new();
    let mut seen: FxHashSet<ModName> = FxHashSet::default();
    // (module, its image when held as `.olean` files, next import index).
    let mut stack: Vec<(Module, Option<ClosureModule>, usize)> = Vec::new();
    let mut roots = targets.iter();
    loop {
        let next = if let Some((m, _, i)) = stack.last_mut() {
            if *i < m.imports.len() {
                *i += 1;
                m.imports[*i - 1].clone()
            } else {
                let (mut m, image, _) = stack.pop().expect("a module on the stack");
                if let Some(image) = image {
                    m.held = Held::Olean(closure.len());
                    closure.push(image);
                }
                mods.push(m);
                continue;
            }
        } else {
            match roots.next() {
                Some(r) => r.clone(),
                None => break,
            }
        };
        if !seen.insert(next.clone()) {
            continue;
        }
        if let Some((p, row)) = in_pack(search, &next, &mut packages)? {
            let imports = packages[p].imports(row)?;
            stack.push((
                Module {
                    name: next,
                    held: Held::Pack(p, row),
                    imports,
                },
                None,
                0,
            ));
            continue;
        }
        let path = sp
            .find_module(&next)
            .map_err(|e| format!("opening the closure: {e}"))?
            .ok_or_else(|| {
                format!(
                    "opening the closure: {}: module not found",
                    mod_name_string(&next)
                )
            })?;
        let image = Image::open_module(&path).map_err(|e| format!("opening the closure: {e}"))?;
        let data = ModuleData::read(&image, image.root())
            .map_err(|e| format!("opening the closure: {}", e.in_file(&path)))?;
        let imports = imports_of(&image, &data)
            .map_err(|e| format!("opening the closure: {}", e.in_file(&path)))?;
        stack.push((
            Module {
                name: next.clone(),
                held: Held::Olean(usize::MAX),
                imports,
            },
            Some(ClosureModule {
                name: next,
                path,
                image,
                data,
            }),
            0,
        ));
    }
    Ok(Mixed {
        mods,
        closure,
        packages,
    })
}

/// The pack and row of module `m`, when the search directory Lean reads its package from holds
/// it in a pack and not as an `.olean` file: its own `.slean` there (spec 017 DEC-12: it overrides
/// its package's packs), else the package pack there that holds it; each pack opened in `packages`
/// the first time a module of it is met.
fn in_pack(
    search: &[PathBuf],
    m: &ModName,
    packages: &mut Vec<Package>,
) -> Result<Option<(usize, u32)>, String> {
    let Some(dir) = m.first().and_then(|p| package_dir(search, p)) else {
        return Ok(None);
    };
    let olean = olean_under(dir, m);
    if olean.exists() {
        return Ok(None);
    }
    let own = olean.with_extension("slean");
    let path = if slean_lean::env::pack_read::is_pack_file(&own) {
        own
    } else {
        match slean_pack::adapter::package_pack_holding(dir, &m.join(".")) {
            Some(path) => path,
            None => return Ok(None),
        }
    };
    let p = match packages.iter().position(|pkg| pkg.path == path) {
        Some(p) => p,
        None => {
            packages.push(Package::open(&path)?);
            packages.len() - 1
        }
    };
    Ok(packages[p].row(m).map(|row| (p, row)))
}

/// Whether the pack `pkg` holds module `m` where Lean's search path, at the search directory
/// `dir` of its package, reads it ([`in_pack`]): the module's own `.slean` there, or a package
/// pack of that directory.
fn held_where_lean_reads(dir: &std::path::Path, m: &ModName, pkg: &Package) -> bool {
    pkg.path == olean_under(dir, m).with_extension("slean") || pkg.path.parent() == Some(dir)
}

/// The infos of the closure's modules: the images' (`images`, in the order of
/// [`Mixed::closure`], and their `index` without `fresh`) and the package pack's (`pack`, in the
/// order of its modules in `mods`), each at its module.
fn merge(
    mods: &[Module],
    images: ClosureInfos,
    pack: Vec<Vec<ConstantInfo>>,
    index: Option<Index>,
) -> (ClosureInfos, Option<Arc<Index>>) {
    let ClosureInfos {
        store,
        infos,
        proofs,
        proof_refs,
    } = images;
    let n = mods.len();
    let mut all_infos: Vec<Vec<ConstantInfo>> = Vec::with_capacity(n);
    let mut all_proofs = Vec::with_capacity(n);
    let mut all_refs = Vec::with_capacity(n);
    let mut images = infos.into_iter().zip(proofs).zip(proof_refs);
    let mut pack = pack.into_iter();
    // The module of each image, for the index.
    let mut at: Vec<u32> = Vec::new();
    for (m, module) in mods.iter().enumerate() {
        match module.held {
            Held::Olean(_) => {
                let ((i, p), r) = images.next().expect("an image's infos");
                all_infos.push(i);
                all_proofs.push(p);
                all_refs.push(r);
                at.push(m as u32);
            }
            Held::Pack(..) => {
                all_infos.push(pack.next().expect("a pack module's infos"));
                all_proofs.push(Vec::new());
                all_refs.push(FxHashMap::default());
            }
        }
    }
    let index = index.map(|Index { names, first }| {
        let mut by_module: Vec<Vec<_>> = (0..n).map(|_| Vec::new()).collect();
        for (k, cs) in names.into_iter().enumerate() {
            by_module[at[k] as usize] = cs;
        }
        Arc::new(Index {
            names: by_module,
            first: first
                .into_iter()
                .map(|(name, (k, i))| (name, (at[k as usize], i)))
                .collect(),
        })
    });
    (
        ClosureInfos {
            store,
            infos: all_infos,
            proofs: all_proofs,
            proof_refs: all_refs,
        },
        index,
    )
}

/// The image of module `m` of the closure.
fn image_of<'a>(
    closure: &'a [ClosureModule],
    olean_of: &[u32],
    m: u32,
) -> Result<&'a Image, String> {
    match olean_of.get(m as usize) {
        Some(&k) if k != u32::MAX => Ok(&closure[k as usize].image),
        _ => Err("a module a pack holds".into()),
    }
}

/// The names a record declares.
fn record_names(d: &ExportDecl) -> Vec<NameId> {
    match d {
        ExportDecl::Constant(c) => vec![c.name()],
        ExportDecl::Inductive { types, ctors, recs } => types
            .iter()
            .map(|t| t.cval.name)
            .chain(ctors.iter().map(|c| c.cval.name))
            .chain(recs.iter().map(|r| r.cval.name))
            .collect(),
    }
}

/// The name of a record's first constant.
fn record_name(store: &Frozen, d: &ExportDecl) -> String {
    match d {
        ExportDecl::Constant(c) => store.name_to_string(c.name()),
        ExportDecl::Inductive { types, .. } => types
            .first()
            .map_or_else(String::new, |t| store.name_to_string(t.cval.name)),
    }
}

/// The search directory slean's `findOLean` takes a module of package `pkg` from
/// (`SearchPath.findWithExt sp "olean"`, lean4 `src/Lean/Util/Path.lean`, as slean-data's
/// `find_olean`): the first that holds the package (`<dir>/<pkg>` a directory or
/// `<dir>/<pkg>.olean` a file), whether or not it holds the module; else (spec 017 FR44, unless
/// `SLEAN_PACK=0`) the first with `<dir>/<pkg>.slean` or a package pack holding the package.
fn package_dir<'a>(search: &'a [PathBuf], pkg: &str) -> Option<&'a PathBuf> {
    let olean = search
        .iter()
        .find(|d| d.join(pkg).is_dir() || add_extension(&d.join(pkg), "olean").exists());
    olean.or_else(|| {
        if slean_base::olean_only() {
            return None;
        }
        search.iter().find(|d| {
            d.join(pkg).is_dir()
                || add_extension(&d.join(pkg), "slean").exists()
                || slean_lean::env::pack_read::package_holds_root(d, pkg)
        })
    })
}

/// The file Lean reads module `m` from in the search directory `dir` when `.olean` files hold it:
/// `modToFilePath dir m "olean"` (a module a pack holds is read from the pack's rows, as
/// [`in_pack`] reads it).
fn lean_reads(dir: &std::path::Path, m: &ModName) -> PathBuf {
    olean_under(dir, m)
}

/// `modToFilePath dir m "olean"`.
fn olean_under(dir: &std::path::Path, m: &ModName) -> PathBuf {
    let mut p = dir.to_path_buf();
    for c in m {
        p.push(c);
    }
    add_extension(&p, "olean")
}

/// Compares what slean-olean opened for `m` with what the reference reads: the file under
/// `dir` (the search directory `findOLean` picks, [`lean_reads`]), parts with the header slean's reader
/// accepts (`flags` included, which slean-olean does not compare), the IR parts
/// `importModulesCore` reads (`.ir.sig` and then `.ir`, when the first exists), and for a
/// `target` of `replayFromImports` the parts it reads itself (`.olean`, `.olean.server` if
/// present, `.olean.private` if both are) with the same imports in its first part.
fn read_as_lean_does(dir: Option<&PathBuf>, m: &ClosureModule, target: bool) -> Result<(), String> {
    let name = mod_name_string(&m.name);
    let reads = dir.map(|d| lean_reads(d, &m.name));
    if reads.as_deref() != Some(m.path.as_path()) {
        return Err(format!(
            "Lean's search path does not find {name} at {}",
            m.path.display()
        ));
    }
    let flags_ok = |p: &Part| p.header().flags == slean_olean_abi::FLAGS;
    if let Some(p) = m.image.parts().iter().find(|p| !flags_ok(p)) {
        return Err(format!(
            "{}: olean flags {:#x}",
            p.path().display(),
            p.header().flags
        ));
    }
    let sig = m.path.with_extension("ir.sig");
    if sig.exists() {
        for f in [sig, m.path.with_extension("ir")] {
            let p = Part::open(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            if !flags_ok(&p) {
                return Err(format!(
                    "{}: olean flags {:#x}",
                    f.display(),
                    p.header().flags
                ));
            }
        }
    }
    if target {
        let parts = m.image.parts();
        if parts.len() == 1 && add_extension(&m.path, "server").exists() {
            return Err(format!("{name} is not a module but has a .olean.server"));
        }
        let first = ModuleData::read(&m.image, parts[0].root()).map_err(|e| e.to_string())?;
        let first = imports_of(&m.image, &first).map_err(|e| e.to_string())?;
        if first != imports_of(&m.image, &m.data).map_err(|e| e.to_string())? {
            return Err(format!("{name}'s parts name different imports"));
        }
    }
    Ok(())
}

/// Each module's imports, transitively, as a bit set over the closure's modules.
struct Reach {
    words: usize,
    bits: Vec<u64>,
}

impl Reach {
    /// From each module's direct imports; a module's imports come before it (Lean's order).
    fn new(imports: &[Vec<u32>]) -> Result<Reach, String> {
        let words = imports.len().div_ceil(64);
        let mut bits = vec![0u64; imports.len() * words];
        for (m, is) in imports.iter().enumerate() {
            let (done, rest) = bits.split_at_mut(m * words);
            let mine = &mut rest[..words];
            for &i in is {
                let i = i as usize;
                if i >= m {
                    return Err("an import comes after its importer (a cycle?)".into());
                }
                for (d, s) in mine.iter_mut().zip(&done[i * words..(i + 1) * words]) {
                    *d |= *s;
                }
                mine[i / 64] |= 1 << (i % 64);
            }
        }
        Ok(Reach { words, bits })
    }

    /// Whether module `m`'s environment holds module `d`'s constants: `d` is `m` or one of
    /// its imports.
    fn sees(&self, m: u32, d: u32) -> bool {
        m == d || self.bits[m as usize * self.words + d as usize / 64] >> (d % 64) & 1 == 1
    }
}

/// The copies of a theorem several modules declare.
struct Copies {
    /// (module, index in the module) of each copy, in module order.
    at: Vec<(u32, u32)>,
    /// Whether every copy has the first one's proof.
    same_proof: bool,
}

/// Which modules declare each constant.
struct Owners {
    /// The first copy (module, index), in module order.
    first: FxHashMap<NameId, (u32, u32)>,
    /// The constants several modules declare.
    copies: FxHashMap<NameId, Copies>,
}

impl Owners {
    /// Every later copy must be a theorem with the first one's name, type, universe parameters
    /// and block (`Err` from `differs(name, module, first module)` otherwise): of two such,
    /// `finalizeImport` keeps one (`subsumesInfo`), anything else it rejects or `Replay`
    /// checks against the other (lean4 `src/Lean/Environment.lean`, `src/Lean/Replay.lean`).
    fn of(
        store: &Frozen,
        infos: &[Vec<ConstantInfo>],
        differs: impl Fn(NameId, u32, u32) -> String,
    ) -> Result<Owners, String> {
        let mut first: FxHashMap<NameId, (u32, u32)> = FxHashMap::default();
        let mut copies: FxHashMap<NameId, Copies> = FxHashMap::default();
        for (m, cs) in infos.iter().enumerate() {
            for (i, c) in cs.iter().enumerate() {
                let n = c.name();
                let Some(&(fm, fi)) = first.get(&n) else {
                    first.insert(n, (m as u32, i as u32));
                    continue;
                };
                let (ConstantInfo::Thm(a), ConstantInfo::Thm(b)) =
                    (&infos[fm as usize][fi as usize], c)
                else {
                    return Err(differs(n, m as u32, fm));
                };
                // `subsumesInfo` compares types with `==` (`Expr.eqv`: up to binder names and infos).
                if a.cval.level_params != b.cval.level_params
                    || a.all != b.all
                    || !slean_kernel::expr_eqv(store, a.cval.ty, b.cval.ty)
                {
                    return Err(differs(n, m as u32, fm));
                }
                let e = copies.entry(n).or_insert_with(|| Copies {
                    at: vec![(fm, fi)],
                    same_proof: true,
                });
                e.at.push((m as u32, i as u32));
                // A proof left out of the store (`ExprId::NONE`) is not compared: another one.
                e.same_proof &= a.value != ExprId::NONE && a.value == b.value;
            }
        }
        Ok(Owners { first, copies })
    }

    /// Whether module `from`'s environment holds a copy of `n`.
    fn visible(&self, reach: &Reach, from: u32, n: NameId) -> bool {
        match self.copies.get(&n) {
            Some(c) => c.at.iter().any(|&(m, _)| reach.sees(from, m)),
            None => self
                .first
                .get(&n)
                .is_some_and(|&(m, _)| reach.sees(from, m)),
        }
    }
}

/// The proofs of the closure's theorems, which are not decoded up front: each is decoded from its
/// module's image when a check needs it (its theorem's own check, or one that unfolds it), into
/// the overlay of the checker that needs it (spec 014 FR12). A proof must refer only to constants its module's environment holds,
/// as the records' terms do ([`visibility`]); a theorem held without a value (copies with
/// different proofs) has none here either.
struct OleanProofs {
    closure: Arc<Vec<ClosureModule>>,
    /// Each module's image in `closure` (`u32::MAX`: none).
    olean_of: Arc<Vec<u32>>,
    /// Each such theorem's module and proof object, by name.
    at: FxHashMap<NameId, (u32, slean_olean::Ptr)>,
    opaque: Arc<FxHashSet<NameId>>,
    owners: Arc<Owners>,
    reach: Arc<Reach>,
    prelude: Option<u32>,
    /// With `--fresh` every constant of the closure is in the environment, Init.Prelude included.
    fresh: bool,
}

impl slean_kernel::TheoremValues for OleanProofs {
    fn value(&self, name: NameId, local: &mut slean_term::Local<'_>) -> Result<ExprId, String> {
        if self.opaque.contains(&name) {
            return Err("its copies have different proofs".into());
        }
        let &(m, p) = self.at.get(&name).ok_or("no proof of that name")?;
        let image = image_of(&self.closure, &self.olean_of, m)?;
        let e = {
            let mut sink = slean_olean::term::TermsSink(&mut *local);
            let mut dec = slean_olean::decode::Decoder::new(image, &mut sink);
            dec.expr(p).map_err(|e| e.to_string())?
        };
        if self.fresh {
            return Ok(e);
        }
        let mut refs = FxHashSet::default();
        let lit = term_refs(&*local, e, &mut FxHashSet::default(), &mut refs);
        if lit && !self.prelude.is_some_and(|q| self.reach.sees(m, q)) {
            return Err("a literal outside Init.Prelude's reach".into());
        }
        if refs
            .iter()
            .any(|&n| !self.owners.visible(&self.reach, m, n))
        {
            return Err("a constant its module's environment does not hold".into());
        }
        Ok(e)
    }
}

/// spec 014 FR16: without `--fresh`, the closure's constants by name, read from the modules'
/// images without decoding their terms: a target's checks decode only the constants they name
/// ([`ClosureLoader`]), not the whole closure up front.
struct Index {
    /// Per module, per constant (in its `constants` order): its name, its kind (slean-olean's
    /// `tag`), its `ConstantInfo` object and, for a theorem, its proof's.
    names: Vec<Vec<(NameId, u8, slean_olean::Ptr, Option<slean_olean::Ptr>)>>,
    /// Each name's first constant (module, index in `names`), in module order.
    first: FxHashMap<NameId, (u32, u32)>,
}

/// spec 014 FR16: without `--fresh`, [`closure_infos_lazy`] for the targets only: the closure's
/// names ([`Index`]), every constant of a target module decoded (its theorems' proofs left out,
/// as there) and, of the other modules, only the copies of a name several modules declare (with
/// their proofs, for [`Owners`] to compare them); `infos[m]` holds module `m`'s decoded
/// constants in their order, `proofs` and `proof_refs` index them.
fn closure_infos_targets(
    store: slean_term::Store,
    closure: &[ClosureModule],
    is_target: &[bool],
    declared_elsewhere: &FxHashSet<NameId>,
) -> Result<(ClosureInfos, Index), String> {
    use slean_olean::decode::{Decoder, tag};
    use slean_olean::term::TermsSink;
    // The names, kinds and objects of every constant.
    let names: Vec<Vec<(NameId, u8, slean_olean::Ptr, Option<slean_olean::Ptr>)>> = closure
        .par_iter()
        .map_init(
            || store.builder(),
            |b, m| -> Result<Vec<_>, String> {
                let img = &m.image;
                let mut sink = TermsSink(b);
                let mut dec = Decoder::new(img, &mut sink);
                let read = |dec: &mut Decoder<'_, _>, c: slean_olean::Ptr| {
                    let ci = img.ctor(c, "a ConstantInfo")?;
                    let v = img.ctor(ci.field(0)?, "a ConstantInfo value")?;
                    let cv = img.ctor(v.field(0)?, "a ConstantVal")?;
                    let name = dec.name(cv.field(0)?)?;
                    let proof = if ci.tag() == tag::THM {
                        Some(v.field(1)?)
                    } else {
                        None
                    };
                    Ok::<_, slean_olean::Error>((name, ci.tag(), c, proof))
                };
                m.data
                    .constants
                    .iter()
                    .map(|&c| read(&mut dec, c).map_err(|e| e.in_file(&m.path).to_string()))
                    .collect()
            },
        )
        .collect::<Result<_, String>>()?;
    let mut first: FxHashMap<NameId, (u32, u32)> = FxHashMap::default();
    let mut shared: FxHashSet<NameId> = FxHashSet::default();
    for (m, cs) in names.iter().enumerate() {
        for (i, &(n, ..)) in cs.iter().enumerate() {
            if first.contains_key(&n) || declared_elsewhere.contains(&n) {
                shared.insert(n);
            }
            first.entry(n).or_insert((m as u32, i as u32));
        }
    }
    // The constants decoded: a target's, and every copy of a shared name, with its proof.
    #[allow(clippy::type_complexity)]
    let decoded: Vec<(
        Vec<slean_olean::decode::ConstantInfo<NameId, ExprId>>,
        Vec<(u32, slean_olean::Ptr)>,
        FxHashMap<u32, Vec<NameId>>,
    )> = closure
        .par_iter()
        .zip(names.par_iter())
        .zip(is_target.par_iter())
        .map_init(
            || store.builder(),
            |b, ((m, cs), &target)| -> Result<_, String> {
                let mut sink = TermsSink(b);
                let mut dec = Decoder::new(&m.image, &mut sink);
                let mut out = Vec::new();
                let mut left_out = Vec::new();
                let mut refs: FxHashMap<u32, Vec<NameId>> = FxHashMap::default();
                let mut visited = FxHashSet::default();
                for &(n, _, c, _) in cs {
                    let copy = shared.contains(&n);
                    if !target && !copy {
                        continue;
                    }
                    let (ci, proof) = dec
                        .constant_opts(c, copy)
                        .map_err(|e| e.in_file(&m.path).to_string())?;
                    let i = out.len() as u32;
                    if let Some(p) = proof {
                        // The constants the proof names, for `order_decls`.
                        let mut rs = Vec::new();
                        visited.clear();
                        dec.const_refs(p, &mut visited, &mut rs)
                            .map_err(|e| e.in_file(&m.path).to_string())?;
                        rs.sort_unstable_by_key(|n: &NameId| n.0);
                        rs.dedup();
                        refs.insert(i, rs);
                        left_out.push((i, p));
                    }
                    out.push(ci);
                }
                Ok((out, left_out, refs))
            },
        )
        .collect::<Result<_, String>>()?;
    let store = store.freeze();
    let mut infos = Vec::with_capacity(decoded.len());
    let mut proofs = Vec::with_capacity(decoded.len());
    let mut proof_refs = Vec::with_capacity(decoded.len());
    for (cs, left_out, refs) in decoded {
        let mut ks: Vec<ConstantInfo> = cs
            .iter()
            .map(slean_olean::decls::to_kernel)
            .collect::<Result<_, _>>()
            .map_err(|e| e.to_string())?;
        for &(i, _) in &left_out {
            if let ConstantInfo::Thm(t) = &mut ks[i as usize] {
                t.value = ExprId::NONE;
            }
        }
        infos.push(ks);
        proofs.push(left_out);
        proof_refs.push(refs);
    }
    Ok((
        ClosureInfos {
            store,
            infos,
            proofs,
            proof_refs,
        },
        Index { names, first },
    ))
}

/// spec 014 FR16: without `--fresh`, the constants of the closure a target's checks name that
/// its environment does not hold (the closure's other modules': the targets' imports), decoded
/// from their modules' images into the checker's overlay when a check first names one, the
/// copy the environment of the closure holds (the first, [`Index::first`]), its theorem's proof
/// left out ([`OleanProofs`] has it). As every record's terms ([`visibility`]), what a loaded
/// constant names must be in its module's environment: else the check declines.
struct ClosureLoader {
    closure: Arc<Vec<ClosureModule>>,
    /// Each module's image in `closure` (`u32::MAX`: none).
    olean_of: Arc<Vec<u32>>,
    index: Arc<Index>,
    /// The names the environment's records declare: never loaded.
    held: Arc<FxHashSet<NameId>>,
    owners: Arc<Owners>,
    reach: Arc<Reach>,
    prelude: Option<u32>,
}

impl slean_kernel::EnvLoader for ClosureLoader {
    fn load(
        &self,
        name: NameId,
        local: &mut slean_term::Local<'_>,
    ) -> Result<Option<ConstantInfo>, String> {
        if self.held.contains(&name) {
            return Ok(None);
        }
        let Some(&(m, i)) = self.index.first.get(&name) else {
            return Ok(None);
        };
        let (_, _, c, _) = self.index.names[m as usize][i as usize];
        let image = image_of(&self.closure, &self.olean_of, m)?;
        let (ci, proof) = {
            let mut sink = slean_olean::term::TermsSink(&mut *local);
            let mut dec = slean_olean::decode::Decoder::new(image, &mut sink);
            dec.constant_opts(c, false).map_err(|e| e.to_string())?
        };
        let mut k = slean_olean::decls::to_kernel(&ci).map_err(|e| e.to_string())?;
        if proof.is_some()
            && let ConstantInfo::Thm(t) = &mut k
        {
            t.value = ExprId::NONE;
        }
        let mut refs = FxHashSet::default();
        let mut visited = FxHashSet::default();
        let mut lit = false;
        for e in constant_terms(&k) {
            lit |= term_refs(&*local, e, &mut visited, &mut refs);
        }
        if lit && !self.prelude.is_some_and(|q| self.reach.sees(m, q)) {
            return Err("a literal outside Init.Prelude's reach".into());
        }
        if refs
            .iter()
            .any(|&n| !self.owners.visible(&self.reach, m, n))
        {
            return Err("a constant its module's environment does not hold".into());
        }
        Ok(Some(k))
    }
}

/// A constant's terms: its type, its value (a definition's, a theorem's or an opaque
/// constant's, when held) and a recursor's rules.
fn constant_terms(c: &ConstantInfo) -> Vec<ExprId> {
    let mut out = vec![c.cval().ty];
    match c {
        ConstantInfo::Defn(d) => out.push(d.value),
        ConstantInfo::Thm(t) => out.push(t.value),
        ConstantInfo::Opaque(o) => out.push(o.value),
        ConstantInfo::Rec(r) => out.extend(r.rules.iter().map(|x| x.rhs)),
        _ => {}
    }
    out.retain(|&e| e != ExprId::NONE);
    out
}

/// The copies the reference checks besides the first ones, which the first check covers: with
/// `fresh`, the copy `finalizeImport` keeps (the last); without, a target's copy when no other
/// copy is in the environment of its imports (`Replay` skips it otherwise). A copy with the
/// first one's proof is the first one's check, in its module's environment (the visibility
/// comparison sees to that), so only the first must be checked, also outside the targets
/// (the second result); one with another proof is checked by a pass of its own (the first
/// result: per pass, (theorem, index of its copy)).
fn extra_copies(
    owners: &Owners,
    reach: &Reach,
    is_target: &[bool],
    fresh: bool,
) -> (Vec<Vec<(NameId, usize)>>, FxHashSet<NameId>) {
    let mut passes: Vec<Vec<(NameId, usize)>> = Vec::new();
    let mut first_too = FxHashSet::default();
    for (&n, c) in &owners.copies {
        let checked: Vec<usize> = if fresh {
            vec![c.at.len() - 1]
        } else {
            (1..c.at.len())
                .filter(|&j| {
                    let (m, _) = c.at[j];
                    is_target[m as usize]
                        && !c
                            .at
                            .iter()
                            .enumerate()
                            .any(|(i, &(o, _))| i != j && o != m && reach.sees(m, o))
                })
                .collect()
        };
        if checked.is_empty() {
            continue;
        }
        if c.same_proof {
            first_too.insert(n);
            continue;
        }
        for (p, j) in checked.into_iter().enumerate() {
            if passes.len() <= p {
                passes.push(Vec::new());
            }
            passes[p].push((n, j));
        }
    }
    (passes, first_too)
}

/// Adds the constants `e` names to `out` (a projection names its structure; `visited` is
/// scratch), as slean-olean's `collect_consts`; returns whether `e` holds a literal.
fn term_refs(
    t: &impl Terms,
    e: ExprId,
    visited: &mut FxHashSet<u32>,
    out: &mut FxHashSet<NameId>,
) -> bool {
    let mut lit = false;
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !visited.insert(e.0) {
            continue;
        }
        match t.expr_view(e) {
            ExprView::Const(n, _) => {
                out.insert(n);
            }
            ExprView::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprView::Lam(_, ty, b, _) | ExprView::Pi(_, ty, b, _) => {
                stack.push(ty);
                stack.push(b);
            }
            ExprView::Let(_, ty, v, b, _) => {
                stack.push(ty);
                stack.push(v);
                stack.push(b);
            }
            ExprView::MData(_, b) => stack.push(b),
            ExprView::Proj(s, _, b) => {
                out.insert(s);
                stack.push(b);
            }
            ExprView::NatSmall(_) | ExprView::NatBig(_) | ExprView::Str(_) => lit = true,
            _ => {}
        }
    }
    lit
}

/// The terms of a record.
fn record_terms(d: &ExportDecl, out: &mut Vec<ExprId>) {
    let mut add = |c: &ConstantInfo| {
        out.push(c.cval().ty);
        if let Some(v) = c.value()
            && v != ExprId::NONE
        {
            out.push(v);
        }
        if let ConstantInfo::Rec(r) = c {
            out.extend(r.rules.iter().map(|x| x.rhs));
        }
    };
    match d {
        ExportDecl::Constant(c) => add(c),
        ExportDecl::Inductive { types, ctors, recs } => {
            for t in types {
                add(&ConstantInfo::Induct(t.clone()));
            }
            for c in ctors {
                add(&ConstantInfo::Ctor(c.clone()));
            }
            for r in recs {
                add(&ConstantInfo::Rec(r.clone()));
            }
        }
    }
}

/// Every record (of `only`, or all) refers only to constants its module's environment holds,
/// and a theorem several modules declare does so from each of them: all its terms when the
/// copies have one proof, its type otherwise (`Err((record, constant, module))`). A record
/// that holds a literal needs `Init.Prelude` (module `prelude`), which declares what the
/// kernel's literals are made of (`Nat`, `String`, `Char`, `List`; the constant
/// `NameId::ANONYMOUS` in the error). The fast kernel itself sees every earlier record of the
/// closure, its module's imports or not.
fn visibility(
    store: &Frozen,
    decls: &[ExportDecl],
    module_of: &[u32],
    owners: &Owners,
    reach: &Reach,
    prelude: Option<u32>,
    only: Option<&[usize]>,
) -> Result<(), (usize, NameId, u32)> {
    let all: Vec<usize>;
    let ks = match only {
        Some(ks) => ks,
        None => {
            all = (0..decls.len()).collect();
            &all
        }
    };
    let blocked = |refs: &FxHashSet<NameId>, lit: bool, from: u32| {
        if lit && !prelude.is_some_and(|p| reach.sees(from, p)) {
            return Some(NameId::ANONYMOUS);
        }
        refs.iter()
            .find(|&&n| !owners.visible(reach, from, n))
            .copied()
    };
    ks.par_iter().try_for_each_init(
        || {
            (
                Vec::<ExprId>::new(),
                FxHashSet::<u32>::default(),
                FxHashSet::<NameId>::default(),
            )
        },
        |(terms, visited, refs), &k| {
            let d = &decls[k];
            terms.clear();
            refs.clear();
            record_terms(d, terms);
            let mut lit = false;
            for &e in terms.iter() {
                lit |= term_refs(store, e, visited, refs);
            }
            visited.clear();
            if let Some(n) = blocked(refs, lit, module_of[k]) {
                return Err((k, n, module_of[k]));
            }
            if let ExportDecl::Constant(c @ ConstantInfo::Thm(_)) = d
                && let Some(copies) = owners.copies.get(&c.name())
            {
                if !copies.same_proof {
                    refs.clear();
                    lit = term_refs(store, c.cval().ty, visited, refs);
                    visited.clear();
                }
                for &(m, _) in &copies.at {
                    if let Some(n) = blocked(refs, lit, m) {
                        return Err((k, n, m));
                    }
                }
            }
            Ok(())
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_term::decl::{AxiomVal, ConstantVal, DefinitionSafety, DefinitionVal, TheoremVal};
    use slean_term::{LevelView, Store, TermsMut};

    /// spec 014 FR16, spec 017 FR44: a package's search directory is the first holding its
    /// directory or `.olean`, else the first holding its `.slean`; a module that directory holds
    /// as `.olean` files is read from its `.olean`.
    #[test]
    fn packages_held_in_slean_files_are_found_as_lean_finds_them() {
        let base = std::env::temp_dir().join(format!("slean-lchk-pkg-{}", std::process::id()));
        let (a, b, c) = (base.join("a"), base.join("b"), base.join("c"));
        for d in [&a, &b, &c] {
            std::fs::create_dir_all(d).unwrap();
        }
        std::fs::write(b.join("Own.slean"), b"").unwrap();
        std::fs::create_dir_all(c.join("Own")).unwrap();
        std::fs::write(c.join("Dir.olean"), b"").unwrap();
        let search = vec![a.clone(), b.clone(), c.clone()];
        if !slean_base::olean_only() {
            assert_eq!(
                package_dir(&search, "Own"),
                Some(&c),
                "a directory comes first"
            );
            assert_eq!(package_dir(&search[..2], "Own"), Some(&b), "then a .slean");
        }
        assert_eq!(package_dir(&search, "Dir"), Some(&c));
        assert_eq!(package_dir(&search, "None"), None);
        assert_eq!(
            lean_reads(&c, &vec!["Dir".to_string()]),
            c.join("Dir.olean")
        );
        let _ = std::fs::remove_dir_all(&base);
    }

    /// spec 014 FR16: a module's environment holds its imports' constants, transitively, and
    /// not a module it does not import.
    #[test]
    fn reach_follows_imports_transitively() {
        // 0 <- 1 <- 2, and 3 imports 0 only.
        let r = Reach::new(&[vec![], vec![0], vec![1], vec![0]]).unwrap();
        assert!(r.sees(2, 0) && r.sees(2, 1) && r.sees(2, 2));
        assert!(r.sees(3, 0) && !r.sees(3, 1) && !r.sees(3, 2));
        assert!(!r.sees(0, 1));
        assert!(Reach::new(&[vec![1], vec![]]).is_err());
    }

    /// A store with `Prop` and constants `A`, `B` (no universe parameters).
    struct Terms3 {
        store: Frozen,
        prop: ExprId,
        a: (NameId, ExprId),
        b: (NameId, ExprId),
        t: NameId,
        /// `(x : A) → A` and `{y : A} → A`: one type up to binder names and infos.
        pis: (ExprId, ExprId),
    }

    fn terms() -> Terms3 {
        let store = Store::new();
        let mut bld = store.builder();
        let zero = bld.intern_level(LevelView::Zero);
        let prop = bld.intern_expr(ExprView::Sort(zero));
        let none = bld.intern_levels(&[]);
        let mut konst = |s: &str| {
            let n = bld.mk_name_from_dotted(s);
            (n, bld.intern_expr(ExprView::Const(n, none)))
        };
        let (a, b) = (konst("A"), konst("B"));
        let t = bld.mk_name_from_dotted("t");
        let (x, y) = (bld.mk_name_from_dotted("x"), bld.mk_name_from_dotted("y"));
        let pis = (
            bld.intern_expr(ExprView::Pi(x, a.1, a.1, slean_term::BinderInfo::Default)),
            bld.intern_expr(ExprView::Pi(y, a.1, a.1, slean_term::BinderInfo::Implicit)),
        );
        drop(bld);
        Terms3 {
            store: store.freeze(),
            prop,
            a,
            b,
            t,
            pis,
        }
    }

    fn cval(name: NameId, ty: ExprId) -> ConstantVal {
        ConstantVal {
            name,
            level_params: vec![],
            ty,
        }
    }

    fn thm(name: NameId, ty: ExprId, value: ExprId) -> ConstantInfo {
        ConstantInfo::Thm(TheoremVal {
            cval: cval(name, ty),
            value,
            all: vec![name],
        })
    }

    fn axiom(name: NameId, ty: ExprId) -> ConstantInfo {
        ConstantInfo::Axiom(AxiomVal {
            cval: cval(name, ty),
            is_unsafe: false,
        })
    }

    /// spec 014 FR16: a constant several modules declare must be a theorem of one type in
    /// each (`finalizeImport` keeps either then); its copies may differ in their proofs. A
    /// definition declared twice, or a theorem of another type, sends the check to the replay.
    #[test]
    fn copies_must_be_one_theorem() {
        let k = terms();
        let differs = |_, m, f| format!("{m} after {f}");
        let same = vec![
            vec![thm(k.t, k.a.1, k.b.1)],
            vec![],
            vec![thm(k.t, k.a.1, k.b.1)],
        ];
        let o = Owners::of(&k.store, &same, differs).unwrap();
        assert_eq!(o.first[&k.t], (0, 0));
        assert_eq!(o.copies[&k.t].at, vec![(0, 0), (2, 0)]);
        assert!(o.copies[&k.t].same_proof);
        let other_proof = vec![vec![thm(k.t, k.a.1, k.b.1)], vec![thm(k.t, k.a.1, k.a.1)]];
        assert!(!Owners::of(&k.store, &other_proof, differs).unwrap().copies[&k.t].same_proof);
        let other_type = vec![vec![thm(k.t, k.a.1, k.b.1)], vec![thm(k.t, k.b.1, k.b.1)]];
        assert_eq!(
            Owners::of(&k.store, &other_type, differs).err().unwrap(),
            "1 after 0"
        );
        // Types are compared as `subsumesInfo` does: up to binder names and infos.
        let renamed = vec![
            vec![thm(k.t, k.pis.0, k.b.1)],
            vec![thm(k.t, k.pis.1, k.b.1)],
        ];
        assert!(Owners::of(&k.store, &renamed, differs).unwrap().copies[&k.t].same_proof);
        let defn = ConstantInfo::Defn(DefinitionVal {
            cval: cval(k.t, k.prop),
            value: k.a.1,
            hints: slean_term::decl::ReducibilityHints::Opaque,
            safety: DefinitionSafety::Safe,
            all: vec![k.t],
        });
        let two_defs = vec![vec![defn.clone()], vec![defn]];
        assert!(Owners::of(&k.store, &two_defs, differs).is_err());
    }

    /// spec 014 FR16: the copies the reference checks. Without `--fresh`, a target's copy is
    /// checked unless its imports hold another; with `--fresh`, the last copy (the one
    /// `finalizeImport` keeps). A copy with the first one's proof is the first one's check.
    #[test]
    fn the_copies_the_reference_checks_are_checked() {
        let k = terms();
        // Modules 0 and 1 declare `t`; module 2 imports both, module 3 imports 0.
        let reach = Reach::new(&[vec![], vec![], vec![0, 1], vec![0]]).unwrap();
        let infos = |p1: ExprId| {
            vec![
                vec![thm(k.t, k.a.1, k.b.1)],
                vec![thm(k.t, k.a.1, p1)],
                vec![],
                vec![],
            ]
        };
        let differs = |_, _, _| String::new();
        let other = Owners::of(&k.store, &infos(k.a.1), differs).unwrap();
        let same = Owners::of(&k.store, &infos(k.b.1), differs).unwrap();
        let targets = [true, true, true, true];
        // Module 1's copy: no other copy in its imports, so checked; another proof, so a pass.
        let (passes, first) = extra_copies(&other, &reach, &targets, false);
        assert_eq!(passes, vec![vec![(k.t, 1)]]);
        assert!(first.is_empty());
        let (passes, first) = extra_copies(&same, &reach, &targets, false);
        assert!(passes.is_empty() && first.contains(&k.t));
        // Only module 0 a target: module 1's copy is not checked.
        let (passes, first) = extra_copies(&other, &reach, &[true, false, true, true], false);
        assert!(passes.is_empty() && first.is_empty());
        // `--fresh`: the last copy.
        let (passes, _) = extra_copies(&other, &reach, &targets, true);
        assert_eq!(passes, vec![vec![(k.t, 1)]]);
    }

    /// spec 014 FR16: a declaration holding a literal needs `Init.Prelude` in its module's
    /// environment (the literal's type and what the kernel unfolds it to are declared there).
    #[test]
    fn a_literal_needs_init_prelude() {
        let store = Store::new();
        let mut bld = store.builder();
        let zero = bld.intern_level(LevelView::Zero);
        let prop = bld.intern_expr(ExprView::Sort(zero));
        let lit = bld.intern_expr(ExprView::NatSmall(5));
        let t = bld.mk_name_from_dotted("t");
        drop(bld);
        let store = store.freeze();
        // Module 0 stands for Init.Prelude; module 1 imports it, module 2 does not.
        let reach = Reach::new(&[vec![], vec![0], vec![]]).unwrap();
        for (m, ok) in [(1u32, true), (2, false)] {
            let mut infos = vec![vec![], vec![], vec![]];
            infos[m as usize].push(thm(t, prop, lit));
            let owners = Owners::of(&store, &infos, |_, _, _| String::new()).unwrap();
            let decls = vec![ExportDecl::Constant(thm(t, prop, lit))];
            let r = visibility(&store, &decls, &[m], &owners, &reach, Some(0), None);
            assert_eq!(r.is_ok(), ok, "module {m}");
            if let Err((_, n, _)) = r {
                assert_eq!(n, NameId::ANONYMOUS);
            }
        }
    }

    /// spec 014 FR16: a declaration may refer only to constants its module's environment
    /// holds (its imports'), though the fast kernel sees every earlier record of the closure.
    #[test]
    fn a_reference_outside_the_imports_is_seen() {
        let k = terms();
        // Module 0 declares `A`, module 1 `B`, module 2 (importing 0 only) `t : A` proved by
        // the constant `B` or `A`.
        let infos = |proof: ExprId| {
            vec![
                vec![axiom(k.a.0, k.prop)],
                vec![axiom(k.b.0, k.prop)],
                vec![thm(k.t, k.a.1, proof)],
            ]
        };
        let reach = Reach::new(&[vec![], vec![], vec![0]]).unwrap();
        for (proof, ok) in [(k.a.1, true), (k.b.1, false)] {
            let infos = infos(proof);
            let owners = Owners::of(&k.store, &infos, |_, _, _| String::new()).unwrap();
            let decls: Vec<ExportDecl> = infos
                .iter()
                .map(|cs| ExportDecl::Constant(cs[0].clone()))
                .collect();
            let r = visibility(&k.store, &decls, &[0, 1, 2], &owners, &reach, None, None);
            assert_eq!(r.is_ok(), ok, "proof {proof:?}");
            if let Err((rec, n, from)) = r {
                assert_eq!((rec, n, from), (2, k.b.0, 2));
            }
        }
    }
}
