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
//! caller replays as the reference does, so a failure, its message included, is
//! the reference's own; but a declaration refused here stays refused, whatever the replay says ([`No`]).

use super::pack::Package;
use lean_obj::LString;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::{List, ListApi as _};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::name;
use slean_base::names;
use slean_lean::env::pack_read::find_module;
use slean_olean::closure::{ClosureModule, imports_of};
use slean_olean::decls::{
    ClosureInfos, OrderedDecls, closure_infos_lazy_in, lazy_exprs_estimate, order_decls,
};
use slean_olean::image::Image;
use slean_olean::module::ModuleData;
use slean_pack::held::Found;
use slean_term::decl::{ConstantInfo, ExportDecl};
use slean_term::{ExprId, ExprView, Frozen, NameId, NatValue, Terms};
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

/// Why the fast kernel does not accept the targets.
#[derive(Debug, PartialEq, Eq)]
pub enum No {
    /// The reference's replay is the answer (the reason): the kernel cannot decide a declaration, or does not take
    /// a closure of this kind, or an import that is not checked itself cannot be read. Every file that is checked
    /// was found, opened and compared all the same.
    Unknown(String),
    /// spec 014 FR91: the kernel refuses a declaration that the reference checks too, or a module that is checked
    /// cannot be found, opened or decoded. The replay says it in the reference's words, and where it accepts, this
    /// is the answer all the same.
    Refused {
        /// The declaration's module.
        module: Option<String>,
        why: String,
    },
    /// spec 014 FR90, spec 017 FR74: a file it reads isn't one that Lean, or slean, wrote (the error): it says two
    /// things of one module. No replay: that reads one of the two.
    Altered(String),
}

/// What nobody gave another meaning is a refusal, never a question for the replay.
impl From<String> for No {
    fn from(why: String) -> No {
        let module = None;
        No::Refused { module, why }
    }
}

/// Checks `targets` on the fast kernel: each target's own declarations in the environment of
/// its imports, or with `fresh` every declaration of the one target's closure. `Ok` means the
/// reference's replay accepts too; `Err` says why that is not known, or that it must not be the answer ([`No`]).
///
/// Besides the fast kernel's verdicts, it compares what the reference reads and resolves:
/// - every module is read from where an import reads it, found by the import's own functions
///   ([`find_module`]: `findOLean`, then the packs), its parts have the header slean's reader accepts, and its
///   IR parts (`.ir.sig`, then `.ir`, which `importModulesCore` reads at the private level) open;
/// - what a module's files say twice, they say the same both times ([`agrees`]), and every pack that is checked
///   is what its content id says ([`No::Altered`]);
/// - a constant that several modules declare is a theorem with one name, type, universe
///   parameters and block in each, as `finalizeImport` requires ([`Owners`]). Which copy an
///   environment holds then decides only the value a check could unfold: when the proofs
///   differ, the fast kernel's environment holds the theorem without one, so such a check
///   declines; and every copy the reference checks is checked, a copy with another proof in a
///   check of its own ([`extra_copies`]);
/// - no proof rests on itself by way of another module's copy: each target's own constants could be added one after the
///   other, each after those that it names ([`each_after_what_it_names`]);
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
    targets: &[names::Name],
    fresh: bool,
    threads: usize,
) -> Result<Checked, No> {
    let t0 = Instant::now();
    // (what an import finds and reads, it asks the file system once)
    slean_lean::env::fs_view::begin_import_in(search.to_vec());
    let path = |p: &PathBuf| FilePath::mk(LString::new(&p.to_string_lossy()));
    let sp = List::from_vec(search.iter().map(path).collect());
    // spec 017 FR46: modules held in `.slean` files and stores found as `lean` finds them; spec 017
    // FR53: those a package pack holds, from its rows ([`Package`]).
    let Mixed {
        mods,
        closure,
        packages: mut packs,
        unread,
    } = open_mixed(&sp, targets, fresh)?;
    let closure = Arc::new(closure);
    let index: FxHashMap<&names::Name, u32> = mods
        .iter()
        .enumerate()
        .map(|(i, m)| (&m.name, i as u32))
        .collect();
    let mut is_target = vec![false; mods.len()];
    for t in targets {
        let &i = index
            .get(t)
            .ok_or_else(|| format!("{} is not in its closure", t))?;
        is_target[i as usize] = true;
    }
    // The packs that are checked: with `fresh` all of them, else the targets'.
    let mut checked = vec![fresh; packs.len()];
    for (m, _) in mods.iter().zip(&is_target).filter(|(_, t)| **t) {
        if let Held::Pack(p, _) = m.held {
            checked[p] = true;
        }
    }
    for (pkg, _) in packs.iter().zip(checked).filter(|(_, c)| *c) {
        pkg.is_what_it_says().map_err(No::Altered)?;
    }
    let imported: FxHashSet<&names::Name> = mods.iter().flat_map(|m| &m.imports).collect();
    // The closure is read and decoded on the threads the process's budget lends (spec 010 FR58):
    // a decoding thread holds a few MiB (`leanchecker --fresh Mathlib.Logic.Relation` held 480 MiB
    // more on 174 threads than on 40, spec 014 FR17), which the waves bound.
    let said = slean_base::concurrency::par_map(mods.len(), |i| -> Result<(), No> {
        let m = &mods[i];
        let checked = fresh || is_target[i];
        let said = match m.held {
            Held::Olean(k) => {
                read_as_lean_does(&closure[k], checked, fresh || imported.contains(&m.name))
            }
            Held::Pack(p, row) => {
                if checked {
                    packs[p].agrees(row).map_err(No::Altered)?;
                }
                packs[p].check_headers(row).map_err(No::from)
            }
        };
        match said {
            Err(No::Refused { why, .. }) if !checked => Err(No::Unknown(why)),
            said => said,
        }
    });
    // Of what was found, a refusal says more than a module that is not checked and cannot be read.
    let mut unread = unread;
    for said in said {
        match said {
            Err(No::Unknown(why)) => unread = unread.or(Some(why)),
            said => said?,
        }
    }
    if let Some(why) = unread {
        return Err(No::Unknown(why));
    }
    let imports: Vec<Vec<u32>> = mods
        .iter()
        .map(|m| -> Result<Vec<u32>, String> {
            m.imports
                .iter()
                .map(|n| {
                    index
                        .get(n)
                        .copied()
                        .ok_or_else(|| format!("{} is not in the closure", n))
                })
                .collect()
        })
        .collect::<Result<_, _>>()?;
    let reach = Reach::new(&imports)?;
    let prelude = mods
        .iter()
        .position(|m| m.name == name!("Init.Prelude").into())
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
    ) = (|| -> Result<_, String> {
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
            // spec 010 FR58: the other packs, and then every pack's modules, on the threads the
            // process's budget lends. A workspace of modules' own `.slean` files has a pack for
            // each module, each of one row, which a pack's own decoding cannot share out: the
            // 23,617 of OpenAI's BSD workspace were mapped and decoded one after another, on one
            // core, for minutes (its `.olean` files: 41.6 s on 174 threads).
            let maps = slean_base::concurrency::par_map_init_with_mem(
                packs.len() - 1,
                0,
                || store.builder(),
                |b, i| packs[i + 1].thaw_mapped(b),
            );
            for (pkg, map) in packs[1..].iter_mut().zip(maps) {
                pkg.set_map(map?);
            }
            let exprs = packs
                .iter()
                .fold(estimate, |n, pkg| n.saturating_add(pkg.exprs()));
            store.reserve_exprs(exprs);
            let mut decoded: Vec<std::vec::IntoIter<Vec<ConstantInfo>>> =
                slean_base::concurrency::par_map(packs.len(), |p| {
                    packs[p].decode(&store, &rows_of[p]).map(Vec::into_iter)
                })
                .into_iter()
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
    })()?;
    let name = |n: NameId| store.name_to_string(n);
    let module = |m: u32| mods[m as usize].name.to_string();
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
    })
    .map_err(No::Unknown)?;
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
                let what = "declares the quotient constants and has imports";
                return Err(No::Unknown(format!("{} {what}", module(t))));
            }
        }
    } else if prelude.is_none() {
        let what = "the closure does not hold Init.Prelude";
        return Err(No::Unknown(what.into()));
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
    let targets = (!fresh).then_some(&is_target[..]);
    // Why the replay has to answer, the first reason. The checks go on all the same: what the kernel refuses is refused.
    let mut unknown: Option<No> = None;
    let mut note = |said: Result<(), No>| match said {
        Err(no @ No::Unknown(_)) => {
            unknown.get_or_insert(no);
            Ok(())
        }
        said => said,
    };
    let in_order = each_after_what_it_names(&store, &infos, &proof_refs, &owners, &reach, targets);
    note(in_order)?;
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

    // What is checked is added one after the other, so there's an order. Of an import that isn't checked nobody asks for one; nor, with
    // `fresh`, of a module that has theorems by other proofs than the last ones, which are those that Lean adds
    // ([`each_after_what_it_names`]): what isn't there yet, the kernel says.
    let mut others = vec![false; mods.len()];
    for c in owners.copies.values().filter(|c| fresh && !c.same_proof) {
        c.at.iter().for_each(|&(m, _)| others[m as usize] = true);
    }
    let has_order = |m: u32| (fresh || is_target[m as usize]) && !others[m as usize];
    let proofs = |m: u32, i: usize, out: &mut FxHashSet<NameId>| {
        out.extend(
            proof_refs[m as usize]
                .get(&(i as u32))
                .into_iter()
                .flatten(),
        );
    };
    let unordered = |e| format!("ordering the declarations: {e}");
    let OrderedDecls {
        decls, module_of, ..
    } = order_decls(&store, &infos, &proofs, &has_order).map_err(unordered)?;
    if !fresh {
        let seen = visibility(&store, &decls, &module_of, &owners, &reach, prelude, None);
        note(seen.map_err(|(k, n, from)| No::Unknown(unseen(&decls, &module_of, k, n, from))))?;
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
    let rejected =
        |decls: &[ExportDecl], module_of: &[u32], errors: &[slean_kernel::CheckError]| {
            let module = |e: &slean_kernel::CheckError| {
                let m = module_of.get(e.decl).copied();
                m.map_or_else(String::new, |m| module(m))
            };
            // (`Replay` passes over what is unsafe or partial. And a constant that isn't there yet may come: here each has its
            // place among those of all modules, where Lean adds what a constant names before it.)
            let refused = |e: &&slean_kernel::CheckError| {
                e.error.failure() != slean_kernel::Failure::Decline
                    && e.error.kind() != Some(slean_kernel::Kind::UnknownConstant)
                    && decls.get(e.decl).is_some_and(replayed)
            };
            match (errors.iter().find(refused), errors.first()) {
                (Some(e), _) => Err(No::Refused {
                    module: Some(module(e)),
                    why: format!(
                        "while checking declaration '{}':\n(kernel) {}",
                        e.name, e.error
                    ),
                }),
                (None, Some(e)) => Err(No::Unknown(
                    format!(
                        "the fast kernel does not accept {} (in {}): {}",
                        e.name,
                        module(e),
                        e.error
                    )
                    .replace('\n', " "),
                )),
                (None, None) => Ok(()),
            }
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
    note(rejected(&decls, &module_of, &errors))?;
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
        } = order_decls(
            &store,
            &left,
            &|m, k, out| proofs(m, kept[m as usize][k] as usize, out),
            &has_order,
        )
        .map_err(unordered)?;
        let only: Vec<usize> = (0..decls.len())
            .filter(|&k| {
                matches!(&decls[k], ExportDecl::Constant(c) if drop_before.contains_key(&c.name()))
            })
            .collect();
        if !fresh {
            let these = Some(&only[..]);
            let seen = visibility(&store, &decls, &module_of, &owners, &reach, prelude, these);
            note(seen.map_err(|(k, n, from)| No::Unknown(unseen(&decls, &module_of, k, n, from))))?;
        }
        records += only.len();
        let errors = check(&decls, only).map_err(|e| format!("the environment: {e}"))?;
        note(rejected(&decls, &module_of, &errors))?;
    }
    if let Some(no) = unknown {
        return Err(no);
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
    name: names::Name,
    held: Held,
    /// The modules it imports, in order.
    imports: Vec<names::Name>,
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
    /// Why a module that is not checked could not be read, the first of them.
    unread: Option<String>,
}

/// The error of an import, as text.
pub(super) fn text_of(e: lean_types::init::system::io_error::Error) -> String {
    let s = slean_init::system::init::system::io_error::to_string(e);
    s.as_str().to_owned()
}

/// The closure of `targets` with the search path `sp` (slean-olean's `open_closure`), each module from where an
/// import reads it (spec 017 FR74: [`find_module`]), as many packs as hold modules of it among them (spec 017
/// FR53, DEC-9 P2, DEC-12). A module that is checked (a target, or any with `fresh`) and cannot be read is an error;
/// another is left out, [`Mixed::unread`].
fn open_mixed(sp: &List<FilePath>, targets: &[names::Name], fresh: bool) -> Result<Mixed, No> {
    let mut packages: Vec<Package> = Vec::new();
    // Each pack's place in `packages`.
    let mut opened: FxHashMap<PathBuf, usize> = FxHashMap::default();
    let mut mods: Vec<Module> = Vec::new();
    let mut closure: Vec<ClosureModule> = Vec::new();
    let mut unread = None;
    let mut seen: FxHashSet<names::Name> = FxHashSet::default();
    // (module, its image when held as `.olean` files, next import index).
    let mut stack: Vec<(Module, Option<ClosureModule>, usize)> = Vec::new();
    let checked: FxHashSet<&names::Name> = targets.iter().collect();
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
        match open_module(sp, &next, &mut packages, &mut opened) {
            Ok((module, image)) => stack.push((module, image, 0)),
            Err(No::Refused { why, .. }) if !fresh && !checked.contains(&next) => {
                unread.get_or_insert(why);
            }
            Err(no) => return Err(no),
        }
    }
    Ok(Mixed {
        mods,
        closure,
        packages,
        unread,
    })
}

/// The module `name`, read from where an import with the search path `sp` reads it: from a pack, opened in
/// `packages` (`opened`: each pack's place there), or its `.olean` files' image (its place among them not known
/// yet).
fn open_module(
    sp: &List<FilePath>,
    name: &names::Name,
    packages: &mut Vec<Package>,
    opened: &mut FxHashMap<PathBuf, usize>,
) -> Result<(Module, Option<ClosureModule>), No> {
    let what = |e: &dyn std::fmt::Display| format!("opening the closure: {e}");
    let (olean, found) = find_module(sp, &lean_types::names::object(name))
        .map_err(|e| what(&format!("{}: {}", name, text_of(e))))?;
    let module = |held, imports| Module {
        name: name.clone(),
        held,
        imports,
    };
    let pack = match found {
        Some(Found::Held(held)) => Some((held.path().to_path_buf(), held.row())),
        Some(Found::Other(own)) => {
            return Err(what(&slean_pack::held::made_by_another(&own)).into());
        }
        Some(Found::Files(_)) | None => None,
    };
    if let Some((path, row)) = pack {
        let p = match opened.get(&path) {
            Some(&p) => p,
            None => {
                packages.push(Package::open(&path)?);
                opened.insert(path, packages.len() - 1);
                packages.len() - 1
            }
        };
        return Ok((module(Held::Pack(p, row), packages[p].imports(row)?), None));
    }
    let path = olean;
    let image = Image::open_module(&path).map_err(|e| what(&e))?;
    let data = ModuleData::read(&image, image.root()).map_err(|e| what(&e.in_file(&path)))?;
    slean_olean::agree::listed(&image, &data)
        .map_err(|e| No::Altered(e.in_file(&path).to_string()))?;
    let imports = imports_of(&image, &data).map_err(|e| what(&e.in_file(&path)))?;
    let of = ClosureModule {
        name: name.clone(),
        path,
        image,
        data,
    };
    Ok((module(Held::Olean(usize::MAX), imports), Some(of)))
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

/// Whether `Replay` checks what `d` declares, or a part of it: nothing that is unsafe or partial.
fn replayed(d: &ExportDecl) -> bool {
    match d {
        ExportDecl::Constant(ConstantInfo::Defn(d)) => {
            d.safety == slean_term::decl::DefinitionSafety::Safe
        }
        ExportDecl::Constant(c) => !c.is_unsafe(),
        ExportDecl::Inductive { types, ctors, recs } => {
            types.iter().any(|t| !t.is_unsafe)
                || ctors.iter().any(|c| !c.is_unsafe)
                || recs.iter().any(|r| !r.is_unsafe)
        }
    }
}

/// spec 014 FR90: refuses a module whose files say two things of it ([`slean_olean::agree`]), and one with a
/// `.olean.server` beside an `.olean` that is no `module`'s.
fn agrees(m: &ClosureModule) -> Result<(), No> {
    let server = slean_base::part::Part::Server.beside(&m.path);
    if m.image.parts().len() == 1 && server.exists() {
        let (server, path) = (server.display(), m.path.display());
        let e = format!("{server} is a part of no module: {path} has no parts");
        return Err(No::Altered(e));
    }
    slean_olean::agree::check(&m.image).map_err(|e| No::Altered(e.in_file(&m.path).to_string()))
}

/// Compares what a module that is `checked` says twice ([`agrees`]), and what slean-olean opened for `m` with what the
/// reference reads: parts with the header slean's reader accepts (`flags` included, which slean-olean does not
/// compare), and the IR parts `importModulesCore` reads of a module that is `imported` (`.ir.sig` and then `.ir`,
/// when the first exists). The code of a checked module that nothing imports is compared where it can be read, and
/// is nobody's otherwise: the reference doesn't open it, and `lean` refuses it where it's imported.
fn read_as_lean_does(m: &ClosureModule, checked: bool, imported: bool) -> Result<(), No> {
    if checked {
        agrees(m)?;
    }
    let flags = |img: &Image| {
        img.parts().iter().try_for_each(|p| match p.header().flags {
            slean_olean_abi::FLAGS => Ok(()),
            f => Err(format!("{}: olean flags {f:#x}", p.path().display())),
        })
    };
    flags(&m.image)?;
    let [sig, ir] = slean_base::part::Part::CODE.map(|p| p.beside(&m.path));
    if !sig.exists() || !imported && !ir.exists() {
        return Ok(());
    }
    let code = if slean_pack::adapter::holds_code(&ir) {
        // (spec 017 FR46: `leanir`'s, which doesn't open with a constant in it)
        Package::open(&ir).and_then(|code| code.check_headers(0).map(|()| None))
    } else {
        let code = Image::open_chain(&[&sig, &ir]).map_err(|e| e.to_string());
        code.and_then(|code| flags(&code).map(|()| Some(code)))
    };
    match code {
        Ok(Some(code)) if checked => slean_olean::agree::no_constants(&code)
            .map_err(|e| No::Altered(e.in_file(&ir).to_string())),
        Err(e) if imported => Err(e.into()),
        _ => Ok(()),
    }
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
    let names: Vec<Vec<(NameId, u8, slean_olean::Ptr, Option<slean_olean::Ptr>)>> =
        slean_base::concurrency::par_map_init_with_mem(
            closure.len(),
            0,
            || store.builder(),
            |b, mi| -> Result<Vec<_>, String> {
                let m = &closure[mi];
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
        .into_iter()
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
    )> = slean_base::concurrency::par_map_init_with_mem(
        closure.len(),
        0,
        || store.builder(),
        |b, k| -> Result<_, String> {
            let (m, cs, target) = (&closure[k], &names[k], is_target[k]);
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
                    // order: the numbers themselves, each once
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
    .into_iter()
    .collect::<Result<_, String>>()?;
    let store = store.freeze();
    let mut infos = Vec::with_capacity(decoded.len());
    let mut proofs = Vec::with_capacity(decoded.len());
    let mut proof_refs = Vec::with_capacity(decoded.len());
    for (cs, left_out, refs) in decoded {
        let mut ks: Vec<ConstantInfo> = cs
            .into_iter()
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
        let mut k = slean_olean::decls::to_kernel(ci).map_err(|e| e.to_string())?;
        if proof.is_some()
            && let ConstantInfo::Thm(t) = &mut k
        {
            t.value = ExprId::NONE;
        }
        let mut refs: FxHashSet<NameId> = k.related().copied().collect();
        let mut visited = FxHashSet::default();
        let mut lit = false;
        for e in terms_of(&k) {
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

/// A constant's terms, without a value that is left out.
fn terms_of(c: &ConstantInfo) -> impl Iterator<Item = ExprId> {
    c.exprs().filter(|&e| e != ExprId::NONE)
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

/// Whether what is checked can be added one after the other, each after those that it names, as Lean adds it.
///
/// Lean adds a module's constants to what its imports have, one by one, each to what is there by then. Here a check goes by
/// whichever copy of a theorem the environment holds. So where `R1` proves `p` and `q`, and `R2` proves its `p` by `q` and its `q` by
/// `p`, each of `R2`'s two is right by `R1`'s other one; and [`order_decls`] sees no circle, for it asks that of the first copies alone.
/// Asked here, of each copy by its own proof:
///
/// - of each of the `targets` that has a copy: all of its own constants, but for the theorems that an import has, too (`Replay` passes
///   over these);
/// - with `--fresh` (no `targets`) Lean adds the last copy of each name, wherever that is: of those whose proof isn't the first
///   one's, and of all that they lead to. (A circle without one of them would be one of first copies, whose checks refuse it.)
///
/// A circle is refused, whatever the replay says of it.
fn each_after_what_it_names(
    store: &Frozen,
    infos: &[Vec<ConstantInfo>],
    proof_refs: &[FxHashMap<u32, Vec<NameId>>],
    owners: &Owners,
    reach: &Reach,
    targets: Option<&[bool]>,
) -> Result<(), No> {
    type At = (u32, u32);
    let of = |(m, i): At| &infos[m as usize][i as usize];
    let proof = |(m, i): At| {
        proof_refs[m as usize]
            .get(&i)
            .into_iter()
            .flatten()
            .copied()
    };
    let in_order = |these: &[At]| {
        let own: Vec<ConstantInfo> = these.iter().map(|&c| of(c).clone()).collect();
        let mut names = FxHashSet::default();
        let mut unknown = None;
        for (c, &(m, i)) in own.iter().zip(these) {
            let left_out = matches!(c, ConstantInfo::Thm(t) if t.value == ExprId::NONE);
            let what = if !names.insert(c.name()) {
                "is there twice in one module"
            } else if left_out && !proof_refs[m as usize].contains_key(&i) {
                "has a proof of which nobody says what it names"
            } else {
                continue;
            };
            let what = || No::Unknown(format!("{} {what}", store.name_to_string(c.name())));
            unknown.get_or_insert_with(what);
        }
        let proofs = |_, k: usize, out: &mut FxHashSet<NameId>| out.extend(proof(these[k]));
        let circle = |e| format!("ordering what a module declares by itself: {e}");
        order_decls(store, &[own], &proofs, &|_| true).map_err(|e| No::from(circle(e)))?;
        unknown.map_or(Ok(()), Err)
    };
    let Some(is_target) = targets else {
        let last = |n: NameId| match owners.copies.get(&n) {
            Some(c) => c.at.last().copied(),
            None => owners.first.get(&n).copied(),
        };
        let others = owners.copies.values().filter(|c| !c.same_proof);
        let mut all: Vec<At> = others.filter_map(|c| c.at.last().copied()).collect();
        let mut met: FxHashSet<At> = all.iter().copied().collect();
        let mut visited = FxHashSet::default();
        let mut k = 0;
        // order: any will do, one circle is as good as another
        while let Some(&c) = all.get(k) {
            k += 1;
            let mut names: FxHashSet<NameId> = of(c).related().copied().chain(proof(c)).collect();
            for e in terms_of(of(c)) {
                term_refs(store, e, &mut visited, &mut names);
            }
            visited.clear();
            all.extend(
                names
                    .into_iter()
                    .filter_map(last)
                    .filter(|&c| met.insert(c)),
            );
        }
        return in_order(&all);
    };
    let with_a_copy = owners
        .copies
        .values()
        .flat_map(|c| c.at.iter().map(|x| x.0));
    let mut with_a_copy: Vec<u32> = with_a_copy.filter(|&m| is_target[m as usize]).collect();
    // order: the modules', each once
    with_a_copy.sort_unstable();
    with_a_copy.dedup();
    let own = slean_base::concurrency::par_map(with_a_copy.len(), |k| {
        let m = with_a_copy[k];
        let an_import_has = |n: NameId| {
            let copies = owners.copies.get(&n);
            copies.is_some_and(|c| c.at.iter().any(|&(o, _)| o != m && reach.sees(m, o)))
        };
        let these = (0..).zip(&infos[m as usize]);
        let these = these.filter(|(_, c)| !an_import_has(c.name()));
        in_order(&these.map(|(i, _)| (m, i)).collect::<Vec<_>>())
    });
    // (one module's circle before what can't be said of another)
    let why = own.into_iter().filter_map(Result::err);
    let (unknown, circles): (Vec<No>, Vec<No>) = why.partition(|no| matches!(no, No::Unknown(_)));
    circles
        .into_iter()
        .chain(unknown)
        .next()
        .map_or(Ok(()), Err)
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
            ExprView::Nat(NatValue::Small(_))
            | ExprView::Nat(NatValue::Big(_))
            | ExprView::Str(_) => lit = true,
            _ => {}
        }
    }
    lit
}

/// Every record (of `only`, or all) refers only to constants its module's environment holds, in its terms or as what
/// belongs with it (an inductive type's constructors: [`ConstantInfo::related`]),
/// and a theorem several modules declare does so from each of them: all its terms when the
/// copies have one proof, its type otherwise (`Err((record, constant, module))`). A record
/// that holds a literal needs `Init.Prelude` (module `prelude`), which declares what the
/// kernel's literals are made of (`Nat`, `String`, `Char`, `List`; the constant
/// `NameId::ANONYMOUS` in the error). Of several constants that a module doesn't hold the error has the one
/// that comes first by its name (spec 010 FR81). The fast kernel itself sees every earlier record of the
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
        let unseen = refs.iter().filter(|&&n| !owners.visible(reach, from, n));
        // order: a name's text; two of one text are reported alike
        unseen.copied().min_by_key(|&n| store.name_to_string(n))
    };
    slean_base::concurrency::par_map_init_with_mem(
        ks.len(),
        0,
        || {
            (
                Vec::<ExprId>::new(),
                FxHashSet::<u32>::default(),
                FxHashSet::<NameId>::default(),
            )
        },
        |state, j| {
            let (terms, visited, refs) = state;
            let k = ks[j];
            let d = &decls[k];
            terms.clear();
            refs.clear();
            for c in &d.constants() {
                terms.extend(terms_of(c));
                refs.extend(c.related());
            }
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
    .into_iter()
    .collect::<Result<Vec<()>, _>>()
    .map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_term::decl::{AxiomVal, ConstantVal, DefinitionSafety, DefinitionVal, TheoremVal};
    use slean_term::{LevelView, Store, TermsMut};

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
        let lit = bld.intern_expr(ExprView::Nat(NatValue::Small(5)));
        let t = bld.mk_name_from_dotted("t");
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

    /// spec 010 FR81: of several constants that a module doesn't hold the error has the first by its name, whatever the
    /// order is in which a table has them.
    #[test]
    fn of_several_constants_the_first_by_its_name_is_said() {
        const N: usize = 40;
        for back in [false, true] {
            let store = Store::new();
            let mut st = store.builder();
            let zero = st.intern_level(LevelView::Zero);
            let prop = st.intern_expr(ExprView::Sort(zero));
            let none = st.intern_levels(&[]);
            let mut names: Vec<NameId> = (0..N)
                .map(|i| st.mk_name_from_dotted(&format!("C{i:02}")))
                .collect();
            let first = names[0];
            if back {
                names.reverse();
            }
            let x = st.mk_name_from_dotted("x");
            let proof = names.iter().fold(prop, |e, &n| {
                let c = st.intern_expr(ExprView::Const(n, none));
                st.intern_expr(ExprView::Lam(x, c, e, slean_term::BinderInfo::Default))
            });
            let t = st.mk_name_from_dotted("t");
            let store = store.freeze();
            // Module 0 declares them all, module 1, which imports nothing, a theorem that names them.
            let infos = vec![
                names.iter().map(|&n| axiom(n, prop)).collect(),
                vec![thm(t, prop, proof)],
            ];
            let owners = Owners::of(&store, &infos, |_, _, _| String::new()).unwrap();
            let decls = vec![ExportDecl::Constant(infos[1][0].clone())];
            let reach = Reach::new(&[vec![], vec![]]).unwrap();
            let r = visibility(&store, &decls, &[1], &owners, &reach, None, None);
            assert_eq!(r, Err((0, first, 1)), "back: {back}");
        }
    }
}
