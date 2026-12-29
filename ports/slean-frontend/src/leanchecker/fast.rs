//! spec 014 FR16: `leanchecker`'s checks on the evaluation-based kernel.
//!
//! The reference (lean4 `src/LeanChecker.lean`, v4.36.0) imports, for every target module, the
//! environment of its imports and replays the module's own constants into it through Lean's
//! kernel (`replayFromImports`, `Lean.Kernel.Environment.replay`, lean4 `src/Lean/Replay.lean`),
//! or with `--fresh` replays every constant of the one target's closure into an empty
//! environment (`replayFromFresh`). Here the closure of the targets is opened once
//! (slean-olean, and [`super::pack`] for what lies in packs), with `--fresh` all of its constants are decoded and without it only
//! the targets' and those that they name ([`decoded_before`]: the other constants are decoded when a check first names one,
//! [`ClosureLoader`]), and the declarations the reference would check are checked in parallel by
//! slean's evaluation-based kernel (slean-kcheck).
//!
//! The answer is used only when it must be the reference's: the fast kernel accepts every
//! declaration the reference would check, and nothing the reference reads or resolves
//! differently from this path is in play ([`check`] lists what it compares). Otherwise the
//! caller replays as the reference does, so a failure, its message included, is
//! the reference's own; but a declaration refused here stays refused, whatever the replay says ([`No`]).

use super::lists::PassedOver;
use super::pack::{Decoded, Package, Proof, Row, once};
use lean_obj::LString;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::{List, ListApi as _};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::name;
use slean_base::names;
use slean_lean::env::import_needs::How;
use slean_lean::env::pack_read::find_module;
use slean_olean::closure::{ClosureModule, imports_of};
use slean_olean::decls::{DeclsOfModules, lazy_exprs_estimate, order_decls, replayed};
use slean_olean::image::Image;
use slean_olean::module::ModuleData;
use slean_pack::held::Found;
use slean_term::decl::{ConstantInfo, ExportDecl};
use slean_term::{ExprId, Frozen, NameId, RestsOn, Terms};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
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
    /// with `--fresh`; without, the targets', those that they name and the copies of the theorems
    /// several modules declare, the others when a check names one.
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

/// Takes out of the proofs that Lean's replay passes over ([`super::lists::Right::passed_over`]) each one that a check found right: it was among the records `only` of `decls`, the kernel `said`
/// nothing against it, and with a `sight` its module sees all that it rests on. Where copies have one proof, the first one's record stands for all. (What can't be said of another module's proof
/// of that name says nothing of this one.)
fn take_right(
    passed_over: &mut PassedOver,
    (store, decls, owners): (&Frozen, &DeclsOfModules, &Owners),
    (only, said): (&[usize], &slean_kernel::CheckReport),
    sight: Option<&Sight>,
) {
    let names: FxHashSet<NameId> = passed_over.keys().map(|c| c.0).collect();
    let errors = said.errors.iter().map(|e| e.decl);
    let not_right: FxHashSet<usize> = errors.chain(said.left_out.iter().copied()).collect();
    let (mut visited, mut refs) = (FxHashSet::default(), FxHashSet::default());
    for &k in only {
        let (ExportDecl::Constant(c @ ConstantInfo::Thm(_)), m) = decls.at(k) else {
            continue;
        };
        let n = c.name();
        let Some(copies) = owners.copies.get(&n).filter(|_| names.contains(&n)) else {
            continue;
        };
        if not_right.contains(&k) {
            continue;
        }
        if let Some(sight) = sight {
            refs.clear();
            sight.rests_on.of(store, c, &mut visited, &mut refs);
            visited.clear();
        }
        let sees = |m: u32| sight.is_none_or(|sight| sight.all(m, &refs).is_ok());
        let its = copies.at.iter().map(|c| c.0);
        for of in its.filter(|&of| (of == m || copies.same_proof) && sees(of)) {
            passed_over.remove(&(n, of));
        }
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
/// - what a module says of its constants beside them follows from them, and each theorem of a module that's checked is right by its own proof, also one that an import has, too, which the
///   reference passes over ([`super::lists`]);
/// - no proof rests on itself by way of another module's copy: each target's own constants could be added one after the
///   other, each after those that it names ([`each_after_what_it_names`]);
/// - without `fresh`: a target's parts are those `replayFromImports` reads and its first part
///   names the same imports; no target with imports declares a quotient constant; every declaration
///   the checks read (a target's, or one a check loads: [`ClosureLoader`]) rests only on
///   constants its module's environment holds (of its own module and
///   its imports): on those that it names, on what its literals stand for, and on what else the kernel asks for by itself ([`RestsOn`]);
/// - with `fresh`: the closure holds `Init.Prelude`.
///
/// A theorem's proof is decoded only when a check needs it (its own check, or one that unfolds
/// it), whether its module lies in `.olean` files or in a pack, and then, without `fresh`, compared as the
/// records' terms are ([`ProofsAsked`]); the copies of a theorem several modules declare keep their proofs, for
/// their comparison.
pub fn check(
    search: &[PathBuf],
    targets: &[names::Name],
    fresh: bool,
    threads: usize,
) -> Result<Checked, No> {
    let mut lists = None;
    let said = check_constants(search, targets, fresh, threads, &mut lists);
    let (why, left) = match (said, lists) {
        // (of the lists the replay says nothing)
        (Err(No::Unknown(why)), None) => return Err(No::Refused { module: None, why }),
        (Err(No::Unknown(why)), Some(Ok(its))) => (why, its.left()),
        (Err(No::Unknown(_)) | Ok(_), Some(Err(no))) => return Err(no),
        (said, _) => return said,
    };
    // Proofs that the replay passes over, and that nobody has found right. With other targets in the run that may be for one of these: where a name is two things in them, no environment
    // holds all, and nothing was checked. Lean checks each target by itself, and so is each that has such a proof here.
    if let ([_], Some((_, why))) = (targets, left.first()) {
        // (the replay's own no comes first, in its words)
        let (module, why) = (None, why.clone());
        return Err(No::Refused { module, why });
    }
    for (module, _) in left {
        match check(search, &[module], fresh, threads) {
            Ok(_) | Err(No::Unknown(_)) => {}
            no => return no,
        }
    }
    Err(No::Unknown(why))
}

/// [`check`]. `lists`: what's to be said of the modules' lists ([`super::lists`]) where nothing is wrong with their constants: nothing as long as nobody has looked at them.
fn check_constants(
    search: &[PathBuf],
    targets: &[names::Name],
    fresh: bool,
    threads: usize,
    lists: &mut Option<Result<super::lists::Right, No>>,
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
        packages: packs,
        unread,
    } = open_mixed(&sp, targets, fresh)?;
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
    let all = mods.iter().flat_map(|m| &m.imports);
    let imported: FxHashSet<&names::Name> = all.map(|(n, _)| n).collect();
    // The closure is read and decoded on several threads, each of which holds a few MiB for it.
    let said = slean_base::desks::each(mods.len(), |i| -> Result<(), No> {
        let m = &mods[i];
        let checked = fresh || is_target[i];
        let imported = fresh || imported.contains(&m.name);
        let said = match m.held {
            Held::Olean(k) => read_as_lean_does(&closure[k], checked, imported),
            Held::Pack(p, row) => {
                let pack = &packs[p];
                if checked {
                    pack.agrees(row).map_err(No::Altered)?;
                }
                let said = pack.check_headers(row).map_err(No::from);
                said.and_then(|()| match pack.is_a_modules_own() {
                    true => code_as_lean_reads_it(&pack.path, checked, imported),
                    false => Ok(()),
                })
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
    let hows: Vec<Vec<(u32, How)>> = mods
        .iter()
        .map(|m| -> Result<Vec<(u32, How)>, String> {
            m.imports
                .iter()
                .map(|(n, how)| {
                    let at = index.get(n).copied();
                    Ok((
                        at.ok_or_else(|| format!("{} is not in the closure", n))?,
                        *how,
                    ))
                })
                .collect()
        })
        .collect::<Result<_, _>>()?;
    let of = |its: &Vec<(u32, How)>| its.iter().map(|i| i.0).collect();
    let imports: Vec<Vec<u32>> = hows.iter().map(of).collect();
    let reach = Reach::new(&imports)?;
    // A theorem's proof is decoded when a check needs it ([`ProofsAsked`]), and without `fresh` of the modules that aren't checked only
    // what the targets name, and what a check names beyond that when it does ([`ClosureLoader`]).
    let from = Arc::new(Files {
        held: mods.iter().map(|m| m.held).collect(),
        names: mods.iter().map(|m| m.name.clone()).collect(),
        imports: hows,
        closure,
        packs,
    });
    let checked: Vec<bool> = is_target.iter().map(|t| fresh || *t).collect();
    for m in (0..mods.len()).filter(|&m| checked[m]) {
        is_over_its_kind(&from, m)?;
    }
    let Before {
        store,
        infos,
        proof_refs,
        named,
        rests_on,
        index,
    } = decoded_before(&from, &checked)?;
    let sees = Sees::new(&from.imports, |m| from.is_module(m), &reach);
    let of = super::lists::Of {
        from: &from,
        store: &store,
        infos: &infos,
        proof_refs: &proof_refs,
        index: &index,
        reach: &reach,
        sees: &sees,
    };
    let lists = lists.insert(super::lists::check(&of, &checked, fresh));
    let mut none = PassedOver::default();
    let (by_own_proof, passed_over) = match lists {
        Ok(its) => (std::mem::take(&mut its.by_own_proof), &mut its.passed_over),
        Err(_) => (super::lists::Copies::default(), &mut none),
    };
    let name = |n: NameId| store.name_to_string(n);
    let module = |m: u32| mods[m as usize].name.to_string();
    let unseen = |decls: &DeclsOfModules, k: usize, n: NameId, from: u32| {
        let (d, m) = decls.at(k);
        format!(
            "{} (in {}) rests on {}, which the environment of {} does not hold",
            record_name(&store, d),
            module(m),
            name(n),
            module(from)
        )
    };
    let decoded = (
        infos.iter().map(Vec::len).sum::<usize>() + named.iter().map(Vec::len).sum::<usize>(),
        index.names.iter().map(Vec::len).sum(),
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
    for (&n, &(m, _)) in &index.first {
        owners.first.entry(n).or_insert((m, u32::MAX));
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
    } else if !mods.iter().any(|m| m.name == name!("Init.Prelude").into()) {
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
    let (extra, first_too) = extra_copies(&owners, &reach, &is_target, fresh, &by_own_proof);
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
    let own = (&proof_refs[..], &rests_on);
    note(each_after_what_it_names(
        &store, &infos, own, &owners, &reach, targets,
    ))?;
    let opaque = Arc::new(opaque);
    let owners = Arc::new(owners);
    let reach = Arc::new(reach);
    let sight = Arc::new(Sight {
        rests_on,
        owners: owners.clone(),
        reach: reach.clone(),
    });
    let named = slean_base::desks::each(named.len(), |m| {
        let its = named[m].iter();
        let said = its.map(|(n, c)| (*n, c.clone().and_then(|c| sight.sees(&store, m as u32, c))));
        said.collect::<Vec<_>>()
    });
    let named: Arc<FxHashMap<_, _>> = Arc::new(named.into_iter().flatten().collect());
    let index = Arc::new(index);
    let values = Some({
        // Every theorem of the closure that a check may unfold, the copy that the environment holds.
        let mut at: FxHashMap<NameId, (u32, At)> = FxHashMap::default();
        for (m, cs) in index.names.iter().enumerate() {
            for (i, c) in cs.iter().enumerate() {
                if let Some(p) = c.proof
                    && index.first.get(&c.name) == Some(&(m as u32, i as u32))
                {
                    at.insert(c.name, (m as u32, p));
                }
            }
        }
        slean_kernel::TheoremSource(Arc::new(ProofsAsked {
            from: from.clone(),
            at,
            opaque: opaque.clone(),
            sight: sight.clone(),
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
    let ordered = order_decls(&store, &infos, &proofs, &has_order).map_err(unordered)?;
    let decls = ordered.decls;
    if !fresh {
        let seen = visibility(&store, &decls, &sight, None);
        note(seen.map_err(|(k, n, from)| No::Unknown(unseen(&decls, k, n, from))))?;
    }
    // What `Replay` checks. (It passes over what's unsafe or partial, and so must this: such a one may name itself, and a check that unfolds it
    // never end. What names one and isn't such itself is refused for that.)
    let is_checked = |d: &ExportDecl, m: u32| {
        let first = |c: &ConstantInfo| first_too.contains(&c.name());
        fresh || is_target[m as usize] || matches!(d, ExportDecl::Constant(c) if first(c))
    };
    let only: Vec<usize> = (0..)
        .zip(decls.with_modules())
        .filter(|(_, (d, m))| is_checked(d, *m) && replayed(d))
        .map(|(k, _)| k)
        .collect();
    let mut records = only.len();
    let prepare = t0.elapsed();
    let t1 = Instant::now();
    let rejected = |decls: &DeclsOfModules, errors: &[slean_kernel::CheckError]| {
        // (a run that didn't check all of them says so of none)
        let is_one = |e: &slean_kernel::CheckError| e.decl < decls.len();
        let module = |e: &slean_kernel::CheckError| match is_one(e) {
            true => module(decls.at(e.decl).1),
            false => String::new(),
        };
        // (A constant that isn't there yet may come: here each has its place among those of all modules, where Lean adds what a constant
        // names before it.)
        let refused = |e: &&slean_kernel::CheckError| {
            e.error.failure() != slean_kernel::Failure::Decline
                && e.error.kind() != Some(slean_kernel::Kind::UnknownConstant)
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
    // records do not declare come from the closure's images and packs when a check names one.
    // Lean's `Replay` adds a module's constants by the order of their names' hashes, each behind those that it names: whether a text's check comes behind
    // the `String.ofList` that its own module declares, that order says and not this one.
    let of_texts: Vec<u32> = (rests_on.of_texts())
        .flat_map(|n| owners.modules_of(n))
        .collect();
    let check = |decls: &DeclsOfModules, only: Vec<usize>, not: Vec<usize>| match fresh {
        true => slean_kernel::kcheck::olean_check::check_records(
            &store,
            decls,
            only,
            threads,
            &opaque,
            values.clone(),
            not,
        ),
        false => {
            let held: Arc<FxHashSet<NameId>> =
                Arc::new(decls.iter().flat_map(record_names).collect());
            let no_texts = (0..).zip(decls.with_modules());
            let no_texts = no_texts.filter(|(_, (_, m))| of_texts.contains(m));
            let make = || ClosureLoader {
                from: from.clone(),
                index: index.clone(),
                named: named.clone(),
                held: held.clone(),
                sight: sight.clone(),
            };
            slean_kernel::kcheck::olean_check::check_records_loading(
                &store,
                decls,
                only,
                threads,
                &opaque,
                values.clone(),
                [not, no_texts.map(|(k, _)| k).collect()],
                Some(&make),
            )
        }
    };
    let sees = (!fresh).then_some(&*sight);
    let said = check(&decls, only.clone(), Vec::new());
    let said = said.map_err(|e| format!("the environment: {e}"))?;
    take_right(passed_over, (&store, &decls, &owners), (&only, &said), sees);
    let errors = said.errors;
    note(rejected(&decls, &errors))?;
    // (a later pass has them in its environment, too, and doesn't check them)
    let its = |e: &slean_kernel::CheckError| decls.get(e.decl).map(record_names);
    let not_accepted: FxHashSet<NameId> = errors.iter().filter_map(its).flatten().collect();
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
        let ordered = order_decls(
            &store,
            &left,
            &|m, k, out| proofs(m, kept[m as usize][k] as usize, out),
            &has_order,
        )
        .map_err(unordered)?;
        let decls = ordered.decls;
        let only: Vec<usize> = (0..decls.len())
            .filter(|&k| {
                matches!(&decls[k], ExportDecl::Constant(c) if drop_before.contains_key(&c.name()))
            })
            .collect();
        if !fresh {
            let these = Some(&only[..]);
            let seen = visibility(&store, &decls, &sight, these);
            note(seen.map_err(|(k, n, from)| No::Unknown(unseen(&decls, k, n, from))))?;
        }
        records += only.len();
        let is_one = |k: &usize| {
            record_names(&decls[*k])
                .iter()
                .any(|n| not_accepted.contains(n))
        };
        let not = match not_accepted.is_empty() {
            true => Vec::new(),
            false => (0..decls.len()).filter(is_one).collect(),
        };
        let said = check(&decls, only.clone(), not);
        let said = said.map_err(|e| format!("the environment: {e}"))?;
        take_right(passed_over, (&store, &decls, &owners), (&only, &said), sees);
        note(rejected(&decls, &said.errors))?;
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
pub(super) enum Held {
    Olean(usize),
    Pack(usize, u32),
}

/// What the closure's modules are read from.
pub(super) struct Files {
    pub(super) closure: Vec<ClosureModule>,
    pub(super) packs: Vec<Package>,
    /// Where each module is.
    pub(super) held: Vec<Held>,
    names: Vec<names::Name>,
    /// The modules that each one imports, by their places, and how, in order.
    pub(super) imports: Vec<Vec<(u32, How)>>,
}

/// Where a constant lies, or a theorem's proof: an object of an image, or the constant's row in a pack.
#[derive(Clone, Copy)]
pub(super) enum At {
    Object(usize, slean_olean::Ptr),
    Row(usize, u32),
}

impl Files {
    /// The file that has module `m`.
    pub(super) fn path(&self, m: usize) -> &Path {
        match self.held[m] {
            Held::Olean(image) => &self.closure[image].path,
            Held::Pack(p, _) => &self.packs[p].path,
        }
    }

    /// The name of module `m`.
    pub(super) fn name(&self, m: usize) -> &names::Name {
        &self.names[m]
    }

    /// Whether module `m` is a `module`. (Each of its parts says the same: of files [`agrees`] asks it, and of a pack whoever opens it.)
    pub(super) fn is_module(&self, m: usize) -> bool {
        match self.held[m] {
            Held::Olean(image) => self.closure[image].data.is_module,
            Held::Pack(p, row) => self.packs[p].last_part(row).is_some_and(|p| p.is_module),
        }
    }

    /// The constant at `at` for one check, into its overlay, a theorem without its proof (`ExprId::NONE`).
    pub(super) fn constant_for(
        &self,
        local: &mut slean_term::Local<'_>,
        at: At,
    ) -> Result<ConstantInfo, String> {
        let (image, c) = match at {
            At::Row(pack, row) => return self.packs[pack].constant_for(local, row),
            At::Object(image, c) => (&self.closure[image].image, c),
        };
        let mut sink = slean_olean::term::TermsSink(local);
        let mut dec = slean_olean::decode::Decoder::new(image, &mut sink);
        let (ci, proof) = dec.constant_opts(c, false).map_err(|e| e.to_string())?;
        let mut k = slean_olean::decls::to_kernel(ci).map_err(|e| e.to_string())?;
        if proof.is_some()
            && let ConstantInfo::Thm(t) = &mut k
        {
            t.value = ExprId::NONE;
        }
        Ok(k)
    }

    /// The proof at `at` for one check, into its overlay.
    pub(super) fn proof_for(
        &self,
        local: &mut slean_term::Local<'_>,
        at: At,
    ) -> Result<ExprId, String> {
        let (image, p) = match at {
            At::Row(pack, row) => return self.packs[pack].proof_for(local, row),
            At::Object(image, p) => (&self.closure[image].image, p),
        };
        let mut sink = slean_olean::term::TermsSink(local);
        let mut dec = slean_olean::decode::Decoder::new(image, &mut sink);
        dec.expr(p).map_err(|e| e.to_string())
    }
}

/// A module of the closure.
struct Module {
    name: names::Name,
    held: Held,
    /// The modules it imports, in order.
    imports: Vec<(names::Name, How)>,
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
                m.imports[*i - 1].0.clone()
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
    let how = data.imports.iter().map(|i| How {
        all: i.import_all,
        exported: i.is_exported,
        meta: i.is_meta,
    });
    let imports = imports.into_iter().zip(how).collect();
    let of = ClosureModule {
        name: name.clone(),
        path,
        image,
        data,
    };
    Ok((module(Held::Olean(usize::MAX), imports), Some(of)))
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

/// Whether each part has the header that slean's reader accepts: its `flags`, which slean-olean does not compare.
fn has_right_flags(files: &Image) -> Result<(), String> {
    files
        .parts()
        .iter()
        .try_for_each(|p| match p.header().flags {
            slean_olean_abi::FLAGS => Ok(()),
            f => Err(format!("{}: olean flags {f:#x}", p.path().display())),
        })
}

/// Whether the module `m` is over `module`s alone, if it's one: Lean writes no other (`importModulesCore`). A `module` that imports such a one would have all the constants of
/// a module that's none, and of what these name only what others show.
fn is_over_its_kind(from: &Files, m: usize) -> Result<(), No> {
    let mut imports = from.imports[m].iter();
    let other = imports.find(|(d, _)| !from.is_module(*d as usize));
    match other.filter(|_| from.is_module(m)) {
        Some(&(d, _)) => {
            let (path, other) = (from.path(m).display(), from.name(d as usize));
            let what = format!("{path}: it's a `module`, and imports {other}, which is none");
            Err(No::Altered(what))
        }
        None => Ok(()),
    }
}

/// Compares what a module that is `checked` says twice ([`agrees`]), and what slean-olean opened for `m` with what the
/// reference reads: parts with the header slean's reader accepts, and its code ([`code_as_lean_reads_it`]).
fn read_as_lean_does(m: &ClosureModule, checked: bool, imported: bool) -> Result<(), No> {
    if checked {
        agrees(m)?;
    }
    has_right_flags(&m.image)?;
    code_as_lean_reads_it(&m.path, checked, imported)
}

/// The same of the code beside the file `path` with a module's data: the IR parts `importModulesCore` reads of a module that is `imported` (`.ir.sig` and then `.ir`,
/// when the first exists), also of one whose data is in a pack of its own (spec 017 FR54). The code of a checked module that nothing imports is compared where it can be read, and
/// is nobody's otherwise: the reference doesn't open it, and `lean` refuses it where it's imported.
fn code_as_lean_reads_it(path: &Path, checked: bool, imported: bool) -> Result<(), No> {
    let [sig, ir] = slean_base::part::Part::CODE.map(|p| p.beside(path));
    if !sig.exists() || !imported && !ir.exists() {
        return Ok(());
    }
    let has_right_headers = |code: Code| match &code {
        Code::Files(files) => has_right_flags(files).map(|()| code),
        Code::Pack(pack) => pack.check_headers(0).map(|()| code),
    };
    let code = Code::beside(path);
    match code.and_then(|code| code.map(has_right_headers).transpose()) {
        Ok(Some(code)) if checked => {
            super::lists::none_in(&code).map_err(|e| No::Altered(format!("{}: {e}", ir.display())))
        }
        Err(e) if imported => Err(e.into()),
        _ => Ok(()),
    }
}

/// A module's code beside its data: its `.ir.sig` and `.ir`, or the pack that `leanir` makes of both (spec 017 FR46), which doesn't open with a constant in it.
pub(super) enum Code {
    Files(Image),
    Pack(Package),
}

impl Code {
    /// That of the module whose `.olean` or own pack is at `path`, if there's some beside it.
    pub(super) fn beside(path: &Path) -> Result<Option<Code>, String> {
        let [sig, ir] = slean_base::part::Part::CODE.map(|p| p.beside(path));
        if !sig.exists() {
            return Ok(None);
        }
        let code = match slean_pack::adapter::holds_code(&ir) {
            true => Package::open(&ir).map(Code::Pack),
            false => {
                let files = Image::open_chain(&[&sig, &ir]);
                files.map(Code::Files).map_err(|e| e.to_string())
            }
        };
        code.map(Some)
    }
}

/// Each module's imports, transitively, as a bit set over the closure's modules.
pub(super) struct Reach {
    words: usize,
    bits: Vec<u64>,
}

impl Reach {
    /// From each module's direct imports; a module's imports come before it (Lean's order).
    fn new(imports: &[Vec<u32>]) -> Result<Reach, String> {
        let mut reach = Reach::none(imports.len());
        for (m, is) in imports.iter().enumerate() {
            for &i in is {
                if i as usize >= m {
                    return Err("an import comes after its importer (a cycle?)".into());
                }
                reach.goes_on(m, i as usize);
            }
        }
        Ok(reach)
    }

    fn none(modules: usize) -> Reach {
        let words = modules.div_ceil(64);
        let bits = vec![0; modules * words];
        Reach { words, bits }
    }

    /// Module `d`, which comes before `m`, is in `m`'s, and so is all that's in `d`'s.
    fn goes_on(&mut self, m: usize, d: usize) {
        let (before, rest) = self.bits.split_at_mut(m * self.words);
        Reach::puts(&mut rest[..self.words], &before[d * self.words..], d);
    }

    /// Module `d` is in `m`'s, and so is all that's in `d`'s of `of`.
    fn goes_on_by(&mut self, m: usize, d: usize, of: &Reach) {
        let mine = &mut self.bits[m * self.words..][..self.words];
        Reach::puts(mine, &of.bits[d * self.words..], d);
    }

    fn puts(mine: &mut [u64], its: &[u64], d: usize) {
        mine.iter_mut().zip(its).for_each(|(to, from)| *to |= from);
        mine[d / 64] |= 1 << (d % 64);
    }

    /// Whether module `m`'s environment holds module `d`'s constants: `d` is `m` or one of
    /// its imports.
    pub(super) fn sees(&self, m: u32, d: u32) -> bool {
        m == d || self.bits[m as usize * self.words + d as usize / 64] >> (d % 64) & 1 == 1
    }
}

/// What each module has of the others: as Lean imports them where it writes the module (`importModulesCore`, [`slean_lean::env::import_needs::Takes`]; proofs/AxiomsOnce.lean, `whole_is` and `some_is`).
pub(super) struct Sees<'a> {
    is_module: Vec<bool>,
    /// One that's no `module` has all of whatever it's over.
    over: &'a Reach,
    /// A `module` has all of what it imports by `import all`, and of what that one has all of.
    whole: Reach,
    /// It has the first part of what it imports, and of what that one shows on, by `public import`; and of what one has that it has all of.
    some: Reach,
}

impl<'a> Sees<'a> {
    fn new(
        imports: &[Vec<(u32, How)>],
        is_module: impl Fn(usize) -> bool,
        over: &'a Reach,
    ) -> Sees<'a> {
        let n = imports.len();
        let [mut public, mut whole, mut some] = [(); 3].map(|()| Reach::none(n));
        for (m, imports) in imports.iter().enumerate() {
            for &(d, how) in imports {
                let d = d as usize;
                if how.exported {
                    public.goes_on(m, d);
                }
                some.goes_on_by(m, d, &public);
                if how.all {
                    whole.goes_on(m, d);
                    some.goes_on(m, d);
                }
            }
        }
        Sees {
            is_module: (0..n).map(is_module).collect(),
            over,
            whole,
            some,
        }
    }

    /// Whether module `m` has all of module `d`, another one; or its first part; or nothing.
    fn of(&self, m: usize, d: usize) -> Option<bool> {
        let is_in = |its: &Reach| its.sees(m as u32, d as u32);
        match self.is_module[m] {
            true if is_in(&self.whole) => Some(true),
            true => is_in(&self.some).then_some(false),
            false => is_in(self.over).then_some(true),
        }
    }

    /// Whether it has the constant `c` of that one, and whether as it is, or by an axiom that stands for it.
    pub(super) fn has(&self, m: usize, d: usize, c: &Named) -> Option<bool> {
        match (self.of(m, d)?, c.shown) {
            (true, _) | (false, Shown::AsItIs) => Some(true),
            (false, Shown::ByAnAxiom) => Some(false),
            (false, Shown::No) => None,
        }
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

    /// The modules that declare `n`.
    fn modules_of(&self, n: NameId) -> impl Iterator<Item = u32> {
        let several = self.copies.get(&n).map_or(&[][..], |c| &c.at);
        let one = self.first.get(&n).filter(|_| several.is_empty());
        one.into_iter().chain(several).map(|&(m, _)| m)
    }

    /// Whether module `from`'s environment holds a copy of `n`.
    fn visible(&self, reach: &Reach, from: u32, n: NameId) -> bool {
        self.modules_of(n).any(|m| reach.sees(from, m))
    }
}

/// The proofs of the closure's theorems, which are not decoded up front: each is decoded from its
/// module's image or pack when a check needs it (its theorem's own check, or one that unfolds it), into
/// the overlay of the checker that needs it (spec 014 FR12). A proof must refer only to constants its module's environment holds,
/// as the records' terms do ([`visibility`]); a theorem held without a value (copies with
/// different proofs) has none here either.
struct ProofsAsked {
    from: Arc<Files>,
    /// Each such theorem's module, and where its proof lies, by name.
    at: FxHashMap<NameId, (u32, At)>,
    opaque: Arc<FxHashSet<NameId>>,
    sight: Arc<Sight>,
    /// With `--fresh` every constant of the closure is in the environment.
    fresh: bool,
}

impl slean_kernel::TheoremValues for ProofsAsked {
    fn value(&self, name: NameId, local: &mut slean_term::Local<'_>) -> Result<ExprId, String> {
        if self.opaque.contains(&name) {
            return Err("its copies have different proofs".into());
        }
        let &(m, p) = self.at.get(&name).ok_or("no proof of that name")?;
        let e = self.from.proof_for(local, p)?;
        if self.fresh {
            return Ok(e);
        }
        let mut refs = FxHashSet::default();
        let of = self.sight.rests_on;
        of.of_term(&*local, e, &mut FxHashSet::default(), &mut refs);
        self.sight.all(m, &refs).map(|()| e)
    }
}

/// spec 014 FR16: the closure's constants by name, read from the modules' images and packs without decoding their terms: without `--fresh`,
/// a target's checks decode only the constants they need ([`decoded_before`], [`ClosureLoader`]), not the whole closure up front.
pub(super) struct Index {
    /// Per module, its constants, in its `constants` order.
    pub(super) names: Vec<Vec<Named>>,
    /// Each name's first constant (module, index in `names`), in module order.
    pub(super) first: FxHashMap<NameId, (u32, u32)>,
    /// The others of the names that several modules declare, in the same order.
    pub(super) again: FxHashMap<NameId, Vec<(u32, u32)>>,
}

/// A constant of the closure: its name, where it lies, and where its proof does if it's a theorem.
pub(super) struct Named {
    pub(super) name: NameId,
    pub(super) at: At,
    pub(super) proof: Option<At>,
    pub(super) shown: Shown,
}

/// How the first part of its module has a constant. That's all that others see of a `module`, but by `import all`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Shown {
    /// It isn't there.
    No,
    /// By an axiom that stands for it.
    ByAnAxiom,
    AsItIs,
}

impl Shown {
    /// `first`: whether it's an axiom there, if it's there; and whether it's one.
    pub(super) fn of(first: Option<bool>, is_an_axiom: bool) -> Shown {
        match first {
            None => Shown::No,
            Some(true) if !is_an_axiom => Shown::ByAnAxiom,
            Some(_) => Shown::AsItIs,
        }
    }
}

/// The constants of module `m`, in its `constants` order: their names put into the store that `b` fills.
fn named(from: &Files, b: &mut slean_term::Builder<'_>, m: usize) -> Result<Vec<Named>, String> {
    use slean_olean::decode::tag;
    let image = match from.held[m] {
        Held::Olean(image) => image,
        Held::Pack(p, row) => {
            let all = from.packs[p].constants(b, row)?;
            let named = |c: Row| Named {
                name: c.name,
                at: At::Row(p, c.row),
                proof: c.is_theorem.then_some(At::Row(p, c.row)),
                shown: c.shown,
            };
            return Ok(all.into_iter().map(named).collect());
        }
    };
    let m = &from.closure[image];
    let img = &m.image;
    let mut sink = slean_olean::term::TermsSink(b);
    let mut dec = slean_olean::decode::Decoder::new(img, &mut sink);
    let tag_of = |c| img.ctor(c, "a ConstantInfo").map(|c| c.tag());
    // Of a module with several parts the constants of the first one, and whether each is an axiom there.
    let mut in_first = |first: &slean_olean::image::Part| {
        let its = ModuleData::read(img, first.root())?;
        let its = its.const_names.iter().zip(&its.constants);
        let is_an_axiom = |c| tag_of(c).map(|t| t == tag::AXIOM);
        let its = its.map(|(&n, &c)| Ok((dec.name(n)?, is_an_axiom(c)?)));
        its.collect::<Result<FxHashMap<NameId, bool>, slean_olean::Error>>()
    };
    let first = img.parts().first().filter(|p| p.root() != m.data.ptr);
    let in_file = |e: slean_olean::Error| e.in_file(&m.path).to_string();
    let first = first.map(&mut in_first).transpose().map_err(in_file)?;
    let mut read = |c: slean_olean::Ptr| {
        let ci = img.ctor(c, "a ConstantInfo")?;
        let v = img.ctor(ci.field(0)?, "a ConstantInfo value")?;
        let cv = img.ctor(v.field(0)?, "a ConstantVal")?;
        let name = dec.name(cv.field(0)?)?;
        let proof = match ci.tag() {
            tag::THM => Some(At::Object(image, v.field(1)?)),
            _ => None,
        };
        let shown = match &first {
            Some(first) => Shown::of(first.get(&name).copied(), ci.tag() == tag::AXIOM),
            None => Shown::AsItIs,
        };
        let at = At::Object(image, c);
        Ok(Named {
            name,
            at,
            proof,
            shown,
        })
    };
    let all = m.data.constants.iter().map(|&c| read(c));
    all.collect::<Result<_, _>>().map_err(in_file)
}

/// The constants `these` of module `m`, put into the store that `b` fills, each with what's made of its proof if it's a theorem.
fn decoded(
    from: &Files,
    b: &mut slean_term::Builder<'_>,
    m: usize,
    these: impl Iterator<Item = (At, Proof)>,
) -> Result<Vec<Result<Decoded, String>>, String> {
    let image = match from.held[m] {
        Held::Olean(image) => image,
        Held::Pack(p, _) => {
            let row = |(at, proof)| match at {
                At::Row(_, row) => (row, proof),
                At::Object(..) => unreachable!("a module's constants lie where it does"),
            };
            return from.packs[p].decoded(b, these.map(row));
        }
    };
    let m = &from.closure[image];
    let mut sink = slean_olean::term::TermsSink(b);
    let mut dec = slean_olean::decode::Decoder::new(&m.image, &mut sink);
    let mut visited = FxHashSet::default();
    let mut one = |at, proof| {
        let At::Object(_, c) = at else {
            unreachable!("a module's constants lie where it does");
        };
        let (ci, left) = dec.constant_opts(c, proof == Proof::Here)?;
        let mut k = slean_olean::decls::to_kernel(ci)?;
        let mut named = None;
        if let Some(p) = left {
            if proof == Proof::Named {
                let mut names = Vec::new();
                visited.clear();
                dec.const_refs(p, &mut visited, &mut names)?;
                named = Some(once(names));
            }
            if let ConstantInfo::Thm(t) = &mut k {
                t.value = ExprId::NONE;
            }
        }
        Ok((k, named))
    };
    let said = |e: slean_olean::Error| e.in_file(&m.path).to_string();
    let one = |(at, proof)| one(at, proof).map_err(said);
    Ok(these.map(one).collect())
}

/// What of the closure is decoded before the checks ([`decoded_before`]).
struct Before {
    store: Frozen,
    /// Per module, those of its constants that the environment holds, in their order: of a checked module all, a theorem without its proof
    /// (`ExprId::NONE`); of the others the copies of what several modules declare.
    infos: Vec<Vec<ConstantInfo>>,
    /// Per module that is checked, the constants that each proof left out names, by the theorem's place in `infos`.
    proof_refs: Vec<FxHashMap<u32, Vec<NameId>>>,
    /// Per module that isn't, its constants that a checked one names, without their proofs, or why one can't be read: what [`ClosureLoader`]
    /// gives to each check that asks for them.
    named: Vec<Vec<(NameId, Result<ConstantInfo, String>)>>,
    rests_on: RestsOn,
    index: Index,
}

/// spec 014 FR16: the closure's names ([`Index`]), every constant of a module that is `checked`, and of the others those that a checked one names
/// and the copies of a name several modules declare, with their proofs, for [`Owners`] to compare them.
fn decoded_before(from: &Files, checked: &[bool]) -> Result<Before, No> {
    let store = slean_term::Store::new();
    let exprs = from.packs.iter().map(Package::exprs);
    store.reserve_exprs(exprs.fold(lazy_exprs_estimate(&from.closure), u32::saturating_add));
    let n = from.held.len();
    let names = slean_base::desks::each_with(
        n,
        || store.builder(),
        |b, m| {
            let its = named(from, b, m)?;
            // spec 014 FR90 (of `.olean` files [`agrees`] has asked it)
            let mut once = FxHashSet::default();
            match its.iter().find(|c| checked[m] && !once.insert(c.name)) {
                Some(c) => {
                    let (path, name) = (from.path(m).display(), b.name_to_string(c.name));
                    Err(No::Altered(format!(
                        "{path}: the constant {name} is listed twice"
                    )))
                }
                None => Ok(its),
            }
        },
    );
    let names: Vec<Vec<Named>> = names.into_iter().collect::<Result<_, No>>()?;
    let mut first: FxHashMap<NameId, (u32, u32)> = FxHashMap::default();
    let mut again: FxHashMap<NameId, Vec<(u32, u32)>> = FxHashMap::default();
    for (m, cs) in (0..).zip(&names) {
        for (i, c) in (0..).zip(cs) {
            if *first.entry(c.name).or_insert((m, i)) != (m, i) {
                again.entry(c.name).or_default().push((m, i));
            }
        }
    }
    // The checked modules' constants, and which of the others' they rest on: by their module and their place there.
    let rests_on = RestsOn::new(&mut store.builder(), |n| first.contains_key(&n));
    let all = checked.iter().all(|c| *c);
    let wanted = names
        .iter()
        .map(|cs| cs.iter().map(|_| AtomicBool::new(false)));
    let wanted: Vec<Vec<AtomicBool>> = wanted.map(Iterator::collect).collect();
    let its = slean_base::desks::each_with(
        n,
        || store.builder(),
        |b, m| -> Result<Vec<Decoded>, String> {
            if !checked[m] {
                return Ok(Vec::new());
            }
            let proof = |c: &Named| match again.contains_key(&c.name) {
                true => Proof::Here,
                false => Proof::Named,
            };
            let these = names[m].iter().map(|c| (c.at, proof(c)));
            let its: Vec<Decoded> = decoded(from, b, m, these)?
                .into_iter()
                .collect::<Result<_, _>>()?;
            if all {
                return Ok(its);
            }
            let (mut visited, mut refs) = (FxHashSet::default(), FxHashSet::default());
            for (c, named) in &its {
                refs.extend(named.iter().flatten());
                rests_on.of(b, c, &mut visited, &mut refs);
            }
            for n in &refs {
                if let Some(&(m, i)) = first.get(n) {
                    wanted[m as usize][i as usize].store(true, Ordering::Relaxed);
                }
            }
            Ok(its)
        },
    );
    type Others = (Vec<Decoded>, Vec<(NameId, Result<ConstantInfo, String>)>);
    let others = slean_base::desks::each_with(
        n,
        || store.builder(),
        |b, m| -> Result<Others, String> {
            if checked[m] {
                return Ok(Others::default());
            }
            let (copies, others): (Vec<_>, Vec<_>) = names[m]
                .iter()
                .zip(&wanted[m])
                .map(|(c, wanted)| (c, wanted.load(Ordering::Relaxed)))
                .filter(|(c, wanted)| *wanted || again.contains_key(&c.name))
                .map(|(c, _)| c)
                .partition(|c| again.contains_key(&c.name));
            let here = copies.iter().map(|c| (c.at, Proof::Here));
            let left = others.iter().map(|c| (c.at, Proof::Left));
            let copies = decoded(from, b, m, here)?
                .into_iter()
                .collect::<Result<_, _>>()?;
            let left = decoded(from, b, m, left)?
                .into_iter()
                .map(|c| c.map(|(c, _)| c));
            Ok((copies, others.iter().map(|c| c.name).zip(left).collect()))
        },
    );
    let (mut infos, mut proof_refs, mut named) = (Vec::new(), Vec::new(), Vec::new());
    for (its, others) in its.into_iter().zip(others) {
        let (mut its, (copies, others)) = (its?, others?);
        its.extend(copies);
        let refs = (0..)
            .zip(&mut its)
            .filter_map(|(i, (_, named))| Some((i, named.take()?)));
        proof_refs.push(refs.collect());
        infos.push(its.into_iter().map(|(c, _)| c).collect());
        named.push(others);
    }
    Ok(Before {
        store: store.freeze(),
        infos,
        proof_refs,
        named,
        rests_on,
        index: Index {
            names,
            first,
            again,
        },
    })
}

/// Which constants the environment of each module holds.
struct Sight {
    rests_on: RestsOn,
    owners: Arc<Owners>,
    reach: Arc<Reach>,
}

impl Sight {
    /// `k`, a constant of module `m` whose terms are `t`'s, if all that it rests on is in the module's environment: else why it isn't taken.
    fn sees(&self, t: &impl Terms, m: u32, k: ConstantInfo) -> Result<ConstantInfo, String> {
        let (mut visited, mut refs) = (FxHashSet::default(), FxHashSet::default());
        self.rests_on.of(t, &k, &mut visited, &mut refs);
        self.all(m, &refs).map(|()| k)
    }

    /// Whether the environment of module `m` holds a constant named `n`.
    fn holds(&self, m: u32, n: NameId) -> bool {
        self.owners.visible(&self.reach, m, n)
    }

    /// Whether it holds all of `refs`: else what's said of the one that rests on them.
    fn all(&self, m: u32, refs: &FxHashSet<NameId>) -> Result<(), String> {
        match refs.iter().all(|&n| self.holds(m, n)) {
            true => Ok(()),
            false => Err("a constant its module's environment does not hold".into()),
        }
    }
}

/// spec 014 FR16: without `--fresh`, the constants of the closure a target's checks name that
/// its environment does not hold (the closure's other modules': the targets' imports): those that
/// a target names itself, decoded before the checks, and any other from its module's image or
/// pack into the checker's overlay when a check first names it. It's the copy the environment of
/// the closure holds (the first, [`Index::first`]), its theorem's proof left out ([`ProofsAsked`]
/// has it). As every record's terms ([`visibility`]), what a loaded constant names must be in its
/// module's environment: else the check declines.
struct ClosureLoader {
    from: Arc<Files>,
    index: Arc<Index>,
    /// What [`ClosureLoader::load`] says of the constants that a target names, whichever check asks.
    named: Arc<FxHashMap<NameId, Result<ConstantInfo, String>>>,
    /// The names the environment's records declare: never loaded.
    held: Arc<FxHashSet<NameId>>,
    sight: Arc<Sight>,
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
        if let Some(said) = self.named.get(&name) {
            return said.clone().map(Some);
        }
        let Some(&(m, i)) = self.index.first.get(&name) else {
            return Ok(None);
        };
        let at = self.index.names[m as usize][i as usize].at;
        let k = self.from.constant_for(local, at)?;
        self.sight.sees(&*local, m, k).map(Some)
    }
}

/// The copies the reference checks besides the first ones, which the first check covers: with
/// `fresh`, the copy `finalizeImport` keeps (the last); without, a target's copy when no other
/// copy is in the environment of its imports (`Replay` skips it otherwise). A copy with the
/// first one's proof is the first one's check, in its module's environment (the visibility
/// comparison sees to that), so only the first must be checked, also outside the targets
/// (the second result); one with another proof is checked by a pass of its own (the first
/// result: per pass, (theorem, index of its copy)). And each that the reference passes over and that has to be right all the same (`by_own_proof`, [`super::lists::Right`]).
fn extra_copies(
    owners: &Owners,
    reach: &Reach,
    is_target: &[bool],
    fresh: bool,
    by_own_proof: &super::lists::Copies,
) -> (Vec<Vec<(NameId, usize)>>, FxHashSet<NameId>) {
    let mut passes: Vec<Vec<(NameId, usize)>> = Vec::new();
    let mut first_too = FxHashSet::default();
    for (&n, c) in &owners.copies {
        let says = |j: usize| by_own_proof.contains(&(n, c.at[j].0));
        let checked: Vec<usize> = if fresh {
            let last = c.at.len() - 1;
            (1..=last).filter(|&j| j == last || says(j)).collect()
        } else {
            (1..c.at.len())
                .filter(|&j| {
                    let (m, _) = c.at[j];
                    says(j)
                        || is_target[m as usize]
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
    (proof_refs, rests_on): (&[FxHashMap<u32, Vec<NameId>>], &RestsOn),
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
        let mut unknown = None;
        for (c, &(m, i)) in own.iter().zip(these) {
            let left_out = matches!(c, ConstantInfo::Thm(t) if t.value == ExprId::NONE);
            if left_out && !proof_refs[m as usize].contains_key(&i) {
                let name = store.name_to_string(c.name());
                let what = "has a proof of which nobody says what it names";
                unknown.get_or_insert_with(|| No::Unknown(format!("{name} {what}")));
            }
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
            let mut names: FxHashSet<NameId> = proof(c).collect();
            rests_on.of(store, of(c), &mut visited, &mut names);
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
    let own = slean_base::desks::each(with_a_copy.len(), |k| {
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

/// Every record (of `only`, or all) rests only on constants its module's environment holds ([`RestsOn`]),
/// and a theorem several modules declare does so from each of them: all its terms when the
/// copies have one proof, its type otherwise (`Err((record, constant, module))`). Of several constants that a module doesn't hold the error has the one
/// that comes first by its name (spec 010 FR81). The fast kernel itself sees every earlier record of the
/// closure, its module's imports or not.
fn visibility(
    store: &Frozen,
    decls: &DeclsOfModules,
    sight: &Sight,
    only: Option<&[usize]>,
) -> Result<(), (usize, NameId, u32)> {
    let (rests_on, owners) = (&sight.rests_on, &sight.owners);
    let all: Vec<usize>;
    let ks = match only {
        Some(ks) => ks,
        None => {
            all = (0..decls.len()).collect();
            &all
        }
    };
    let blocked = |refs: &FxHashSet<NameId>, from: u32| {
        let unseen = refs.iter().filter(|&&n| !sight.holds(from, n));
        // order: a name's text; two of one text are reported alike
        unseen.copied().min_by_key(|&n| store.name_to_string(n))
    };
    slean_base::desks::each_with(
        ks.len(),
        || (FxHashSet::<u32>::default(), FxHashSet::<NameId>::default()),
        |state, j| {
            let (visited, refs) = state;
            let k = ks[j];
            let (d, module) = decls.at(k);
            refs.clear();
            for c in &d.constants() {
                rests_on.of(store, c, visited, refs);
            }
            visited.clear();
            if let Some(n) = blocked(refs, module) {
                return Err((k, n, module));
            }
            if let ExportDecl::Constant(c @ ConstantInfo::Thm(_)) = d
                && let Some(copies) = owners.copies.get(&c.name())
            {
                if !copies.same_proof {
                    refs.clear();
                    rests_on.of_term(store, c.cval().ty, visited, refs);
                    visited.clear();
                }
                for &(m, _) in &copies.at {
                    if let Some(n) = blocked(refs, m) {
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
    use slean_term::{ExprView, LevelView, NatValue, Store, TermsMut};

    /// Records, each with its module.
    fn of_modules(all: impl IntoIterator<Item = (u32, ExportDecl)>) -> DeclsOfModules {
        let mut decls = DeclsOfModules::default();
        for (m, d) in all {
            decls.extend(m, vec![d]);
        }
        decls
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

    /// spec 014 FR112: what a module has of each other one is what Lean's import gives it where the module is written, whatever comes by how many ways ([`slean_lean::env::import_needs`]).
    #[test]
    fn a_module_sees_what_an_import_gives_it() {
        use lean_types::lean::environment::OLeanLevel;
        use slean_lean::env::import_needs::{Asks, Takes};
        // Of each module what's taken of it, by all ways from `m` (`importModulesCore`).
        fn takes(imports: &[Vec<(u32, How)>], m: usize, is_module: bool) -> Vec<Option<Takes>> {
            let level = match is_module {
                true => OLeanLevel::Exported,
                false => OLeanLevel::Private,
            };
            let asks = Asks {
                level,
                signatures: false,
            };
            let mut met = vec![None; imports.len()];
            let mut open = vec![(m, Takes::at_first(is_module))];
            while let Some((of, above)) = open.pop() {
                for &(d, how) in &imports[of] {
                    let Some(takes) = above.below(how, asks).filter(|t| t.data) else {
                        continue;
                    };
                    let met = &mut met[d as usize];
                    let now = met.map_or(takes, |before: Takes| before.and(takes));
                    if *met != Some(now) {
                        *met = Some(now);
                        open.push((d as usize, takes));
                    }
                }
            }
            met
        }
        let mut random = slean_base::random::Random::new(112);
        let mut seen = [0; 3];
        for _ in 0..400 {
            let n = 2 + random.below(9u32);
            let is_module: Vec<bool> = (0..n).map(|_| random.chance(3, 4)).collect();
            let mut import = |d| {
                let [all, exported, meta] = [(); 3].map(|()| random.chance(1, 2));
                let how = How {
                    all,
                    exported,
                    meta,
                };
                random.chance(2, 5).then_some((d, how))
            };
            let imports = (0..n).map(|m| (0..m).filter_map(&mut import).collect());
            let imports: Vec<Vec<(u32, How)>> = imports.collect();
            let of = |its: &Vec<(u32, How)>| its.iter().map(|i| i.0).collect();
            let over = Reach::new(&imports.iter().map(of).collect::<Vec<_>>()).expect("in order");
            let sees = Sees::new(&imports, |m| is_module[m], &over);
            for m in 0..n as usize {
                let takes = takes(&imports, m, is_module[m]);
                for d in (0..n as usize).filter(|d| *d != m) {
                    let is = takes[d].map(|takes| takes.all);
                    assert_eq!(sees.of(m, d), is, "{m} of {d}: {imports:?} {is_module:?}");
                    seen[is.map_or(0, |all| 1 + usize::from(all))] += 1;
                }
            }
        }
        assert!(seen.iter().all(|n| *n > 1000), "{seen:?}");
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
        let none = Default::default();
        // Module 1's copy: no other copy in its imports, so checked; another proof, so a pass.
        let (passes, first) = extra_copies(&other, &reach, &targets, false, &none);
        assert_eq!(passes, vec![vec![(k.t, 1)]]);
        assert!(first.is_empty());
        let (passes, first) = extra_copies(&same, &reach, &targets, false, &none);
        assert!(passes.is_empty() && first.contains(&k.t));
        // Only module 0 a target: module 1's copy is not checked.
        let (passes, first) =
            extra_copies(&other, &reach, &[true, false, true, true], false, &none);
        assert!(passes.is_empty() && first.is_empty());
        // `--fresh`: the last copy.
        let (passes, _) = extra_copies(&other, &reach, &targets, true, &none);
        assert_eq!(passes, vec![vec![(k.t, 1)]]);
        // spec 014 FR112: one by whose own proof a list goes, though it's no target's, or not the last one.
        let own = [(k.t, 1)].into_iter().collect();
        let (passes, first) = extra_copies(&other, &reach, &[true, false, true, true], false, &own);
        assert_eq!(passes, vec![vec![(k.t, 1)]]);
        assert!(first.is_empty());
        let (_, first) = extra_copies(&same, &reach, &[false; 4], false, &own);
        assert!(first.contains(&k.t));
    }

    /// What `visibility` goes by, for the constants of `infos` and imports as `reach` has them.
    fn sight(store: &Frozen, infos: &[Vec<ConstantInfo>], reach: Reach) -> Sight {
        let owners = Owners::of(store, infos, |_, _, _| String::new()).unwrap();
        let rests_on = RestsOn::new(&mut store.local(), |n| owners.first.contains_key(&n));
        Sight {
            rests_on,
            owners: Arc::new(owners),
            reach: Arc::new(reach),
        }
    }

    /// spec 014 FR16: a declaration holding a literal needs the literal's type in its module's environment, wherever that is declared.
    #[test]
    fn a_literal_needs_its_type() {
        let store = Store::new();
        let mut bld = store.builder();
        let zero = bld.intern_level(LevelView::Zero);
        let prop = bld.intern_expr(ExprView::Sort(zero));
        let number = bld.intern_expr(ExprView::Nat(NatValue::Small(5)));
        let text = bld.intern_str("text");
        let text = bld.intern_expr(ExprView::Str(text));
        let [t, nat, string] = ["t", "Nat", "String"].map(|n| bld.mk_name_from_dotted(n));
        let store = store.freeze();
        // Module 0 declares `Nat`, module 1 `String`; module 2 imports the first, 3 the second, 4 none.
        let of = |m: u32, e: ExprId| {
            let mut infos = vec![vec![axiom(nat, prop)], vec![axiom(string, prop)]];
            infos.resize(5, vec![]);
            infos[m as usize].push(thm(t, prop, e));
            let reach = Reach::new(&[vec![], vec![], vec![0], vec![1], vec![]]).unwrap();
            let decls = of_modules([(m, ExportDecl::Constant(thm(t, prop, e)))]);
            visibility(&store, &decls, &sight(&store, &infos, reach), None)
        };
        for (e, its, sees) in [(number, nat, [0, 2]), (text, string, [1, 3])] {
            for m in 0..5 {
                let want = if sees.contains(&m) {
                    Ok(())
                } else {
                    Err((0, its, m))
                };
                assert_eq!(of(m, e), want, "module {m}");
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
        for (proof, ok) in [(k.a.1, true), (k.b.1, false)] {
            let infos = infos(proof);
            let one = |cs: &Vec<ConstantInfo>| ExportDecl::Constant(cs[0].clone());
            let decls = of_modules((0..).zip(infos.iter().map(one)));
            let reach = Reach::new(&[vec![], vec![], vec![0]]).unwrap();
            let r = visibility(&k.store, &decls, &sight(&k.store, &infos, reach), None);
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
            let decls = of_modules([(1, ExportDecl::Constant(infos[1][0].clone()))]);
            let reach = Reach::new(&[vec![], vec![]]).unwrap();
            let r = visibility(&store, &decls, &sight(&store, &infos, reach), None);
            assert_eq!(r, Err((0, first, 1)), "back: {back}");
        }
    }
}
