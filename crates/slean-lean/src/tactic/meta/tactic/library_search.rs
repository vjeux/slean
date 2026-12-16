//! `Lean.Meta.Tactic.LibrarySearch` (`Lean/Meta/Tactic/LibrarySearch.lean`): the search behind
//! `exact?` and `apply?`: candidate lemmas from the lazy discrimination tree, tried in order with
//! speculation aborted when heartbeats run low.
//!
//! Not ported (the compiled originals run): the discrimination tree initialization (`addImport`,
//! `libSearchFindDecls`, `getStarLemmas`).

use crate::core::rt::trace::{default_trace_result, with_trace_node};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Nat, Obj, Value};
use lean_types::init::meta::defs::{ApplyConfig, ApplyConfigApi, ApplyNewGoals};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::{Exception, ExceptionView};
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::metavar_context::MetavarContext;
use lean_types::monad::{MetaFamily, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Prod};

static TRACE_LIBRARY_SEARCH: LeanStatic<Name> = LeanStatic::new();
static NAME_IFF_MP: LeanStatic<Name> = LeanStatic::new();
static NAME_IFF_MPR: LeanStatic<Name> = LeanStatic::new();
static NAME_IFF: LeanStatic<Name> = LeanStatic::new();
static NAME_TRUE: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    TRACE_LIBRARY_SEARCH.set(dotted(&["Tactic", "librarySearch"]));
    NAME_IFF_MP.set(dotted(&["Iff", "mp"]));
    NAME_IFF_MPR.set(dotted(&["Iff", "mpr"]));
    NAME_IFF.set(dotted(&["Iff"]));
    NAME_TRUE.set(dotted(&["True"]));
}

pub use lean_types::lean::meta::tactic::library_search::DeclMod;

lean_obj::global! {
    /// `ext : IO.Ref (Option (LazyDiscrTree (Name × DeclMod)))` (private): the process-global tree
    /// of imported candidates.
    pub static LIB_SEARCH_EXT: lean_obj::Obj =
        "l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_ext";
    /// `starLemmasExt : IO.Ref (Option (Array (Name × DeclMod)))` (private): the star-indexed
    /// lemmas the tree drops.
    pub static STAR_LEMMAS_EXT: lean_obj::Obj =
        "l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_starLemmasExt";
}

/// `Name.isMetaprogramming n`: rooted at `Lean`, or with a `Tactic`, `Linter`, `Simproc` or
/// `Meta` component.
pub(crate) fn name_is_metaprogramming(n: &Name) -> bool {
    use lean_types::init::prelude::NameView;
    let mut comps: Vec<String> = Vec::new();
    let mut cur = n.clone();
    loop {
        let next = match cur.view() {
            NameView::Anonymous => break,
            NameView::Str { pre, str, .. } => {
                comps.push(str.as_str().to_string());
                pre.clone()
            }
            NameView::Num { pre, .. } => {
                comps.push(String::new());
                pre.clone()
            }
            _ => break,
        };
        cur = next;
    }
    comps.reverse();
    comps.first().is_some_and(|c| c == "Lean")
        || comps
            .iter()
            .any(|c| c == "Tactic" || c == "Linter" || c == "Simproc" || c == "Meta")
}

/// `addImport name c` (private): an imported declaration's candidate entries, none for a deprecated
/// or metaprogramming one; its statement's conclusion keyed (`InitEntry.fromExpr`), plus the `mp`
/// and `mpr` sub-entries of an `Iff`.
fn add_import(
    m: &mut MetaM<'_>,
    name: &Name,
    c: lean_types::lean::environment::AsyncConstantInfo,
) -> MetaResult<LArray<Obj>> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::meta::lazy_discr_tree::{InitEntryApi as _, KeyView};
    // Don't report deprecated lemmas.
    if crate::elab::linter::deprecated::is_deprecated(&m.inner().env(), name) {
        return Ok(LArray::new());
    }
    // Don't report lemmas from metaprogramming namespaces.
    if name_is_metaprogramming(name) {
        return Ok(LArray::new());
    }
    // Only the signature is needed; this avoids blocking on async theorem bodies (lean4#13705).
    let ty = crate::env::environment::aci_to_constant_val(c)
        .r#type()
        .clone();
    let value = |d: DeclMod| {
        Prod::<Name, lean_types::Boxed<DeclMod>>::new(name.clone(), lean_types::Boxed::new(d))
            .into_obj()
    };
    m.forall_telescope(ty, true, |m, _, ty| {
        let e = crate::meta::lazy_discr_tree::init_entry_from_expr(m, &ty, value(DeclMod::None))?;
        let is_iff = match e.key().view() {
            KeyView::Const { a0, a1 } => {
                calls::name_beq(a0, NAME_IFF.get()) && *a1 == lean_obj::Nat::small(2)
            }
            _ => false,
        };
        let mut a = vec![e.clone().into_obj()];
        if is_iff {
            a.push(
                crate::meta::lazy_discr_tree::init_entry_mk_sub_entry(
                    m,
                    &e,
                    0,
                    value(DeclMod::Mp),
                )?
                .into_obj(),
            );
            a.push(
                crate::meta::lazy_discr_tree::init_entry_mk_sub_entry(
                    m,
                    &e,
                    1,
                    value(DeclMod::Mpr),
                )?
                .into_obj(),
            );
        }
        Ok(LArray::from_vec(a))
    })
}

/// `libSearchFindDecls ty`: the candidates `ty`'s discrimination-tree keys find among the module's
/// and the imports' declarations (`.star` and `Eq * * *` dropped, the dropped entries saved in
/// `starLemmasExt`).
pub fn lib_search_find_decls(
    m: &mut MetaM<'_>,
    ty: Expr,
) -> MetaResult<LArray<Prod<Name, lean_types::Boxed<DeclMod>>>> {
    let add = Closure::from_monadic_fn::<MetaFamily>(2, |m, mut args| {
        let c = lean_types::lean::environment::AsyncConstantInfo::from_obj(
            args.pop().expect("two arguments"),
        );
        let name = Name::from_obj(args.pop().expect("two arguments"));
        add_import(m, &name, c)
            .map(|a| a.into_obj())
            .map_err(|e| e.into_obj())
    })
    .into_obj();
    // `droppedKeys` (Rewrites' are the same keys).
    let dropped_keys = crate::tactic::meta::tactic::rewrites::dropped_keys();
    let r =
        crate::meta::exact_index::with_role("Lean.Meta.LibrarySearch.libSearchFindDecls", || {
            crate::meta::lazy_discr_tree::find_matches(
                m,
                LIB_SEARCH_EXT.get(),
                &add,
                &dropped_keys,
                // `constantsPerImportTask`
                &lean_obj::Nat::small(6500),
                &lean_types::Option::some(STAR_LEMMAS_EXT.get().clone()),
                &ty,
            )
        })?;
    Ok(LArray::from_obj(r.into_obj()))
}

/// `getStarLemmas`: the star-indexed lemmas, computed with the imports' tree when not yet there
/// (by searching for `True`).
pub fn get_star_lemmas(
    m: &mut MetaM<'_>,
) -> MetaResult<LArray<Prod<Name, lean_types::Boxed<DeclMod>>>> {
    let r: lean_obj::monad::LeanRef<
        lean_types::Option<LArray<Prod<Name, lean_types::Boxed<DeclMod>>>>,
    > = lean_obj::monad::LeanRef::new(STAR_LEMMAS_EXT.get().clone())
        .expect("starLemmasExt: an IO.Ref");
    if let Some(lemmas) = r.get().get().cloned() {
        return Ok(lemmas);
    }
    let _ = lib_search_find_decls(
        m,
        Expr::r#const(NAME_TRUE.get().clone(), lean_types::List::nil()),
    )?;
    Ok(r.get().get().cloned().unwrap_or_else(LArray::new))
}

/// `Candidate`: `((goal, mctx), (name, mod))`.
pub type Candidate = Prod<Prod<MVarId, MetavarContext>, Prod<Name, lean_types::Boxed<DeclMod>>>;

fn candidate_parts(c: &Candidate) -> (MVarId, MetavarContext, Name, DeclMod) {
    use lean_types::BoxedApi;
    let (gm, nm) = (c.fst(), c.snd());
    (
        gm.fst().clone(),
        gm.snd().clone(),
        nm.fst().clone(),
        nm.snd().get(),
    )
}

fn call_meta(m: &mut MetaM<'_>, f: &Obj, args: Vec<Obj>) -> MetaResult<Obj> {
    Closure::from_obj(f.clone())
        .call(m, args)
        .map_err(Exception::from_obj)
}

fn failed<T>(m: &mut MetaM<'_>) -> MetaResult<T> {
    throw_error(m, calls::string_to_message_data("failed"))
}

/// `mkHeartbeatCheck leavePercent`: whether fewer than `leavePercent`% of the heartbeats left now
/// remain (never, without a heartbeat limit).
pub fn mk_heartbeat_check(
    m: &mut MetaM<'_>,
    leave_percent: &Nat,
) -> MetaResult<Box<dyn Fn(&mut MetaM<'_>) -> MetaResult<bool>>> {
    let max_hb = calls::nat_to_usize(&crate::data::util::heartbeats::get_max_heartbeats(
        m.inner_mut(),
    )?);
    let remaining = calls::nat_to_usize(&crate::data::util::heartbeats::get_remaining_heartbeats(
        m.inner_mut(),
    )?);
    let threshold = remaining * calls::nat_to_usize(leave_percent) / 100;
    if max_hb == 0 {
        return Ok(Box::new(|_| Ok(false)));
    }
    Ok(Box::new(move |m| {
        let now = calls::nat_to_usize(&crate::data::util::heartbeats::get_remaining_heartbeats(
            m.inner_mut(),
        )?);
        Ok(now < threshold)
    }))
}

/// `abortSpeculation`.
pub fn abort_speculation<T>() -> MetaResult<T> {
    Err(Exception::internal(
        crate::lean_globals::lean::meta::tactic::library_search::ABORT_SPECULATION_ID
            .get()
            .clone(),
        <lean_types::lean::data::kv_map::KVMap as lean_types::lean::data::kv_map::KVMapApi>::mk(
            List::nil(),
        ),
    ))
}

/// `isAbortSpeculation e`.
pub fn is_abort_speculation(e: &Exception) -> bool {
    match e.view() {
        ExceptionView::Internal { id, .. } => {
            calls::nat_to_usize(
                lean_types::lean::internal_exception_id::InternalExceptionIdApi::idx(id),
            ) == calls::nat_to_usize(
                lean_types::lean::internal_exception_id::InternalExceptionIdApi::idx(
                    crate::lean_globals::lean::meta::tactic::library_search::ABORT_SPECULATION_ID
                        .get(),
                ),
            )
        }
        _ => false,
    }
}

/// `interleaveWith f x g y`: alternately from both, the rest of the longer after.
fn interleave<T: Clone>(x: Vec<T>, y: Vec<T>) -> Vec<T> {
    let n = x.len().min(y.len());
    let mut res = Vec::with_capacity(x.len() + y.len());
    for i in 0..n {
        res.push(x[i].clone());
        res.push(y[i].clone());
    }
    if x.len() > n {
        res.extend(x[n..].iter().cloned());
    } else {
        res.extend(y[n..].iter().cloned());
    }
    res
}

fn mk_candidate(
    goal: &MVarId,
    mctx: &MetavarContext,
    e: &Prod<Name, lean_types::Boxed<DeclMod>>,
) -> Candidate {
    Prod::new(Prod::new(goal.clone(), mctx.clone()), e.clone())
}

/// `librarySearchSymm searchFn goal`: the candidates for the goal, interleaved with those for its
/// symmetric version (in their own metavariable context).
pub fn library_search_symm(
    m: &mut MetaM<'_>,
    search_fn: &Obj,
    goal: &MVarId,
) -> MetaResult<Vec<Candidate>> {
    let tgt = crate::tactic::meta::tactic::util::get_type(m, goal)?;
    let l1 = LArray::<Prod<Name, lean_types::Boxed<DeclMod>>>::from_obj(call_meta(
        m,
        search_fn,
        vec![tgt.into_obj()],
    )?);
    let core_mctx = m.mctx();
    // `observing? goal.applySymm`.
    let saved = m.save_state()?;
    let symm = lean_obj::except::try_catch(
        m,
        |m| crate::tactic::meta::tactic::symm::mvar_apply_symm(m, goal).map(Some),
        |m, _| {
            m.restore(&saved)?;
            Ok(None)
        },
    )?;
    match symm {
        Some(symm_goal) => {
            let ty = crate::tactic::meta::tactic::util::get_type(m, &symm_goal)?;
            let new_type = m.instantiate_mvars(ty);
            let l2 = LArray::<Prod<Name, lean_types::Boxed<DeclMod>>>::from_obj(call_meta(
                m,
                search_fn,
                vec![new_type.into_obj()],
            )?);
            let symm_mctx = m.mctx();
            m.set_mctx(core_mctx.clone());
            let x: Vec<Candidate> = l1
                .iter()
                .map(|e| mk_candidate(goal, &core_mctx, e))
                .collect();
            let y: Vec<Candidate> = l2
                .iter()
                .map(|e| mk_candidate(&symm_goal, &symm_mctx, e))
                .collect();
            Ok(interleave(x, y))
        }
        None => Ok(l1
            .iter()
            .map(|e| mk_candidate(goal, &core_mctx, e))
            .collect()),
    }
}

/// `mkLibrarySearchLemma lem mod`.
pub fn mk_library_search_lemma(m: &mut MetaM<'_>, lem: &Name, md: DeclMod) -> MetaResult<Expr> {
    let lem = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(m, lem.clone())?;
    let iff = match md {
        DeclMod::None => return Ok(lem),
        DeclMod::Mp => NAME_IFF_MP.get().clone(),
        DeclMod::Mpr => NAME_IFF_MPR.get().clone(),
    };
    let f = Closure::from_monadic_fn_local::<MetaFamily>(1, move |m, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        calls::mk_app_m(m, &iff, &[e])
            .map(|e| e.into_obj())
            .map_err(|e| e.into_obj())
    });
    crate::meta::basic_misc::exports::map_forall_telescope(m, f.into_obj(), lem)
}

/// `librarySearchLemma cfg act allowFailure cand`.
fn library_search_lemma(
    m: &mut MetaM<'_>,
    cfg: &ApplyConfig,
    act: &Obj,
    allow_failure: &Obj,
    cand: &Candidate,
) -> MetaResult<List<MVarId>> {
    let (goal, mctx, name, md) = candidate_parts(cand);
    let pp_mod = match md {
        DeclMod::None => "",
        DeclMod::Mp => " with mp",
        DeclMod::Mpr => " with mpr",
    };
    let msg = m!(
        "trying ",
        name.clone(),
        calls::string_to_message_data(pp_mod),
        " "
    );
    with_trace_node(
        m,
        TRACE_LIBRARY_SEARCH.get(),
        default_trace_result,
        move |_, _| Ok(msg),
        |m| {
            m.set_mctx(mctx);
            let lem = mk_library_search_lemma(m, &name, md)?;
            let new_goals = crate::tactic::meta::tactic::apply::apply(m, &goal, lem, cfg, None)?;
            lean_obj::except::try_catch(
                m,
                |m| {
                    call_meta(m, act, vec![new_goals.clone().into_obj()])
                        .map(List::<MVarId>::from_obj)
                },
                |m, _| {
                    let ok = call_meta(m, allow_failure, vec![goal.clone().into_obj()])?;
                    if ok.unbox() == Some(1) {
                        Ok(new_goals.clone())
                    } else {
                        failed(m)
                    }
                },
            )
        },
        true,
        "",
    )
}

/// `tryOnEach act candidates collectAll`: `none` once a candidate closes the goal (unless
/// `collectAll`), else the remaining goals of each candidate that applied, with its context.
pub fn try_on_each(
    m: &mut MetaM<'_>,
    act: &mut dyn FnMut(&mut MetaM<'_>, &Candidate) -> MetaResult<List<MVarId>>,
    candidates: &[Candidate],
    collect_all: bool,
) -> MetaResult<Option<Vec<(List<MVarId>, MetavarContext)>>> {
    let mut a = Vec::new();
    let s = m.save_state()?;
    for c in candidates {
        let r = lean_obj::except::try_catch(m, |m| act(m, c).map(Ok), |_, e| Ok(Err(e)))?;
        match r {
            Err(e) => {
                m.restore(&s)?;
                if is_abort_speculation(&e) {
                    break;
                }
            }
            Ok(remaining) => {
                if remaining.iter().next().is_none() && !collect_all {
                    return Ok(None);
                }
                let ctx = m.mctx();
                m.restore(&s)?;
                a.push((remaining, ctx));
            }
        }
    }
    Ok(Some(a))
}

/// `librarySearch' goal tactic allowFailure leavePercentHeartbeats includeStar collectAll`.
pub fn library_search(
    m: &mut MetaM<'_>,
    goal: &MVarId,
    tactic: &Obj,
    allow_failure: &Obj,
    leave_percent: &Nat,
    include_star: bool,
    collect_all: bool,
) -> MetaResult<Option<Vec<(List<MVarId>, MetavarContext)>>> {
    let goal2 = goal.clone();
    // `ExceptToTraceResult ε (Option α)`: `none` (a goal closed) is a failure (❌), as in Lean.
    with_trace_node(
        m,
        TRACE_LIBRARY_SEARCH.get(),
        crate::core::rt::trace::option_trace_result,
        move |m, _| {
            let ty = crate::tactic::meta::tactic::util::get_type(m, &goal2)?;
            Ok(m!(ty))
        },
        |m| {
            // `profileitM Exception "librarySearch" (← getOptions)`: with the profiler on, the
            // search's time is reported under its own category, as in Lean.
            use crate::core::rt::core_m::CoreOps as _;
            let opts = m.inner().options().clone();
            let (goal, tactic, allow_failure, leave_percent) = (
                goal.clone(),
                tactic.clone(),
                allow_failure.clone(),
                leave_percent.clone(),
            );
            let r = crate::meta::imports::profileit_meta(
                m,
                "librarySearch",
                &opts,
                Name::anonymous(),
                move |m| {
                    let r = library_search_core(
                        m,
                        &goal,
                        &tactic,
                        &allow_failure,
                        &leave_percent,
                        include_star,
                        collect_all,
                    )?;
                    Ok(r.map(|v| {
                        LArray::from_vec(
                            v.into_iter()
                                .map(|(goals, mctx)| Prod::new(goals, mctx))
                                .collect::<Vec<_>>(),
                        )
                    }))
                },
            )?;
            Ok(r.map(|a| {
                a.iter()
                    .map(|p| (p.fst().clone(), p.snd().clone()))
                    .collect()
            }))
        },
        true,
        "",
    )
}

/// `librarySearch'`'s body, under its trace node and `profileitM`.
fn library_search_core(
    m: &mut MetaM<'_>,
    goal: &MVarId,
    tactic: &Obj,
    allow_failure: &Obj,
    leave_percent: &Nat,
    include_star: bool,
    collect_all: bool,
) -> MetaResult<Option<Vec<(List<MVarId>, MetavarContext)>>> {
    // `{ allowSynthFailures := true }`.
    let cfg = ApplyConfig::mk(ApplyNewGoals::NonDependentFirst, true, true, true);
    let should_abort = mk_heartbeat_check(m, leave_percent)?;
    let mut act = |m: &mut MetaM<'_>, cand: &Candidate| -> MetaResult<List<MVarId>> {
        if should_abort(m)? {
            return abort_speculation();
        }
        library_search_lemma(m, &cfg, tactic, allow_failure, cand)
    };
    let find = Closure::from_monadic_fn::<MetaFamily>(1, |m, mut args| {
        let ty = Expr::from_obj(args.pop().expect("one argument"));
        lib_search_find_decls(m, ty)
            .map(|a| a.into_obj())
            .map_err(|e| e.into_obj())
    })
    .into_obj();
    let candidates = library_search_symm(m, &find, goal)?;
    let Some(results) = try_on_each(m, &mut act, &candidates, collect_all)? else {
        return Ok(None);
    };
    let has_complete = results.iter().any(|(r, _)| r.iter().next().is_none());
    if has_complete || (!collect_all && !results.is_empty()) || !include_star {
        return Ok(Some(results));
    }
    let star_lemmas = get_star_lemmas(m)?;
    if star_lemmas.is_empty() {
        return Ok(Some(results));
    }
    let mctx = m.mctx();
    let star_candidates: Vec<Candidate> = star_lemmas
        .iter()
        .map(|e| mk_candidate(goal, &mctx, e))
        .collect();
    match try_on_each(m, &mut act, &star_candidates, collect_all)? {
        None => Ok(None),
        Some(star_results) => {
            let mut all = results;
            all.extend(star_results);
            Ok(Some(all))
        }
    }
}

fn results_obj(
    r: Option<Vec<(List<MVarId>, MetavarContext)>>,
) -> lean_types::Option<LArray<Prod<List<MVarId>, MetavarContext>>> {
    match r {
        None => lean_types::Option::none(),
        Some(v) => lean_types::Option::some(LArray::from_vec(
            v.into_iter().map(|(a, b)| Prod::new(a, b)).collect(),
        )),
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn lib_search_find_decls(
        m: &mut MetaM<'_>,
        ty: Expr,
    ) -> MetaResult<LArray<Prod<Name, lean_types::Boxed<DeclMod>>>> {
        crate::tactic::init_ports();
        super::lib_search_find_decls(m, ty)
    }

    pub fn get_star_lemmas(
        m: &mut MetaM<'_>,
    ) -> MetaResult<LArray<Prod<Name, lean_types::Boxed<DeclMod>>>> {
        crate::tactic::init_ports();
        super::get_star_lemmas(m)
    }

    pub fn is_abort_speculation(e: &Exception) -> bool {
        crate::tactic::init_ports();
        super::is_abort_speculation(e)
    }

    pub fn library_search_symm(
        m: &mut MetaM<'_>,
        search_fn: Obj,
        goal: MVarId,
    ) -> MetaResult<LArray<Candidate>> {
        crate::tactic::init_ports();
        super::library_search_symm(m, &search_fn, &goal).map(LArray::from_vec)
    }

    pub fn mk_library_search_lemma(m: &mut MetaM<'_>, lem: Name, md: DeclMod) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::mk_library_search_lemma(m, &lem, md)
    }

    pub fn try_on_each(
        m: &mut MetaM<'_>,
        act: Obj,
        candidates: &LArray<Candidate>,
        collect_all: bool,
    ) -> MetaResult<lean_types::Option<LArray<Prod<List<MVarId>, MetavarContext>>>> {
        crate::tactic::init_ports();
        let cs: Vec<Candidate> = candidates.iter().cloned().collect();
        let mut f = |m: &mut MetaM<'_>, c: &Candidate| {
            call_meta(m, &act, vec![c.clone().into_obj()]).map(List::<MVarId>::from_obj)
        };
        super::try_on_each(m, &mut f, &cs, collect_all).map(results_obj)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn library_search(
        m: &mut MetaM<'_>,
        goal: MVarId,
        tactic: Obj,
        allow_failure: Obj,
        leave_percent: Nat,
        include_star: bool,
        collect_all: bool,
    ) -> MetaResult<lean_types::Option<LArray<Prod<List<MVarId>, MetavarContext>>>> {
        crate::tactic::init_ports();
        super::library_search(
            m,
            &goal,
            &tactic,
            &allow_failure,
            &leave_percent,
            include_star,
            collect_all,
        )
        .map(results_obj)
    }
}

/// `({} : ApplyConfig)`.
fn default_apply_config() -> ApplyConfig {
    ApplyConfig::mk(ApplyNewGoals::NonDependentFirst, true, false, true)
}

/// `mvarId.apply (mkApp (.const marker [u]) type)` where `type` is the goal's type at level `u`:
/// the single subgoal of the marker wrapper (`none` when `apply` leaves another shape).
fn apply_marker(m: &mut MetaM<'_>, g: &MVarId, marker: &[&str]) -> MetaResult<Option<MVarId>> {
    let ty = crate::tactic::meta::tactic::util::get_type(m, g)?;
    let u = calls::get_level(m, ty.clone())?;
    let marker = Expr::app(
        Expr::r#const(dotted(marker), List::cons(u, List::nil())),
        ty,
    );
    let gs =
        crate::tactic::meta::tactic::apply::apply(m, g, marker, &default_apply_config(), None)?;
    let gs: Vec<MVarId> = gs.iter().cloned().collect();
    Ok(match gs.as_slice() {
        [subgoal] => Some(subgoal.clone()),
        _ => None,
    })
}

/// `({} : Grind.Config)` for <= v4.34 (`Grind.Config` has neither `hom` nor `distrib`, and the
/// bv_decide frontend is left out there, spec 036).
fn default_grind_config_le_4_34() -> lean_types::init::grind::config::Config {
    slean_version::if_else_ge_4_35!({
        unreachable!("only called on <= v4.34")
    } else {{
        use lean_types::init::grind::config::{Config, ConfigApi as _};
        let n = lean_obj::Nat::small;
        Config::mk(
            false,                      // trace
            false,                      // markInstances
            false,                      // lax
            false,                      // suggestions
            false,                      // locals
            n(9),                       // splits
            n(5),                       // ematch
            n(8),                       // gen
            n(8),                       // genLocal
            n(1000),                    // instances
            true,                       // matchEqs
            true,                       // splitMatch
            true,                       // splitIte
            false,                      // splitIndPred
            false,                      // splitImp
            n(1000),                    // canonHeartbeats
            true,                       // ext
            false,                      // extAll
            true,                       // etaStruct
            true,                       // funext
            true,                       // lookahead
            true,                       // verbose
            true,                       // clean
            false,                      // qlia
            true,                       // mbtc
            true,                       // zetaDelta
            true,                       // zeta
            true,                       // ring
            n(100_000),                 // ringSteps
            n(1024),                    // ringMaxDegree
            true,                       // linarith
            true,                       // lia
            n(10_000),                  // liaSteps
            true,                       // ac
            n(1000),                    // acSteps
            n(1_048_576),               // exp
            true,                       // abstractProof
            true,                       // inj
            true,                       // order
            n(10),                      // min
            n(50),                      // detailed
            true,                       // useSorry
            false,                      // revert
            true,                       // funCC
            true,                       // reducible
            lean_types::Option::none(), // maxSuggestions
        )
    }})
}

/// `grindDischarger mvarId`: `grind` on the goal wrapped in `Grind.Marker` (so suggestions show
/// `(by grind)`): `some []` when it closes it, `none` otherwise, also on an error (`try … catch _`,
/// which lets interrupts and runtime exceptions through).
pub fn grind_discharger(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Option<List<MVarId>>> {
    let g = mvar_id.clone();
    lean_obj::except::try_catch(
        m,
        move |m| {
            let Some(subgoal) = apply_marker(m, &g, &["Lean", "Grind", "Marker"])? else {
                return Ok(None);
            };
            let params =
                crate::grind::main_driver::exports::mk_default_params(m, default_grind_config())?;
            let r = crate::grind::main_run::main(m, subgoal, params)?;
            Ok(if crate::grind::main_result::entry_result_has_failed(&r) {
                None
            } else {
                Some(List::nil())
            })
        },
        |_, _| Ok(None),
    )
}

/// `tryDischarger mvarId`: `try?` on the goal wrapped in `Try.Marker` (so suggestions show
/// `(by try?)`), run as a tactic with its messages suppressed: `some []` when no goal remains,
/// `none` otherwise, also on an error.
pub fn try_discharger(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Option<List<MVarId>>> {
    let g = mvar_id.clone();
    lean_obj::except::try_catch(
        m,
        move |m| {
            let Some(subgoal) = apply_marker(m, &g, &["Lean", "Try", "Marker"])? else {
                return Ok(None);
            };
            // `(tactic| try?)`: `tryTrace` over the `try?` atom and an empty `optConfig`.
            let q = crate::tactic::quote::Q::new(m.inner().ctx());
            let opt_config = q.node_of(
                &dotted(&["Lean", "Parser", "Tactic", "optConfig"]),
                vec![q.null(vec![])],
            );
            let tac = q.node_of(
                &dotted(&["Lean", "Parser", "Tactic", "tryTrace"]),
                vec![q.atom("try?"), opt_config],
            );
            let go = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                vec![subgoal.into_obj(), tac.into_obj()],
                0,
                |t, caps, _| {
                    let subgoal = MVarId::cast_ref(&caps[0]).clone();
                    let tac = lean_types::init::prelude::Syntax::cast_ref(&caps[1]).clone();
                    crate::tactic::elab::tactic::basic::run(t, &subgoal, move |t| {
                        crate::tactic::elab::tactic::basic::with_suppressed_messages(t, move |t| {
                            crate::tactic::elab::tactic::basic::eval_tactic(t, tac)
                        })
                    })
                    .map(Value::into_obj)
                    .map_err(Value::into_obj)
                },
            );
            let st =
                crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
                    .get()
                    .clone();
            let r: Prod<List<MVarId>, lean_types::lean::elab::term::term_elab_m::TermState> =
                ::lean_obj::retype(crate::elab::term::term_elab_m::term_elab_m_run(
                    m,
                    go.into_obj(),
                    crate::meta::mk_iff::default_term_context(),
                    st,
                )?);
            Ok(if r.fst().is_nil() {
                Some(List::nil())
            } else {
                None
            })
        },
        |_, _| Ok(None),
    )
}

/// A discharger as the `MVarId → MetaM (Option (List MVarId))` closure `withDischarge` takes.
fn discharger_closure(f: fn(&mut MetaM<'_>, &MVarId) -> MetaResult<Option<List<MVarId>>>) -> Obj {
    Closure::from_monadic_fn::<MetaFamily>(1, move |m, mut args| {
        let g = MVarId::from_obj(args.pop().expect("one argument"));
        f(m, &g)
            .map(|r| match r {
                Some(l) => lean_types::Option::some(l).into_obj(),
                None => lean_types::Option::<List<MVarId>>::none().into_obj(),
            })
            .map_err(Value::into_obj)
    })
    .into_obj()
}

/// `LibrarySearch.solveByElim required exfalso goals maxDepth grind try?`: `solve_by_elim` with
/// `symm`, `commitIndependentGoals`, the current transparency and no `constructor`, `try?` or
/// `grind` as a fallback discharger, the local hypotheses as lemmas, every `required`
/// expression used when there are any.
#[allow(clippy::too_many_arguments)]
pub fn solve_by_elim(
    m: &mut MetaM<'_>,
    required: List<Expr>,
    exfalso: bool,
    goals: List<MVarId>,
    max_depth: Nat,
    grind: bool,
    try_q: bool,
) -> MetaResult<List<MVarId>> {
    use crate::tactic::meta::tactic::solve_by_elim as sbe;
    use lean_types::lean::meta::tactic::backtrack::{BacktrackConfig, BacktrackConfigApi as _};
    use lean_types::lean::meta::tactic::solve_by_elim::{
        ApplyRulesConfig, ApplyRulesConfigApi as _, SolveByElimConfig, SolveByElimConfigApi as _,
    };
    let d = sbe::default_backtrack_config(0);
    let bt = BacktrackConfig::mk(
        max_depth,
        d.proc().clone(),
        d.suspend().clone(),
        d.discharge().clone(),
        true,
    );
    let arc = ApplyRulesConfig::mk(bt, default_apply_config(), m.transparency(), true, exfalso);
    let mut cfg = SolveByElimConfig::mk(arc, true, true, false, false);
    if try_q {
        cfg = sbe::with_discharge(cfg, discharger_closure(try_discharger));
    } else if grind {
        cfg = sbe::with_discharge(cfg, discharger_closure(grind_discharger));
    }
    let r = crate::tactic::meta::tactic::solve_by_elim::exports::mk_assumption_set(
        m,
        false,
        false,
        List::nil(),
        List::nil(),
        LArray::new(),
    )?;
    let (lemmas, ctx) = (r.fst().clone(), r.snd().clone());
    if !required.is_nil() {
        cfg = sbe::require_using_all(cfg, required);
    }
    sbe::solve_by_elim(m, cfg, lemmas, ctx, goals)
}

/// Entries for `grindDischarger`, `tryDischarger` and `solveByElim` (`ports.txt`).
pub mod discharger_exports {
    use super::*;

    fn opt(r: Option<List<MVarId>>) -> lean_types::Option<List<MVarId>> {
        match r {
            Some(l) => lean_types::Option::some(l),
            None => lean_types::Option::none(),
        }
    }

    pub fn grind_discharger(
        m: &mut MetaM<'_>,
        g: MVarId,
    ) -> MetaResult<lean_types::Option<List<MVarId>>> {
        crate::tactic::init_ports();
        super::grind_discharger(m, &g).map(opt)
    }

    pub fn try_discharger(
        m: &mut MetaM<'_>,
        g: MVarId,
    ) -> MetaResult<lean_types::Option<List<MVarId>>> {
        crate::tactic::init_ports();
        super::try_discharger(m, &g).map(opt)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn solve_by_elim(
        m: &mut MetaM<'_>,
        required: List<Expr>,
        exfalso: bool,
        goals: List<MVarId>,
        max_depth: Nat,
        grind: bool,
        try_q: bool,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::solve_by_elim(m, required, exfalso, goals, max_depth, grind, try_q)
    }
}

/// `constantsPerImportTask` (private): 6500.
pub fn constants_per_import_task() -> lean_obj::Nat {
    lean_obj::Nat::small(6500)
}

/// `({} : Grind.Config)`: bv_decide's frontend builds it up to v4.36; v4.37's fields (`branches`,
/// `maxChar`, `liaReorders`, `liaReorderCases`, `verbose := false`) are listed here, in declaration
/// order (Init/Grind/Config.lean), as bv_decide's frontend is held there (spec 036 FR4).
fn default_grind_config() -> lean_types::init::grind::config::Config {
    slean_version::if_else_ge_4_37!({{
        use lean_types::init::grind::config::{Config, ConfigApi};
        let n = lean_obj::Nat::small;
        Config::mk(
            false,                      // trace
            false,                      // markInstances
            false,                      // lax
            false,                      // suggestions
            false,                      // locals
            n(1024),                    // branches
            n(9),                       // splits
            n(5),                       // ematch
            n(8),                       // gen
            n(8),                       // genLocal
            n(1000),                    // instances
            true,                       // matchEqs
            true,                       // splitMatch
            true,                       // splitIte
            false,                      // splitIndPred
            false,                      // splitImp
            n(1000),                    // canonHeartbeats
            true,                       // ext
            false,                      // extAll
            true,                       // etaStruct
            true,                       // funext
            true,                       // lookahead
            false,                      // verbose
            true,                       // clean
            false,                      // qlia
            true,                       // mbtc
            true,                       // zetaDelta
            true,                       // zeta
            false,                      // distrib
            n(0),                       // maxChar
            true,                       // ring
            n(100_000),                 // ringSteps
            n(1024),                    // ringMaxDegree
            true,                       // linarith
            true,                       // lia
            n(10_000),                  // liaSteps
            n(8),                       // liaReorders
            n(16),                      // liaReorderCases
            true,                       // hom
            true,                       // ac
            n(1000),                    // acSteps
            n(1_048_576),               // exp
            true,                       // abstractProof
            true,                       // inj
            true,                       // order
            n(10),                      // min
            n(50),                      // detailed
            true,                       // useSorry
            false,                      // revert
            true,                       // funCC
            true,                       // reducible
            lean_types::Option::none(), // maxSuggestions
        )
    }} else {
        slean_version::if_else_ge_4_35!({
            crate::tactic::elab::tactic::bv_decide::default_grind_config()
        } else {
            default_grind_config_le_4_34()
        })
    })
}
