//! Native `simp` (Step 4a, spec 027 FR27): each outermost `Simp.main` call run with the default
//! methods is redone by slean-meta-arena's `simp` engine. With `SLEAN_DEBUG=simp-shadow`, Meta's
//! simp answers every call and the native result (expression and proof) is compared with it from
//! the state Meta's call started from (counts at exit): the engine's coverage and agreement are
//! measured before it answers for Meta.

use super::*;
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, SimpTheorem, SimpTheorems};
use lean_types::lean::meta::tactic::simp::types::{
    Context as SimpContext, Methods, Result as SimpResult, SimprocEntry, Simprocs,
};
use slean_meta_arena::discr::{Key, TrieSource, TrieView};
use slean_meta_arena::simp::{OriginRef, SimpCand, SimpConfig, SimpHost, SimpThm, ThmRef};

#[path = "simp_foreign.rs"]
pub(crate) mod foreign;

/// Whether Meta's simp answers and the native engine's result is compared with it.
pub(crate) fn shadow_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| slean_base::debug("simp-shadow"))
}

thread_local! {
    /// The methods `mkMethods` made (`Methods` object, its simprocs, whether its discharger is
    /// `dischargeDefault?`), newest last: a `Simp.main` call with one of them runs
    /// `preDefault`/`postDefault` over those simprocs.
    static METHODS: RefCell<Vec<(Obj, lean_obj::LArray<Simprocs>, bool, bool)>> = const { RefCell::new(Vec::new()) };
}

/// Records `methods`, made by `mkMethods simprocs` (`mkDefaultMethodsCore` when
/// `default_discharge`).
pub(crate) fn register_methods(
    methods: &Methods,
    simprocs: &lean_obj::LArray<Simprocs>,
    default_discharge: bool,
    seval: bool,
) {
    METHODS.with(|d| {
        let mut d = d.borrow_mut();
        if d.len() >= 64 {
            d.remove(0);
        }
        d.push((
            methods.as_obj().clone(),
            simprocs.clone(),
            default_discharge,
            seval,
        ));
    });
}

/// The simprocs of `methods`, whether its discharger is the default one, and whether they are
/// `mkSEvalMethods`' (else `mkMethods`'), when one of them made them.
fn registered_methods(methods: &Methods) -> Option<(lean_obj::LArray<Simprocs>, bool, bool)> {
    METHODS.with(|d| {
        d.borrow()
            .iter()
            .rev()
            .find(|(o, ..)| o.ptr_eq(methods.as_obj()))
            .map(|(_, s, dd, se)| (s.clone(), *dd, *se))
    })
}

/// The state a `Simp.main` call started from.
pub(crate) struct Before {
    /// The call's whole state (what the closures the engine hands terms to run from in the
    /// shadow).
    states: foreign::States,
    mctx: lean_types::lean::metavar_context::MetavarContext,
    ngen: lean_types::init::meta_types::NameGenerator,
    tiers: Box<meta_tiers::MetaTiers>,
    /// Meta's resolution cache, for the engine's `synthPending`s.
    lean: Box<synth_shadow::LeanTiers>,
    num_steps: u64,
    /// The state's cache (`Simp.State.cache`) as the call found it.
    cache: Vec<(Expr, SimpResult)>,
    /// Under the shadow, what Meta's run of the call writes (its closures' state too), taken back
    /// before the engine runs the call from the same state and put forward after.
    journal: Option<slean_rt::refs::Journal>,
}

impl Before {
    /// `sm`'s state before Meta runs the call.
    pub(crate) fn of(sm: &mut crate::simp::runtime::SimpM<'_>) -> Before {
        use crate::simp::runtime::SimpOps as _;
        use lean_types::lean::meta::tactic::simp::types::StateApi as _;
        let states = foreign::Reentry::of(sm).states();
        let m = sm.meta_m();
        let mctx = m.mctx();
        let ngen = m.inner().with_state(|s| s.ngen().clone());
        let tiers = meta_tiers::MetaTiers::of(m, true, m.inner().is_diagnostics_enabled());
        let lean =
            synth_shadow::LeanTiers::of(m, crate::meta::synth_instance::nested_key_template(m));
        let (num_steps, cache) = sm.with_simp_state(|s| {
            use slean_rt::containers::smap::SMapExt as _;
            let cache = <lean_types::lean::data::s_map::SMap<Expr, SimpResult> as Value>::cast_ref(
                s.cache(),
            );
            (
                s.num_steps().to_u64().unwrap_or(u64::MAX),
                cache.fold(Vec::new(), |mut v, k, r| {
                    v.push((k.clone(), r.clone()));
                    v
                }),
            )
        });
        Before {
            states,
            mctx,
            ngen,
            tiers,
            lean,
            num_steps,
            cache,
            journal: shadow_enabled().then(slean_rt::refs::journal_begin_unwatched),
        }
    }
}

/// What the engine reads of the call's Lean side ([`SimpHost`]).
pub(crate) struct SimpSeed {
    trees: Vec<SimpTheorems>,
    /// A step's own theorem tree and erased set (`rewrite? e s erased`), past `trees`
    /// ([`slean_meta_arena::simp::rewrite_extra`]).
    extra_tree: Option<(Obj, Obj)>,
    simprocs: lean_obj::LArray<Simprocs>,
    simprocs_on: bool,
    congr: lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorems,
    thms: Vec<SimpTheorem>,
    thm_index: FxHashMap<usize, u32>,
    /// [`SimpHost::simp_thm`]'s answers, by theorem.
    thm_data: FxHashMap<u32, SimpThm>,
    /// [`SimpHost::simp_thm_proof`]'s answers, by theorem: a theorem the engine rewrites with
    /// again and again is decoded once.
    thm_proofs: FxHashMap<u32, ExprId>,
    /// The question's free variables (`MetaCtx::fvar_objs`, the first `fvar_indexed` of them) by
    /// their names' hashes, for [`decode_proof`].
    fvar_index: FxHashMap<u64, Vec<u32>>,
    fvar_indexed: usize,
    origins: Vec<Origin>,
    /// The origins by their hash (`Origin`'s `Hashable`), for [`origin_ref`].
    origin_index: FxHashMap<u64, Vec<u32>>,
    /// [`SimpHost::simp_erased`]'s answers, by tree and origin.
    erased: FxHashMap<(usize, u32), bool>,
    used: Vec<OriginRef>,
    /// Under `diagnostics`, what the call recorded for the counters (`modifyDiag`).
    diag: Option<SeedDiag>,
    /// Under a `trace.Meta.Tactic.simp.*` class, the messages the call traced, in order, each
    /// with where it was traced.
    trace: Option<Vec<(slean_meta_arena::simp::SimpTrace, TraceAt)>>,
    /// The binder names of the telescope metavariables the messages may print.
    trace_names: Vec<(ExprId, NameId)>,
    congr_none: Vec<ExprId>,
    /// The caller's `currRecDepth` and the context's `maxRecDepth` ([`SimpHost::simp_rec_depth`]).
    rec_depth: (u64, u64),
    /// Whether a trace option is set (`Options.hasTrace`): the type class searches are Lean's, as
    /// outside simp (spec 023 FR83), and trace as Lean's do.
    has_trace: bool,
    /// `tactic.skipAssignedInstances`
    skip_assigned_instances: bool,
    /// `backward.defeqAttrib.useBackward`
    use_backward_defeq: bool,
    /// `backward.dsimp.useDefEqAttr`: `isRflTheorem` reads the `[defeq]` attributes.
    use_def_eq_attr: bool,
    /// This call's number ([`TreeMemo::call`]).
    call: u64,
    /// The `SimpM` the call answers for, which the closures the engine hands terms to run in.
    reentry: Option<std::rc::Rc<foreign::Reentry>>,
    /// The `proc` of each simproc a candidate search found, by name.
    procs: FxHashMap<NameId, Obj>,
    /// What the closures wrote into the `Simp.State` the engine shares with them, for the engine
    /// to take in ([`slean_meta_arena::simp::SimpHost::simp_imported`]).
    imported: Option<slean_meta_arena::simp::Imported>,
}

/// The entries a call under `diagnostics` recorded for `Simp.State.diag`'s counters, in order.
#[derive(Default)]
struct SeedDiag {
    /// `recordSimpTheorem`'s: a failed discharger's included, which `usedTheorems` drops
    /// (`discharge?'` puts back `usedTheorems` only).
    used: Vec<OriginRef>,
    /// `recordTriedSimpTheorem`'s.
    tried: Vec<OriginRef>,
    /// `recordCongrTheorem`'s.
    congr: Vec<NameId>,
    /// `recordTheoremWithBadKeys`'s.
    bad_keys: Vec<ThmRef>,
}

impl SimpSeed {
    /// `recordSimpTheorem o`: `usedTheorems`, and the use counter under `diagnostics`.
    fn record_used(&mut self, o: OriginRef) {
        self.used.push(o);
        if let Some(d) = &mut self.diag {
            d.used.push(o);
        }
    }
}

/// A discrimination tree's decoded nodes and root lookups, kept in the session from call to call
/// (`MetaCtx::simp_trees`, by the tree's object) but for those naming a free variable: the
/// question's variables are numbered call by call, so those are the call's.
#[derive(Default)]
pub(super) struct TreeMemo {
    nodes: FxHashMap<usize, (Obj, std::rc::Rc<TrieView<Obj, Obj>>)>,
    roots: FxHashMap<Key, Option<Obj>>,
    /// The call the entries below are for ([`SimpSeed::call`]).
    call: u64,
    call_nodes: FxHashMap<usize, (Obj, std::rc::Rc<TrieView<Obj, Obj>>)>,
    call_roots: FxHashMap<Key, Option<Obj>>,
}

/// The most trees the session keeps decoded nodes of (a theorem set changed is another tree).
const SIMP_TREES: usize = 32;

thread_local! {
    /// The calls numbered so far ([`SimpSeed::call`]).
    static SIMP_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// One of Lean's discrimination trees (`DiscrTree α`), its values as objects.
struct LeanTree<'a> {
    d: Obj,
    memo: &'a mut TreeMemo,
    unknown_fvars: u32,
}

impl TrieSource<MetaCtx<'_>> for LeanTree<'_> {
    type Node = Obj;
    type Value = Obj;

    fn root_find(
        &mut self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        k: &Key,
    ) -> Option<Obj> {
        let roots = if matches!(k, Key::FVar(..)) {
            &mut self.memo.call_roots
        } else {
            &mut self.memo.roots
        };
        if let Some(r) = roots.get(k) {
            return r.clone();
        }
        let d = <DiscrTree<Obj> as Value>::cast_ref(&self.d);
        let r = synth_shadow::encode_key(chk, k).and_then(|ok| {
            use lean_types::lean::meta::discr_tree::types::DiscrTreeApi as _;
            use slean_rt::containers::PersistentHashMapExt as _;
            d.root().find(&ok).map(|c| c.as_obj().clone())
        });
        roots.insert(k.clone(), r.clone());
        r
    }

    fn root_all(
        &mut self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ) -> Vec<(Key, Obj)> {
        use lean_types::lean::meta::discr_tree::types::DiscrTreeApi as _;
        use slean_rt::containers::PersistentHashMapExt as _;
        let d = <DiscrTree<Obj> as Value>::cast_ref(&self.d);
        let mut entries: Vec<(lean_types::lean::meta::discr_tree::types::Key, Obj)> = Vec::new();
        d.root()
            .foldl((), |(), k, c| entries.push((k.clone(), c.as_obj().clone())));
        entries
            .into_iter()
            .map(|(k, c)| {
                (
                    synth_shadow::decode_key(chk, &k, &mut self.unknown_fvars),
                    c,
                )
            })
            .collect()
    }

    fn view(
        &mut self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        n: &Obj,
    ) -> std::rc::Rc<TrieView<Obj, Obj>> {
        use lean_types::compat::{CompatTrieView, discr_trie_force, discr_trie_view};
        type T = lean_types::lean::meta::discr_tree::types::Trie<Obj>;
        if let Some((_, v)) = self
            .memo
            .nodes
            .get(&n.addr())
            .or_else(|| self.memo.call_nodes.get(&n.addr()))
        {
            return v.clone();
        }
        let t = discr_trie_force(<T as Value>::cast_ref(n));
        let v = match discr_trie_view(&t) {
            CompatTrieView::Chain { key, child } => TrieView::Chain(
                synth_shadow::decode_key(chk, key, &mut self.unknown_fvars),
                child.as_obj().clone(),
            ),
            CompatTrieView::Node { vs, children } => {
                let vs = vs.iter().map(|v| v.clone()).collect();
                let cs = children
                    .iter()
                    .map(|kc| {
                        (
                            synth_shadow::decode_key(chk, kc.fst(), &mut self.unknown_fvars),
                            kc.snd().as_obj().clone(),
                        )
                    })
                    .collect();
                TrieView::Node(vs, cs)
            }
            _ => unreachable!("discr_trie_force returns Chain or Node"),
        };
        let names_fvar = match &v {
            TrieView::Chain(k, _) => matches!(k, Key::FVar(..)),
            TrieView::Node(_, cs) => cs.iter().any(|(k, _)| matches!(k, Key::FVar(..))),
        };
        let v = std::rc::Rc::new(v);
        let nodes = if names_fvar {
            &mut self.memo.call_nodes
        } else {
            &mut self.memo.nodes
        };
        nodes.insert(n.addr(), (n.clone(), v.clone()));
        v
    }
}

fn seed<'c>(chk: &'c mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> &'c mut SimpSeed {
    chk.ctx.simp.as_mut().expect("a simp question's seed")
}

/// Runs `f` on the tree `d`, with what the session decoded of it before.
/// The tree the engine's `i`th theorem set gives (`post`'s side, else `pre`'s), or a step's own
/// tree past them ([`SimpSeed::extra_tree`]).
fn tree_at(s: &SimpSeed, i: usize, post: bool) -> Obj {
    match s.trees.get(i) {
        Some(t) => if post { t.post() } else { t.pre() }.as_obj().clone(),
        None => s
            .extra_tree
            .as_ref()
            .expect("the step's own tree")
            .0
            .clone(),
    }
}

fn with_tree<T>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    d: Obj,
    f: impl FnOnce(&mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, &mut LeanTree<'_>) -> T,
) -> T {
    let call = seed(chk).call;
    let addr = d.addr();
    let mut memo = chk
        .ctx
        .simp_trees
        .borrow_mut()
        .remove(&addr)
        .map(|(_, m)| m)
        .unwrap_or_default();
    if memo.call != call {
        memo.call = call;
        memo.call_nodes.clear();
        memo.call_roots.clear();
    }
    let r = {
        let mut t = LeanTree {
            d: d.clone(),
            memo: &mut memo,
            unknown_fvars: 0,
        };
        f(chk, &mut t)
    };
    let mut trees = chk.ctx.simp_trees.borrow_mut();
    if trees.len() >= SIMP_TREES {
        trees.clear();
    }
    trees.insert(addr, (d, memo));
    r
}

/// A level of a theorem's proof (its universe parameters and constants).
fn decode_level(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    l: &lean_types::lean::level::Level,
) -> Option<LevelId> {
    use lean_types::lean::level::LevelView as L;
    use slean_term::LevelView as T;
    Some(match l.view() {
        L::Zero => chk.st.intern_level(T::Zero),
        L::Succ { a0 } => {
            let a = decode_level(chk, a0)?;
            chk.st.intern_level(T::Succ(a))
        }
        L::Max { a0, a1 } => {
            let (a, b) = (decode_level(chk, a0)?, decode_level(chk, a1)?);
            chk.st.intern_level(T::Max(a, b))
        }
        L::Imax { a0, a1 } => {
            let (a, b) = (decode_level(chk, a0)?, decode_level(chk, a1)?);
            chk.st.intern_level(T::IMax(a, b))
        }
        L::Param { a0 } => {
            let n = chk.ctx.name_id(&mut chk.st, a0);
            chk.st.intern_level(T::Param(n))
        }
        L::Mvar { .. } => return None,
    })
}

/// A theorem's proof: a term over constants (at universe parameters), the question's free
/// variables, sorts, literals, binders and projections; metavariables, `let` and metadata are
/// declined. Each object is decoded once (`memo`, by address: `p` keeps them alive), so a proof
/// that shares its subterms costs its graph, not its tree (one of FLT's `AdeleRing` took
/// 33,000 visits a decoding).
fn decode_proof(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    p: &Expr,
    memo: &mut FxHashMap<usize, ExprId>,
) -> slean_kernel::R<ExprId> {
    if let Some(&e) = memo.get(&p.as_obj().addr()) {
        return Ok(e);
    }
    let e = decode_proof_node(chk, p, memo)?;
    memo.insert(p.as_obj().addr(), e);
    Ok(e)
}

/// [`decode_proof`] of `p`'s own node, its children through the memo.
fn decode_proof_node(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    p: &Expr,
    memo: &mut FxHashMap<usize, ExprId>,
) -> slean_kernel::R<ExprId> {
    use lean_types::lean::expr::BinderInfo as L;
    use slean_term::BinderInfo as B;
    let bi = |b: &L| match b {
        L::Default => B::Default,
        L::Implicit => B::Implicit,
        L::StrictImplicit => B::StrictImplicit,
        L::InstImplicit => B::InstImplicit,
    };
    Ok(match p.view() {
        ExprView::Bvar { de_bruijn_index } => match de_bruijn_index.to_small() {
            Some(i) => chk.st.mk_bvar(i as u32),
            None => return slean_meta_arena::decline("simp: a theorem's proof term"),
        },
        ExprView::Sort { u } => match decode_level(chk, u) {
            Some(l) => chk.st.mk_sort(l),
            None => return slean_meta_arena::decline("simp: a theorem's universe"),
        },
        ExprView::Const { decl_name, us } => {
            let n = chk.ctx.name_id(&mut chk.st, decl_name);
            let mut ls = Vec::new();
            for u in us.iter() {
                match decode_level(chk, u) {
                    Some(l) => ls.push(l),
                    None => return slean_meta_arena::decline("simp: a theorem's universe"),
                }
            }
            let ls = chk.st.intern_levels(&ls);
            chk.st.mk_const(n, ls)
        }
        ExprView::Fvar { fvar_id } => {
            let pos = foreign_fvar_pos(chk, fvar_id);
            match pos {
                Some(i) => chk.st.mk_fvar(FVarId(FOREIGN_FVAR | i as u32)),
                None => return slean_meta_arena::decline("simp: a theorem's free variable"),
            }
        }
        ExprView::App { r#fn, arg } => {
            let (f, a) = (
                decode_proof(chk, r#fn, memo)?,
                decode_proof(chk, arg, memo)?,
            );
            chk.st.mk_app(f, a)
        }
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let n = chk.ctx.name_id(&mut chk.st, binder_name);
            let (t, b) = (
                decode_proof(chk, binder_type, memo)?,
                decode_proof(chk, body, memo)?,
            );
            chk.st.mk_lam(n, t, b, bi(&binder_info))
        }
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let n = chk.ctx.name_id(&mut chk.st, binder_name);
            let (t, b) = (
                decode_proof(chk, binder_type, memo)?,
                decode_proof(chk, body, memo)?,
            );
            chk.st.mk_pi(n, t, b, bi(&binder_info))
        }
        ExprView::Lit { a0 } => match a0.view() {
            lean_types::lean::expr::LiteralView::NatVal { val } => match val.to_u64() {
                Some(v) => chk.st.mk_nat_small(v),
                None => return slean_meta_arena::decline("simp: a theorem's literal"),
            },
            lean_types::lean::expr::LiteralView::StrVal { val } => chk.st.mk_str_lit(val.as_str()),
            _ => return slean_meta_arena::decline("simp: a theorem's literal"),
        },
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let n = chk.ctx.name_id(&mut chk.st, type_name);
            let Some(i) = idx.to_u64() else {
                return slean_meta_arena::decline("simp: a theorem's proof term");
            };
            let b = decode_proof(chk, r#struct, memo)?;
            chk.st.mk_proj(n, i as u32, b)
        }
        _ => return slean_meta_arena::decline("simp: a theorem's proof term"),
    })
}

/// The position of `x` among the question's free variables (`MetaCtx::fvar_objs`), found by its
/// name's hash (the variables decoded since the last lookup indexed first).
fn foreign_fvar_pos(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    x: &lean_types::lean::expr::FVarId,
) -> Option<usize> {
    use lean_types::lean::expr::{FVarId, FVarIdApi as _};
    let hash = |x: &FVarId| slean_rt::containers::name::hash_of(x.name().as_obj());
    let objs = &chk.ctx.dec.fvar_objs;
    let s = chk.ctx.simp.as_mut().expect("a simp question's seed");
    for (i, o) in objs.iter().enumerate().skip(s.fvar_indexed) {
        let h = hash(<FVarId as Value>::cast_ref(o));
        s.fvar_index.entry(h).or_default().push(i as u32);
    }
    s.fvar_indexed = objs.len();
    s.fvar_index
        .get(&hash(x))?
        .iter()
        .map(|&i| i as usize)
        .find(|&i| <FVarId as Value>::cast_ref(&objs[i]) == x)
}

/// `Expr.lt` orders free variables by their names (`simpArith`'s atoms): a foreign one's, from
/// the question's local context; one the engine opened has none it knows (declined).
impl slean_meta_arena::simp_arith::ArithHost for MetaCtx<'_> {
    fn mdata_lt(
        chk: &slean_meta_arena::Checker<'_, Self>,
        a: slean_term::MDataId,
        b: slean_term::MDataId,
    ) -> Option<bool> {
        let (a, b) = (encode_mdata(chk, a)?, encode_mdata(chk, b)?);
        Some(slean_leanobj::expr_lt::kvmap_lt(a.as_obj(), b.as_obj()))
    }

    fn fvar_name(chk: &mut slean_meta_arena::Checker<'_, Self>, x: FVarId) -> Option<NameId> {
        use lean_types::lean::expr::FVarIdApi as _;
        let FVarId(i) = x;
        if i & FOREIGN_FVAR == 0 {
            // A variable the engine opened for a binder: the name Meta's `mkFreshFVarId` gives it.
            use slean_meta_arena::ArenaCtx as _;
            let idx = *chk.ctx.mctx().fvar_ngen.get(&i)?;
            let prefix = chk.ctx.name_obj(&chk.st, chk.ctx.arena.ngen.prefix);
            let n = Name::num(prefix, lean_obj::Nat::from_u64(idx));
            return Some(chk.ctx.name_id(&mut chk.st, &n));
        }
        let o = chk
            .ctx
            .dec
            .fvar_objs
            .get((i & !FOREIGN_FVAR) as usize)
            .cloned()?;
        let n = <lean_types::lean::expr::FVarId as Value>::cast_ref(&o)
            .name()
            .clone();
        Some(chk.ctx.name_id(&mut chk.st, &n))
    }
}

impl SimpHost for MetaCtx<'_> {
    fn simp_check_system(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        heartbeats: u64,
        place: &'static str,
    ) -> slean_kernel::R<()> {
        // `checkSystem place` (DIFFERENCES.md, Heartbeats): past the elaboration's limit, Lean's
        // exception.
        lean_obj::charge(heartbeats);
        if chk.ctx.past_heartbeat_limit() {
            return Err(foreign::throw(
                chk,
                slean_meta_arena::simp::SimpThrow::MaxHeartbeats(place),
            ));
        }
        Ok(())
    }

    fn simp_tree_count(chk: &mut slean_meta_arena::Checker<'_, Self>) -> usize {
        seed(chk).trees.len()
    }

    fn simp_candidates(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        i: usize,
        post: bool,
        e: ExprId,
        overlay: Option<&slean_meta_arena::discr::Overlay>,
    ) -> slean_kernel::R<Vec<(SimpCand, u32)>> {
        use slean_meta_arena::discr::MergedValue;
        let d = tree_at(seed(chk), i, post);
        let cands = with_tree(chk, d, |chk, t| match overlay {
            Some(overlay) => {
                let mut m = slean_meta_arena::discr::Merged { base: t, overlay };
                slean_meta_arena::discr::get_match_with_extra(chk, &mut m, e)
            }
            None => slean_meta_arena::discr::get_match_with_extra(chk, t, e).map(|cs| {
                cs.into_iter()
                    .map(|(v, k)| (MergedValue::Base(v), k))
                    .collect()
            }),
        })?;
        let s = seed(chk);
        Ok(cands
            .into_iter()
            .map(|(v, k)| match v {
                MergedValue::Base(o) => {
                    let n = s.thms.len() as u32;
                    let id = *s.thm_index.entry(o.addr()).or_insert_with(|| {
                        s.thms.push(<SimpTheorem as Value>::from_obj(o.clone()));
                        n
                    });
                    (SimpCand::Thm(ThmRef(id)), k)
                }
                MergedValue::Overlay(j) => (SimpCand::Local(j), k),
            })
            .collect())
    }

    fn simp_candidates_liberal(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        i: usize,
        post: bool,
        e: ExprId,
        overlay: Option<&slean_meta_arena::discr::Overlay>,
    ) -> slean_kernel::R<(Vec<SimpCand>, u32)> {
        use slean_meta_arena::discr::MergedValue;
        let d = tree_at(seed(chk), i, post);
        let (cands, n) = with_tree(chk, d, |chk, t| match overlay {
            Some(overlay) => {
                let mut m = slean_meta_arena::discr::Merged { base: t, overlay };
                slean_meta_arena::discr::get_match_liberal(chk, &mut m, e)
            }
            None => slean_meta_arena::discr::get_match_liberal(chk, t, e)
                .map(|(cs, n)| (cs.into_iter().map(MergedValue::Base).collect(), n)),
        })?;
        let s = seed(chk);
        let cands = cands
            .into_iter()
            .map(|v| match v {
                MergedValue::Base(o) => {
                    let k = s.thms.len() as u32;
                    let id = *s.thm_index.entry(o.addr()).or_insert_with(|| {
                        s.thms.push(<SimpTheorem as Value>::from_obj(o.clone()));
                        k
                    });
                    SimpCand::Thm(ThmRef(id))
                }
                MergedValue::Overlay(j) => SimpCand::Local(j),
            })
            .collect();
        Ok((cands, n))
    }

    fn simp_record_bad_keys(chk: &mut slean_meta_arena::Checker<'_, Self>, t: ThmRef) {
        if let Some(d) = &mut seed(chk).diag {
            d.bad_keys.push(t);
        }
    }

    fn simp_thm(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        t: ThmRef,
    ) -> slean_kernel::R<SimpThm> {
        if let Some(d) = seed(chk).thm_data.get(&t.0) {
            return Ok(d.clone());
        }
        let thm = seed(chk).thms[t.0 as usize].clone();
        let level_params = thm
            .level_params()
            .iter()
            .map(|n| chk.ctx.name_id(&mut chk.st, n))
            .collect();
        let origin = origin_ref(seed(chk), thm.origin());
        let d = SimpThm {
            thm: t,
            level_params,
            priority: thm.priority().to_u64().unwrap_or(u64::MAX),
            perm: thm.perm(),
            rfl: thm.rfl(),
            backward_rfl: thm.backward_rfl(),
            origin: OriginRef(origin),
            proof: None,
        };
        seed(chk).thm_data.insert(t.0, d.clone());
        Ok(d)
    }

    fn simp_thm_proof(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        t: ThmRef,
    ) -> slean_kernel::R<ExprId> {
        if let Some(&p) = seed(chk).thm_proofs.get(&t.0) {
            return Ok(p);
        }
        let thm = seed(chk).thms[t.0 as usize].clone();
        if let Ok(p) = decode_proof(chk, thm.proof(), &mut FxHashMap::default()) {
            seed(chk).thm_proofs.insert(t.0, p);
            return Ok(p);
        }
        // Metavariables, universe metavariables or metadata: the question's single decoder decodes
        // the proof as it decoded the input (its metavariables and `_sleanKV` metadata registered
        // directly in `chk.ctx.dec`).
        match chk.ctx.dec.expr(&mut chk.st, thm.proof().as_obj()) {
            Some(p) => {
                seed(chk).thm_proofs.insert(t.0, p);
                Ok(p)
            }
            None => slean_meta_arena::decline("simp: a theorem's proof term"),
        }
    }

    fn with_ignore_transparency<T>(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        f: impl FnOnce(&mut slean_meta_arena::Checker<'_, Self>) -> T,
    ) -> T {
        chk.ctx.ignore_transparency = true;
        let r = f(chk);
        chk.ctx.ignore_transparency = false;
        r
    }

    fn reducible_class_field(chk: &mut slean_meta_arena::Checker<'_, Self>) -> bool {
        chk.ctx.reducible_class_field
    }

    fn simp_erased(chk: &mut slean_meta_arena::Checker<'_, Self>, i: usize, o: OriginRef) -> bool {
        let s = seed(chk);
        if let Some(&b) = s.erased.get(&(i, o.0)) {
            return b;
        }
        let origin = s.origins[o.0 as usize].clone();
        let b = match s.trees.get(i) {
            Some(t) => crate::simp::simp_theorems::simp_theorems_array_is_erased(
                &lean_obj::LArray::new().push(t.clone()),
                &origin,
            ),
            None => {
                use slean_rt::containers::PersistentHashSetExt as _;
                let erased = &s.extra_tree.as_ref().expect("the step's own tree").1;
                lean_types::lean::data::persistent_hash_set::PersistentHashSet::<Origin>::cast_ref(
                    erased,
                )
                .contains(&origin)
            }
        };
        s.erased.insert((i, o.0), b);
        b
    }

    fn simp_decl_to_unfold(chk: &mut slean_meta_arena::Checker<'_, Self>, n: NameId) -> bool {
        let name = chk.ctx.name_obj(&chk.st, n);
        seed(chk)
            .trees
            .iter()
            .any(|t| crate::simp::simp_theorems::is_decl_to_unfold(t, &name))
    }

    fn simp_let_decl_to_unfold(chk: &mut slean_meta_arena::Checker<'_, Self>, x: ExprId) -> bool {
        let TExprView::FVar(FVarId(i)) = chk.st.expr_view(x) else {
            return false;
        };
        if i & FOREIGN_FVAR == 0 {
            return false;
        }
        let Some(o) = chk
            .ctx
            .dec
            .fvar_objs
            .get((i & !FOREIGN_FVAR) as usize)
            .cloned()
        else {
            return false;
        };
        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(&o).clone();
        seed(chk)
            .trees
            .iter()
            .any(|t| crate::simp::simp_theorems::is_let_decl_to_unfold(t, &id))
    }

    fn simp_congr_simp_const(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        n: NameId,
    ) -> slean_meta_arena::simp::CongrConst {
        use lean_types::lean::env_extension::MapDeclarationExtensionApi as _;
        use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
        use slean_meta_arena::simp::CongrConst;
        let name = chk.ctx.name_obj(&chk.st, n);
        let thm = Name::str(name, lean_obj::LString::new("congr_simp"));
        if !crate::env::environment::contains_on_branch(&chk.ctx.env, &thm) {
            // `mkCongrSimpForConst?` runs its reserved name's action here: the run declines for
            // it, or Lean runs it now where the run cannot decline. Once run, a theorem it did not
            // make is `none` (`inferType` throws, caught), as is one whose action threw.
            if foreign::congr_realized(&thm) {
                return CongrConst::Absent;
            }
            let r = foreign::Realize::CongrSimp(thm.clone());
            if !foreign::realize_here(chk, &r) {
                foreign::want(r);
                return CongrConst::Realize;
            }
            if !crate::env::environment::contains_on_branch(&chk.ctx.env, &thm) {
                return CongrConst::Absent;
            }
        }
        let env = chk.ctx.env.clone();
        let ext = crate::lean_globals::lean::meta::congr_theorems::CONGR_KINDS_EXT.get();
        let async_mode = ext
            .to_persistent_env_extension()
            .to_env_extension()
            .async_mode()
            .clone();
        let inhabited = lean_types::init::prelude::Inhabited::mk(lean_obj::LArray::new());
        let kinds = crate::env::env_extension::map_find(
            inhabited,
            ext,
            env,
            thm.clone(),
            &async_mode,
            lean_types::lean::environment::OLeanLevel::from_repr(0),
        );
        // `congrKindsExt.find? (← getEnv) thmName |>.getD #[]`
        let ks = match kinds.get() {
            Some(kinds) => {
                let kinds: &lean_obj::LArray<
                    lean_types::Boxed<lean_types::lean::meta::congr_theorems::CongrArgKind>,
                > = kinds;
                kinds
                    .iter()
                    .map(|k| k.as_obj().unbox().unwrap_or(usize::MAX) as u8)
                    .collect()
            }
            None => Vec::new(),
        };
        CongrConst::Found(chk.ctx.name_id(&mut chk.st, &thm), ks)
    }

    fn simp_take_macro_scope(chk: &mut slean_meta_arena::Checker<'_, Self>) {
        foreign::take_macro_scope(chk);
    }

    fn simp_congr_theorems(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        n: NameId,
    ) -> Vec<slean_meta_arena::simp::CongrThm> {
        use lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheoremApi as _;
        let name = chk.ctx.name_obj(&chk.st, n);
        let c = seed(chk).congr.clone();
        let thms: Vec<_> = crate::simp::simp_congr_theorems::get(&c, &name)
            .iter()
            .cloned()
            .collect();
        thms.into_iter()
            .map(|t| slean_meta_arena::simp::CongrThm {
                name: chk.ctx.name_id(&mut chk.st, t.theorem_name()),
                hypotheses_pos: t
                    .hypotheses_pos()
                    .iter()
                    .map(|p| p.to_u64().unwrap_or(u64::MAX) as u32)
                    .collect(),
            })
            .collect()
    }

    fn simproc_array_count(chk: &mut slean_meta_arena::Checker<'_, Self>) -> usize {
        let s = seed(chk);
        if s.simprocs_on {
            s.simprocs.iter().count()
        } else {
            0
        }
    }

    fn simproc_candidates(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        j: usize,
        pre: bool,
        e: ExprId,
    ) -> slean_kernel::R<Vec<slean_meta_arena::simp::simproc::SimprocCand>> {
        let Some(s) = seed(chk).simprocs.iter().nth(j).cloned() else {
            return Ok(Vec::new());
        };
        let d = if pre { s.pre() } else { s.post() };
        let cands = with_tree(chk, d.as_obj().clone(), |chk, t| {
            slean_meta_arena::discr::get_match_with_extra(chk, t, e)
        })?;
        use slean_rt::containers::PersistentHashSetExt as _;
        let erased =
            lean_types::lean::data::persistent_hash_set::PersistentHashSet::<Name>::cast_ref(
                s.erased(),
            );
        let mut out = Vec::with_capacity(cands.len());
        for (o, extra) in cands {
            let entry = <SimprocEntry as Value>::from_obj(o);
            let n = entry.to_simproc_o_lean_entry().decl_name().clone();
            let is_erased = erased.contains(&n);
            // `proc : Simproc ⊕ DSimproc`: `.inr` (tag 1) is a `DSimproc`.
            let dsimproc = entry.proc().as_obj().tag() == Some(1);
            let name = chk.ctx.name_id(&mut chk.st, &n);
            seed(chk)
                .procs
                .entry(name)
                .or_insert_with(|| entry.proc().as_obj().clone());
            out.push(slean_meta_arena::simp::simproc::SimprocCand {
                name,
                extra,
                erased: is_erased,
                dsimproc,
            });
        }
        Ok(out)
    }

    fn simp_record_simproc(chk: &mut slean_meta_arena::Checker<'_, Self>, n: NameId, post: bool) {
        use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
        let name = chk.ctx.name_obj(&chk.st, n);
        let origin = Origin::decl(name, post, false);
        let s = seed(chk);
        let i = origin_ref(s, &origin);
        s.record_used(OriginRef(i));
    }

    fn simp_fvar_index(chk: &mut slean_meta_arena::Checker<'_, Self>, x: FVarId) -> Option<u64> {
        let FVarId(i) = x;
        if i & FOREIGN_FVAR == 0 {
            return None;
        }
        chk.ctx.fvar_index((i & !FOREIGN_FVAR) as usize)
    }

    fn simp_imported(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
    ) -> Option<slean_meta_arena::simp::Imported> {
        seed(chk).imported.take()
    }

    type CacheMark = Option<Obj>;

    fn simp_cache_mark(chk: &mut slean_meta_arena::Checker<'_, Self>) -> Self::CacheMark {
        foreign::lean_cache(chk)
    }

    fn simp_cache_restore(chk: &mut slean_meta_arena::Checker<'_, Self>, mark: Self::CacheMark) {
        if let Some(imp) = &mut seed(chk).imported {
            imp.cache.clear();
        }
        if let Some(cache) = mark {
            foreign::set_lean_cache(chk, cache);
        }
    }

    type UsedMark = (
        usize,
        Option<lean_types::lean::meta::tactic::simp::types::UsedSimps>,
    );

    fn simp_used_mark(chk: &mut slean_meta_arena::Checker<'_, Self>) -> Self::UsedMark {
        let lean = foreign::lean_used(chk);
        (seed(chk).used.len(), lean)
    }

    fn simp_used_rollback(chk: &mut slean_meta_arena::Checker<'_, Self>, mark: Self::UsedMark) {
        seed(chk).used.truncate(mark.0);
        if let Some(used) = mark.1 {
            foreign::set_lean_used(chk, used);
        }
    }

    fn simp_record(chk: &mut slean_meta_arena::Checker<'_, Self>, o: OriginRef) {
        seed(chk).record_used(o);
    }

    fn simp_trace(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ev: slean_meta_arena::simp::SimpTrace,
    ) {
        use slean_meta_arena::ArenaCtx as _;
        let at = TraceAt {
            locals: chk.ctx.mctx().open_locals().to_vec(),
            mvars: chk.ctx.arena.created_mvar_indices().len(),
        };
        if let Some(t) = &mut seed(chk).trace {
            t.push((ev, at));
        }
    }

    fn simp_trace_mvar_name(chk: &mut slean_meta_arena::Checker<'_, Self>, m: ExprId, n: NameId) {
        seed(chk).trace_names.push((m, n));
    }

    fn simp_thrown_caught(_chk: &mut slean_meta_arena::Checker<'_, Self>) {
        foreign::forget_thrown();
        THROWN_RECORD.with(|r| r.borrow_mut().take());
    }

    fn simp_throw(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        what: slean_meta_arena::simp::SimpThrow,
    ) -> Box<slean_kernel::KernelError> {
        foreign::throw(chk, what)
    }

    fn simp_record_tried(chk: &mut slean_meta_arena::Checker<'_, Self>, o: OriginRef) {
        if let Some(d) = &mut seed(chk).diag {
            d.tried.push(o);
        }
    }

    fn simp_record_congr(chk: &mut slean_meta_arena::Checker<'_, Self>, n: NameId) {
        if let Some(d) = &mut seed(chk).diag {
            d.congr.push(n);
        }
    }

    fn simp_match_eqns(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        n: NameId,
    ) -> Option<Vec<SimpThm>> {
        use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi as _};
        use lean_types::lean::meta::r#match::match_eqs_ext::{
            MatchEqns, MatchEqnsApi as _, MatchEqnsExtState, MatchEqnsExtStateApi as _,
        };
        use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
        if !seed(chk).use_def_eq_attr {
            return None;
        }
        let name = chk.ctx.name_obj(&chk.st, n);
        let base = crate::core::modifiers::mk_private_name(&chk.ctx.env, name.clone());
        let splitter = Name::str(base, lean_obj::LString::new("splitter"));
        if !crate::env::environment::contains_on_branch(&chk.ctx.env, &splitter) {
            // `Match.getEquationsFor` realizes them here: the run declines for them, or Lean
            // realizes them now where the run cannot decline.
            let r = foreign::Realize::MatchEqns(name.clone());
            if !foreign::realize_here(chk, &r) {
                foreign::want(r);
                return None;
            }
            if !crate::env::environment::contains_on_branch(&chk.ctx.env, &splitter) {
                return None;
            }
        }
        let env = chk.ctx.env.clone();
        let ext = crate::lean_globals::lean::meta::r#match::match_eqs_ext::MATCH_EQNS_EXT.get();
        let inst = crate::lean_globals::lean::meta::r#match::match_eqs_ext::INST_INHABITED_MATCH_EQNS_EXT_STATE
            .get();
        let mode = AsyncMode::r#async(AsyncBranch::AsyncEnv);
        let st: MatchEqnsExtState = crate::core::rt::compat::env_ext_get_state_unsafe(
            inst,
            ext,
            env.clone(),
            &mode,
            splitter,
            false,
        );
        let map: lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, MatchEqns> =
            Value::from_obj(st.map().clone());
        let found = crate::data::data::persistent_hash_map::find_q(
            slean_init::lean_globals::init::prelude::INST_B_EQ
                .get()
                .clone(),
            slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME
                .get()
                .clone(),
            &map,
            name,
        );
        let eqns = found.get()?.clone();
        let mut out = Vec::new();
        for eqn in eqns.eqn_names().iter() {
            let defeq = |attr| crate::env::attributes::has_tag(attr, env.clone(), eqn.clone());
            let rfl = defeq(crate::lean_globals::lean::def_eq_attrib::DEFEQ_ATTR.get());
            let backward_rfl =
                rfl || defeq(crate::lean_globals::lean::def_eq_attrib::BACKWARD_DEFEQ_ATTR.get());
            let origin = Origin::decl(eqn.clone(), true, false);
            let o = origin_ref(seed(chk), &origin);
            let c = chk.ctx.name_id(&mut chk.st, eqn);
            let ls = chk.st.intern_levels(&[]);
            let proof = chk.st.mk_const(c, ls);
            out.push(SimpThm {
                thm: ThmRef(u32::MAX),
                level_params: Vec::new(),
                // `eval_prio default`
                priority: 1000,
                perm: false,
                rfl,
                backward_rfl,
                origin: OriginRef(o),
                proof: Some(proof),
            });
        }
        Some(out)
    }

    fn simp_record_fvar(chk: &mut slean_meta_arena::Checker<'_, Self>, x: ExprId) {
        use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
        let slean_term::ExprView::FVar(FVarId(i)) = chk.st.expr_view(x) else {
            unreachable!("a let variable")
        };
        debug_assert!(i & FOREIGN_FVAR != 0, "a let variable of the question's");
        let fv = <lean_types::lean::expr::FVarId as Value>::from_obj(
            chk.ctx.dec.fvar_objs[(i & !FOREIGN_FVAR) as usize].clone(),
        );
        let origin = Origin::fvar(fv);
        let s = seed(chk);
        let o = origin_ref(s, &origin);
        s.record_used(OriginRef(o));
    }

    fn simp_synth_instance(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ty: ExprId,
    ) -> slean_kernel::R<Option<ExprId>> {
        // At the current position: under the engine's binders, their local context and local
        // instances. Meta's `trySynthInstance` answers under a trace option (its search traces
        // as Lean's); for a query naming one of the engine's own variables, whose answer the
        // native search does not keep (the variable's id is reused by a later binder) where
        // Meta's cache keys it by the variable's `FVarId` (each query under the same binder
        // answered once, as in Lean); and where the native search declines (a
        // `synthInstance.maxHeartbeats` of its own), from the state before the native search
        // and with its heartbeats taken back, but past the elaboration's `maxHeartbeats`, where
        // Lean's search in the same budget would fail: the run declines.
        if seed(chk).has_trace || slean_meta_arena::synth::names_checker_fvar(chk, ty) {
            return match foreign::synth_instance(chk, ty)? {
                Some(r) => Ok(r),
                None => slean_meta_arena::decline(
                    "simp: Lean's type class search on a term it cannot take",
                ),
            };
        }
        let cp = chk.ctx.arena.checkpoint();
        let heartbeats = slean_leanobj::abi::heartbeats();
        match synth_shadow::synth_instance_outside(chk, ty) {
            Err(e)
                if matches!(e.failure, slean_kernel::Failure::Decline)
                    && slean_meta_arena::thrown(&e).is_none()
                    && !chk.ctx.past_heartbeat_limit() =>
            {
                chk.ctx.arena.rollback(cp);
                slean_leanobj::abi::set_heartbeats(heartbeats);
                match foreign::synth_instance(chk, ty)? {
                    Some(r) => Ok(r),
                    None => Err(e),
                }
            }
            r => r,
        }
    }

    fn simp_skip_assigned_instances(chk: &mut slean_meta_arena::Checker<'_, Self>) -> bool {
        seed(chk).skip_assigned_instances
    }

    fn simp_use_backward_defeq(chk: &mut slean_meta_arena::Checker<'_, Self>) -> bool {
        seed(chk).use_backward_defeq
    }

    fn simp_record_decl(chk: &mut slean_meta_arena::Checker<'_, Self>, n: NameId) {
        use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
        let name = chk.ctx.name_obj(&chk.st, n);
        let origin = Origin::decl(name, true, false);
        let s = seed(chk);
        let i = origin_ref(s, &origin);
        s.record_used(OriginRef(i));
    }

    fn simp_congr_cache_none(chk: &mut slean_meta_arena::Checker<'_, Self>, f: ExprId) {
        seed(chk).congr_none.push(f);
    }

    fn simp_is_irreducible(chk: &mut slean_meta_arena::Checker<'_, Self>, n: NameId) -> bool {
        let name = chk.ctx.name_obj(&chk.st, n);
        matches!(
            crate::env::reducibility_attrs::get_reducibility_status_core(&chk.ctx.env, &name),
            lean_types::lean::reducibility_attrs::ReducibilityStatus::Irreducible
        )
    }

    fn simp_foreign_simproc(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        n: NameId,
        e: ExprId,
        ctx: slean_meta_arena::simp::CallCtx,
    ) -> slean_kernel::R<Option<slean_meta_arena::simp::Step>> {
        foreign::simproc(chk, n, e, ctx)
    }

    fn simp_is_subobject_field(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        s: NameId,
        field: NameId,
    ) -> bool {
        let (s, field) = (
            chk.ctx.name_obj(&chk.st, s),
            chk.ctx.name_obj(&chk.st, field),
        );
        crate::env::structure::is_subobject_field_q(chk.ctx.env.clone(), s, field)
            .get()
            .is_some()
    }

    fn simp_discharge_eqn_thm_hypothesis(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
        ctx: slean_meta_arena::simp::CallCtx,
    ) -> slean_kernel::R<Option<Option<ExprId>>> {
        foreign::discharge_eqn_thm_hypothesis(chk, e, ctx)
    }

    fn simp_resolve_binder_name_hint(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> slean_kernel::R<Option<ExprId>> {
        foreign::resolve_binder_name_hint(chk, e)
    }

    fn simp_methods_step(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        post: bool,
        e: ExprId,
        ctx: slean_meta_arena::simp::CallCtx,
    ) -> slean_kernel::R<Option<slean_meta_arena::simp::Step>> {
        foreign::methods_step(chk, post, e, ctx)
    }

    fn simp_ground(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
        ctx: slean_meta_arena::simp::CallCtx,
    ) -> slean_kernel::R<Option<slean_meta_arena::simp::Step>> {
        foreign::simp_ground(chk, e, ctx)
    }

    fn simp_ground_eqns(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        n: NameId,
    ) -> slean_kernel::R<Option<Vec<SimpThm>>> {
        use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
        let name = chk.ctx.name_obj(&chk.st, n);
        if foreign::ground_eqns(&name).is_none() {
            // `getEqnsFor?` may make them: the run declines for them, realized (or found
            // missing) outside it, or Lean realizes them now where the run cannot decline.
            let r = foreign::Realize::Eqns(name.clone());
            if !foreign::realize_here(chk, &r) {
                foreign::want(r);
                return slean_meta_arena::decline("simp: sevalGround's equation theorems");
            }
        }
        let Some(known) = foreign::ground_eqns(&name) else {
            return slean_meta_arena::decline("simp: sevalGround's equation theorems");
        };
        let Some(eqns) = known else {
            return Ok(None);
        };
        let mut out = Vec::with_capacity(eqns.len());
        for (eqn, rfl, backward_rfl) in eqns {
            let origin = Origin::decl(eqn.clone(), true, false);
            let o = origin_ref(seed(chk), &origin);
            let c = chk.ctx.name_id(&mut chk.st, &eqn);
            let ls = chk.st.intern_levels(&[]);
            let proof = chk.st.mk_const(c, ls);
            out.push(SimpThm {
                thm: ThmRef(u32::MAX),
                level_params: Vec::new(),
                priority: 1000,
                perm: false,
                rfl,
                backward_rfl,
                origin: OriginRef(o),
                proof: Some(proof),
            });
        }
        Ok(Some(out))
    }

    fn simp_methods_dstep(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        post: bool,
        e: ExprId,
        ctx: slean_meta_arena::simp::CallCtx,
    ) -> slean_kernel::R<Option<slean_meta_arena::simp::DStep>> {
        foreign::methods_dstep(chk, post, e, ctx)
    }

    fn simp_methods_discharge(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
        ctx: slean_meta_arena::simp::CallCtx,
    ) -> slean_kernel::R<Option<Option<ExprId>>> {
        foreign::methods_discharge(chk, e, ctx)
    }

    fn simp_smart_unfolding(chk: &mut slean_meta_arena::Checker<'_, Self>, n: NameId) -> bool {
        chk.ctx.smart_unfolding && Self::simp_has_smart_unfolding_decl(chk, n)
    }

    fn simp_has_smart_unfolding_decl(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        n: NameId,
    ) -> bool {
        let name = chk.ctx.name_obj(&chk.st, n);
        let su = crate::meta::whnf::mk_smart_unfolding_name_for(&name);
        crate::env::environment::find(&chk.ctx.env, &su, false).is_some()
    }

    fn simp_decl_erased(chk: &mut slean_meta_arena::Checker<'_, Self>, n: NameId) -> bool {
        let name = chk.ctx.name_obj(&chk.st, n);
        let origin =
            lean_types::lean::meta::tactic::simp::simp_theorems::Origin::decl(name, true, false);
        let trees = seed(chk)
            .trees
            .iter()
            .cloned()
            .collect::<lean_obj::LArray<_>>();
        crate::simp::simp_theorems::simp_theorems_array_is_erased(&trees, &origin)
    }

    fn simp_reduce_matcher(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> slean_kernel::R<Option<Option<ExprId>>> {
        foreign::reduce_matcher(chk, e)
    }

    fn simp_rec_depth(chk: &mut slean_meta_arena::Checker<'_, Self>) -> (u64, u64) {
        seed(chk).rec_depth
    }

    fn is_implementation_detail_fvar(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        x: ExprId,
    ) -> bool {
        let TExprView::FVar(FVarId(i)) = chk.st.expr_view(x) else {
            return false;
        };
        if i & FOREIGN_FVAR == 0 {
            return false;
        }
        let Some(o) = chk
            .ctx
            .dec
            .fvar_objs
            .get((i & !FOREIGN_FVAR) as usize)
            .cloned()
        else {
            return false;
        };
        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(&o).clone();
        crate::data::vocab::local_context::find_q(chk.ctx.lctx.clone(), id)
            .get()
            .is_some_and(|d| crate::data::vocab::local_context::is_implementation_detail(d))
    }

    fn is_class_constructor(chk: &mut slean_meta_arena::Checker<'_, Self>, c: NameId) -> bool {
        let Some(info) = chk.find_or_load_const(c) else {
            return false;
        };
        let slean_term::decl::ConstantInfo::Ctor(ctor) = &*info else {
            return false;
        };
        let induct = ctor.induct;
        <MetaCtx as slean_meta_arena::ArenaCtx>::is_class(chk, induct)
    }
}

/// `Simp.Config` as the engine reads it.
fn simp_config(c: &lean_types::init::meta_types::SimpConfig) -> SimpConfig {
    use lean_types::init::meta_types::SimpConfigApi as _;
    SimpConfig {
        max_steps: c.max_steps().to_u64().unwrap_or(u64::MAX),
        max_discharge_depth: c.max_discharge_depth().to_u64().unwrap_or(u64::MAX),
        contextual: c.contextual(),
        memoize: c.memoize(),
        single_pass: c.single_pass(),
        zeta: c.zeta(),
        beta: c.beta(),
        eta: c.eta(),
        iota: c.iota(),
        proj: c.proj(),
        decide: c.decide(),
        arith: c.arith(),
        auto_unfold: c.auto_unfold(),
        dsimp: c.dsimp(),
        ground: c.ground(),
        unfold_partial_app: c.unfold_partial_app(),
        zeta_delta: c.zeta_delta(),
        index: c.index(),
        implicit_def_eq_proofs: c.implicit_def_eq_proofs(),
        zeta_unused: c.zeta_unused(),
        zeta_have: c.zeta_have(),
        let_to_have: c.let_to_have(),
        congr_consts: c.congr_consts(),
        instances: c.instances(),
        warn_exponents: c.warn_exponents(),
    }
}

/// Whether `a` and `b` are the same term but for their metadata maps (each `mdata` at the same
/// place).
fn up_to_mdata(chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>, a: ExprId, b: ExprId) -> bool {
    up_to(chk, a, b, &mut |_, _, _| false)
}

/// [`up_to_mdata`], two different metavariables also taken as the same where `mvars` says so.
fn up_to(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    a: ExprId,
    b: ExprId,
    mvars: &mut impl FnMut(&slean_meta_arena::Checker<'_, MetaCtx<'_>>, ExprId, ExprId) -> bool,
) -> bool {
    let mut seen = rustc_hash::FxHashSet::default();
    let mut stack = vec![(a, b)];
    while let Some((x, y)) = stack.pop() {
        if x == y || !seen.insert((x, y)) {
            continue;
        }
        use TExprView as V;
        match (chk.st.expr_view(x), chk.st.expr_view(y)) {
            (V::MData(_, x1), V::MData(_, y1)) => stack.push((x1, y1)),
            (V::App(f1, a1), V::App(f2, a2)) => {
                stack.push((f1, f2));
                stack.push((a1, a2));
            }
            (V::Lam(n1, t1, b1, i1), V::Lam(n2, t2, b2, i2))
            | (V::Pi(n1, t1, b1, i1), V::Pi(n2, t2, b2, i2)) => {
                if n1 != n2 || i1 != i2 {
                    return false;
                }
                stack.push((t1, t2));
                stack.push((b1, b2));
            }
            (V::Let(n1, t1, v1, b1, d1), V::Let(n2, t2, v2, b2, d2)) => {
                if n1 != n2 || d1 != d2 {
                    return false;
                }
                stack.push((t1, t2));
                stack.push((v1, v2));
                stack.push((b1, b2));
            }
            (V::Proj(s1, i1, e1), V::Proj(s2, i2, e2)) => {
                if s1 != s2 || i1 != i2 {
                    return false;
                }
                stack.push((e1, e2));
            }
            (V::MVar(_), V::MVar(_)) if mvars(chk, x, y) => {}
            _ => return false,
        }
    }
    true
}

// ---------------------------------------------------------------------------------------------
// The comparison (`SLEAN_DEBUG=simp-shadow`).

#[derive(Default)]
struct Counts {
    agree: u64,
    differ: u64,
    declined: u64,
    skipped: FxHashMap<&'static str, u64>,
    obj_ns: u64,
    native_ns: u64,
    decline_reasons: FxHashMap<String, u64>,
    samples: Vec<String>,
}

static COUNTS: std::sync::Mutex<Option<Counts>> = std::sync::Mutex::new(None);

fn with_counts(f: impl FnOnce(&mut Counts)) {
    static HOOKED: std::sync::Once = std::sync::Once::new();
    HOOKED.call_once(|| {
        slean_rt::io::at_exit(|| {
            let g = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
            let Some(c) = g.as_ref() else {
                return;
            };
            let skipped: u64 = c.skipped.values().sum();
            eprintln!(
                "simp-shadow: agree {}, differ {}, declined {}, skipped {}; obj {:.1} ms, native {:.1} ms (agreeing)",
                c.agree,
                c.differ,
                c.declined,
                skipped,
                c.obj_ns as f64 / 1e6,
                c.native_ns as f64 / 1e6
            );
            let mut ss: Vec<_> = c.skipped.iter().collect();
            ss.sort_by(|a, b| b.1.cmp(a.1));
            for (r, n) in ss {
                eprintln!("simp-shadow skipped {n}: {r}");
            }
            let mut rs: Vec<_> = c.decline_reasons.iter().collect();
            rs.sort_by(|a, b| b.1.cmp(a.1));
            for (r, n) in rs.iter().take(25) {
                eprintln!("simp-shadow declined {n}: {r}");
            }
            for s in &c.samples {
                eprintln!("simp-shadow sample: {s}");
            }
        })
    });
    let mut g = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
    f(g.get_or_insert_with(Counts::default))
}

fn skip(why: &'static str) {
    with_counts(|c| *c.skipped.entry(why).or_insert(0) += 1);
}

/// Redoes the `Simp.main` call `simp e` of `sm` natively from `before`, and compares the result
/// with Meta's `r` (Meta's call took `obj_ns`).
pub(crate) fn shadow(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    before: Before,
    r: &SimpResult,
    obj_ns: u64,
) -> crate::meta::imports::MetaResult<()> {
    shadow_at(sm, e, before, r, obj_ns, Entry::Simp)
}

/// [`shadow`] for a `Simp.dsimpMain` call: Meta's term `r`.
pub(crate) fn shadow_dsimp(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    before: Before,
    r: &Expr,
    obj_ns: u64,
) -> crate::meta::imports::MetaResult<()> {
    let r = crate::simp::types::result_of(r.clone());
    shadow_at(sm, e, before, &r, obj_ns, Entry::Dsimp)
}

fn shadow_at(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    mut before: Before,
    r: &SimpResult,
    obj_ns: u64,
    entry: Entry,
) -> crate::meta::imports::MetaResult<()> {
    if foreign::in_closure() {
        return Ok(());
    }
    // The realizations of an earlier call do not hold: the run starts from the state Meta's call
    // started from.
    foreign::forget_congr_realized();
    // Meta's result read in the metavariable context its run left: what its closures assigned
    // there (a metavariable, a universe level) instantiated, as the engine's answers from them
    // come back.
    let r = {
        use crate::meta::basic::MetaOps as _;
        use crate::simp::runtime::SimpOps as _;
        use lean_types::lean::meta::tactic::simp::types::ResultApi as _;
        let mut mctx = sm.meta_m().mctx();
        let mut inst = |x: &Expr| -> Expr {
            if !(x.has_expr_mvar() || x.has_level_mvar()) {
                return x.clone();
            }
            let p = crate::meta::imports::instantiate_mvars_core(mctx.clone(), x.clone());
            mctx = p.snd().clone();
            p.fst().clone()
        };
        let expr = inst(r.expr());
        let proof = r.proof_q().get().map(&mut inst);
        crate::simp::types::mk_result(expr, proof, r.cache())
    };
    // What Meta's run wrote, its closures' state included (a `conv` pattern's goals, `ring_nf`'s
    // atoms), taken back so that the engine's closures run from the state Meta's started from,
    // and put forward after; a task Meta's run spawned leaves the call uncompared.
    let redo = match before.journal.take().map(|j| j.rollback_redo()) {
        None => None,
        Some(Ok(redo)) => Some(redo),
        Some(Err(slean_rt::refs::Leaky)) => {
            skip("a task Meta's run spawned");
            return Ok(());
        }
    };
    // A leaky rollback is logged and counted by the run; Meta's answer stands. A constant the
    // run declined for is realized and the call runs again, as when promoting.
    let mut before = Some(before);
    // The comparison's runs (and the realizations they ask for, which Meta's run made) are not
    // Lean's: the heartbeats they take go back after them.
    let heartbeats = slean_leanobj::abi::heartbeats();
    for _ in 0..REALIZE_TRIES {
        let b = before.take().unwrap_or_else(|| {
            let mut b = Before::of(sm);
            drop(b.journal.take());
            b
        });
        let ran = run(sm, e, b, Mode::Shadow(&r, obj_ns), &entry);
        // An interrupt Lean's code met inside the run passes on, Meta's state put forward first.
        if let Some(interrupt) = foreign::take_interrupt() {
            slean_leanobj::abi::set_heartbeats(heartbeats);
            if let Some(redo) = redo {
                redo.apply();
            }
            return Err(interrupt);
        }
        match ran {
            Ok(Ran::Realize(w)) => match foreign::realize(sm, &w) {
                Ok(()) => {}
                // Meta's state is put forward before the interrupt passes on.
                Err(ex)
                    if {
                        use lean_obj::except::LeanException as _;
                        ex.is_interrupt()
                    } =>
                {
                    if let Some(redo) = redo {
                        redo.apply();
                    }
                    return Err(ex);
                }
                Err(_) => {
                    skip("a realization that threw");
                    break;
                }
            },
            _ => break,
        }
    }
    slean_leanobj::abi::set_heartbeats(heartbeats);
    if let Some(redo) = redo {
        redo.apply();
    }
    Ok(())
}

/// The call a native run answers: `Simp.main`'s `simp e`, `Simp.dsimpMain`'s `dsimp e`, or one
/// of simp's steps a tactic's code takes at `e` ([`promote_op`]).
#[derive(Clone)]
enum Entry {
    Simp,
    Dsimp,
    Op(Op),
}

/// One of simp's steps a tactic's code takes at a term (from its methods, or in a `SimpM` of its
/// own), answered by the engine with the call's methods ([`promote_op`]).
#[derive(Clone)]
pub(crate) enum Op {
    /// `Simp.preDefault s e` (`Simp.postDefault s e` when `post`): the default methods' step over
    /// the simprocs `s`, whatever the call's methods (their discharger is the call's).
    Default {
        post: bool,
        simprocs: lean_obj::LArray<Simprocs>,
    },
    /// `Simp.tryTheorem? e thm`
    TryTheorem(SimpTheorem),
    /// `Simp.simpMatchCore matcher e`
    SimpMatchCore(Name),
    /// `Simp.simpMatchDiscrs? info e`: the matcher's prefix (its parameters and motive), its
    /// discriminants and its arity.
    SimpMatchDiscrs {
        prefix: usize,
        ndiscrs: usize,
        arity: usize,
    },
    /// `Simp.dischargeRfl e`
    DischargeRfl,
    /// `Simp.rewrite? e s erased tag rflOnly`: the tree `s`, the erased set `erased` (`tag` names
    /// only debug traces).
    Rewrite {
        tree: Obj,
        erased: Obj,
        rfl_only: bool,
    },
}

/// What the engine answered: a call's result, or a step's.
enum Answer {
    Result(slean_meta_arena::simp::Res),
    Step(slean_meta_arena::simp::Step),
    /// An `Option Result`.
    OptResult(Option<slean_meta_arena::simp::Res>),
    /// An `Option Expr`.
    OptExpr(Option<ExprId>),
}

/// What a native run of a `Simp.main` call is for.
enum Mode<'a> {
    /// Compared with Meta's result (Meta's call took the time given): `SLEAN_DEBUG=simp-shadow`.
    Shadow(&'a SimpResult, u64),
    /// The call's answer, with its effects, when the engine runs it to the end.
    Promote,
}

/// A native run's answer to a `Simp.main` call and its effects in Lean's state.
pub(crate) struct Promoted {
    /// The answer: a `Simp.Result`, or a step's `Simp.Step`.
    answer: Obj,
    write_back: WriteBack,
    /// The entries the call added to `Simp.State.cache`, in Lean's order (those under a binder of
    /// the call left out: their variables are never made again, so no later call finds them).
    cache: Vec<(Expr, SimpResult)>,
    /// The entries the call's `dsimp`s added to `Simp.State.dsimpCache`, likewise.
    dsimp: Vec<(Expr, Expr)>,
    /// The theorems and declarations used, in Lean's order (`recordSimpTheorem`).
    used: Vec<Origin>,
    /// Under `diagnostics`, what the call adds to Meta's and the simp state's counters.
    diag: Option<Box<Diag>>,
    /// Under simp's trace classes, the messages the call traced.
    traces: Option<Box<Traces>>,
    num_steps: u64,
    /// The reads the engine noted for an enclosing type class search's cache entry.
    reads: u8,
    /// The `let` variables of the call's local context its reductions unfolded under
    /// `trackZetaDelta` (`whnfEasyCases`' `zetaDeltaFVarIds`), in their order.
    zeta_delta: Vec<lean_types::lean::expr::FVarId>,
    /// The literals that left a `Nat` operation of the call unevaluated where Meta warns (a
    /// reduction's, a `reducePow` simproc's under `warnExponents`).
    unevaluated: Vec<crate::meta::whnf_shadow::UnevaluatedNat>,
}

/// The messages a promoted call traced, each with its class, and the context they print in: the
/// metavariables the run made (named by their binders where a telescope made them), and the
/// variables of the binders the run was under.
struct Traces {
    nodes: Vec<TraceNode>,
    /// The metavariables the run made, in order.
    mvars: Vec<(lean_types::lean::expr::MVarId, u64, Expr)>,
    names: Vec<(lean_types::lean::expr::MVarId, Name)>,
    /// The engine's binders' variables the messages' contexts hold, by their numbers.
    locals: FxHashMap<u32, TraceLocal>,
}

/// A variable of the engine's binders, declared in a message's local context.
struct TraceLocal {
    id: lean_types::lean::expr::FVarId,
    name: Name,
    ty: Expr,
    value: Option<Expr>,
    bi: lean_types::lean::expr::BinderInfo,
}

/// Where a message was traced: the engine's binders open (their variables' numbers, outermost
/// first) and how many metavariables the run had made (Lean's message keeps the contexts of
/// that moment: a variable of a binder closed since, or a later metavariable of the same name,
/// is not there).
#[derive(Clone)]
struct TraceAt {
    locals: Vec<u32>,
    mvars: usize,
}

/// A traced message, or a trace node and the messages traced under it.
enum TraceNode {
    /// `trace[cls] msg`
    Msg(Name, lean_types::lean::message::MessageData, TraceAt),
    /// `discharge?'`'s `withTraceNode `Meta.Tactic.simp.discharge`: its message, where it was
    /// built (after the discharger), its children.
    Discharge(
        lean_types::lean::message::MessageData,
        TraceAt,
        Vec<TraceNode>,
    ),
}

/// What a promoted call under `diagnostics` adds to the counters (`modifyDiag`, `recordUnfold`,
/// `recordInstance`), each in the order the call recorded it.
/// What a run that threw had recorded, as Lean's state holds it when Meta's run throws there (a
/// `StateRefT` keeps what was written before the exception): the theorems it used, its
/// diagnostics, its traces and its step count. `checkLoops` reads the used theorems after the
/// exception it catches, `Simp.main`'s `reportDiag` the diagnostics.
struct Thrown {
    used: Vec<Origin>,
    diag: Option<Box<Diag>>,
    traces: Option<Box<Traces>>,
    num_steps: u64,
}

thread_local! {
    /// The record of the run whose exception [`foreign::take_thrown`] holds ([`Thrown`]), for
    /// [`promote_at`] to write before it throws.
    static THROWN_RECORD: std::cell::RefCell<Option<Box<Thrown>>> =
        const { std::cell::RefCell::new(None) };
}

struct Diag {
    /// `recordSimpTheorem`'s: a failed discharger's included.
    used: Vec<Origin>,
    tried: Vec<Origin>,
    congr: Vec<Name>,
    /// The declarations the run's reductions unfolded, and how many times.
    unfolds: Vec<(Name, u64)>,
    /// The instances the nested type class searches used.
    instances: Vec<Name>,
    /// The theorems the index would not have found (`index := false`).
    bad_keys: Vec<SimpTheorem>,
}

/// The engine's answer to the `Simp.main` call `simp e` of `sm`, from the state as it is; `None`:
/// Meta answers (the engine declined, or its result or effects cannot be written).
pub(crate) fn promote(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
) -> crate::meta::imports::MetaResult<Option<Box<Promoted>>> {
    promote_at(sm, e, Entry::Simp)
}

/// [`promote`] for one of simp's steps a tactic's code takes at `e` ([`apply_op`]).
pub(crate) fn promote_op(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    op: Op,
) -> crate::meta::imports::MetaResult<Option<Box<Promoted>>> {
    promote_at(sm, e, Entry::Op(op))
}

/// The engine's run of the step `op` at `id`.
fn run_op(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    s: &mut slean_meta_arena::simp::Simp,
    id: ExprId,
    op: &Op,
) -> slean_kernel::R<Answer> {
    use slean_meta_arena::simp as engine;
    match op {
        Op::Default { post, .. } => engine::default_step(chk, s, id, *post).map(Answer::Step),
        Op::TryTheorem(thm) => {
            let t = {
                let sd = seed(chk);
                let n = sd.thms.len() as u32;
                sd.thms.push(thm.clone());
                ThmRef(n)
            };
            let thm = <MetaCtx as engine::SimpHost>::simp_thm(chk, t)?;
            engine::try_theorem(chk, s, id, &thm).map(Answer::OptResult)
        }
        Op::SimpMatchCore(n) => {
            let c = chk.ctx.name_id(&mut chk.st, n);
            let r = engine::simp_match_core(chk, s, id, c)?;
            Ok(Answer::Step(match r {
                Some(r) => engine::Step::Visit(r),
                None => engine::Step::Continue(None),
            }))
        }
        Op::SimpMatchDiscrs {
            prefix,
            ndiscrs,
            arity,
        } => {
            engine::simp_match_discrs(chk, s, id, *prefix, *ndiscrs, *arity).map(Answer::OptResult)
        }
        Op::DischargeRfl => engine::discharge_rfl(chk, s, id).map(Answer::OptExpr),
        Op::Rewrite {
            tree,
            erased,
            rfl_only,
        } => {
            seed(chk).extra_tree = Some((tree.clone(), erased.clone()));
            engine::rewrite_extra(chk, s, id, *rfl_only).map(Answer::OptResult)
        }
    }
}

/// [`promote`] for a `Simp.dsimpMain` call.
pub(crate) fn promote_dsimp(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
) -> crate::meta::imports::MetaResult<Option<Box<Promoted>>> {
    promote_at(sm, e, Entry::Dsimp)
}

fn promote_at(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    entry: Entry,
) -> crate::meta::imports::MetaResult<Option<Box<Promoted>>> {
    // `sevalGround`'s equation theorems realized for an earlier top-level call are found again
    // (the environment may have moved on).
    if !foreign::in_closure() {
        foreign::forget_ground_eqns();
        foreign::forget_congr_realized();
    }
    // A constant the run declined for is realized, as Meta's call realizes it where the engine
    // met it, and the call runs again.
    for _ in 0..REALIZE_TRIES {
        let before = Before::of(sm);
        // A run that declines leaves no trace in Lean's state, its heartbeats included: Meta's
        // run then counts as stock Lean's does.
        let heartbeats = slean_leanobj::abi::heartbeats();
        let ran = run(sm, e, before, Mode::Promote, &entry);
        // An interrupt Lean's code met inside the run passes on now, and so does the exception a
        // closure threw: Meta's run throws it there too.
        let record = THROWN_RECORD.with(|r| r.borrow_mut().take());
        if let Some(interrupt) = foreign::take_interrupt() {
            return Err(interrupt);
        }
        if let Some(ex) = foreign::take_thrown() {
            if let Some(t) = record {
                let Thrown {
                    used,
                    diag,
                    traces,
                    num_steps,
                } = *t;
                if let Some(t) = traces {
                    use crate::simp::runtime::SimpOps as _;
                    replay_traces(sm.meta_m(), *t)?;
                }
                apply_records(sm, used, diag, num_steps)?;
            }
            return Err(ex);
        }
        match ran {
            Ok(Ran::Answer(Some(p))) => return Ok(Some(p)),
            Ok(Ran::Answer(None)) => {
                slean_leanobj::abi::set_heartbeats(heartbeats);
                return Ok(None);
            }
            Ok(Ran::Realize(w)) => {
                slean_leanobj::abi::set_heartbeats(heartbeats);
                foreign::realize(sm, &w)?;
            }
            Err(slean_rt::refs::Leaky) => {
                use crate::simp::runtime::SimpOps as _;
                return crate::meta::imports::throw_error_meta(
                    sm.meta_m(),
                    crate::m!(
                        "internal error: a native `simp` run declined after a closure it called spawned a task, whose writes cannot be put back (spec 027 FR27)"
                    ),
                );
            }
        }
    }
    Ok(None)
}

/// How many constants a native run of one call may decline for and have realized before Meta
/// answers the call.
const REALIZE_TRIES: usize = 32;

/// What a native run gives: its answer (in a promotion, the engine's, if it gave one), or the
/// constant it declined for, to realize before the call runs again ([`foreign::want`]).
enum Ran {
    Answer(Option<Box<Promoted>>),
    Realize(foreign::Realize),
}

/// [`apply`] for a `Simp.dsimpMain` call: its term.
pub(crate) fn apply_dsimp(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    p: Box<Promoted>,
) -> crate::meta::imports::MetaResult<Expr> {
    use lean_types::lean::meta::tactic::simp::types::ResultApi as _;
    Ok(apply(sm, p)?.expr().clone())
}

/// `p`'s effects written into Lean's state (Meta's caches, metavariables and name generator; the
/// call's `Simp.State`), and its answer.
pub(crate) fn apply(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    p: Box<Promoted>,
) -> crate::meta::imports::MetaResult<SimpResult> {
    Ok(Value::from_obj(apply_answer(sm, p)?))
}

/// [`apply`] for a step ([`promote_op`]): its answer (a `Simp.Step`, an `Option Result`, an
/// `Option Expr`).
pub(crate) fn apply_op<T: Value>(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    p: Box<Promoted>,
) -> crate::meta::imports::MetaResult<T> {
    Ok(Value::from_obj(apply_answer(sm, p)?))
}

/// `p`'s effects written into Lean's state, and its answer's object.
fn apply_answer(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    p: Box<Promoted>,
) -> crate::meta::imports::MetaResult<Obj> {
    use crate::simp::runtime::SimpOps as _;
    let Promoted {
        answer,
        write_back,
        cache,
        dsimp,
        used,
        diag,
        traces,
        num_steps,
        reads,
        zeta_delta,
        unevaluated,
    } = *p;
    {
        let m = sm.meta_m();
        synth_shadow::record_search_deps(m.inner_mut(), reads)?;
        synth_shadow::LeanTiers::flush_kept(m)?;
        meta_tiers::MetaTiers::flush_kept(m);
        // The messages, in the context they were traced in: before the run's assignments.
        if let Some(t) = traces {
            replay_traces(m, *t)?;
        }
        apply_write_back(m, None, write_back);
        for fv in zeta_delta {
            crate::meta::basic_misc::add_zeta_delta_fvar_id(m, fv);
        }
        crate::meta::whnf_shadow::warn_unevaluated(m, unevaluated)?;
    }
    apply_records(sm, used, diag, num_steps)?;
    // A call answered in the `Simp.State` a native run shares with the closure it runs (a step
    // of its methods, `Simp.simp` from Lean's code): that run takes the entries in.
    foreign::note_nested_cache(sm, &cache);
    sm.modify_simp_state(|st| {
        use lean_types::lean::meta::tactic::simp::types::StateApi as _;
        use slean_rt::containers::smap::SMapExt as _;
        let mut c =
            <lean_types::lean::data::s_map::SMap<Expr, SimpResult> as Value>::cast_ref(st.cache())
                .clone();
        for (k, r) in cache {
            c = c.insert(k, r);
        }
        let mut d = st.dsimp_cache().clone();
        for (k, v) in &dsimp {
            d = crate::simp::dsimp::dsimp_cache_insert(d, k, v);
        }
        st.with_cache(c.into_obj()).with_dsimp_cache(d)
    });
    Ok(answer)
}

/// A run's records written into the call's `Simp.State` and Meta's counters: the theorems it
/// used, its diagnostics, its step count.
fn apply_records(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    used: Vec<Origin>,
    diag: Option<Box<Diag>>,
    num_steps: u64,
) -> crate::meta::imports::MetaResult<()> {
    use crate::simp::runtime::SimpOps as _;
    if let Some(d) = diag {
        for o in &d.used {
            crate::simp::types::record_used_counter(sm, o);
        }
        for o in d.tried {
            crate::simp::types::record_tried_simp_theorem(sm, o)?;
        }
        for n in d.congr {
            crate::simp::types::record_congr_theorem(sm, n)?;
        }
        for t in d.bad_keys {
            crate::simp::types::record_theorem_with_bad_keys(sm, t)?;
        }
        let m = sm.meta_m();
        for (n, count) in d.unfolds {
            for _ in 0..count {
                crate::meta::basic_state::record_unfold(m, n.clone());
            }
        }
        for n in d.instances {
            crate::meta::imports::record_instance(m, n)?;
        }
    }
    for o in used {
        crate::simp::types::record_used_theorem(sm, o)?;
    }
    sm.modify_simp_state(|st| {
        use lean_types::lean::meta::tactic::simp::types::StateApi as _;
        st.with_num_steps(lean_obj::Nat::from_u64(num_steps))
    });
    Ok(())
}

/// The native run of `simp e` from `before`, for `mode`: in a promotion, its answer if the engine
/// gives one, or the constant it declined for, to realize. `Leaky` when it declined after a
/// closure it called spawned a task: what that task wrote could not be put back, so Meta cannot
/// answer from the state it would see.
fn run(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    before: Before,
    mode: Mode<'_>,
    entry: &Entry,
) -> Result<Ran, slean_rt::refs::Leaky> {
    use crate::simp::runtime::SimpOps as _;
    // What an earlier run declined for and nobody took (a decline the engine went past).
    let _ = foreign::take_wanted();
    use lean_types::lean::meta::basic::ConfigWithKeyApi as _;
    let methods = sm.methods().clone();
    let ctx: SimpContext = sm.simp_ctx().clone();
    let promoting = matches!(mode, Mode::Promote);
    let reentry = std::rc::Rc::new(foreign::Reentry::of(sm));
    // Methods `mkMethods` did not make (a tactic's own: `norm_num`'s, `ring_nf`'s, ...) are
    // Lean's to run, on the terms the engine hands over ([`foreign::methods_step`]).
    let (simprocs, default_discharge, custom_methods, seval) =
        match (registered_methods(&methods), entry) {
            // A default method's step runs over its own simprocs; what it recurses into (a
            // simproc's `simp`, `discharge?'`) runs the call's methods, a tactic's own included.
            (r, Entry::Op(Op::Default { simprocs, .. })) => (
                simprocs.clone(),
                r.as_ref().is_some_and(|(_, d, _)| *d),
                r.is_none(),
                false,
            ),
            (Some((s, d, se)), _) => (s, d, false, se),
            (None, _) => (lean_obj::LArray::new(), false, true, false),
        };
    let well_behaved = {
        use lean_types::lean::meta::tactic::simp::types::MethodsApi as _;
        methods.well_behaved_discharge()
    };
    let m = sm.meta_m();
    let mut cfg = simp_config(ctx.config());
    // The call's context where its caller moved it ([`slean_meta_arena::simp::Simp::enter`]):
    // `discharge?'` reads the context's own `maxDischargeDepth`.
    let (discharge_depth, parent, in_dsimp) = {
        use lean_types::lean::meta::tactic::simp::types::ContextApi as _;
        cfg.max_discharge_depth = u64::from(ctx.max_discharge_depth());
        (
            ctx.discharge_depth(),
            ctx.parent_q().get().cloned(),
            ctx.in_d_simp(),
        )
    };
    let simprocs_on = {
        use lean_types::lean::data::options::OptionApi as _;
        let opt = crate::lean_globals::lean::meta::tactic::simp::simproc::SIMPROCS.get();
        crate::data::data::options::get_bool(&m.options(), opt.name(), opt.def_value().get())
    };
    let rec_depth = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        let ctx = m.inner().ctx();
        let curr = ctx.curr_rec_depth().to_u64().unwrap_or(u64::MAX);
        let max = ctx.to_cold().max_rec_depth().to_u64().unwrap_or(0);
        (curr, max)
    };
    let has_trace = {
        use lean_types::lean::data::options::OptionsApi as _;
        m.inner().options().has_trace()
    };
    let skip_assigned_instances = {
        use lean_types::lean::data::options::OptionApi as _;
        let opt = crate::lean_globals::lean::meta::tactic::util::SKIP_ASSIGNED_INSTANCES.get();
        crate::data::data::options::get_bool(&m.options(), opt.name(), opt.def_value().get())
    };
    let use_backward_defeq = {
        use lean_types::lean::data::options::OptionApi as _;
        let opt = crate::lean_globals::lean::def_eq_attrib::USE_BACKWARD.get();
        crate::data::data::options::get_bool(&m.options(), opt.name(), opt.def_value().get())
    };
    let use_def_eq_attr = {
        use lean_types::lean::data::options::OptionApi as _;
        let opt =
            crate::lean_globals::lean::meta::tactic::simp::simp_theorems::USE_DEF_EQ_ATTR.get();
        crate::data::data::options::get_bool(&m.options(), opt.name(), opt.def_value().get())
    };
    let kenv = m.inner().with_state(|s| {
        let base = s
            .env()
            .as_obj()
            .ctor()
            .expect("an environment")
            .field(0)
            .clone();
        base.ctor().expect("a visibility map").field(0).clone()
    });
    let kenv = slean_kernel_lean::environment::Environment::from_obj(kenv);
    let lctx = m.lctx().clone();
    let mut persist = super::take_persist(&lctx);
    let Persist {
        arena,
        dec: pdec,
        session,
        imported,
        kept: kept_caches,
        synth_memo,
        meta_locals,
        spare_mctx,
        ..
    } = &mut *persist;
    let mut mctx_new = new_meta_ctx(m, pdec, spare_mctx);
    let diag_on = mctx_new.diag_on;
    let traces = simp_traces(m.inner());
    let base_cfg = mctx_new.acfg;
    let meta_cfg = arena_config(&ctx.meta_config().config(), base_cfg);
    let index_cfg = arena_config(&ctx.index_config().config(), base_cfg);
    mctx_new.meta_tiers = Some(before.tiers);
    // A metavariable the engine assigns by `synthPending` is resolved natively in its context.
    mctx_new.synth_seed = Some(Box::new(synth_shadow::SynthSeed {
        mctx: before.mctx.clone(),
        opts: synth_shadow::synth_options(&m.inner().options()),
        lean: Some(before.lean),
        lazy_lean: None,
        nested_telescope: Default::default(),
        id: synth_shadow::SynthSeed::next_id(),
        base_local_instances: Some(m.local_instances().clone()),
    }));
    mctx_new.simp = Some(Box::new(SimpSeed {
        trees: ctx.simp_theorems().iter().cloned().collect(),
        extra_tree: None,
        simprocs,
        simprocs_on,
        congr: ctx.congr_theorems().clone(),
        thms: Vec::new(),
        thm_index: FxHashMap::default(),
        thm_data: FxHashMap::default(),
        thm_proofs: FxHashMap::default(),
        fvar_index: FxHashMap::default(),
        fvar_indexed: 0,
        origins: Vec::new(),
        origin_index: FxHashMap::default(),
        erased: FxHashMap::default(),
        used: Vec::new(),
        diag: diag_on.then(SeedDiag::default),
        trace: traces_on(&traces).then(Vec::new),
        trace_names: Vec::new(),
        congr_none: Vec::new(),
        rec_depth,
        has_trace,
        skip_assigned_instances,
        use_backward_defeq,
        use_def_eq_attr,
        call: SIMP_CALLS.with(|c| {
            c.set(c.get() + 1);
            c.get()
        }),
        reentry: Some(reentry.clone()),
        procs: FxHashMap::default(),
        imported: None,
    }));
    let menv = crate::env::environment::set_recording_deps(mctx_new.env.clone(), false);
    // A constant a closure the run called added is found in the environment it left. A call
    // run inside a closure keeps the environment the closures of the run it is inside left: that
    // run looks its constants up there once the closure returns.
    if !foreign::in_closure() {
        foreign::forget_added();
    }
    let fallback = move |n: &Obj| -> Option<Obj> {
        let n = <Name as Value>::cast_ref(n);
        crate::env::environment::find_for_engine(&menv, n, false)
            .map(|c| c.into_obj())
            .or_else(|| foreign::added(n))
    };
    // The local context's declarations, whose free variables a theorem's proof may be.
    let lctx_fvars: Vec<Expr> = {
        use slean_rt::containers::PersistentArrayExt;
        let ds = lctx.decls();
        (0..PersistentArrayExt::size(ds))
            .filter_map(|i| PersistentArrayExt::get(ds, i).and_then(|d| d.get().cloned()))
            .map(|d| match d.view() {
                LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
                    Expr::fvar(fvar_id.clone())
                }
                LocalDeclView::_Phantom(..) => unreachable!(),
            })
            .collect()
    };
    enum Out {
        Agree(u64),
        Differ(String),
        Declined(String),
        Skipped(&'static str),
        Promoted(Box<Promoted>),
    }
    let mut too_big = false;
    let _locals_guard = super::guard_persist_locals(meta_locals);
    // The reference cells the run writes (through the Lean closures it hands terms to: an
    // `IO.Ref` a tactic captured, the monads' states), journaled until its answer is known. The
    // engine's own tasks (an environment lookup's) do only what Meta's run would do again; a
    // closure's are watched by its call's journal ([`foreign::call`]).
    let journal = slean_rt::refs::journal_begin_unwatched();
    let out = slean_kernel_lean::nbe_bridge::with_persistent_meta_checker(
        &kenv,
        &fallback,
        arena,
        mctx_new,
        |chk, kept| {
            if !kept {
                chk.ctx.dec.reset(lctx.clone());
                *session = None;
                *imported = Default::default();
                *kept_caches = None;
                *synth_memo = None;
            }
            chk.ctx.synth_memo = synth_memo.take();
            *chk.ctx.imported.borrow_mut() = std::mem::take(imported);
            let mut ran = false;
            let out = (|| {
                chk.ctx.dec.begin(lctx.clone(), Some(before.mctx.clone()));
                // A variable no local context of the question declares (one a `let` value of the
                // context names after the context lost it) is decoded without a declaration, as
                // in the native questions: the engine fails where it needs one, as Meta throws.
                chk.ctx.dec.allow_foreign_fvars = true;
                let Some(id) = chk.ctx.dec.expr(&mut chk.st, e.as_obj()) else {
                    return Out::Skipped("decoding the term");
                };
                let parent = match &parent {
                    None => None,
                    Some(p) => match chk.ctx.dec.expr(&mut chk.st, p.as_obj()) {
                        Some(p) => Some(p),
                        None => return Out::Skipped("decoding the context's parent"),
                    },
                };
                // Meta's result, to compare with.
                let meta = match mode {
                    Mode::Shadow(r, _) => {
                        let Some(rid) = chk.ctx.dec.expr(&mut chk.st, r.expr().as_obj()) else {
                            return Out::Skipped("decoding Meta's result");
                        };
                        let pid = match r.proof_q().get() {
                            Some(p) => match chk.ctx.dec.expr(&mut chk.st, p.as_obj()) {
                                Some(p) => Some(p),
                                None => return Out::Skipped("decoding Meta's proof"),
                            },
                            None => None,
                        };
                        Some((r, rid, pid))
                    }
                    Mode::Promote => None,
                };
                // The local context's variables, decoded.
                let mut scope_fvars: rustc_hash::FxHashSet<slean_term::ExprId> =
                    rustc_hash::FxHashSet::default();
                for x in &lctx_fvars {
                    if let Some(f) = chk.ctx.dec.expr(&mut chk.st, x.as_obj()) {
                        scope_fvars.insert(f);
                    }
                }
                // The cache the call starts with, decoded (its entries answer as in Lean).
                let mut cache = Vec::with_capacity(before.cache.len());
                let mut within = rustc_hash::FxHashSet::default();
                let key = scope_key(&scope_fvars);
                let mut in_scope = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
                                    e: slean_term::ExprId| {
                    if !chk.st.expr(e).has_fvar() {
                        return true;
                    }
                    match chk.ctx.dec.scope_verdicts.get(&e) {
                        Some(&(k, b)) if k == key => b,
                        _ => {
                            let b = fvars_within(chk, e, &scope_fvars, &mut within);
                            chk.ctx.dec.scope_verdicts.insert(e, (key, b));
                            b
                        }
                    }
                };
                for (k, v) in &before.cache {
                    // A key the question cannot decode, or with a variable not in this local
                    // context (an earlier call's binder: its id is never made again), matches no
                    // term of this call.
                    let Some(dk) = chk.ctx.dec.expr(&mut chk.st, k.as_obj()) else {
                        continue;
                    };
                    if !in_scope(chk, dk) {
                        continue;
                    }
                    // A result with a variable out of this local context (an earlier call's
                    // hypothesis, where calls share their state) answers a hit as it is, as in
                    // Lean.
                    let Some(dv) = chk.ctx.dec.expr(&mut chk.st, v.expr().as_obj()) else {
                        return Out::Skipped("decoding the cache");
                    };
                    let dp = match v.proof_q().get() {
                        Some(p) => match chk.ctx.dec.expr(&mut chk.st, p.as_obj()) {
                            Some(p) => Some(p),
                            None => return Out::Skipped("decoding the cache"),
                        },
                        None => None,
                    };
                    cache.push((dk, dv, dp, v.cache()));
                }
                let mut roots = vec![id];
                if let Some((_, rid, pid)) = meta {
                    roots.push(rid);
                    roots.extend(pid);
                }
                // An entry without metavariables reaches only the local context's variables, which
                // are roots already.
                for &(k, v, p, _) in &cache {
                    if [Some(k), Some(v), p]
                        .into_iter()
                        .flatten()
                        .any(|x| chk.st.expr(x).has_mvar())
                    {
                        roots.push(k);
                        roots.push(v);
                        roots.extend(p);
                    }
                }
                roots.extend(scope_fvars.iter().copied());
                if chk.ctx.dec.collect(&mut chk.st, &roots).is_none() {
                    return Out::Skipped("collecting the context");
                }
                chk.ctx.hints = Some(crate::meta::unification_hint::recorded_hints_tree(
                    &chk.ctx.env,
                ));
                let scope = chk.ctx.dec.lctx_list(&mut chk.st, &lctx);
                let mut mdecls = Vec::with_capacity(chk.ctx.dec.mvars.len());
                let mut ids = Vec::new();
                for i in std::mem::take(&mut chk.ctx.dec.mvars) {
                    let (mlctx, mscope) = chk.ctx.dec.lctx_scope(&mut chk.st, &i.lctx);
                    mdecls.push(slean_meta_arena::MVarDecl {
                        term: i.term,
                        ty: i.ty,
                        lctx: mlctx,
                        scope: mscope,
                        kind: match i.kind {
                            0 => slean_meta_arena::MVarKind::Natural,
                            1 => slean_meta_arena::MVarKind::Synthetic,
                            _ => slean_meta_arena::MVarKind::SyntheticOpaque,
                        },
                        depth: i.depth,
                        num_scope_args: i.num_scope_args,
                        instance_typed: i.instance_typed,
                    });
                    ids.push((i.term, i.id));
                }
                let ldecls = std::mem::take(&mut chk.ctx.dec.lmvars)
                    .into_iter()
                    .map(|i| slean_meta_arena::LMVarDecl {
                        level: i.level,
                        depth: i.depth,
                    })
                    .collect();
                let (depth, level_assign_depth) = {
                    use lean_types::lean::metavar_context::MetavarContextApi as _;
                    (
                        before.mctx.depth().to_u64().unwrap_or(0) as u32,
                        before.mctx.level_assign_depth().to_u64().unwrap_or(0) as u32,
                    )
                };
                chk.ctx.dec.sync_fvar_decls_len();
                ran = true;
                continue_session(chk, session);
                *chk.ctx.arena = slean_meta_arena::MCtx::new(
                    depth,
                    level_assign_depth,
                    mdecls,
                    ldecls,
                    std::mem::take(&mut chk.ctx.dec.eassigned),
                    std::mem::take(&mut chk.ctx.dec.lassigned),
                );
                // The delayed assignments the collection read (a local hypothesis's type naming
                // one, say): without them such a metavariable is one nothing assigned, which a
                // rewrite at a deeper depth cannot unify (`expandDelayedAssigned?`).
                for (m, da) in std::mem::take(&mut chk.ctx.dec.delayed_assigns) {
                    chk.ctx.arena.add_delayed(m, da);
                }
                chk.ctx.mvar_ids = ids;
                chk.ctx.arena.base_lctx = scope;
                {
                    use lean_types::init::meta_types::NameGeneratorApi as _;
                    let prefix = chk.ctx.name_id(&mut chk.st, before.ngen.name_prefix());
                    chk.ctx.arena.ngen = slean_meta_arena::NameGen {
                        prefix,
                        idx: before.ngen.idx().to_u64().unwrap_or(0),
                    };
                }
                let mut s =
                    slean_meta_arena::simp::Simp::new(cfg, meta_cfg, index_cfg, before.num_steps);
                s.enter(discharge_depth, parent, in_dsimp);
                s.default_discharge = default_discharge;
                s.well_behaved_discharge = well_behaved;
                s.custom_methods = custom_methods;
                s.diag = diag_on;
                s.traces = traces;
                s.seval = seval;
                // `diagnostics`: the declarations the run's reductions unfold are counted
                // (`recordUnfold`), for Meta's counter.
                if diag_on {
                    chk.unfolds = Some(Default::default());
                }
                let cache_start = cache.len();
                for (k, v, p, c) in cache {
                    let key = slean_meta_arena::simp::eqv_key(chk, k);
                    s.cache.insert(
                        key,
                        slean_meta_arena::simp::Res {
                            expr: v,
                            proof: p,
                            cache: c,
                        },
                    );
                    s.cache_order.push(k);
                }
                let t0 = std::time::Instant::now();
                // The shadow's closures run from the state Meta's call started from.
                let after = (!promoting).then(|| {
                    let a = reentry.states();
                    reentry.set_states(before.states.clone());
                    a
                });
                // Lean's metavariables the engine knows so far: the ones after, the closures made.
                let known = chk.ctx.mvar_ids.len();
                let res = match entry {
                    Entry::Simp => {
                        slean_meta_arena::simp::simp(chk, &mut s, id).map(Answer::Result)
                    }
                    Entry::Dsimp => {
                        slean_meta_arena::simp::dsimp_main(chk, &mut s, id).map(Answer::Result)
                    }
                    Entry::Op(op) => run_op(chk, &mut s, id, op),
                };
                if let Some(a) = after {
                    reentry.set_states(a);
                }
                // A custom `canUnfold` predicate (`withCanUnfoldPred`), which the engine's
                // reductions ask as Meta's do, threw: Meta's run meets the same exception.
                if chk
                    .ctx
                    .custom_can_unfold
                    .as_ref()
                    .is_some_and(|cu| cu.error.borrow_mut().take().is_some())
                {
                    return Out::Declined("a custom canUnfold threw".to_string());
                }
                let native_ns = t0.elapsed().as_nanos() as u64;
                let (res, (r, rid, pid)) = match (res, meta) {
                    // A closure's exception, which the caller throws ([`foreign::take_thrown`]).
                    (Err(err), _) if slean_meta_arena::thrown(&err).is_some() => {
                        if let Ok((used, diag, traces)) = records(chk, &mut s) {
                            let t = Thrown {
                                used,
                                diag,
                                traces,
                                num_steps: s.num_steps,
                            };
                            THROWN_RECORD.with(|r| *r.borrow_mut() = Some(Box::new(t)));
                        }
                        return Out::Declined(format!("thrown: {}", err.msg));
                    }
                    (Err(err), _) => return Out::Declined(err.msg.clone()),
                    (Ok(res), None) => {
                        return match promoted(chk, &mut s, res, cache_start) {
                            Ok(p) => Out::Promoted(p),
                            Err(why) => Out::Declined(why.to_string()),
                        };
                    }
                    (Ok(Answer::Result(res)), Some(m)) => (res, m),
                    // A step's run is never compared ([`promote_op`]).
                    (Ok(_), Some(_)) => unreachable!("a step's run is a promotion"),
                };
                {
                    {
                        // The same term, or Lean's terms equal (`Expr.equal`): metadata decode by
                        // their objects' identity, and Meta's call may rebuild a map it kept.
                        let same = (res.expr == rid && res.proof == pid) || {
                            let mut memo = FxHashMap::default();
                            let eq = |x: Option<Expr>, y: &Expr| {
                                x.is_some_and(|x| {
                                    lean_glue::instances::lean_expr_equal(x.as_obj(), y.as_obj())
                                })
                            };
                            let ne = encode(chk, res.expr, &mut memo);
                            eq(ne, r.expr())
                                && match (res.proof, r.proof_q().get()) {
                                    (None, None) => true,
                                    (Some(p), Some(q)) => {
                                        let np = encode(chk, p, &mut memo);
                                        eq(np, q)
                                    }
                                    _ => false,
                                }
                        };
                        // Metadata the engine took from a declaration's statement (a theorem's
                        // `no_index`) is the kernel decoder's object, which the question's decoder
                        // cannot give back: the terms are compared with the maps' places only.
                        let same = same
                            || (up_to_mdata(chk, res.expr, rid)
                                && match (res.proof, pid) {
                                    (None, None) => true,
                                    (Some(p), Some(q)) => up_to_mdata(chk, p, q),
                                    _ => false,
                                });
                        // A closure the engine handed a term to answers instantiated, where Meta's
                        // keeps the metavariables it assigned (the same terms once instantiated).
                        let same = same || {
                            let a = slean_meta_arena::inst(chk, res.expr);
                            let b = slean_meta_arena::inst(chk, rid);
                            up_to_mdata(chk, a, b)
                                && match (res.proof, pid) {
                                    (None, None) => true,
                                    (Some(p), Some(q)) => {
                                        let p = slean_meta_arena::inst(chk, p);
                                        let q = slean_meta_arena::inst(chk, q);
                                        up_to_mdata(chk, p, q)
                                    }
                                    _ => false,
                                }
                        };
                        // The metavariables the closures made (a `conv` pattern's goals) are named
                        // by the generator at their calls, where the engine's names are not Meta's
                        // run's: the terms compared up to a renaming of those to the ones Meta's run
                        // made, one to one (any but the question's own, whose names a metavariable
                        // the engine made may share).
                        let same = same || {
                            let ids = &chk.ctx.mvar_ids;
                            let made: rustc_hash::FxHashSet<ExprId> =
                                ids.iter().skip(known).map(|(t, _)| *t).collect();
                            let question: rustc_hash::FxHashSet<ExprId> =
                                ids.iter().take(known).map(|(t, _)| *t).collect();
                            !made.is_empty() && {
                                let a = slean_meta_arena::inst(chk, res.expr);
                                let b = slean_meta_arena::inst(chk, rid);
                                let pq = match (res.proof, pid) {
                                    (Some(p), Some(q)) => Some(Some((
                                        slean_meta_arena::inst(chk, p),
                                        slean_meta_arena::inst(chk, q),
                                    ))),
                                    (None, None) => Some(None),
                                    _ => None,
                                };
                                let (mut to, mut from) =
                                    (FxHashMap::default(), FxHashMap::default());
                                let mut rename =
                                    |_: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
                                     x: ExprId,
                                     y: ExprId| {
                                        made.contains(&x)
                                            && !question.contains(&y)
                                            && *to.entry(x).or_insert(y) == y
                                            && *from.entry(y).or_insert(x) == x
                                    };
                                up_to(chk, a, b, &mut rename)
                                    && match pq {
                                        None => false,
                                        Some(None) => true,
                                        Some(Some((p, q))) => up_to(chk, p, q, &mut rename),
                                    }
                            }
                        };
                        if same {
                            Out::Agree(native_ns)
                        } else {
                            let pp = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
                                      x: Option<ExprId>| {
                                x.map_or("none".to_string(), |x| clip(chk.pp(x)))
                            };
                            let (ne, np) = (res.expr, res.proof);
                            Out::Differ(format!(
                                "IN {} | META {} BY {} | NATIVE {} BY {}",
                                clip(chk.pp(id)),
                                clip(chk.pp(rid)),
                                pp(chk, pid),
                                clip(chk.pp(ne)),
                                pp(chk, np)
                            ))
                        }
                    }
                }
            })();
            // The answer stands for Meta's: the entries its inferences and nested resolutions
            // left in Meta's caches go there, as Meta's own would.
            if let Out::Promoted(_) = out {
                if let Some(t) = chk.ctx.meta_tiers.take() {
                    t.keep();
                }
                if let Some(l) = chk.ctx.synth_seed.as_mut().and_then(|s| s.lean.take()) {
                    l.keep();
                }
            }
            if ran {
                *session = Some(GlueSession::take(chk));
            }
            *imported = std::mem::take(&mut *chk.ctx.imported.borrow_mut());
            *synth_memo = chk.ctx.synth_memo.take();
            too_big = chk.st.num_local_exprs() > ARENA_EXPRS_MAX
                || chk.ctx.dec.roots.len() > ARENA_ROOTS_MAX;
            out
        },
    );
    drop(_locals_guard);
    if !too_big {
        super::put_persist(persist);
    }
    // The engine's answer stands: what the closures wrote stays. Otherwise every cell is put back,
    // so that Meta's own run (or, in the shadow, the rest of Meta's elaboration) starts from the
    // state this run found.
    let leaked = match &out {
        Out::Promoted(_) => {
            journal.commit();
            None
        }
        _ => journal.rollback().err(),
    };
    debug_assert!(
        leaked.is_none(),
        "a native simp run declined after its closures spawned a task"
    );
    if let Some(leaky) = leaked {
        slean_base::logln!(
            "simp-journal",
            "a native simp run declined after its closures spawned a task: {}",
            match &out {
                Out::Declined(w) => w.clone(),
                Out::Skipped(w) => w.to_string(),
                _ => "a compared call".to_string(),
            }
        );
        if shadow_enabled() || slean_base::debug("simp-native-stats") {
            with_counts(|c| *c.skipped.entry("a task its closures spawned").or_insert(0) += 1);
        }
        return Err(leaky);
    }
    // A decline for a constant to realize: the caller realizes it and runs the call again.
    if matches!(out, Out::Declined(_))
        && let Some(w) = foreign::take_wanted()
    {
        return Ok(Ran::Realize(w));
    }
    let obj_ns = match mode {
        Mode::Shadow(_, ns) => ns,
        Mode::Promote => {
            if slean_base::debug("simp-native-stats") {
                let step = match entry {
                    Entry::Op(Op::Default { .. }) => " (a default method's step)",
                    Entry::Op(Op::TryTheorem(_)) => " (a step: tryTheorem?)",
                    Entry::Op(Op::SimpMatchCore(_)) => " (a step: simpMatchCore)",
                    Entry::Op(Op::SimpMatchDiscrs { .. }) => " (a step: simpMatchDiscrs?)",
                    Entry::Op(Op::DischargeRfl) => " (a step: dischargeRfl)",
                    Entry::Op(Op::Rewrite { .. }) => " (a step: rewrite?)",
                    Entry::Simp | Entry::Dsimp => "",
                };
                let why = match &out {
                    Out::Promoted(_) => format!("promoted{step}"),
                    Out::Declined(w) => format!("declined{step}: {w}"),
                    Out::Skipped(w) => format!("skipped{step}: {w}"),
                    Out::Agree(_) | Out::Differ(_) => unreachable!("a promoted call"),
                };
                with_counts(|c| *c.decline_reasons.entry(why).or_insert(0) += 1);
            }
            return Ok(Ran::Answer(match out {
                Out::Promoted(p) => Some(p),
                _ => None,
            }));
        }
    };
    if slean_base::debug("simp-shadow-calls") {
        let what = match &out {
            Out::Agree(ns) => format!("agree native {:.1} ms", *ns as f64 / 1e6),
            Out::Differ(_) => "differ".to_string(),
            Out::Declined(w) => format!("declined: {w}"),
            Out::Skipped(w) => format!("skipped: {w}"),
            Out::Promoted(_) => unreachable!("a compared call"),
        };
        eprintln!(
            "simp-shadow call: obj {:.1} ms, {what}",
            obj_ns as f64 / 1e6
        );
    }
    with_counts(|c| match out {
        Out::Agree(native_ns) => {
            c.agree += 1;
            c.obj_ns += obj_ns;
            c.native_ns += native_ns;
        }
        Out::Differ(s) => {
            c.differ += 1;
            if c.samples.len() < 20 {
                c.samples.push(s);
            }
        }
        Out::Declined(why) => {
            c.declined += 1;
            *c.decline_reasons.entry(why).or_insert(0) += 1;
        }
        Out::Skipped(why) => *c.skipped.entry(why).or_insert(0) += 1,
        Out::Promoted(_) => unreachable!("a compared call"),
    });
    Ok(Ran::Answer(None))
}

/// A native answer's terms and effects as Lean's ([`Promoted`]): its result, the cache entries the
/// call added and the terms its `dsimp`s left (those with a variable of one of the call's binders
/// left out), the theorems used. `Err`: Meta answers (a metavariable the engine made under a
/// binder, a term the encoding cannot express).
fn promoted(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    s: &mut slean_meta_arena::simp::Simp,
    answer: Answer,
    cache_start: usize,
) -> Result<Box<Promoted>, &'static str> {
    use lean_types::lean::meta::tactic::simp::types::{Step as LStep, StepApi as _};
    use slean_meta_arena::simp::Step;
    // What is written besides the metavariables: the answer, the kept cache and dsimp entries.
    let mut clean = rustc_hash::FxHashSet::default();
    let answered: Option<slean_meta_arena::simp::Res> = match &answer {
        Answer::Result(r) | Answer::OptResult(Some(r)) => Some(*r),
        Answer::Step(Step::Done(r) | Step::Visit(r) | Step::Continue(Some(r))) => Some(*r),
        Answer::Step(Step::Continue(None)) | Answer::OptResult(None) | Answer::OptExpr(_) => None,
    };
    let mut reach = Vec::new();
    if let Some(r) = answered {
        reach.push(r.expr);
        reach.extend(r.proof);
    }
    if let Answer::OptExpr(Some(p)) = answer {
        reach.push(p);
    }
    for i in cache_start..s.cache_order.len() {
        let k = s.cache_order[i];
        if has_local_fvar(chk, k, &mut clean) {
            continue;
        }
        let key = slean_meta_arena::simp::eqv_key(chk, k);
        if let Some(&r) = s.cache.get(&key) {
            reach.push(k);
            reach.push(r.expr);
            reach.extend(r.proof);
        }
    }
    for (k, v) in s.dsimp_cached() {
        if !has_local_fvar(chk, k, &mut clean) && !has_local_fvar(chk, v, &mut clean) {
            reach.push(k);
            reach.push(v);
        }
    }
    // Each value the run assigned, instantiated as `instantiateMVars` saves it (`MCtx::compress`):
    // a metavariable the engine's `elimMVarDeps` abstracted under several of its binders is
    // assigned through metavariables at those binders' local contexts, which the write-back
    // cannot declare to Lean, and its value names them no more.
    let assigned: Vec<ExprId> = chk.ctx.arena.engine_assigned().to_vec();
    for m in assigned {
        let _ = slean_meta_arena::inst(chk, m);
    }
    let write_back = write_back(chk, Some(&reach))?;
    let mut memo = FxHashMap::default();
    let mut enc = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
                   x: ExprId,
                   what: &'static str|
     -> Result<Expr, &'static str> { encode(chk, x, &mut memo).ok_or(what) };
    let mut result_of = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
                         r: slean_meta_arena::simp::Res|
     -> Result<SimpResult, &'static str> {
        let expr = enc(chk, r.expr, "promotion: the result")?;
        let proof = match r.proof {
            Some(p) => Some(enc(chk, p, "promotion: the proof")?),
            None => None,
        };
        Ok(crate::simp::types::mk_result(expr, proof, r.cache))
    };
    let answer = match answer {
        Answer::Result(r) => result_of(chk, r)?.into_obj(),
        Answer::Step(Step::Done(r)) => LStep::done(result_of(chk, r)?).into_obj(),
        Answer::Step(Step::Visit(r)) => LStep::visit(result_of(chk, r)?).into_obj(),
        Answer::Step(Step::Continue(r)) => {
            let r = match r {
                Some(r) => Some(result_of(chk, r)?),
                None => None,
            };
            LStep::r#continue(lean_types::Option::from_option(r)).into_obj()
        }
        Answer::OptResult(r) => {
            let r = match r {
                Some(r) => Some(result_of(chk, r)?),
                None => None,
            };
            lean_types::Option::from_option(r).into_obj()
        }
        Answer::OptExpr(p) => {
            let p = match p {
                Some(p) => Some(enc(chk, p, "promotion: the proof")?),
                None => None,
            };
            lean_types::Option::from_option(p).into_obj()
        }
    };
    let mut cache = Vec::new();
    for i in cache_start..s.cache_order.len() {
        let k = s.cache_order[i];
        if has_local_fvar(chk, k, &mut clean) {
            continue;
        }
        let key = slean_meta_arena::simp::eqv_key(chk, k);
        let Some(&r) = s.cache.get(&key) else {
            return Err("promotion: a cache entry");
        };
        let ke = enc(chk, k, "promotion: a cache key")?;
        let re = enc(chk, r.expr, "promotion: a cached result")?;
        let rp = match r.proof {
            Some(p) => Some(enc(chk, p, "promotion: a cached proof")?),
            None => None,
        };
        cache.push((ke, crate::simp::types::mk_result(re, rp, r.cache)));
    }
    let mut dsimp = Vec::new();
    for (k, v) in s.dsimp_cached() {
        if has_local_fvar(chk, k, &mut clean) || has_local_fvar(chk, v, &mut clean) {
            continue;
        }
        let ke = enc(chk, k, "promotion: a dsimp cache entry")?;
        let ve = enc(chk, v, "promotion: a dsimp cache result")?;
        dsimp.push((ke, ve));
    }
    let (used, diag, traces) = records(chk, s)?;
    Ok(Box::new(Promoted {
        answer,
        write_back,
        cache,
        dsimp,
        used,
        diag,
        traces,
        num_steps: s.num_steps,
        reads: {
            use slean_meta_arena::ArenaCtx as _;
            chk.ctx.recorded_reads()
        },
        zeta_delta: {
            let ks = std::mem::take(&mut *chk.ctx.tracked_zeta_delta.borrow_mut());
            ks.into_iter()
                .filter_map(|k| {
                    chk.ctx
                        .dec
                        .fvar_objs
                        .get(k as usize)
                        .map(|o| <lean_types::lean::expr::FVarId as Value>::cast_ref(o).clone())
                })
                .collect()
        },
        unevaluated: std::mem::take(&mut *chk.ctx.unevaluated.borrow_mut()),
    }))
}

/// The run's records as Lean's: the theorems it used, its diagnostics and its traces.
#[allow(clippy::type_complexity)]
fn records(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    s: &mut slean_meta_arena::simp::Simp,
) -> Result<(Vec<Origin>, Option<Box<Diag>>, Option<Box<Traces>>), &'static str> {
    let refs = seed(chk).used.clone();
    let used = origins_of(chk, s, &refs)?;
    let diag = match seed(chk).diag.take() {
        None => None,
        Some(d) => {
            let bad_keys: Vec<SimpTheorem> = {
                let thms = &seed(chk).thms;
                d.bad_keys
                    .iter()
                    .map(|t| thms[t.0 as usize].clone())
                    .collect()
            };
            Some(Box::new(Diag {
                bad_keys,
                used: origins_of(chk, s, &d.used)?,
                tried: origins_of(chk, s, &d.tried)?,
                congr: d
                    .congr
                    .iter()
                    .map(|&n| chk.ctx.name_obj(&chk.st, n))
                    .collect(),
                unfolds: chk
                    .unfolds
                    .take()
                    .unwrap_or_default()
                    .into_iter()
                    .map(|(n, c)| (chk.ctx.name_obj(&chk.st, n), c))
                    .collect(),
                instances: std::mem::take(&mut *chk.ctx.diag_instances.borrow_mut())
                    .into_iter()
                    .map(|n| chk.ctx.name_obj(&chk.st, n))
                    .collect(),
            }))
        }
    };
    let traces = match seed(chk).trace.take() {
        None => None,
        Some(evs) => Some(Box::new(traced_messages(chk, s, &evs)?)),
    };
    Ok((used, diag, traces))
}

/// The origins `refs` name: a local hypothesis's theorem (`simp +contextual`) is `.fvar x` with
/// the name Meta's `mkFreshFVarId` gives `x`, the generator's prefix and index.
fn origins_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    s: &slean_meta_arena::simp::Simp,
    refs: &[OriginRef],
) -> Result<Vec<Origin>, &'static str> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    let prefix = chk.ctx.name_obj(&chk.st, chk.ctx.arena.ngen.prefix);
    let mut out = Vec::with_capacity(refs.len());
    for &o in refs {
        if o.0 & slean_meta_arena::simp::LOCAL_ORIGIN != 0 {
            let Some(idx) = s.local_origin_name(o) else {
                return Err("promotion: a local hypothesis's theorem of an unnamed variable");
            };
            let n = Name::num(prefix.clone(), lean_obj::Nat::from_u64(idx));
            out.push(Origin::fvar(lean_types::lean::expr::FVarId::mk(n)));
        } else {
            out.push(seed(chk).origins[o.0 as usize].clone());
        }
    }
    Ok(out)
}

crate::static_name! {
    TR_SIMP_REWRITE = "Meta.Tactic.simp.rewrite";
    TR_SIMP_UNIFY = "Meta.Tactic.simp.unify";
    TR_SIMP_DISCHARGE = "Meta.Tactic.simp.discharge";
    TR_SIMP_CONGR = "Meta.Tactic.simp.congr";
    TR_SIMP_BACKWARD_DEFEQ = "Meta.Tactic.simp.backwardDefEq";
    TR_SIMP_HEADS = "Meta.Tactic.simp.heads";
    TR_SIMP_GROUND = "Meta.Tactic.simp.ground";
    TR_CONGR_THM = "congr.thm";
}

/// The `trace.Meta.Tactic.simp.*` classes enabled (`isTracingEnabledFor`), whose messages the
/// engine records.
fn simp_traces(c: &crate::core::rt::core_m::CoreM<'_>) -> slean_meta_arena::simp::SimpTraces {
    use crate::core::rt::trace::is_tracing_enabled_for as on;
    slean_meta_arena::simp::SimpTraces {
        rewrite: on(c, TR_SIMP_REWRITE.get()),
        unify: on(c, TR_SIMP_UNIFY.get()),
        discharge: on(c, TR_SIMP_DISCHARGE.get()),
        congr: on(c, TR_SIMP_CONGR.get()),
        backward_defeq: on(c, TR_SIMP_BACKWARD_DEFEQ.get()),
        heads: on(c, TR_SIMP_HEADS.get()),
        ground: on(c, TR_SIMP_GROUND.get()),
        congr_thm: on(c, TR_CONGR_THM.get()),
    }
}

/// Whether any class of `t` is enabled.
fn traces_on(t: &slean_meta_arena::simp::SimpTraces) -> bool {
    t.rewrite
        || t.unify
        || t.discharge
        || t.congr
        || t.backward_defeq
        || t.heads
        || t.ground
        || t.congr_thm
}

/// The messages `evs` the run traced, as Lean's simp builds them (Simp/Rewrite.lean, Main.lean,
/// Types.lean), their terms as they were recorded, with the context they print in.
fn traced_messages(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    s: &slean_meta_arena::simp::Simp,
    evs: &[(slean_meta_arena::simp::SimpTrace, TraceAt)],
) -> Result<Traces, &'static str> {
    use crate::core::rt::message::{indent_expr, of_expr, of_format, of_name, of_text_string};
    use crate::m;
    use slean_meta_arena::simp::{DischargeOutcome as D, SimpTrace as T, TracedOrigin};
    let mut tr = TraceEnc {
        memo: FxHashMap::default(),
        roots: Vec::new(),
    };
    // The messages of each open `discharge?'` node, the outermost level first.
    let mut levels: Vec<Vec<TraceNode>> = vec![Vec::new()];
    for (ev, at) in evs {
        for &i in &at.locals {
            let x = chk.st.mk_fvar(FVarId(i));
            tr.roots.push(x);
        }
        let start = tr.roots.len();
        let (cls, msg) = match *ev {
            T::DischargeEnter => {
                levels.push(Vec::new());
                continue;
            }
            T::DischargeExit {
                origin,
                ty,
                outcome,
            } => {
                let o = tr.origin_msg(chk, s, origin)?;
                let ty = tr.enc(chk, ty);
                use crate::lean_globals::lean::util::trace::{CHECK_EMOJI, CROSS_EMOJI};
                let check = || of_text_string(CHECK_EMOJI.get().clone());
                let cross = || of_text_string(CROSS_EMOJI.get().clone());
                let msg = match outcome {
                    D::Proved => m!(o, " discharge ", check(), indent_expr(&ty)),
                    D::NotProved => m!(o, " discharge ", cross(), indent_expr(&ty)),
                    D::MaxDepth => m!(o, " discharge ", cross(), " max depth", indent_expr(&ty)),
                    D::FailedAssign => m!(
                        o,
                        " discharge ",
                        cross(),
                        " failed to assign proof",
                        indent_expr(&ty)
                    ),
                };
                let at = with_locals_of(chk, at, &tr.roots[start..]);
                let children = levels.pop().expect("a discharge node's messages");
                let Some(parent) = levels.last_mut() else {
                    return Err("promotion: a discharge trace node without its start");
                };
                parent.push(TraceNode::Discharge(msg, at, children));
                continue;
            }
            T::Rewrite { thm, e, rhs } => {
                let t = tr.thm_msg(chk, s, &thm)?;
                let (e, rhs) = (tr.enc(chk, e), tr.enc(chk, rhs));
                let msg = m!(t, ":", indent_expr(&e), "\n==>", indent_expr(&rhs));
                (TR_SIMP_REWRITE.get(), msg)
            }
            T::PermRejected { thm, e, rhs } => {
                let t = tr.thm_msg(chk, s, &thm)?;
                let (e, rhs) = (tr.enc(chk, e), tr.enc(chk, rhs));
                let msg = m!(t, ", perm rejected ", of_expr(&e), " ==> ", of_expr(&rhs));
                (TR_SIMP_REWRITE.get(), msg)
            }
            T::UnassignedProof { thm } => {
                let t = tr.thm_msg(chk, s, &thm)?;
                let msg = m!(t, ", has unassigned metavariables after unification");
                (TR_SIMP_REWRITE.get(), msg)
            }
            T::UnassignedResult { thm } => {
                let t = tr.thm_msg(chk, s, &thm)?;
                let msg = m!(t, ", resulting expression has unassigned metavariables");
                (TR_SIMP_REWRITE.get(), msg)
            }
            T::Unfold { f, e, e2 } => {
                let (f, e, e2) = (tr.enc(chk, f), tr.enc(chk, e), tr.enc(chk, e2));
                let msg = m!(
                    "unfold ",
                    crate::pp::pretty_printer::entries5::of_const(f),
                    ", ",
                    of_expr(&e),
                    " ==> ",
                    of_expr(&e2)
                );
                (TR_SIMP_REWRITE.get(), msg)
            }
            T::Unify { thm, lhs, e } => {
                let t = tr.thm_msg(chk, s, &thm)?;
                let (lhs, e) = (tr.enc(chk, lhs), tr.enc(chk, e));
                let msg = m!(
                    t,
                    ", failed to unify",
                    indent_expr(&lhs),
                    "\nwith",
                    indent_expr(&e)
                );
                (TR_SIMP_UNIFY.get(), msg)
            }
            T::InstanceNotDefEq { origin, ty, val, x } => {
                let o = tr.origin_msg(chk, s, origin)?;
                let (ty, val, x) = (tr.enc(chk, ty), tr.enc(chk, val), tr.enc(chk, x));
                let msg = m!(
                    o,
                    ", failed to assign instance",
                    indent_expr(&ty),
                    "\nsynthesized value",
                    indent_expr(&val),
                    "\nis not definitionally equal to",
                    indent_expr(&x)
                );
                (TR_SIMP_DISCHARGE.get(), msg)
            }
            T::InstanceFailed { origin, ty } => {
                let o = tr.origin_msg(chk, s, origin)?;
                let ty = tr.enc(chk, ty);
                let msg = m!(o, ", failed to synthesize instance", indent_expr(&ty));
                (TR_SIMP_DISCHARGE.get(), msg)
            }
            T::DischargeRfl { e } => {
                let e = tr.enc(chk, e);
                (
                    TR_SIMP_DISCHARGE.get(),
                    m!("Discharging with rfl: ", of_expr(&e)),
                )
            }
            T::BackwardDefEq { origin, e } => {
                let o = tr.origin_msg(chk, s, TracedOrigin::Simp(origin))?;
                let e = tr.enc(chk, e);
                let msg = m!(
                    "used `[backward_defeq]` theorem ",
                    o,
                    " to rewrite",
                    indent_expr(&e)
                );
                (TR_SIMP_BACKWARD_DEFEQ.get(), msg)
            }
            T::CongrThmGlobal { thm } => {
                let thm = tr.enc(chk, thm);
                let msg = m!("used global `", of_expr(&thm), "`");
                (TR_CONGR_THM.get(), msg)
            }
            T::CongrThmArgKinds { decl } => {
                let n = chk.ctx.name_obj(&chk.st, decl);
                let msg = m!(
                    "argKind mismatch while generating congr_simp theorem for `",
                    of_name(&n),
                    "`"
                );
                (TR_CONGR_THM.get(), msg)
            }
            T::GroundUnfolded { e, r } => {
                let (e, r) = (tr.enc(chk, e), tr.enc(chk, r));
                let msg = m!("unfolded, ", of_expr(&e), " => ", of_expr(&r));
                (TR_SIMP_GROUND.get(), msg)
            }
            T::GroundDelta { e, e2 } => {
                let (e, e2) = (tr.enc(chk, e), tr.enc(chk, e2));
                let msg = m!("delta, ", of_expr(&e), " => ", of_expr(&e2));
                (TR_SIMP_GROUND.get(), msg)
            }
            T::Heads { e } => {
                let e = tr.enc(chk, e);
                let h = crate::core::head_index::to_head_index(e);
                let msg = of_format(
                    ::lean_types::lean::head_index::lean_inst_repr_head_index_repr::<
                        crate::data::derive_rt::Rt,
                    >(h, &lean_obj::Nat::small(0)),
                );
                (TR_SIMP_HEADS.get(), msg)
            }
            T::CongrHypothesisFailed { name, h_ty } => {
                let n = chk.ctx.name_obj(&chk.st, name);
                let h_ty = tr.enc(chk, h_ty);
                let msg = m!(
                    "processCongrHypothesis ",
                    of_name(&n),
                    " failed ",
                    of_expr(&h_ty)
                );
                (TR_SIMP_CONGR.get(), msg)
            }
            T::CongrNotModified { name } => {
                let n = chk.ctx.name_obj(&chk.st, name);
                (TR_SIMP_CONGR.get(), m!(of_name(&n), " not modified"))
            }
            T::CongrSynthesizeArgsFailed { name } => {
                let n = chk.ctx.name_obj(&chk.st, name);
                (
                    TR_SIMP_CONGR.get(),
                    m!(of_name(&n), " synthesizeArgs failed"),
                )
            }
            T::CongrUnassigned { name } => {
                let n = chk.ctx.name_obj(&chk.st, name);
                let msg = m!(of_name(&n), " has unassigned metavariables");
                (TR_SIMP_CONGR.get(), msg)
            }
            T::CongrInstanceFailed { cls } => {
                let cls = tr.enc(chk, cls);
                let msg = m!("failed to synthesize instance", indent_expr(&cls));
                (TR_SIMP_CONGR.get(), msg)
            }
        };
        let at = with_locals_of(chk, at, &tr.roots[start..]);
        levels
            .last_mut()
            .expect("the outermost level")
            .push(TraceNode::Msg(cls.clone(), msg, at));
    }
    let nodes = match <[_; 1]>::try_from(levels) {
        Ok([nodes]) => nodes,
        Err(_) => return Err("promotion: a discharge trace node without its end"),
    };
    let TraceEnc { mut memo, roots } = tr;
    // The variables of the engine's binders the messages print, with those their declarations
    // name, in the order the engine opened them.
    let locals = local_decls_of(chk, roots)
        .into_iter()
        .map(|(i, d)| {
            let bi = match d.bi {
                slean_term::BinderInfo::Default => lean_types::lean::expr::BinderInfo::Default,
                slean_term::BinderInfo::Implicit => lean_types::lean::expr::BinderInfo::Implicit,
                slean_term::BinderInfo::StrictImplicit => {
                    lean_types::lean::expr::BinderInfo::StrictImplicit
                }
                slean_term::BinderInfo::InstImplicit => {
                    lean_types::lean::expr::BinderInfo::InstImplicit
                }
            };
            let local = TraceLocal {
                id: synth_shadow::trace_fvar_id(i),
                name: chk.ctx.name_obj(&chk.st, d.name),
                ty: synth_shadow::encode_trace_expr(chk, d.ty, &mut memo),
                value: d
                    .value
                    .map(|v| synth_shadow::encode_trace_expr(chk, v, &mut memo)),
                bi,
            };
            (i, local)
        })
        .collect();
    let names = seed(chk)
        .trace_names
        .clone()
        .into_iter()
        .filter_map(|(mv, n)| match chk.st.expr_view(mv) {
            slean_term::ExprView::MVar(id) => Some((
                lean_types::lean::expr::MVarId::mk(chk.ctx.name_obj(&chk.st, id)),
                chk.ctx.name_obj(&chk.st, n),
            )),
            _ => None,
        })
        .collect();
    Ok(Traces {
        nodes,
        mvars: synth_shadow::encode_trace_mvars(chk),
        names,
        locals,
    })
}

/// The encoding of a traced call's messages: their terms as recorded (`encode_trace_expr`), and
/// every term encoded, whose variables of the engine's binders the messages' contexts declare.
struct TraceEnc {
    memo: FxHashMap<ExprId, Expr>,
    roots: Vec<ExprId>,
}

impl TraceEnc {
    /// `x` encoded as recorded.
    fn enc(&mut self, chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>, x: ExprId) -> Expr {
        self.roots.push(x);
        synth_shadow::encode_trace_expr(chk, x, &mut self.memo)
    }

    /// The origin `o`: a local hypothesis's (`simp +contextual`) is its variable, declared where
    /// the message prints it.
    fn origin(
        &mut self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        s: &slean_meta_arena::simp::Simp,
        o: OriginRef,
    ) -> Result<Origin, &'static str> {
        use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
        if o.0 & slean_meta_arena::simp::LOCAL_ORIGIN != 0
            && let Some(x) = s.local_origin_fvar(o)
            && let slean_term::ExprView::FVar(FVarId(i)) = chk.st.expr_view(x)
        {
            self.roots.push(x);
            return Ok(Origin::fvar(synth_shadow::trace_fvar_id(i)));
        }
        origins_of(chk, s, &[o]).map(|mut v| v.remove(0))
    }

    /// `ppOrigin` of `o`.
    fn origin_msg(
        &mut self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        s: &slean_meta_arena::simp::Simp,
        o: slean_meta_arena::simp::TracedOrigin,
    ) -> Result<lean_types::lean::message::MessageData, &'static str> {
        use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
        let o = match o {
            slean_meta_arena::simp::TracedOrigin::Simp(r) => self.origin(chk, s, r)?,
            slean_meta_arena::simp::TracedOrigin::Decl(n) => {
                Origin::decl(chk.ctx.name_obj(&chk.st, n), true, false)
            }
        };
        Ok(crate::simp::simp_theorems::pp_origin(&o))
    }

    /// `ppSimpTheorem` of `t`: `ppOrigin s.origin`, `:{s.priority}`, `:perm`.
    fn thm_msg(
        &mut self,
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        s: &slean_meta_arena::simp::Simp,
        t: &slean_meta_arena::simp::TracedThm,
    ) -> Result<lean_types::lean::message::MessageData, &'static str> {
        use crate::m;
        let o = self.origin(chk, s, t.origin)?;
        let perm = if t.perm { ":perm" } else { "" };
        let prio = crate::core::rt::message::of_text(&t.priority.to_string());
        Ok(m!(
            crate::simp::simp_theorems::pp_origin(&o),
            m!(":", prio),
            perm
        ))
    }
}

/// The variables of the engine's binders in `roots`, with those their declarations name, by
/// their numbers (the order the engine opened them).
fn local_decls_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    roots: Vec<ExprId>,
) -> std::collections::BTreeMap<u32, slean_kernel::error::LocalDecl> {
    let mut locals = std::collections::BTreeMap::new();
    let mut todo = roots;
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some(x) = todo.pop() {
        if !chk.st.expr(x).has_fvar() || !seen.insert(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            slean_term::ExprView::FVar(FVarId(i))
                if i & FOREIGN_FVAR == 0 && i & slean_meta_arena::synth::TC_FVAR == 0 =>
            {
                if let std::collections::btree_map::Entry::Vacant(v) = locals.entry(i)
                    && let Some(d) = chk.local_decl(x)
                {
                    todo.push(d.ty);
                    todo.extend(d.value);
                    v.insert(d);
                }
            }
            slean_term::ExprView::App(f, a) => todo.extend([f, a]),
            slean_term::ExprView::Lam(_, d, b, _) | slean_term::ExprView::Pi(_, d, b, _) => {
                todo.extend([d, b])
            }
            slean_term::ExprView::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            slean_term::ExprView::MData(_, b) => todo.push(b),
            slean_term::ExprView::Proj(_, _, b) => todo.push(b),
            _ => {}
        }
    }
    locals
}

/// `at` with the engine's variables its message's terms `roots` name added (a variable of a
/// binder `open_locals` does not hold, the engine's telescopes'), in the engine's order.
fn with_locals_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    at: &TraceAt,
    roots: &[ExprId],
) -> TraceAt {
    let mut locals = at.locals.clone();
    for i in local_decls_of(chk, roots.to_vec()).into_keys() {
        if !locals.contains(&i) {
            locals.push(i);
        }
    }
    locals.sort_unstable();
    TraceAt {
        locals,
        mvars: at.mvars,
    }
}

/// The messages of `t` traced in Meta's state, each in its context: the run's metavariables made
/// by then declared, unassigned (Meta's own as they were before the run), and the variables of
/// the engine's binders open then declared.
fn replay_traces(m: &mut MetaM<'_>, t: Traces) -> crate::meta::imports::MetaResult<()> {
    let Traces {
        nodes,
        mvars,
        names,
        locals,
    } = t;
    let ctx = std::cell::RefCell::new(ReplayCtx {
        mctx: m.mctx(),
        lctx: m.lctx().clone(),
        mvars: mvars.into_iter(),
        made: 0,
        names,
        locals,
    });
    replay_nodes(m, &ctx, nodes)
}

/// The contexts [`replay_traces`] traces in.
struct ReplayCtx {
    /// Meta's metavariable context with the run's metavariables declared so far.
    mctx: lean_types::lean::metavar_context::MetavarContext,
    /// Meta's local context.
    lctx: lean_types::lean::local_context::LocalContext,
    mvars: std::vec::IntoIter<(lean_types::lean::expr::MVarId, u64, Expr)>,
    made: usize,
    names: Vec<(lean_types::lean::expr::MVarId, Name)>,
    locals: FxHashMap<u32, TraceLocal>,
}

impl ReplayCtx {
    /// The contexts of a message traced at `at`.
    fn at(
        &mut self,
        m: &mut MetaM<'_>,
        at: &TraceAt,
    ) -> (
        lean_types::lean::metavar_context::MetavarContext,
        lean_types::lean::local_context::LocalContext,
    ) {
        if at.mvars > self.made {
            let more: Vec<_> = self.mvars.by_ref().take(at.mvars - self.made).collect();
            self.made = at.mvars;
            let base = self.mctx.clone();
            self.mctx = m.with_mctx(base, |m| {
                synth_shadow::trace_mctx(m, more, Vec::new(), &self.names)
            });
        }
        let mut lctx = self.lctx.clone();
        for i in &at.locals {
            let Some(l) = self.locals.get(i) else {
                continue;
            };
            let kind = lean_types::lean::local_context::LocalDeclKind::Default;
            lctx = match &l.value {
                Some(v) => crate::data::vocab::local_context::mk_let_decl(
                    lctx,
                    l.id.clone(),
                    l.name.clone(),
                    l.ty.clone(),
                    v.clone(),
                    false,
                    kind,
                ),
                None => crate::data::vocab::local_context::mk_local_decl(
                    lctx,
                    l.id.clone(),
                    l.name.clone(),
                    l.ty.clone(),
                    l.bi,
                    kind,
                ),
            };
        }
        (self.mctx.clone(), lctx)
    }
}

/// `nodes` traced in order, each in its contexts, a node's children under it.
fn replay_nodes(
    m: &mut MetaM<'_>,
    ctx: &std::cell::RefCell<ReplayCtx>,
    nodes: Vec<TraceNode>,
) -> crate::meta::imports::MetaResult<()> {
    use crate::core::rt::trace::{TraceM as _, add_trace, default_trace_result, with_trace_node};
    for n in nodes {
        match n {
            TraceNode::Msg(cls, msg, at) => {
                let (mctx, lctx) = ctx.borrow_mut().at(m, &at);
                m.with_mctx(mctx, |m| m.with_lctx(lctx, |m| add_trace(m, &cls, msg)))?;
            }
            TraceNode::Discharge(msg, at, children) => {
                // The node's message is built after its children, in the contexts of then.
                with_trace_node(
                    m,
                    TR_SIMP_DISCHARGE.get(),
                    default_trace_result,
                    |m, _: &Result<(), _>| {
                        let (mctx, lctx) = ctx.borrow_mut().at(m, &at);
                        m.with_mctx(mctx, |m| m.with_lctx(lctx, |m| m.add_message_context(msg)))
                    },
                    |m| replay_nodes(m, ctx, children),
                    true,
                    "",
                )?;
            }
        }
    }
    Ok(())
}

/// Whether `e` has a free variable of the checker's own (a binder's the engine opened).
/// `clean` holds the subterms found to have none, shared by one write-back's checks.
fn has_local_fvar(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    clean: &mut rustc_hash::FxHashSet<ExprId>,
) -> bool {
    let mut added = Vec::new();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        if !chk.st.expr(x).has_fvar() || clean.contains(&x) {
            continue;
        }
        let view = chk.st.expr_view(x);
        if let slean_term::ExprView::FVar(FVarId(i)) = view
            && i & FOREIGN_FVAR == 0
        {
            for y in added {
                clean.remove(&y);
            }
            return true;
        }
        clean.insert(x);
        added.push(x);
        match view {
            slean_term::ExprView::App(f, a) => todo.extend([f, a]),
            slean_term::ExprView::Lam(_, t, b, _) | slean_term::ExprView::Pi(_, t, b, _) => {
                todo.extend([t, b])
            }
            slean_term::ExprView::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            slean_term::ExprView::MData(_, y) | slean_term::ExprView::Proj(_, _, y) => todo.push(y),
            _ => {}
        }
    }
    false
}

/// A key for the set `scope` of a call's local context's variables: the same for the same set (a
/// hash of the sorted variables and a sum of their mixed ids, with the set's size).
fn scope_key(scope: &rustc_hash::FxHashSet<slean_term::ExprId>) -> u128 {
    use std::hash::{Hash as _, Hasher as _};
    let mut xs: Vec<u32> = scope.iter().map(|x| x.raw()).collect();
    xs.sort_unstable();
    let mut h = rustc_hash::FxHasher::default();
    xs.hash(&mut h);
    let mixed = xs.iter().fold(xs.len() as u64, |acc, &x| {
        acc.wrapping_add(
            u64::from(x)
                .wrapping_mul(0x9E37_79B9_7F4A_7C15)
                .rotate_left(29),
        )
    });
    (u128::from(h.finish()) << 64) | u128::from(mixed)
}

/// Whether every free variable of `e` is in `scope`. `ok` holds the subterms already found to have
/// none outside it, shared by the checks of one decoding (the cache's keys, results and proofs
/// share most of their subterms, each walked once); a walk that finds one outside takes back what
/// it added.
fn fvars_within(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: slean_term::ExprId,
    scope: &rustc_hash::FxHashSet<slean_term::ExprId>,
    ok: &mut rustc_hash::FxHashSet<slean_term::ExprId>,
) -> bool {
    let mut added = Vec::new();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        if !chk.st.expr(x).has_fvar() || ok.contains(&x) {
            continue;
        }
        let view = chk.st.expr_view(x);
        if let slean_term::ExprView::FVar(_) = view
            && !scope.contains(&x)
        {
            for y in added {
                ok.remove(&y);
            }
            return false;
        }
        ok.insert(x);
        added.push(x);
        match view {
            slean_term::ExprView::App(f, a) => todo.extend([f, a]),
            slean_term::ExprView::Lam(_, t, b, _) | slean_term::ExprView::Pi(_, t, b, _) => {
                todo.extend([t, b])
            }
            slean_term::ExprView::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            slean_term::ExprView::MData(_, y) | slean_term::ExprView::Proj(_, _, y) => todo.push(y),
            _ => {}
        }
    }
    true
}

/// The index of `origin` among the call's origins (`Origin`'s `BEq` among those of its hash),
/// added when new.
fn origin_ref(s: &mut SimpSeed, origin: &Origin) -> u32 {
    let h = lean_types::derive::Hashable::hash(origin);
    if let Some(is) = s.origin_index.get(&h)
        && let Some(&i) = is.iter().find(|&&i| s.origins[i as usize] == *origin)
    {
        return i;
    }
    s.origins.push(origin.clone());
    let i = (s.origins.len() - 1) as u32;
    s.origin_index.entry(h).or_default().push(i);
    i
}
