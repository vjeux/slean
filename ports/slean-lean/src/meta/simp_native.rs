//! Native `simp` (spec 027 FR27): every `Simp.main`, `Simp.dsimpMain`, `Simp.simp` and
//! `Simp.dsimp` call, and the steps of simp a tactic's code takes, are answered by
//! slean-meta-arena's `simp` engine. Lean has no other simp: a run that declines is an internal
//! error. `SLEAN_DEBUG=simp-native-stats` counts the calls by outcome (printed at exit).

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
#[path = "simp_state.rs"]
mod state;

use slean_base::session_cache::Fresh as _;
slean_base::session_cache! {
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
    METHODS.with_fresh(|d| {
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
    METHODS.with_fresh(|d| {
        d.borrow()
            .iter()
            .rev()
            .find(|(o, ..)| o.ptr_eq(methods.as_obj()))
            .map(|(_, s, dd, se)| (s.clone(), *dd, *se))
    })
}

/// The state a `Simp.main` call started from.
pub(crate) struct Before {
    mctx: lean_types::lean::metavar_context::MetavarContext,
    ngen: lean_types::init::meta_types::NameGenerator,
    tiers: Box<meta_tiers::MetaTiers>,
    /// Meta's resolution cache, for the engine's `synthPending`s.
    lean: Box<synth_shadow::LeanTiers>,
}

impl Before {
    /// `sm`'s state before the engine runs the call.
    fn of(sm: &mut crate::simp::runtime::SimpM<'_>) -> Before {
        use crate::simp::runtime::SimpOps as _;
        let m = sm.meta_m();
        let mctx = m.mctx();
        let ngen = m.inner().with_state(|s| s.ngen().clone());
        let tiers = meta_tiers::MetaTiers::of(m, true, true);
        let lean =
            synth_shadow::LeanTiers::of(m, crate::meta::synth_instance::nested_key_template(m));
        Before {
            mctx,
            ngen,
            tiers,
            lean,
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
    origins: Vec<Origin>,
    /// The origins by their hash (`Origin`'s `Hashable`), for [`origin_ref`].
    origin_index: FxHashMap<u64, Vec<u32>>,
    /// [`SimpHost::simp_erased`]'s answers, by tree and origin.
    erased: FxHashMap<(usize, u32), bool>,
    /// The hypotheses `simp +contextual` added the theorems of ([`SimpHost::simp_local_origin`]),
    /// each with the index of its name in Meta's generator.
    local_origins: Vec<(u64, ExprId)>,
    /// The call's `Simp.State`.
    state: state::RunState,
    /// Lean's terms for the run's.
    encoded: FxHashMap<ExprId, Expr>,
    /// Under `diagnostics`, what the call recorded for the counters (`modifyDiag`).
    diag: Option<SeedDiag>,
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
    /// The `withNewMCtxDepth`s the engine is under, outermost first: what each puts back in Lean's
    /// state when it ends, where code of Lean's ran in it.
    mctx_scopes: Vec<Option<foreign::MCtxScope>>,
}

impl SimpSeed {
    /// The engine enters a `withNewMCtxDepth` ([`foreign::MCtxScope`]).
    pub(super) fn enter_mctx_depth(&mut self) {
        self.mctx_scopes.push(None);
    }
}

/// The engine leaves a `withNewMCtxDepth` ([`foreign::MCtxScope::leave`]).
pub(super) fn leave_mctx_depth(ctx: &mut MetaCtx<'_>) {
    foreign::MCtxScope::leave(ctx);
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
        self.state.record_used(o);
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
            priority: crate::meta::arena::priority(thm.priority()),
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
        chk.ctx.opts.read().flags.reducible_class_field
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
    ) -> slean_kernel::R<Option<slean_meta_arena::simp::CongrConst>> {
        use lean_types::lean::env_extension::MapDeclarationExtensionApi as _;
        use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
        use slean_meta_arena::simp::CongrConst;
        let name = chk.ctx.name_obj(&chk.st, n);
        let thm = Name::str(name, lean_obj::LString::new("congr_simp"));
        if !crate::env::environment::contains_on_branch(&chk.ctx.env, &thm) {
            // `mkCongrSimpForConst?` runs its reserved name's action here. Once run, a theorem it
            // did not make is `none` (`inferType` throws, caught), as is one whose action threw.
            if foreign::congr_realized(&thm) {
                return Ok(None);
            }
            foreign::realize_here(chk, &foreign::Realize::CongrSimp(thm.clone()))?;
            if !crate::env::environment::contains_on_branch(&chk.ctx.env, &thm) {
                return Ok(None);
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
        let kinds = match kinds.get() {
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
        let thm = chk.ctx.name_id(&mut chk.st, &thm);
        Ok(Some(CongrConst { thm, kinds }))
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

    fn simp_cached(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> Option<slean_meta_arena::simp::Res> {
        state::cached(chk, e)
    }

    fn simp_cache(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
        r: slean_meta_arena::simp::Res,
    ) {
        state::cache(chk, e, r);
    }

    fn simp_cache_enter(chk: &mut slean_meta_arena::Checker<'_, Self>, fresh: bool) {
        state::enter_cache(chk, fresh);
    }

    fn simp_cache_leave(chk: &mut slean_meta_arena::Checker<'_, Self>) {
        state::leave_cache(chk);
    }

    fn simp_dsimp_enter(chk: &mut slean_meta_arena::Checker<'_, Self>) {
        state::enter_dsimp(chk);
    }

    fn simp_dsimp_leave(chk: &mut slean_meta_arena::Checker<'_, Self>, done: bool) {
        state::leave_dsimp(chk, done);
    }

    fn simp_dsimp_cached(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> Option<ExprId> {
        state::dsimp_cached(chk, e)
    }

    fn simp_dsimp_cache(chk: &mut slean_meta_arena::Checker<'_, Self>, e: ExprId, r: ExprId) {
        state::dsimp_cache(chk, e, r);
    }

    fn simp_used_mark(chk: &mut slean_meta_arena::Checker<'_, Self>) {
        state::mark_used(chk);
    }

    fn simp_used_unmark(chk: &mut slean_meta_arena::Checker<'_, Self>, failed: bool) {
        state::unmark_used(chk, failed);
    }

    fn simp_num_steps<'c>(chk: &'c mut slean_meta_arena::Checker<'_, Self>) -> &'c mut u64 {
        &mut seed(chk).state.num_steps
    }

    fn simp_local_origin(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        x: ExprId,
    ) -> slean_kernel::R<OriginRef> {
        use slean_meta_arena::ArenaCtx as _;
        let name = match chk.st.expr_view(x) {
            TExprView::FVar(FVarId(i)) => chk.ctx.mctx().fvar_ngen.get(&i).copied(),
            _ => None,
        };
        let Some(name) = name else {
            return slean_meta_arena::decline("simp: a hypothesis without a name");
        };
        let origins = &mut seed(chk).local_origins;
        origins.push((name, x));
        let i = origins.len() as u32 - 1;
        Ok(OriginRef(slean_meta_arena::simp::LOCAL_ORIGIN | i))
    }

    fn simp_record(chk: &mut slean_meta_arena::Checker<'_, Self>, o: OriginRef) {
        seed(chk).record_used(o);
    }

    fn simp_origin_hyp(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        o: OriginRef,
    ) -> Option<ExprId> {
        local_origin(seed(chk), o).map(|(_, x)| x)
    }

    fn simp_thrown(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        err: &slean_kernel::KernelError,
    ) -> Option<slean_meta_arena::trace::Part> {
        slean_meta_arena::thrown(err)?;
        arena_trace::message_part(chk, foreign::thrown_message()?)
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
    ) -> slean_kernel::R<Vec<SimpThm>> {
        use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi as _};
        use lean_types::lean::meta::r#match::match_eqs_ext::{
            MatchEqns, MatchEqnsApi as _, MatchEqnsExtState, MatchEqnsExtStateApi as _,
        };
        let name = chk.ctx.name_obj(&chk.st, n);
        let r = foreign::Realize::MatchEqns(name.clone());
        let by_attr = seed(chk).use_def_eq_attr;
        let base = crate::core::modifiers::mk_private_name(&chk.ctx.env, name.clone());
        let splitter = crate::meta_match::match_::match_eqs::splitter_name(&base);
        if !crate::env::environment::contains_on_branch(&chk.ctx.env, &splitter)
            || !by_attr && foreign::eqns_of(&r).is_none()
        {
            // `Match.getEquationsFor` realizes them here (`realizeConst`), at each use while the
            // splitter is not on this branch, and then reads them from the extension's state: a
            // realization the matcher's own context made earlier leaves the splitter off a branch
            // that realizes it again (a `realizeConst` action's), the equations found all the same.
            // With `backward.dsimp.useDefEqAttr` off, `isRflTheorem` reads the proofs: there too.
            foreign::realize_here(chk, &r)?;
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
        let eqns = if by_attr {
            use crate::lean_globals::lean::def_eq_attrib::{BACKWARD_DEFEQ_ATTR, DEFEQ_ATTR};
            found.get().map(|eqns| -> foreign::Eqns {
                let eqns = eqns.eqn_names().iter().map(|eqn| {
                    let defeq =
                        |attr| crate::env::attributes::has_tag(attr, env.clone(), eqn.clone());
                    let rfl = defeq(DEFEQ_ATTR.get());
                    (eqn.clone(), rfl, rfl || defeq(BACKWARD_DEFEQ_ATTR.get()))
                });
                eqns.collect()
            })
        } else {
            foreign::eqns_of(&r).flatten()
        };
        match eqns {
            Some(eqns) => Ok(eqn_theorems(chk, eqns)),
            None => slean_meta_arena::decline("simp: simpMatch's equation theorems"),
        }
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
        // instances. Meta's `trySynthInstance` answers for a query naming one of the engine's own
        // variables, which Meta's cache keys by the variable's `FVarId`; and where the native search
        // declines, from the state before the native search and with its heartbeats taken back.
        if slean_meta_arena::synth::names_checker_fvar(chk, ty) {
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
                    && slean_meta_arena::thrown(&e).is_none() =>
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

    fn simp_builtin_instance(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        ty: ExprId,
    ) -> Option<ExprId> {
        // (each of the table's classes is a closed term)
        let t = chk.st.expr(ty);
        if t.has_fvar() || t.has_mvar() {
            return None;
        }
        let ty = super::encode(chk, ty, &mut FxHashMap::default())?;
        let inst = crate::sym::synth_instance::get_builtin_instance_q(&ty);
        chk.ctx.dec.expr(&mut chk.st, inst.get()?.as_obj())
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
        let r = foreign::Realize::Eqns(chk.ctx.name_obj(&chk.st, n));
        if foreign::eqns_of(&r).is_none() {
            // `getEqnsFor?` may make them.
            foreign::realize_here(chk, &r)?;
        }
        let Some(known) = foreign::eqns_of(&r) else {
            return slean_meta_arena::decline("simp: sevalGround's equation theorems");
        };
        Ok(known.map(|eqns| eqn_theorems(chk, eqns)))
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
        Self::simp_has_smart_unfolding_decl(chk, n) && chk.ctx.opts.read().smart_unfolding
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

// ---------------------------------------------------------------------------------------------
// The calls' outcomes (`SLEAN_DEBUG=simp-native-stats`).

/// How many calls ended each way (`promoted`, a step's, or the reason a run declined), printed
/// when the process exits.
static COUNTS: crate::sync::Mutex<Option<FxHashMap<String, u64>>> = crate::sync::Mutex::new(None);

fn count(why: String) {
    static HOOKED: crate::sync::Once = crate::sync::Once::new();
    HOOKED.call_once(|| {
        slean_rt::io::at_exit(|| {
            let g = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
            let Some(c) = g.as_ref() else {
                return;
            };
            let mut rs: Vec<_> = c.iter().collect();
            rs.sort_by(|a, b| b.1.cmp(a.1));
            for (r, n) in rs.iter().take(25) {
                slean_base::eprintln!("simp-shadow declined {n}: {r}");
            }
        })
    });
    let mut g = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
    *g.get_or_insert_with(FxHashMap::default)
        .entry(why)
        .or_insert(0) += 1;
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
    /// `Simp.preDefault s e` (`Simp.postDefault s e` when `post`; `Simp.preSEval s e` and
    /// `Simp.postSEval s e` when `seval`): the default methods' step over the simprocs `s`,
    /// whatever the call's methods (their discharger is the call's).
    Default {
        post: bool,
        simprocs: lean_obj::LArray<Simprocs>,
        seval: bool,
    },
    /// `Simp.dpreDefault s e` (`Simp.dpostDefault s e` when `post`): the default methods' `dsimp`
    /// step over the simprocs `s`.
    DDefault {
        post: bool,
        simprocs: lean_obj::LArray<Simprocs>,
    },
    /// `Simp.dischargeDefault? e` (`Simp.dischargeGround e` when `ground`)
    Discharge { ground: bool },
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
    /// `Simp.rewrite? e s erased tag rflOnly`: the tree `s`, the erased set `erased`; `tag` names it
    /// in the debug traces.
    Rewrite {
        tree: Obj,
        erased: Obj,
        tag: String,
        rfl_only: bool,
    },
}

/// What the engine answered: a call's result, or a step's.
enum Answer {
    Result(slean_meta_arena::simp::Res),
    Step(slean_meta_arena::simp::Step),
    /// A `dsimp` step (`TransformStep`).
    DStep(slean_meta_arena::simp::DStep),
    /// An `Option Result`.
    OptResult(Option<slean_meta_arena::simp::Res>),
    /// An `Option Expr`.
    OptExpr(Option<ExprId>),
}

/// A native run's answer to a `Simp.main` call and its effects in Lean's state.
pub(crate) struct Promoted {
    /// The answer: a `Simp.Result`, or a step's `Simp.Step`.
    answer: Obj,
    write_back: WriteBack,
    /// What the call printed.
    printout: Option<Box<arena_trace::Printout>>,
    /// The reads the engine noted for an enclosing type class search's cache entry.
    reads: u8,
    /// The `let` variables of the call's local context its reductions unfolded under
    /// `trackZetaDelta` (`whnfEasyCases`' `zetaDeltaFVarIds`), in their order.
    zeta_delta: Vec<lean_types::lean::expr::FVarId>,
    /// The exponents past `exponentiation.threshold` the call met where `checkExponent` warns (a
    /// reduction's, a `reducePow` simproc's under `warnExponents`).
    exponents: Vec<slean_term::BigUint>,
}

/// What a promoted call under `diagnostics` adds to the counters (`modifyDiag`, `recordUnfold`,
/// `recordInstance`), each in the order the call recorded it.
struct Diag {
    /// `recordSimpTheorem`'s: a failed discharger's included.
    used: Vec<Origin>,
    tried: Vec<Origin>,
    congr: Vec<Name>,
    /// The declarations the run's reductions unfolded, and how many times.
    unfolds: Vec<(Name, u64)>,
    /// The instances the nested type class searches used.
    instances: Vec<Name>,
    /// The `recordSynthPendingFailure`s of their `synthPending`s (spec 023 FR105).
    synth_pending_failures: Vec<(Expr, arena_trace::EngineTerm)>,
    /// The theorems the index would not have found (`index := false`).
    bad_keys: Vec<SimpTheorem>,
}

/// The engine's answer to the call `simp e` of `sm`, from the state as it is. `keep`: someone goes
/// on with the state's caches (`Simp.main` gives back its statistics only).
pub(crate) fn promote(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    keep: bool,
) -> crate::meta::imports::MetaResult<Box<Promoted>> {
    promote_at(sm, e, Entry::Simp, keep)
}

/// [`promote`] for one of simp's steps a tactic's code takes at `e` ([`apply_op`]).
pub(crate) fn promote_op(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    op: Op,
) -> crate::meta::imports::MetaResult<Box<Promoted>> {
    promote_at(sm, e, Entry::Op(op), true)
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
        Op::DDefault { post, .. } => engine::default_dstep(chk, s, id, *post).map(Answer::DStep),
        Op::Discharge { ground } => {
            engine::discharge_step(chk, s, id, *ground).map(Answer::OptExpr)
        }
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
            tag,
            rfl_only,
        } => {
            seed(chk).extra_tree = Some((tree.clone(), erased.clone()));
            engine::rewrite_extra(chk, s, id, tag, *rfl_only).map(Answer::OptResult)
        }
    }
}

/// Forgets the exception a closure of the run threw.
pub(super) fn forget_thrown() {
    foreign::forget_thrown();
}

/// [`promote`] for a call `dsimp e`.
pub(crate) fn promote_dsimp(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    keep: bool,
) -> crate::meta::imports::MetaResult<Box<Promoted>> {
    promote_at(sm, e, Entry::Dsimp, keep)
}

fn promote_at(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    entry: Entry,
    keep: bool,
) -> crate::meta::imports::MetaResult<Box<Promoted>> {
    // `sevalGround`'s equation theorems realized for an earlier top-level call are found again
    // (the environment may have moved on).
    if !foreign::in_closure() {
        foreign::forget_eqns();
        foreign::forget_congr_realized();
        // spec 044 FR3: a top-level call starts from nothing an unwound call left untaken
        foreign::forget_thrown();
    }
    let before = Before::of(sm);
    let end = if keep {
        state::For::End
    } else {
        state::For::Stats
    };
    match run(sm, e, before, &entry, end) {
        Ran::Answer(p) => Ok(p),
        Ran::Threw {
            why,
            printout,
            stop,
        } => {
            if let Some(p) = printout {
                use crate::simp::runtime::SimpOps as _;
                arena_trace::print(sm.meta_m(), &p)?;
            }
            if let Some(ex) = foreign::take_thrown() {
                return Err(ex);
            }
            // Lean's exception where the engine stopped, as a native `isDefEq` or `whnf` throws it.
            {
                use crate::simp::runtime::SimpOps as _;
                flush_native_effects(sm.meta_m(), stop.map(|s| *s))?;
            }
            declined(sm, &why)
        }
        Ran::Declined(why) => declined(sm, &why),
    }
}

/// The internal error a native run that declined throws: Lean's simp has no other answer.
fn declined<T>(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    why: &str,
) -> crate::meta::imports::MetaResult<T> {
    use crate::simp::runtime::SimpOps as _;
    let msg = crate::core::rt::message::of_text_string(lean_obj::LString::new(&format!(
        "internal error: the native `simp` declined: {why} (spec 027 FR27)"
    )));
    crate::meta::imports::throw_error_meta(sm.meta_m(), msg)
}

/// What a native run gives.
enum Ran {
    /// Its answer.
    Answer(Box<Promoted>),
    /// It stopped where Lean's run throws: an exception kept for the caller
    /// ([`foreign::take_thrown`]) or the stop the engine recorded ([`native_stop`]), and what the
    /// run had printed until then.
    Threw {
        why: String,
        printout: Option<Box<arena_trace::Printout>>,
        stop: Option<Box<NativeEffects>>,
    },
    /// Why it declined.
    Declined(String),
}

/// [`apply`] for a `Simp.dsimpMain` call: its term.
pub(crate) fn apply_dsimp(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    p: Box<Promoted>,
) -> crate::meta::imports::MetaResult<Expr> {
    use lean_types::lean::meta::tactic::simp::types::ResultApi as _;
    Ok(apply(sm, p)?.expr().clone())
}

/// `p`'s effects written into Lean's state (Meta's caches, metavariables and name generator), and its
/// answer.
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
        printout,
        reads,
        zeta_delta,
        exponents,
    } = *p;
    {
        let m = sm.meta_m();
        synth_shadow::record_search_deps(m.inner_mut(), reads)?;
        synth_shadow::LeanTiers::flush_kept(m)?;
        meta_tiers::MetaTiers::flush_kept(m);
        if let Some(p) = printout {
            arena_trace::print(m, &p)?;
        }
        apply_write_back(m, None, write_back);
        for fv in zeta_delta {
            crate::meta::basic_misc::add_zeta_delta_fvar_id(m, fv);
        }
        // `checkExponent`'s warning, logged once (`logMessageKind`) as Meta's run logs it.
        for n in exponents {
            let n = super::nat_of(&n);
            crate::env::safe_exponentiation::check_exponent(m.inner_mut(), n, true)?;
        }
    }
    Ok(answer)
}

/// A run's records written into the call's `Simp.State` and Meta's counters: the theorems it
/// used, its diagnostics, its step count.
fn apply_records(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    used: impl Iterator<Item = Origin>,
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
        for (ty, shown) in d.synth_pending_failures {
            shown.within(m, |m, shown| {
                crate::meta::basic_state::record_synth_pending_failure(m, ty, &shown)
            })?;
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

/// The native run of `simp e` from `before`, for `entry`; its end hands the state over for `end`.
fn run(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    before: Before,
    entry: &Entry,
    end: state::For<'_>,
) -> Ran {
    use crate::simp::runtime::SimpOps as _;
    use lean_types::lean::meta::basic::ConfigWithKeyApi as _;
    let methods = sm.methods().clone();
    let ctx: SimpContext = sm.simp_ctx().clone();
    let reentry = std::rc::Rc::new(foreign::Reentry::of(sm));
    let run_state = state::RunState::of(sm);
    // Methods `mkMethods` did not make (a tactic's own: `norm_num`'s, `ring_nf`'s, ...) are
    // Lean's to run, on the terms the engine hands over ([`foreign::methods_step`]).
    let (simprocs, default_discharge, custom_methods, seval) =
        match (registered_methods(&methods), entry) {
            // A default method's step runs over its own simprocs; what it recurses into (a
            // simproc's `simp`, `discharge?'`) runs the call's methods, a tactic's own included.
            (
                r,
                Entry::Op(Op::Default {
                    simprocs, seval, ..
                }),
            ) => (
                simprocs.clone(),
                r.as_ref().is_some_and(|(_, d, _)| *d),
                r.is_none(),
                *seval,
            ),
            (r, Entry::Op(Op::DDefault { simprocs, .. })) => (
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
    let kenv = m.with_env_ref(super::kernel_env);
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
        answers: Default::default(),
        base_local_instances: Some(m.local_instances().clone()),
    }));
    // `SimpTheoremsArray.addTheorem` adds a hypothesis to the first set, a new one where there is
    // none.
    let mut trees: Vec<SimpTheorems> = ctx.simp_theorems().iter().cloned().collect();
    let no_theorem_sets = trees.is_empty();
    if no_theorem_sets {
        trees.push(crate::simp::simp_theorems::empty_simp_theorems());
    }
    mctx_new.simp = Some(Box::new(SimpSeed {
        trees,
        extra_tree: None,
        simprocs,
        simprocs_on,
        congr: ctx.congr_theorems().clone(),
        thms: Vec::new(),
        thm_index: FxHashMap::default(),
        thm_data: FxHashMap::default(),
        thm_proofs: FxHashMap::default(),
        origins: Vec::new(),
        origin_index: FxHashMap::default(),
        erased: FxHashMap::default(),
        local_origins: Vec::new(),
        state: run_state,
        encoded: FxHashMap::default(),
        diag: diag_on.then(SeedDiag::default),
        skip_assigned_instances,
        use_backward_defeq,
        use_def_eq_attr,
        call: SIMP_CALLS.with(|c| {
            c.set(c.get() + 1);
            c.get()
        }),
        reentry: Some(reentry.clone()),
        procs: FxHashMap::default(),
        mctx_scopes: Vec::new(),
    }));
    let fallback = mctx_new.constants();
    let local_insts: Vec<Expr> = {
        use lean_types::lean::metavar_context::LocalInstanceApi as _;
        let insts = m.local_instances();
        insts.iter().map(|i| i.fvar().clone()).collect()
    };
    let mut too_big = false;
    let _locals_guard = super::guard_persist_locals(meta_locals);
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
                    return Ran::Declined("decoding the term".to_string());
                };
                let parent = match &parent {
                    None => None,
                    Some(p) => match chk.ctx.dec.expr(&mut chk.st, p.as_obj()) {
                        Some(p) => Some(p),
                        None => return Ran::Declined("decoding the context's parent".to_string()),
                    },
                };
                // The rest of the local context, the metavariables and the state's caches are read
                // where the run asks for them.
                for x in &local_insts {
                    let _ = chk.ctx.dec.expr(&mut chk.st, x.as_obj());
                }
                chk.ctx.hints = Some(chk.ctx.dec.hints_tree(&chk.ctx.env));
                let scope = chk.ctx.dec.lctx_list(&mut chk.st, &lctx);
                chk.ctx.dec.sync_fvar_decls_len();
                ran = true;
                continue_session(chk, session);
                let ngen = {
                    use lean_types::init::meta_types::NameGeneratorApi as _;
                    slean_meta_arena::NameGen {
                        prefix: chk.ctx.name_id(&mut chk.st, before.ngen.name_prefix()),
                        idx: before.ngen.idx().to_u64().unwrap_or(0),
                    }
                };
                chk.ctx.start_lazily(&before.mctx, scope, Some(ngen));
                let mut s = slean_meta_arena::simp::Simp::new(cfg, meta_cfg, index_cfg);
                s.enter(discharge_depth, parent, in_dsimp);
                s.default_discharge = default_discharge;
                s.well_behaved_discharge = well_behaved;
                s.custom_methods = custom_methods;
                s.no_theorem_sets = no_theorem_sets;
                s.diag = diag_on;
                s.seval = seval;
                // `diagnostics`: the declarations the run's reductions unfold are counted
                // (`recordUnfold`), for Meta's counter.
                super::begin_native(chk);
                let res = match entry {
                    Entry::Simp => {
                        slean_meta_arena::simp::simp(chk, &mut s, id).map(Answer::Result)
                    }
                    Entry::Dsimp => {
                        slean_meta_arena::simp::dsimp_main(chk, &mut s, id).map(Answer::Result)
                    }
                    Entry::Op(op) => run_op(chk, &mut s, id, op),
                };
                // A custom `canUnfold` predicate (`withCanUnfoldPred`), which the engine's
                // reductions ask as Meta's do, threw: its exception passes on, as in Lean.
                if let Some(ex) = chk
                    .ctx
                    .custom_can_unfold
                    .as_ref()
                    .and_then(|cu| cu.error.borrow_mut().take())
                {
                    foreign::keep_thrown(ex);
                    return Ran::Threw {
                        why: "a custom canUnfold's exception".to_string(),
                        printout: threw(chk, end),
                        stop: None,
                    };
                }
                match res {
                    // The engine unwound for an exception (its own or a closure's, kept for the
                    // caller to throw: [`foreign::take_thrown`]), stopped, or declined.
                    // not a Lean exception: the engine's own error (`slean_kernel::R`)
                    Err(err) => {
                        let lean_threw = slean_meta_arena::thrown(&err).is_some();
                        let infer_throw = super::infer_throw(chk, &err);
                        let stop = native_stop(chk, infer_throw);
                        if lean_threw || stop.is_some() {
                            Ran::Threw {
                                why: err.msg.clone(),
                                printout: threw(chk, end),
                                stop,
                            }
                        } else {
                            Ran::Declined(err.msg.clone())
                        }
                    }
                    Ok(res) => match promoted(chk, res, end) {
                        Ok(p) => Ran::Answer(p),
                        Err(why) => Ran::Declined(why.to_string()),
                    },
                }
            })();
            super::end_unfolds(chk, None);
            // The answer stands for Lean's: the entries its inferences and nested resolutions
            // left in Meta's caches go there, as Meta's own would.
            if let Ran::Answer(_) = out {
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
    if slean_base::debug("simp-native-stats") {
        let step = match entry {
            Entry::Op(Op::Default { .. }) => " (a default method's step)",
            Entry::Op(Op::DDefault { .. }) => " (a default method's dsimp step)",
            Entry::Op(Op::Discharge { .. }) => " (a step: the default discharger)",
            Entry::Op(Op::TryTheorem(_)) => " (a step: tryTheorem?)",
            Entry::Op(Op::SimpMatchCore(_)) => " (a step: simpMatchCore)",
            Entry::Op(Op::SimpMatchDiscrs { .. }) => " (a step: simpMatchDiscrs?)",
            Entry::Op(Op::DischargeRfl) => " (a step: dischargeRfl)",
            Entry::Op(Op::Rewrite { .. }) => " (a step: rewrite?)",
            Entry::Simp | Entry::Dsimp => "",
        };
        count(match &out {
            Ran::Answer(_) => format!("promoted{step}"),
            Ran::Threw { why, .. } => format!("declined{step}: thrown: {why}"),
            Ran::Declined(why) => format!("declined{step}: {why}"),
        });
    }
    out
}

/// The run threw: what it did to the state until then stays there, as in Lean (a `StateRefT` keeps
/// what was written before an exception; `checkLoops` reads the used theorems after the one it
/// catches, `Simp.main`'s `reportDiag` the diagnostics), and what it printed.
fn threw(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    end: state::For<'_>,
) -> Option<Box<arena_trace::Printout>> {
    let re = seed(chk).reentry.clone();
    let locals = re.and_then(|re| foreign::Locals::of(chk, &re));
    let end = match (end, &locals) {
        (state::For::End, Some(l)) => state::For::Call(l),
        _ => state::For::Stats,
    };
    if let Err(ex) = state::hand_over(chk, end) {
        foreign::keep_thrown(ex);
    }
    arena_trace::take(chk)
}

/// The stop the engine recorded before its decline (`DefEqStop`: the maximum recursion depth, the
/// heartbeats, an interrupt; [`super::Thrown`] at a constant; a failed inference), as the effects
/// [`flush_native_effects`] throws as Lean's exception: Meta's run of the call would have thrown it
/// where the engine stopped.
fn native_stop(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    infer_throw: Option<super::InferFailed>,
) -> Option<Box<NativeEffects>> {
    let defeq_stop = chk.ctx.defeq_stop.take();
    let search_error = chk.ctx.search_error.take();
    let thrown = super::take_thrown(chk);
    if defeq_stop.is_none() && search_error.is_none() && thrown.is_none() && infer_throw.is_none() {
        return None;
    }
    Some(Box::new(NativeEffects {
        printout: None,
        diag_unfolds: Vec::new(),
        diag_instances: Vec::new(),
        synth_pending_failures: std::mem::take(&mut *chk.ctx.diag_synth_pending.borrow_mut()),
        unfold_axioms: Vec::new(),
        zeta_delta_fvars: Vec::new(),
        defeq_stop,
        search_error,
        exponent_warnings: Vec::new(),
        custom_unfold_err: None,
        thrown,
        infer_throw,
    }))
}

/// A native answer's terms and effects as Lean's ([`Promoted`]), what the run did to the state handed
/// over for `end`. `Err`: the run declines (a metavariable the engine made under a binder, a term the
/// encoding cannot express).
fn promoted(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    answer: Answer,
    end: state::For<'_>,
) -> Result<Box<Promoted>, &'static str> {
    use lean_types::lean::meta::tactic::simp::types::{Step as LStep, StepApi as _};
    use slean_meta_arena::simp::Step;
    // What is written besides the metavariables: the answer and the caches' new entries.
    let answered: Option<slean_meta_arena::simp::Res> = match &answer {
        Answer::Result(r) | Answer::OptResult(Some(r)) => Some(*r),
        Answer::Step(Step::Done(r) | Step::Visit(r) | Step::Continue(Some(r))) => Some(*r),
        Answer::Step(Step::Continue(None))
        | Answer::OptResult(None)
        | Answer::OptExpr(_)
        | Answer::DStep(_) => None,
    };
    let mut reach = Vec::new();
    if let Some(r) = answered {
        reach.push(r.expr);
        reach.extend(r.proof);
    }
    if let Answer::OptExpr(Some(p)) = answer {
        reach.push(p);
    }
    if let Answer::DStep(
        slean_meta_arena::simp::DStep::Done(x)
        | slean_meta_arena::simp::DStep::Visit(x)
        | slean_meta_arena::simp::DStep::Continue(Some(x)),
    ) = answer
    {
        reach.push(x);
    }
    if matches!(end, state::For::End) {
        reach.extend(state::reach(chk));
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
        Answer::DStep(d) => {
            use lean_types::lean::meta::transform::{TransformStep, TransformStepApi as _};
            use slean_meta_arena::simp::DStep;
            match d {
                DStep::Done(x) => TransformStep::done(enc(chk, x, "promotion: the term")?),
                DStep::Visit(x) => TransformStep::visit(enc(chk, x, "promotion: the term")?),
                DStep::Continue(x) => {
                    let x = match x {
                        Some(x) => Some(enc(chk, x, "promotion: the term")?),
                        None => None,
                    };
                    TransformStep::r#continue(lean_types::Option::from_option(x))
                }
            }
            .into_obj()
        }
    };
    if let Err(ex) = state::hand_over(chk, end) {
        foreign::keep_thrown(ex);
        return Err("promotion: an exception recording the run");
    }
    Ok(Box::new(Promoted {
        answer,
        write_back,
        printout: arena_trace::take(chk),
        reads: {
            use slean_meta_arena::ArenaCtx as _;
            chk.ctx.recorded_reads()
        },
        zeta_delta: super::take_zeta_delta_fvars(chk),
        exponents: std::mem::take(&mut *chk.ctx.exponent_warnings.borrow_mut()),
    }))
}

/// The origins `refs` name: a local hypothesis's theorem (`simp +contextual`) is `.fvar x` with
/// the name Meta's `mkFreshFVarId` gives `x`, the generator's prefix and index.
fn origins_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    refs: &[OriginRef],
) -> Vec<Origin> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    let prefix = chk.ctx.name_obj(&chk.st, chk.ctx.arena.ngen.prefix);
    let s = seed(chk);
    refs.iter()
        .map(|o| match local_origin(s, *o) {
            Some((i, _)) => {
                let n = Name::num(prefix.clone(), lean_obj::Nat::from_u64(i));
                Origin::fvar(lean_types::lean::expr::FVarId::mk(n))
            }
            None => s.origins[o.0 as usize].clone(),
        })
        .collect()
}

/// The origin `o`, none of the engine's own hypotheses.
pub(super) fn origin_of(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    o: OriginRef,
) -> Origin {
    seed(chk).origins[o.0 as usize].clone()
}

/// The hypothesis `o` stands for ([`SimpSeed::local_origins`]).
fn local_origin(s: &SimpSeed, o: OriginRef) -> Option<(u64, ExprId)> {
    let local = slean_meta_arena::simp::LOCAL_ORIGIN;
    (o.0 & local != 0).then(|| s.local_origins[(o.0 & !local) as usize])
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

/// Equation theorems as `simpMatchCore` and `sevalGround` make them simp theorems: `.decl eqn`, the
/// constant as its proof.
fn eqn_theorems(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    eqns: foreign::Eqns,
) -> Vec<SimpThm> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
    let theorem = |(eqn, rfl, backward_rfl): (Name, bool, bool)| {
        let o = origin_ref(seed(chk), &Origin::decl(eqn.clone(), true, false));
        let c = chk.ctx.name_id(&mut chk.st, &eqn);
        let ls = chk.st.intern_levels(&[]);
        let proof = chk.st.mk_const(c, ls);
        SimpThm {
            thm: ThmRef(u32::MAX),
            level_params: Vec::new(),
            priority: slean_meta_arena::DEFAULT_PRIORITY,
            perm: false,
            rfl,
            backward_rfl,
            origin: OriginRef(o),
            proof: Some(proof),
        }
    };
    eqns.into_iter().map(theorem).collect()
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
