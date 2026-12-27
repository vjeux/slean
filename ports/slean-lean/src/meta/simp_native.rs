//! Native `simp` (spec 027 FR27): every `Simp.main`, `Simp.dsimpMain`, `Simp.simp` and
//! `Simp.dsimp` call, and the steps of simp a tactic's code takes, are answered by
//! slean-meta-arena's `simp` engine. Lean has no other simp: a run that declines is an internal
//! error. `SLEAN_DEBUG=simp-native-stats` counts the calls by outcome (printed at exit).

use super::*;
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Key};
use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, SimpTheorem, SimpTheorems};
use lean_types::lean::meta::tactic::simp::types::{
    Context as SimpContext, Methods, Result as SimpResult, SimprocEntry, Simprocs,
};
use slean_meta_arena::simp::{OriginRef, SimpCand, SimpConfig, SimpHost, SimpThm, ThmRef};

#[path = "simp_foreign.rs"]
pub(crate) mod foreign;

/// The `proc`s of a call's simprocs, each object once, numbered as the engine knows them.
#[derive(Default)]
struct Procs {
    objs: Vec<Obj>,
    at: FxHashMap<usize, u32>,
}

impl Procs {
    fn number(&mut self, proc: &Obj) -> slean_meta_arena::simp::simproc::ProcRef {
        let objs = &mut self.objs;
        let k = *self.at.entry(proc.addr()).or_insert_with(|| {
            objs.push(proc.clone());
            objs.len() as u32 - 1
        });
        slean_meta_arena::simp::simproc::ProcRef(k)
    }

    fn get(&self, proc: slean_meta_arena::simp::simproc::ProcRef) -> Obj {
        self.objs[proc.0 as usize].clone()
    }
}

/// The state a `Simp.main` call started from.
pub(crate) struct Before {
    mctx: lean_types::lean::metavar_context::MetavarContext,
    ngen: lean_types::init::meta_types::NameGenerator,
    tiers: Box<meta_tiers::MetaTiers>,
    /// Meta's resolution cache, for the engine's `synthPending`s.
    lean: Box<synth_shadow::LeanTiers>,
    num_steps: Natural,
}

impl Before {
    /// `sm`'s state before the engine runs the call.
    fn of(sm: &mut crate::simp::runtime::SimpM<'_>) -> Before {
        use crate::simp::runtime::SimpOps as _;
        use lean_types::lean::meta::tactic::simp::types::StateApi as _;
        let m = sm.meta_m();
        let mctx = m.mctx();
        let ngen = m.inner().with_state(|s| s.ngen().clone());
        let tiers = meta_tiers::MetaTiers::of(m);
        let lean = synth_shadow::LeanTiers::of(m);
        let num_steps = sm.with_simp_state(|s| s.num_steps().into());
        Before {
            mctx,
            ngen,
            tiers,
            lean,
            num_steps,
        }
    }
}

/// A theorem of a hypothesis that `simp +contextual` added.
struct AddedHyp {
    x: ExprId,
    proof: ExprId,
    perm: bool,
    keys: LArray<Key>,
    /// The first set's `post` tree with it and those before it, where its value is its number ([`SimpCand::Local`]).
    tree: DiscrTree<Obj>,
    /// The context's sets with it and those before it, once code of Lean's has run under it ([`foreign::sets_with_hyps`]).
    sets: Option<LArray<SimpTheorems>>,
}

/// What the engine reads of the call's Lean side ([`SimpHost`]).
pub(crate) struct SimpSeed {
    trees: Vec<SimpTheorems>,
    /// How many of `trees` the call's context has: `trees` holds an empty one where it has none.
    own_trees: usize,
    /// A step's own theorem tree and erased set (`rewrite? e s erased`), past `trees`
    /// ([`slean_meta_arena::simp::rewrite_extra`]).
    extra_tree: Option<(Obj, Obj)>,
    /// The theorems of the hypotheses that `simp +contextual` added to the first set.
    hyps: Vec<AddedHyp>,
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
    used: Vec<OriginRef>,
    /// Under `diagnostics`, what the call recorded for the counters (`modifyDiag`).
    diag: Option<SeedDiag>,
    /// What was traced on its way into Lean's trace ([`foreign::flush_trace`]).
    replay: super::traced::Replay,
    /// `tactic.skipAssignedInstances`
    skip_assigned_instances: bool,
    /// `backward.defeqAttrib.useBackward`
    use_backward_defeq: bool,
    /// `backward.dsimp.useDefEqAttr`: `isRflTheorem` reads the `[defeq]` attributes.
    use_def_eq_attr: bool,
    /// `debug.tactic.simp.checkDefEqAttr`, which does something only under `backward.dsimp.useDefEqAttr`
    check_def_eq_attr: bool,
    /// `backward.dsimp.proofs`
    dsimp_proofs: bool,
    /// `debug.simp.check.have`
    check_have: bool,
    /// The `SimpM` the call answers for, which the closures the engine hands terms to run in.
    reentry: Option<std::rc::Rc<foreign::Reentry>>,
    /// The `proc`s of the simprocs the candidate searches found.
    procs: Procs,
    asked: foreign::Asked,
    /// A method, a simproc or a discharger that isn't slean's ran in the call's `SimpM`. It can keep the state's reference, and somebody
    /// reads that after the run.
    state_is_seen: bool,
    /// The `dsimpCache`s that the running `dsimp`s took out of Lean's `Simp.State` ([`foreign::with_lean_dsimp_cache`]).
    dsimp_caches: Vec<Obj>,
    /// How many of `used` Lean's `Simp.State` has ([`SimpHost::simp_tell`]).
    used_told: usize,
    /// `map₂` and `stage₁` of the cache of Lean's `Simp.State` when each `withPreservedCache` that it knows of began
    /// ([`SimpHost::simp_preserved_end`]).
    preserved: Vec<(Obj, bool)>,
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
        self.used.push(o);
        if let Some(d) = &mut self.diag {
            d.used.push(o);
        }
    }
}

/// `checkSystem place`'s exception, past the elaboration's heartbeat limit.
pub(super) fn throw_max_heartbeats(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    place: &'static str,
) -> Box<slean_meta_arena::Stop> {
    foreign::throw(chk, slean_meta_arena::simp::SimpThrow::MaxHeartbeats(place))
}

/// `mkFreshBinderNameForTactic`'s macro scope, taken from Core's state where `simp` runs. `false`: another question asks.
pub(super) fn take_macro_scope(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> bool {
    let simp = chk.ctx.simp.is_some();
    if simp {
        foreign::take_macro_scope(chk);
    }
    simp
}

fn seed<'c>(chk: &'c mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> &'c mut SimpSeed {
    chk.ctx.simp.as_mut().expect("a simp question's seed")
}

/// The tree of the engine's `i`th theorem set (`post`'s side, else `pre`'s), the hypotheses it added among the first one's, or
/// a step's own tree past them ([`SimpSeed::extra_tree`]).
fn tree_at(s: &SimpSeed, i: usize, post: bool) -> DiscrTree<Obj> {
    let tree = match (s.trees.get(i), s.hyps.last()) {
        (Some(_), Some(hyp)) if i == 0 && post => return hyp.tree.clone(),
        (Some(t), _) => if post { t.post() } else { t.pre() }.as_obj(),
        (None, _) => &s.extra_tree.as_ref().expect("the step's own tree").0,
    };
    Value::from_obj(tree.clone())
}

/// The candidate that the value `v` of a theorem set's tree is ([`tree_at`]).
fn candidate(s: &mut SimpSeed, v: Obj) -> SimpCand {
    if let Some(j) = v.unbox() {
        return SimpCand::Local(j as u32);
    }
    let n = s.thms.len() as u32;
    let id = *s.thm_index.entry(v.addr()).or_insert_with(|| {
        s.thms.push(<SimpTheorem as Value>::from_obj(v.clone()));
        n
    });
    SimpCand::Thm(ThmRef(id))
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
            let idx = chk.ctx.mctx().fvar_ngen.get(&i)?;
            let prefix = chk.ctx.name_obj(&chk.st, chk.ctx.arena.ngen.prefix);
            let n = Name::num(prefix, idx.into());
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
    fn simp_tree_count(chk: &mut slean_meta_arena::Checker<'_, Self>) -> usize {
        seed(chk).own_trees
    }

    fn simp_candidates(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        i: usize,
        post: bool,
        e: ExprId,
    ) -> slean_meta_arena::R<Vec<(SimpCand, u32)>> {
        let d = tree_at(seed(chk), i, post);
        let found = lookup::matches_with_extra(chk, &d, e)?;
        let s = seed(chk);
        let found = found.into_iter().map(|(v, k)| (candidate(s, v), k as u32));
        Ok(found.collect())
    }

    fn simp_candidates_liberal(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        i: usize,
        post: bool,
        e: ExprId,
    ) -> slean_meta_arena::R<(Vec<SimpCand>, u32)> {
        let d = tree_at(seed(chk), i, post);
        let (found, n) = lookup::matches_liberal(chk, &d, e)?;
        let s = seed(chk);
        let found = found.into_iter().map(|v| candidate(s, v)).collect();
        Ok((found, n as u32))
    }

    fn simp_add_hyp(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        hyp: slean_meta_arena::simp::Hyp,
    ) {
        let slean_meta_arena::simp::Hyp {
            x,
            proof,
            perm,
            keys,
        } = hyp;
        // (Each variable that `simp` opens has its name from the start, so a key says the same now and when it's looked up.)
        let keys = keys.iter().map(|k| lookup::key_obj(chk, k)).collect();
        let keys = LArray::from_vec(keys);
        let s = seed(chk);
        let v = Obj::boxed(s.hyps.len());
        // (`BEq SimpTheorem` compares the proofs: a new variable's is no other's.)
        let new = |_: &Obj, _: &Obj| false;
        let tree = tree_at(s, 0, true);
        let tree = crate::meta::discr_tree::basic::insert_key_value_with(&new, tree, &keys, v);
        s.hyps.push(AddedHyp {
            x,
            proof,
            perm,
            keys,
            tree,
            sets: None,
        });
    }

    fn simp_keep_hyps(chk: &mut slean_meta_arena::Checker<'_, Self>, n: usize) {
        seed(chk).hyps.truncate(n);
    }

    fn simp_record_bad_keys(chk: &mut slean_meta_arena::Checker<'_, Self>, t: ThmRef) {
        if let Some(d) = &mut seed(chk).diag {
            d.bad_keys.push(t);
        }
    }

    fn simp_thm(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        t: ThmRef,
    ) -> slean_meta_arena::R<SimpThm> {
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
    ) -> slean_meta_arena::R<ExprId> {
        if let Some(&p) = seed(chk).thm_proofs.get(&t.0) {
            return Ok(p);
        }
        let thm = seed(chk).thms[t.0 as usize].clone();
        // (metavariables and metadata as the question's own terms have them)
        let p = chk.ctx.dec.expr(&mut chk.st, thm.proof().as_obj());
        // (`← h` has the two sides of `h`'s type in it, and what they were elaborated with.)
        chk.ctx.declare_what(&mut chk.st, p);
        seed(chk).thm_proofs.insert(t.0, p);
        Ok(p)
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

    fn simp_without_exporting<T>(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        f: impl FnOnce(&mut slean_meta_arena::Checker<'_, Self>) -> slean_meta_arena::R<T>,
    ) -> slean_meta_arena::R<T> {
        foreign::without_exporting(chk, f)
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
    ) -> slean_meta_arena::R<Option<slean_meta_arena::simp::CongrConst>> {
        use lean_types::lean::env_extension::MapDeclarationExtensionApi as _;
        use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
        use slean_meta_arena::simp::CongrConst;
        let name = chk.ctx.name_obj(&chk.st, n);
        let thm = Name::str(name, lean_obj::LString::new("congr_simp"));
        if !crate::env::environment::contains_on_branch(&chk.ctx.env, &thm) {
            // `mkCongrSimpForConst?` runs its reserved name's action here. A theorem it did not make is `none`
            // (`inferType` throws, caught), as is one whose action threw.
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
            Some(kinds) => super::engine_congr_kinds(kinds),
            None => Vec::new(),
        };
        let thm = chk.ctx.name_id(&mut chk.st, &thm);
        Ok(Some(CongrConst { thm, kinds }))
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
                hypotheses_pos: t.hypotheses_pos().iter().map(Nat::cut).collect(),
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
    ) -> slean_meta_arena::R<Vec<slean_meta_arena::simp::simproc::SimprocCand>> {
        let Some(s) = seed(chk).simprocs.iter().nth(j).cloned() else {
            return Ok(Vec::new());
        };
        let d = if pre { s.pre() } else { s.post() };
        let d: DiscrTree<Obj> = Value::from_obj(d.as_obj().clone());
        let cands = lookup::matches_with_extra(chk, &d, e)?;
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
            out.push(slean_meta_arena::simp::simproc::SimprocCand {
                name,
                proc: seed(chk).procs.number(entry.proc().as_obj()),
                own: crate::simp::simproc::own_simproc(entry.proc()),
                extra: extra as u32,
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

    fn simp_cached(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> Option<slean_meta_arena::simp::Res> {
        foreign::lean_cached(chk, e)
    }

    fn with_dsimp_cache<T>(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        f: impl FnOnce(&mut slean_meta_arena::Checker<'_, Self>) -> slean_meta_arena::R<T>,
    ) -> slean_meta_arena::R<T> {
        foreign::with_lean_dsimp_cache(chk, f)
    }

    fn dsimp_cached(chk: &mut slean_meta_arena::Checker<'_, Self>, e: ExprId) -> Option<ExprId> {
        foreign::lean_dsimp_cached(chk, e)
    }

    fn simp_tell(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        s: &slean_meta_arena::simp::Simp,
        found: slean_meta_arena::simp::Found,
    ) -> slean_meta_arena::R<()> {
        foreign::tell(chk, s, found)
    }

    fn simp_steps(chk: &mut slean_meta_arena::Checker<'_, Self>) -> Option<Natural> {
        foreign::lean_steps(chk)
    }

    fn simp_preserved_end(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        added: slean_meta_arena::simp::Found,
    ) {
        foreign::restore_preserved(chk, &added);
    }

    type SavedCache = Option<Obj>;

    fn simp_cache_fresh(chk: &mut slean_meta_arena::Checker<'_, Self>) -> Self::SavedCache {
        foreign::change_lean_cache(chk, |c| {
            let fresh = Value::from_obj(crate::simp::main::empty_cache());
            (fresh, c.into_obj())
        })
    }

    fn simp_cache_restore(chk: &mut slean_meta_arena::Checker<'_, Self>, saved: Self::SavedCache) {
        if let Some(cache) = saved {
            foreign::change_lean_cache(chk, |_| (Value::from_obj(cache), ()));
        }
    }

    /// How many the engine has, how many of them Lean's state has, and that state's.
    type UsedMark = (
        usize,
        usize,
        Option<lean_types::lean::meta::tactic::simp::types::UsedSimps>,
    );

    fn simp_used_mark(chk: &mut slean_meta_arena::Checker<'_, Self>) -> Self::UsedMark {
        let lean = foreign::lean_used(chk);
        let s = seed(chk);
        (s.used.len(), s.used_told, lean)
    }

    fn simp_used_rollback(chk: &mut slean_meta_arena::Checker<'_, Self>, mark: Self::UsedMark) {
        let s = seed(chk);
        s.used.truncate(mark.0);
        s.used_told = mark.1;
        if let Some(used) = mark.2 {
            foreign::set_lean_used(chk, used);
        }
    }

    fn simp_record(chk: &mut slean_meta_arena::Checker<'_, Self>, o: OriginRef) {
        seed(chk).record_used(o);
    }

    fn simp_throw(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        what: slean_meta_arena::simp::SimpThrow,
    ) -> Box<slean_meta_arena::Stop> {
        foreign::throw(chk, what)
    }

    fn simp_record_tried(chk: &mut slean_meta_arena::Checker<'_, Self>, o: OriginRef) {
        if let Some(d) = &mut seed(chk).diag {
            d.tried.push(o);
        }
    }

    fn simp_universes_of_whole(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        n: NameId,
    ) -> Option<usize> {
        use lean_types::lean::declaration::ConstantValApi as _;
        let name = chk.ctx.name_obj(&chk.st, n);
        let c = crate::env::environment::find_info_val(&chk.ctx.env, &name, false)?;
        Some(c.level_params().iter().count())
    }

    fn simp_record_congr(chk: &mut slean_meta_arena::Checker<'_, Self>, n: NameId) {
        if let Some(d) = &mut seed(chk).diag {
            d.congr.push(n);
        }
    }

    fn simp_match_eqns(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        n: NameId,
    ) -> slean_meta_arena::R<Vec<SimpThm>> {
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
    ) -> slean_meta_arena::R<Option<ExprId>> {
        // At the current position: under the engine's binders, their local context and local instances. Where the native
        // search declines Meta's `trySynthInstance` answers, from the state before it and with its heartbeats taken back, and
        // what the native one traced is gone.
        let cp = chk.ctx.arena.checkpoint();
        let traced = chk.ctx.trace.len();
        let heartbeats = slean_leanobj::abi::heartbeats();
        match synth_shadow::synth_instance_outside(chk, ty) {
            Err(e) if matches!(*e, slean_meta_arena::Stop::Declined(_)) => {
                chk.ctx.arena.rollback(cp);
                chk.ctx.trace.truncate(traced);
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
        let ty = super::encode(chk, ty)?;
        let inst = crate::sym::synth_instance::get_builtin_instance_q(&ty);
        Some(chk.ctx.dec.expr(&mut chk.st, inst.get()?.as_obj()))
    }

    fn simp_skip_assigned_instances(chk: &mut slean_meta_arena::Checker<'_, Self>) -> bool {
        seed(chk).skip_assigned_instances
    }

    fn simp_use_backward_defeq(chk: &mut slean_meta_arena::Checker<'_, Self>) -> bool {
        seed(chk).use_backward_defeq
    }

    fn simp_dsimp_proofs(chk: &mut slean_meta_arena::Checker<'_, Self>) -> bool {
        seed(chk).dsimp_proofs
    }

    fn simp_check_have(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        made: [ExprId; 2],
    ) -> slean_meta_arena::R<()> {
        if !seed(chk).check_have {
            return Ok(());
        }
        made.into_iter().try_for_each(|e| foreign::check(chk, e))
    }

    fn simp_not_by_rfl(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        thm: &SimpThm,
    ) -> slean_meta_arena::R<()> {
        if !seed(chk).check_def_eq_attr {
            return Ok(());
        }
        let proof = match thm.proof {
            Some(p) => p,
            None => Self::simp_thm_proof(chk, thm.thm)?,
        };
        foreign::warn_if_rfl(chk, proof)
    }

    fn simp_record_decl(chk: &mut slean_meta_arena::Checker<'_, Self>, n: NameId) {
        use lean_types::lean::meta::tactic::simp::simp_theorems::OriginApi as _;
        let name = chk.ctx.name_obj(&chk.st, n);
        let origin = Origin::decl(name, true, false);
        let s = seed(chk);
        let i = origin_ref(s, &origin);
        s.record_used(OriginRef(i));
    }

    fn simp_congr_cached(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        f: ExprId,
    ) -> Option<Option<CongrTheorem>> {
        foreign::lean_congr_cached(chk, f)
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
        proc: slean_meta_arena::simp::simproc::ProcRef,
        e: ExprId,
        ctx: slean_meta_arena::simp::CallCtx,
    ) -> slean_meta_arena::R<Option<slean_meta_arena::simp::Step>> {
        foreign::simproc(chk, proc, e, ctx)
    }

    fn simp_ported(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        what: slean_meta_arena::simp::simproc::Ported,
        e: ExprId,
    ) -> slean_meta_arena::R<Option<Option<(ExprId, ExprId)>>> {
        foreign::ported(chk, what, e)
    }

    fn simp_discharge_eqn_thm_hypothesis(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
        ctx: slean_meta_arena::simp::CallCtx,
    ) -> slean_meta_arena::R<Option<Option<ExprId>>> {
        foreign::discharge_eqn_thm_hypothesis(chk, e, ctx)
    }

    fn simp_resolve_binder_name_hint(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
    ) -> slean_meta_arena::R<Option<ExprId>> {
        foreign::resolve_binder_name_hint(chk, e)
    }

    fn simp_methods_step(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        post: bool,
        e: ExprId,
        ctx: slean_meta_arena::simp::CallCtx,
    ) -> slean_meta_arena::R<Option<slean_meta_arena::simp::Step>> {
        foreign::methods_step(chk, post, e, ctx)
    }

    fn simp_ground(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
        ctx: slean_meta_arena::simp::CallCtx,
    ) -> slean_meta_arena::R<Option<slean_meta_arena::simp::Step>> {
        foreign::simp_ground(chk, e, ctx)
    }

    fn simp_ground_eqns(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        n: NameId,
    ) -> slean_meta_arena::R<Option<Vec<SimpThm>>> {
        let r = foreign::Realize::Eqns(chk.ctx.name_obj(&chk.st, n));
        // (At each visit: `getEqnsFor?` may make them, which empties Meta's caches, and it takes names where these don't have what it
        // asks.)
        foreign::realize_here(chk, &r)?;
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
    ) -> slean_meta_arena::R<Option<slean_meta_arena::simp::DStep>> {
        foreign::methods_dstep(chk, post, e, ctx)
    }

    fn simp_methods_discharge(
        chk: &mut slean_meta_arena::Checker<'_, Self>,
        e: ExprId,
        ctx: slean_meta_arena::simp::CallCtx,
    ) -> slean_meta_arena::R<Option<Option<ExprId>>> {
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
    ) -> slean_meta_arena::R<Option<Option<ExprId>>> {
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
}

/// `Simp.Config` as the engine reads it.
fn simp_config(c: &lean_types::init::meta_types::SimpConfig) -> SimpConfig {
    use lean_types::init::meta_types::SimpConfigApi as _;
    SimpConfig {
        max_steps: c.max_steps().into(),
        max_discharge_depth: c.max_discharge_depth().saturating_u32(),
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
        slean_rt::ending::at_exit(|| {
            let g = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
            let Some(c) = g.as_ref() else {
                return;
            };
            let mut rs: Vec<_> = c.iter().collect();
            // order: each reason is there once
            rs.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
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
    Simp(Reads),
    Dsimp(Reads),
    Op(Op),
}

/// What the caller of a run sees of its `Simp.State`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Reads {
    /// All of it: `mainCore`'s and `dsimpMainCore`'s callers, and code of Lean's that runs in a `SimpM`.
    State,
    /// Its `Simp.Stats`, the theorems used and the diagnostics: `Simp.main` and `dsimpMain` drop the rest. So nobody can see what the run
    /// found for the three caches, unless code of somebody else's ran in it ([`SimpSeed::state_is_seen`]).
    Stats,
}

impl Entry {
    /// Whether the caller sees what the run found for the caches.
    fn is_kept(&self) -> bool {
        !matches!(self, Entry::Simp(Reads::Stats) | Entry::Dsimp(Reads::Stats))
    }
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
        prefix: Cut,
        ndiscrs: Cut,
        arity: Cut,
    },
    /// `Simp.dischargeRfl e`
    DischargeRfl,
    /// One of Lean's built-in simprocs that the engine has, called by its name.
    Simproc(slean_meta_arena::simp::simproc::OwnSimproc),
    /// Such a `DSimproc`.
    DSimproc(slean_meta_arena::simp::simproc::OwnSimproc),
    /// `Simp.rewrite? e s erased tag rflOnly`: the tree `s`, the erased set `erased` and `tag`, which
    /// debug traces say.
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
    found: Found,
    /// The theorems and declarations used, in Lean's order (`recordSimpTheorem`), less those that Lean's state has.
    used: Vec<Origin>,
    /// Under `diagnostics`, what the call adds to Meta's and the simp state's counters.
    diag: Option<Box<Diag>>,
    num_steps: Natural,
    /// The reads the engine noted for an enclosing type class search's cache entry.
    reads: u8,
    noted: Noted,
}

/// What a run that threw had recorded, as Lean's state holds it when its run throws there (a
/// `StateRefT` keeps what was written before the exception): what it found, the theorems it used, its
/// diagnostics, its step count and what it noted. `checkLoops` reads the used theorems after the
/// exception it catches, `Simp.main`'s `reportDiag` the diagnostics.
struct Thrown {
    found: Found,
    used: Vec<Origin>,
    diag: Option<Box<Diag>>,
    num_steps: Natural,
    noted: Noted,
}

/// What a run notes in the states of `Meta` and `Core`, however it ends.
struct Noted {
    /// The `let` variables of the call's local context its reductions unfolded under
    /// `trackZetaDelta` (`whnfEasyCases`' `zetaDeltaFVarIds`), in their order.
    zeta_delta: Vec<lean_types::lean::expr::FVarId>,
    /// The first exponent past `exponentiation.threshold` the call met where `checkExponent` warns (a
    /// reduction's, a `reducePow` simproc's under `warnExponents`).
    exponent: Option<slean_term::Natural>,
}

impl Noted {
    fn of(chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>) -> Noted {
        Noted {
            zeta_delta: super::take_zeta_delta_fvars(chk),
            exponent: chk.ctx.exponent_warning.take(),
        }
    }

    fn tell(self, m: &mut MetaM<'_>) -> crate::meta::imports::MetaResult<()> {
        for x in self.zeta_delta {
            crate::meta::basic_misc::add_zeta_delta_fvar_id(m, x);
        }
        super::warn_of_exponent(m, self.exponent)
    }
}

/// What a run found that Lean's `Simp.State` doesn't have yet ([`slean_meta_arena::simp::Found`]), on Lean's terms: its entries of
/// `cache`, `dsimpCache` and `congrCache`, each in Lean's order.
#[derive(Default)]
struct Found {
    cache: Vec<(Expr, SimpResult)>,
    dsimp: Vec<(Expr, Expr)>,
    congr: Vec<(Expr, lean_types::Option<LeanCongrTheorem>)>,
}

impl Found {
    /// (An entry with a variable that has no name of Lean's isn't there: `simp` opens none such.)
    fn of(
        chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        found: &slean_meta_arena::simp::Found,
    ) -> Found {
        let mut on_lean_s = Found::default();
        for (e, r) in &found.cache {
            let proof = r.proof.map(|p| encode(chk, p));
            if let (Some(e), Some(x)) = (encode(chk, *e), encode(chk, r.expr))
                && proof != Some(None)
            {
                let r = crate::simp::types::mk_result(x, proof.flatten(), r.cache);
                on_lean_s.cache.push((e, r));
            }
        }
        for &(e, r) in &found.dsimp {
            if let (Some(e), Some(r)) = (encode(chk, e), encode(chk, r)) {
                on_lean_s.dsimp.push((e, r));
            }
        }
        for (f, t) in &found.congr {
            let t = t.as_ref().map(|t| super::encode_congr(chk, t));
            if let Some(f) = encode(chk, *f)
                && !matches!(t, Some(None))
            {
                let t = lean_types::Option::from_option(t.flatten());
                on_lean_s.congr.push((f, t));
            }
        }
        on_lean_s
    }

    fn is_empty(&self) -> bool {
        self.cache.is_empty() && self.dsimp.is_empty() && self.congr.is_empty()
    }

    /// `st` with the entries.
    fn file(
        self,
        st: lean_types::lean::meta::tactic::simp::types::State,
    ) -> lean_types::lean::meta::tactic::simp::types::State {
        use lean_types::lean::meta::tactic::simp::types::StateApi as _;
        use slean_rt::containers::hash_map::HashMapExt as _;
        use slean_rt::containers::smap::SMapExt as _;
        // (Each table is taken out of the state first, so that it's added to in place. `grind` begins thousands of calls
        // with one state: a copy at each would go through all of it.)
        let mut st = st;
        if !self.cache.is_empty() {
            let c = foreign::LeanCache::cast_ref(st.cache()).clone();
            st = st.with_cache(crate::simp::main::empty_cache());
            let c = self.cache.into_iter().fold(c, |c, (k, r)| c.insert(k, r));
            st = st.with_cache(c.into_obj());
        }
        if !self.dsimp.is_empty() {
            let d = st.dsimp_cache().clone();
            st = st.with_dsimp_cache(slean_rt::containers::hash_map::raw::empty(8));
            let add = |d, (k, v): &(Expr, Expr)| crate::simp::dsimp::dsimp_cache_insert(d, k, v);
            st = st.with_dsimp_cache(self.dsimp.iter().fold(d, add));
        }
        if !self.congr.is_empty() {
            let c = foreign::CongrCache::cast_ref(st.congr_cache()).clone();
            st = st.with_congr_cache(foreign::CongrCache::empty().into_obj());
            let c = self.congr.into_iter().fold(c, |c, (f, t)| c.insert(f, t));
            st = st.with_congr_cache(c.into_obj());
        }
        st
    }
}

/// What a promoted call under `diagnostics` adds to the counters (`modifyDiag`, `recordInstance`), each
/// in the order the call recorded it.
struct Diag {
    /// `recordSimpTheorem`'s: a failed discharger's included.
    used: Vec<Origin>,
    tried: Vec<Origin>,
    congr: Vec<Name>,
    /// What the run's reductions counted.
    counts: Vec<(slean_meta_arena::Counted, Name, u64)>,
    /// The instances the nested type class searches used.
    instances: Vec<Name>,
    /// The `recordSynthPendingFailure`s of their `synthPending`s (spec 023 FR105).
    synth_pending_failures: Vec<(Expr, synth_shadow::EngineTerm)>,
    /// The axioms, and definitions that aren't exposed, that `Meta` tried to unfold (`recordUnfoldAxiom`).
    unfold_axioms: Vec<Name>,
    /// The theorems the index would not have found (`index := false`).
    bad_keys: Vec<SimpTheorem>,
}

/// The engine's answer to the `Simp.main` call `simp e` of `sm`, from the state as it is; `None`:
/// Meta answers (the engine declined, or its result or effects cannot be written).
pub(crate) fn promote(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    reads: Reads,
) -> crate::meta::imports::MetaResult<Box<Promoted>> {
    promote_at(sm, e, Entry::Simp(reads))
}

/// [`promote`] for one of simp's steps a tactic's code takes at `e` ([`apply_op`]).
pub(crate) fn promote_op(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    op: Op,
) -> crate::meta::imports::MetaResult<Box<Promoted>> {
    promote_at(sm, e, Entry::Op(op))
}

/// The engine's run of the step `op` at `id`.
fn run_op(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    s: &mut slean_meta_arena::simp::Simp,
    id: ExprId,
    op: &Op,
) -> slean_meta_arena::R<Answer> {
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
        Op::Simproc(own) => engine::simproc_step(chk, s, id, *own).map(Answer::Step),
        Op::DSimproc(own) => engine::dsimproc_step(chk, s, id, *own).map(Answer::DStep),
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

/// The exception that a closure of the run threw.
pub(super) fn thrown() -> Option<lean_types::lean::exception::Exception> {
    foreign::thrown()
}

/// Forgets the exception a closure of the run threw.
pub(super) fn forget_thrown() {
    foreign::forget_thrown();
}

/// `k`, after which the exception a closure of the run threw is the one from before it.
pub(super) fn keeping_thrown<T>(k: impl FnOnce() -> T) -> T {
    foreign::keeping_thrown(k)
}

/// [`promote`] for a `Simp.dsimpMain` call.
pub(crate) fn promote_dsimp(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    reads: Reads,
) -> crate::meta::imports::MetaResult<Box<Promoted>> {
    promote_at(sm, e, Entry::Dsimp(reads))
}

fn promote_at(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    e: &Expr,
    entry: Entry,
) -> crate::meta::imports::MetaResult<Box<Promoted>> {
    // `sevalGround`'s equation theorems realized for an earlier top-level call are found again
    // (the environment may have moved on).
    if !foreign::in_closure() {
        foreign::forget_eqns();
        // spec 044 FR3: a top-level call starts from nothing an unwound call left untaken
        foreign::forget_thrown();
    }
    let before = Before::of(sm);
    match run(sm, e, before, &entry) {
        Ran::Answer(p) => Ok(p),
        Ran::Threw { why, record, stop } => {
            use crate::simp::runtime::SimpOps as _;
            flush_kept(sm.meta_m())?;
            if let Some(t) = record {
                let Thrown {
                    found,
                    used,
                    diag,
                    num_steps,
                    noted,
                } = *t;
                noted.tell(sm.meta_m())?;
                apply_records(sm, used, diag, num_steps)?;
                sm.modify_simp_state(|st| found.file(st));
            }
            if let Some(ex) = foreign::take_thrown() {
                return Err(ex);
            }
            // Lean's exception where the engine stopped, as a native `isDefEq` or `whnf` throws it.
            flush_native_effects(sm.meta_m(), stop)?;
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
    /// run had recorded until then.
    Threw {
        why: String,
        record: Option<Box<Thrown>>,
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
        found,
        used,
        diag,
        num_steps,
        reads,
        noted,
    } = *p;
    {
        let m = sm.meta_m();
        synth_shadow::record_search_deps(m.inner_mut(), reads)?;
        flush_kept(m)?;
        apply_write_back(m, None, write_back);
        noted.tell(m)?;
    }
    apply_records(sm, used, diag, num_steps)?;
    sm.modify_simp_state(|st| found.file(st));
    Ok(answer)
}

/// A run's records written into the call's `Simp.State` and Meta's counters: the theorems it
/// used, its diagnostics, its step count.
fn apply_records(
    sm: &mut crate::simp::runtime::SimpM<'_>,
    used: Vec<Origin>,
    diag: Option<Box<Diag>>,
    num_steps: Natural,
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
        crate::meta::basic_state::record_counts(m, d.counts);
        for n in d.instances {
            crate::meta::imports::record_instance(m, n)?;
        }
        for (ty, shown) in d.synth_pending_failures {
            shown.within(m, |m, shown| {
                crate::meta::basic_state::record_synth_pending_failure(m, ty, &shown)
            })?;
        }
        for n in d.unfold_axioms {
            crate::meta::basic_state::record_unfold_axiom(m, n);
        }
    }
    for o in used {
        crate::simp::types::record_used_theorem(sm, o)?;
    }
    sm.modify_simp_state(|st| {
        use lean_types::lean::meta::tactic::simp::types::StateApi as _;
        st.with_num_steps((&num_steps).into())
    });
    Ok(())
}

/// The native run of `simp e` from `before`, for `entry`.
fn run(sm: &mut crate::simp::runtime::SimpM<'_>, e: &Expr, before: Before, entry: &Entry) -> Ran {
    use crate::simp::runtime::SimpOps as _;
    use lean_types::lean::meta::basic::ConfigWithKeyApi as _;
    let methods = sm.methods().clone();
    let ctx: SimpContext = sm.simp_ctx().clone();
    let reentry = std::rc::Rc::new(foreign::Reentry::of(sm));
    // Methods `mkMethods` did not make (a tactic's own: `norm_num`'s, `ring_nf`'s, ...) are
    // Lean's to run, on the terms the engine hands over ([`foreign::methods_step`]).
    let (simprocs, default_discharge, custom_methods, seval) =
        match (crate::simp::rewrite::made_over(&methods), entry) {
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
        cfg.max_discharge_depth = ctx.max_discharge_depth();
        (
            ctx.discharge_depth(),
            ctx.parent_q().get().cloned(),
            ctx.in_d_simp(),
        )
    };
    let options = m.options();
    let on = |opt| crate::data::data::options::get(&options, opt);
    use crate::lean_globals::lean::meta::tactic::simp::{main, simp_theorems, simproc};
    let simprocs_on = on(simproc::SIMPROCS.get());
    let skip_assigned_instances =
        on(crate::lean_globals::lean::meta::tactic::util::SKIP_ASSIGNED_INSTANCES.get());
    let use_backward_defeq = on(crate::lean_globals::lean::def_eq_attrib::USE_BACKWARD.get());
    let use_def_eq_attr = on(simp_theorems::USE_DEF_EQ_ATTR.get());
    let check_def_eq_attr = use_def_eq_attr && on(simp_theorems::CHECK_DEF_EQ_ATTR.get());
    let dsimp_proofs = on(main::PROOFS.get());
    let check_have = on(main::CHECK_HAVE.get());
    let kenv = m.with_env_ref(super::kernel_env);
    let lctx = m.lctx().clone();
    let mut persist = super::take_persist(&lctx);
    let Persist {
        arena,
        dec: pdec,
        session,
        shared,
        kept: known,
        synth_memo,
        meta_locals,
        spare_mctx,
        ..
    } = &mut *persist;
    let shared = &*shared;
    let mut mctx_new = new_meta_ctx(m, pdec, spare_mctx, shared);
    let diag_on = mctx_new.diag_on;
    mctx_new.traced = super::traced::asked(m);
    let base_cfg = mctx_new.acfg;
    let meta_cfg = arena_config(&ctx.meta_config().config(), base_cfg);
    let index_cfg = arena_config(&ctx.index_config().config(), base_cfg);
    mctx_new.meta_tiers = Some(before.tiers);
    // A metavariable the engine assigns by `synthPending` is resolved natively in its context.
    mctx_new.synth_seed = Some(Box::new(synth_shadow::SynthSeed {
        opts: synth_shadow::synth_options(&m.inner().options()),
        lean: Some(before.lean),
        lazy_lean: None,
    }));
    // `SimpTheoremsArray.addTheorem` adds a hypothesis to the first set, a new one where there is
    // none.
    let mut trees: Vec<SimpTheorems> = ctx.simp_theorems().iter().cloned().collect();
    let own_trees = trees.len();
    if trees.is_empty() {
        trees.push(crate::simp::simp_theorems::empty_simp_theorems());
    }
    mctx_new.simp = Some(Box::new(SimpSeed {
        trees,
        own_trees,
        extra_tree: None,
        hyps: Vec::new(),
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
        used: Vec::new(),
        diag: diag_on.then(SeedDiag::default),
        replay: Default::default(),
        skip_assigned_instances,
        use_backward_defeq,
        use_def_eq_attr,
        check_def_eq_attr,
        dsimp_proofs,
        check_have,
        reentry: Some(reentry.clone()),
        procs: Procs::default(),
        asked: Default::default(),
        state_is_seen: false,
        dsimp_caches: Vec::new(),
        used_told: 0,
        preserved: Vec::new(),
        mctx_scopes: Vec::new(),
    }));
    let fallback = mctx_new.constants();
    let mut left = None;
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
                shared.forget();
                *known = Default::default();
                *synth_memo = None;
            }
            chk.ctx.synth_memo = synth_memo.take();
            // The previous question's session continues ([`continue_session`]).
            chk.ctx.tables = Some(&shared.tables);
            let last = super::same_side(chk, shared, session.take());
            continue_session(chk, last);
            let out = (|| {
                chk.ctx.dec.begin(lctx.clone(), Some(before.mctx.clone()));
                let id = chk.ctx.dec.expr(&mut chk.st, e.as_obj());
                let parent = parent.as_ref();
                let parent = parent.map(|p| chk.ctx.dec.expr(&mut chk.st, p.as_obj()));
                // (A hypothesis is read once it's asked for: `grind` calls with thousands of them.)
                let st = &mut chk.st;
                chk.ctx.dec.on_demand(|dec| dec.collect(st, &[id]));
                chk.ctx.hints = Some(crate::meta::unification_hint::recorded_hints_tree(
                    &chk.ctx.env,
                ));
                let base_lctx = chk.ctx.question_lctx(&mut chk.st);
                let (mdecls, ids) = chk.ctx.take_mvar_decls(&mut chk.st);
                let ldecls = std::mem::take(&mut chk.ctx.dec.lmvars);
                let (depth, level_assign_depth) = {
                    use lean_types::lean::metavar_context::MetavarContextApi as _;
                    let mctx = &before.mctx;
                    (mctx.depth().into(), mctx.level_assign_depth().into())
                };
                chk.ctx.dec.sync_fvar_decls_len();
                *chk.ctx.arena = slean_meta_arena::MCtx::new(
                    depth,
                    level_assign_depth,
                    mdecls,
                    ldecls,
                    std::mem::take(&mut chk.ctx.dec.eassigned),
                    std::mem::take(&mut chk.ctx.dec.lassigned),
                );
                chk.ctx.note_unread_assignments();
                // The delayed assignments the collection read (a local hypothesis's type naming
                // one, say): without them such a metavariable is one nothing assigned, which a
                // rewrite at a deeper depth cannot unify (`expandDelayedAssigned?`).
                for (m, da) in std::mem::take(&mut chk.ctx.dec.delayed_assigns) {
                    chk.ctx.arena.add_delayed(m, da);
                }
                chk.ctx.mvar_ids = ids;
                chk.ctx.arena.counters = super::counters(&before.mctx);
                chk.ctx.arena.base_lctx = base_lctx;
                {
                    use lean_types::init::meta_types::NameGeneratorApi as _;
                    let prefix = chk.ctx.name_id(&mut chk.st, before.ngen.name_prefix());
                    chk.ctx.arena.ngen = slean_meta_arena::NameGen {
                        prefix,
                        idx: before.ngen.idx().into(),
                    };
                }
                let mut s =
                    slean_meta_arena::simp::Simp::new(cfg, meta_cfg, index_cfg, before.num_steps);
                s.enter(discharge_depth, parent, in_dsimp);
                s.default_discharge = default_discharge;
                s.well_behaved_discharge = well_behaved;
                s.custom_methods = custom_methods;
                s.diag = diag_on;
                s.seval = seval;
                if diag_on {
                    chk.counts = Some(Default::default());
                }
                let res = match entry {
                    Entry::Simp(_) => {
                        slean_meta_arena::simp::simp(chk, &mut s, id).map(Answer::Result)
                    }
                    Entry::Dsimp(_) => {
                        slean_meta_arena::simp::dsimp_main(chk, &mut s, id).map(Answer::Result)
                    }
                    Entry::Op(op) => run_op(chk, &mut s, id, op),
                };
                let mut threw = None;
                if let Err(ex) = foreign::flush_trace(chk) {
                    threw = Some(ex);
                }
                // A custom `canUnfold` predicate (`withCanUnfoldPred`), which the engine's
                // reductions ask as Meta's do, threw: its exception passes on, as in Lean.
                let asked = chk.ctx.custom_can_unfold.as_ref();
                if let Some(ex) = asked.and_then(|cu| cu.error.borrow_mut().take()) {
                    threw = Some(ex);
                }
                if let Some(ex) = threw {
                    foreign::keep_thrown(ex);
                    return Ran::Threw {
                        why: "a custom canUnfold's exception, or one of a trace's message"
                            .to_string(),
                        record: thrown_record(chk, &mut s, entry.is_kept()),
                        stop: None,
                    };
                }
                match res {
                    // The engine unwound for an exception (its own or a closure's, kept for the
                    // caller to throw: [`foreign::take_thrown`]), stopped, or declined.
                    // not a Lean exception: the engine's own error (`slean_kernel::R`)
                    Err(err) => {
                        let threw = slean_meta_arena::thrown(&err).is_some();
                        let exception = super::exception_of(chk, &err);
                        let stop = native_stop(chk, exception);
                        if threw || stop.is_some() {
                            Ran::Threw {
                                why: err.to_string(),
                                record: thrown_record(chk, &mut s, entry.is_kept()),
                                stop,
                            }
                        } else {
                            Ran::Declined(err.to_string())
                        }
                    }
                    Ok(res) => match promoted(chk, &mut s, e, res, entry.is_kept()) {
                        Ok(p) => Ran::Answer(p),
                        Err(why) => Ran::Declined(why.to_string()),
                    },
                }
            })();
            // The answer, or the exception, stands for Lean's: the entries its inferences and nested
            // resolutions left in Meta's caches go there, as Meta's own would.
            if !matches!(out, Ran::Declined(_)) {
                if let Some(t) = meta_tiers::MetaTiers::leave(chk) {
                    t.keep();
                }
                if let Some(l) = chk.ctx.synth_seed.as_mut().and_then(|s| s.lean.take()) {
                    l.keep();
                }
            }
            *session = Some((chk.take_session(), super::session_env(&mut chk.ctx)));
            *synth_memo = chk.ctx.synth_memo.take();
            left = arena_left(chk);
            out
        },
    );
    drop((_locals_guard, fallback));
    super::put_persist(persist, left);
    if slean_base::debug("simp-native-stats") {
        let step = match entry {
            Entry::Op(Op::Default { .. }) => " (a default method's step)",
            Entry::Op(Op::DDefault { .. }) => " (a default method's dsimp step)",
            Entry::Op(Op::Discharge { .. }) => " (a step: the default discharger)",
            Entry::Op(Op::TryTheorem(_)) => " (a step: tryTheorem?)",
            Entry::Op(Op::SimpMatchCore(_)) => " (a step: simpMatchCore)",
            Entry::Op(Op::SimpMatchDiscrs { .. }) => " (a step: simpMatchDiscrs?)",
            Entry::Op(Op::DischargeRfl) => " (a step: dischargeRfl)",
            Entry::Op(Op::Simproc(_) | Op::DSimproc(_)) => " (a step: a built-in simproc)",
            Entry::Op(Op::Rewrite { .. }) => " (a step: rewrite?)",
            Entry::Simp(_) | Entry::Dsimp(_) => "",
        };
        count(match &out {
            Ran::Answer(_) => format!("promoted{step}"),
            Ran::Threw { why, .. } => format!("declined{step}: thrown: {why}"),
            Ran::Declined(why) => format!("declined{step}: {why}"),
        });
    }
    out
}

/// What the run had recorded when it threw ([`Thrown`]); with what it found for the caches if that's `kept`.
fn thrown_record(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    s: &mut slean_meta_arena::simp::Simp,
    kept: bool,
) -> Option<Box<Thrown>> {
    let (used, diag) = records(chk, s).ok()?;
    // (After an exception nothing writes the metavariables that the run made.)
    let mut found = found_by(chk, s, kept);
    found.retain(|terms| !terms.iter().any(|&e| foreign::names_made(chk, e)));
    Some(Box::new(Thrown {
        found: Found::of(chk, &found),
        used,
        diag,
        num_steps: s.num_steps.clone(),
        noted: Noted::of(chk),
    }))
}

/// The stop the engine recorded before its decline (`DefEqStop`: the maximum recursion depth, the
/// heartbeats, an interrupt; an exception of `Meta`'s), as the effects
/// [`flush_native_effects`] throws as Lean's exception: Meta's run of the call would have thrown it
/// where the engine stopped.
fn native_stop(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    exception: Option<super::MetaException>,
) -> Option<Box<NativeEffects>> {
    let (defeq_stop, search_error, assigned_until_then) = super::take_stop(chk);
    if defeq_stop.is_none() && search_error.is_none() && exception.is_none() {
        return None;
    }
    Some(Box::new(NativeEffects {
        trace: super::traced::Traced::default(),
        diag_counts: Vec::new(),
        diag_instances: Vec::new(),
        synth_pending_failures: std::mem::take(&mut *chk.ctx.diag_synth_pending.borrow_mut()),
        unfold_axioms: Vec::new(),
        zeta_delta_fvars: Vec::new(),
        defeq_stop,
        search_error,
        assigned_until_then,
        exponent_warning: None,
        custom_unfold_err: None,
        exception,
    }))
}

/// What the run found for the caches of Lean's `Simp.State`; nothing if that isn't `kept` and nobody else can have it.
fn found_by(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    s: &mut slean_meta_arena::simp::Simp,
    kept: bool,
) -> slean_meta_arena::simp::Found {
    match kept || seed(chk).state_is_seen {
        true => s.take_found(chk),
        false => slean_meta_arena::simp::Found::default(),
    }
}

/// A native answer's terms and effects as Lean's ([`Promoted`]): its result, the cache entries the
/// call added and the terms its `dsimp`s left (those with a variable of one of the call's binders
/// left out) if these are `kept`, the theorems used. `Err`: Meta answers (a metavariable the engine made under a
/// binder, a term the encoding cannot express).
fn promoted(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    s: &mut slean_meta_arena::simp::Simp,
    asked: &Expr,
    answer: Answer,
    kept: bool,
) -> Result<Box<Promoted>, &'static str> {
    use lean_types::lean::meta::tactic::simp::types::{Step as LStep, StepApi as _};
    use slean_meta_arena::simp::Step;
    // What is written besides the metavariables: the answer, and what the run found.
    let named = std::mem::take(&mut seed(chk).asked).named;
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
    // (An entry under a binder that the engine opened asks for no metavariable to be written: one that names such is left out.)
    let mut found = found_by(chk, s, kept);
    found.retain(|terms| {
        let under_binders = terms.iter().any(|&e| chk.st.expr(e).has_own_fvar());
        !under_binders || !terms.iter().any(|&e| foreign::names_made(chk, e))
    });
    reach.extend(found.terms().filter(|&e| chk.st.expr(e).has_mvar()));
    // What Lean's `Simp.State` got while the run went on names metavariables, too.
    reach.extend(named.into_iter().filter(|&m| {
        let of_the_question = |d: &slean_meta_arena::MVarDecl| {
            d.lctx.iter().all(|k| k & slean_meta_arena::LOCAL_FVAR == 0)
        };
        foreign::is_made(chk, m) && chk.ctx.arena.decl(m).is_none_or(of_the_question)
    }));
    // The values as the run left them. Where one names a metavariable at a binder's local
    // context, which the write-back can't declare to Lean, the assigned ones are instantiated
    // first: such a metavariable is assigned through them, and its value names them no more.
    // (Lean declares it at that context; nothing else here asks for that.)
    let write_back_ = write_back(chk, Some(&reach));
    let write_back = match write_back_ {
        Err("a metavariable at another local context") => {
            let assigned: Vec<ExprId> = chk.ctx.arena.engine_assigned().to_vec();
            for m in assigned {
                let _ = slean_meta_arena::inst(chk, m);
            }
            write_back(chk, Some(&reach))?
        }
        r => r?,
    };
    let enc = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
               x: ExprId,
               what: &'static str|
     -> Result<Expr, &'static str> { encode(chk, x).ok_or(what) };
    let whole = matches!(answer, Answer::Result(_));
    let result_of = |chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
                     r: slean_meta_arena::simp::Res|
     -> Result<SimpResult, &'static str> {
        // (A step's is what a theorem made of the term, for whoever simplifies what it's in.)
        let expr = match whole {
            true => encode_made_of(chk, asked, s.cfg.memoize, r.expr),
            false => encode(chk, r.expr),
        };
        let expr = expr.ok_or("promotion: the result")?;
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
    let (used, diag) = records(chk, s)?;
    Ok(Box::new(Promoted {
        answer,
        write_back,
        found: Found::of(chk, &found),
        used,
        diag,
        num_steps: s.num_steps.clone(),
        reads: {
            use slean_meta_arena::ArenaCtx as _;
            chk.ctx.recorded_reads()
        },
        noted: Noted::of(chk),
    }))
}

/// The theorems that the run has used and that Lean's `Simp.State` doesn't have.
fn used_since(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    s: &slean_meta_arena::simp::Simp,
) -> Result<Vec<Origin>, &'static str> {
    let sd = seed(chk);
    let refs = sd.used[sd.used_told..].to_vec();
    sd.used_told = sd.used.len();
    origins_of(chk, s, &refs)
}

/// The run's records as Lean's, as far as Lean's state doesn't have them: the theorems it used and its diagnostics.
#[allow(clippy::type_complexity)]
fn records(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    s: &slean_meta_arena::simp::Simp,
) -> Result<(Vec<Origin>, Option<Box<Diag>>), &'static str> {
    let used = used_since(chk, s)?;
    let diag = match seed(chk).diag.as_mut().map(std::mem::take) {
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
                counts: {
                    let counts = chk.counts.as_mut().map(std::mem::take);
                    counts_of(chk, counts)
                },
                instances: std::mem::take(&mut *chk.ctx.diag_instances.borrow_mut())
                    .into_iter()
                    .map(|n| chk.ctx.name_obj(&chk.st, n))
                    .collect(),
                synth_pending_failures: std::mem::take(
                    &mut *chk.ctx.diag_synth_pending.borrow_mut(),
                ),
                unfold_axioms: std::mem::take(&mut *chk.ctx.unfold_axioms.borrow_mut())
                    .into_iter()
                    .map(|n| chk.ctx.name_obj(&chk.st, n))
                    .collect(),
            }))
        }
    };
    Ok((used, diag))
}

/// The origin that the engine has a number for.
pub(super) fn origin_at(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    o: OriginRef,
) -> Origin {
    seed(chk).origins[o.0 as usize].clone()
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
            let n = Name::num(prefix.clone(), idx.into());
            out.push(Origin::fvar(lean_types::lean::expr::FVarId::mk(n)));
        } else {
            out.push(seed(chk).origins[o.0 as usize].clone());
        }
    }
    Ok(out)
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
