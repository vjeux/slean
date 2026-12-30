//! spec 027 FR75: `grind` goes on from where the last one with the same hypotheses stood. After `constructor <;> grind` each goal has
//! the hypotheses of the one before, and `processHypotheses` is most of what such a `grind` does.
//!
//! **One start is kept, while a loop over goals has more to come** (`all_goals`, `any_goals`, and `<;>`, which is the first of these;
//! [`Goals`]): the next goal comes back to the same `grind`. It goes when the loop ends. A `grind` by itself keeps nothing.
//!
//! A later call takes over what the step left there if all that it reads is the same:
//! - its [`Start`]: the hypotheses, and all that the contexts and states of its monads hold. `Meta`'s and `Core`'s caches are empty both
//!   times, as they are where a declaration was just added;
//! - what the step asked of the environment ([`crate::env::asked`]) has the same answers.
//!
//! What it leaves is put in place: the goal's state, `SymM`'s and `GrindM`'s, the caches, the mark of `markRecordingStart`, the counts of
//! names, macro scopes and heartbeats.
//!
//! **None of the names that it made is in what's put in place**, so it doesn't matter which they were. Only the caches have some, in the
//! keys of entries that nobody can ask for any more: these are left out ([`Kept::without_names`]). Where one is anywhere else, the
//! start isn't taken over. And none of them has the number of a name that was there before, in this step or in the later one: `grind`'s
//! patterns in an import have some, of level variables from when they were made (`_uniq.7101` in that of `List.length_erase`).
//!
//! **A step isn't kept** where it did anything else, or read what no list has: whoever does that says so ([`slean_base::step`]), a
//! user's code, an order of its own names' hashes and a walk over the constants among them.
//!
//! **Why that's right:** `proofs/KeptStart.lean`.

use super::handles::Res;
use crate::core::rt::views::ExprExt as _;
use crate::env::environment as at;
use crate::env::{asked, asked::Asked, pack_read::numbers_in_files as in_files};
use crate::meta::arena::OffTheCount;
use crate::meta::basic::MetaOps as _;
use lean_obj::graph::Walk;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::meta_types::NameGeneratorApi as _;
use lean_types::init::prelude::Name;
use lean_types::lean::core_m::{
    Cache as CoreCache, CacheView as CoreCacheView, ColdApi as _, ColdView, Context as CoreContext,
    ContextApi as _, ContextView as CoreContextView, State as CoreState, StateApi as _,
    StateView as CoreStateView,
};
use lean_types::lean::data::options::OptionsApi as _;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::s_map::{SMap, SMapView};
use lean_types::lean::environment::{
    KernelEnvironmentView, LeanEnvironment, LeanEnvironmentApi as _, LeanEnvironmentView,
    VisibilityMapApi as _,
};
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::level::{Level, LevelMVarId};
use lean_types::lean::local_context::{LocalContextApi as _, LocalDecl};
use lean_types::lean::meta::basic::{
    Cache as MetaCache, CacheApi as _, CacheView as MetaCacheView, ContextApi as _,
    State as MetaState, StateApi as _, StateView as MetaStateView,
};
use lean_types::lean::meta::sym::alpha_share_common::{
    AlphaShareCommonState, AlphaShareCommonStateApi as _,
};
use lean_types::lean::meta::sym::sym_m::{
    CanonState, CanonStateApi as _, CanonStateView, SymState, SymStateApi as _,
};
use lean_types::lean::meta::tactic::grind::types::{
    Goal, GoalApi as _, GoalStateApi as _, GrindState, GrindStateApi as _,
};
use lean_types::lean::meta::tactic::simp::types::StateApi as _;
use lean_types::lean::metavar_context::{MetavarContext, MetavarContextApi as _};
use lean_types::monad::{GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_base::session_cache::Fresh as _;
use slean_base::step;
use slean_kernel_lean::environment::Imports;
use slean_rt::containers::PersistentHashMapExt as _;
use slean_rt::containers::key::Key;
use slean_rt::containers::phash_map::raw;
use slean_rt::containers::walked::{self, Looked, Unsure};
use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::ops::Range;

pub(crate) use lean_types::lean::meta::sym::sym_m::Context as SymContext;

slean_base::session_cache! {
    /// What the loop that runs on this thread has. (A session's end and a freed region empty it, too.)
    static LAST: RefCell<Last> = const { RefCell::new(Last::None) };
}

thread_local! {
    /// How many goals the loops on this thread have to come.
    static TO_COME: Cell<usize> = const { Cell::new(0) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { to_come: cell(TO_COME) }
}

/// What a loop has of the starts so far.
#[derive(Default)]
enum Last {
    #[default]
    None,
    /// The last one.
    Kept(Kept),
    /// One had a name of its own where that can't be left out, or nobody could look everywhere for one ([`Kept::without_names`]). The next ones
    /// are much like it, so none is kept any more.
    NoMore,
}

/// A tactic's loop over goals. The start that's kept in it is the loop's, and goes with it, also where that's left for good; one in
/// another's middle is part of that.
pub(crate) struct Goals {
    /// How many goals the loops around it have to come.
    outer: usize,
    _is_left: Option<slean_base::scoped::IfLeft>,
}

impl Goals {
    pub(crate) fn begin() -> Goals {
        let outer = TO_COME.get();
        Goals {
            outer,
            _is_left: (outer == 0).then(|| slean_base::scoped::if_left(forget)),
        }
    }

    /// `f`, the tactic at one of the goals; `more`: how many there are after it.
    pub(crate) fn at<R>(&self, more: usize, f: impl FnOnce() -> R) -> R {
        let _more = slean_base::scoped::set(&TO_COME, self.outer + more);
        f()
    }
}

impl Drop for Goals {
    fn drop(&mut self) {
        if self.outer == 0 {
            forget();
        }
    }
}

fn forget() {
    let _ = LAST.try_with_fresh(|l| drop(l.take()));
}

impl Last {
    /// This one, for a step in an environment with the imports at `imports`. A start of others goes here: another thread may be freeing those,
    /// and waits for this (spec 003 FR17). These are in use.
    fn of(self, imports: ImportsAt) -> Last {
        match self {
            Last::Kept(kept) if kept.start.imports != imports => Last::None,
            last => last,
        }
    }
}

/// Where the imports lie that an environment has, all of them and what everybody is shown: their constants, and which module has each. No others
/// lie there while something has these.
type ImportsAt = [[usize; 2]; 2];

fn imports_at(env: &LeanEnvironment) -> ImportsAt {
    [env.base().private(), env.base().public()].map(|kernels| {
        let constants = Imports::from_obj(kernels.as_obj().clone()).imports_at();
        [constants, kernels.const2_mod_idx().as_obj().addr()]
    })
}

/// What a step begins with. The goal's metavariable isn't among it: the step looks at its local context alone, and hypotheses have no
/// metavariables. Neither are the macro scope and the info trees: whoever reads them says so.
struct Start {
    /// What's compared by content, each with what the log calls it.
    parts: Vec<Part>,
    /// The same of the environment: names of constants and modules, none of a variable.
    of_env: Vec<Part>,
    env: LeanEnvironment,
    imports: ImportsAt,
    /// The next name's number.
    first: Option<u64>,
}

/// A start, and what the step left.
struct Kept {
    start: Start,
    asked: Asked,
    /// What its names begin with, and the first one's number.
    prefix: Name,
    first: u64,
    names: u64,
    beats: u64,
    /// Whether an instance was looked for, so that the environment is marked; `None` where it was marked before and nobody can say.
    marks: Option<bool>,
    goal: Goal,
    shared: SymContext,
    sym: SymState,
    grind: GrindState,
    cache: MetaCache,
    core_cache: CoreCache,
    /// The numbers of the names in what the step began with and in what the environment answered, once it's [`Kept::without_names`].
    before: Option<BTreeSet<u64>>,
}

fn meta<'b, 'a>(m: &'b mut GrindM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

/// The maps of `Meta`'s caches.
fn maps_of_meta(cache: &MetaCache) -> [&Obj; 6] {
    let MetaCacheView {
        infer_type,
        fun_info,
        synth_instance,
        whnf,
        def_eq_trans,
        def_eq_perm,
        _p: _,
    } = cache.view();
    [
        infer_type.as_obj(),
        fun_info.as_obj(),
        synth_instance.as_obj(),
        whnf.as_obj(),
        def_eq_trans.as_obj(),
        def_eq_perm.as_obj(),
    ]
}

/// The maps of `Core`'s caches.
fn maps_of_core(cache: &CoreCache) -> [&Obj; 2] {
    let CoreCacheView {
        inst_level_type,
        inst_level_value,
        _p: _,
    } = cache.view();
    [inst_level_type.as_obj(), inst_level_value.as_obj()]
}

type Part = (&'static str, Obj);

/// Adds fields to the parts, under one name: each as it is, a number or a flag (after `;`) as its object.
macro_rules! add {
    ($parts:ident, $what:literal, $($field:ident),* $(; $($flag:ident),*)?) => {
        $($parts.push(($what, $field.as_obj().clone()));)*
        $($($parts.push(($what, Obj::boxed($flag as usize)));)*)?
    };
}

/// What of `env` can be read without a question of [`Asked`]'s. (Every field is named here: one that a version of Lean has more is seen
/// to.)
fn of_the_environment(env: &LeanEnvironment, parts: &mut Vec<Part>) {
    let LeanEnvironmentView {
        base,
        server_base_exts,
        async_ctx_q,
        import_realization_ctx_q,
        decl_change_log,
        // (that nothing is exported and no read recorded is seen to by [`Start::of`])
        is_exporting: _,
        is_recording_deps: _,
        // the constants, what's realized, and the instances found before: by a question
        async_consts_map: _,
        checked: _,
        local_realization_ctx_map: _,
        all_realizations: _,
        synth_cache_raw_q: _,
        // the counts of constants: they go into the instances that a step finds, and the mark of the search ([`Kept::take_over`])
        recording_const_gen: _,
        const_added_gens: _,
        const_gen: _,
        _p: _,
    } = env.view();
    add!(
        parts,
        "the environment",
        server_base_exts,
        async_ctx_q,
        import_realization_ctx_q,
        decl_change_log
    );
    for kernels in [base.private(), base.public()] {
        let KernelEnvironmentView {
            // the imports' by [`imports_at`], the file's own by a question
            constants_unrecorded: _,
            const2_mod_idx: _,
            quot_init,
            diagnostics,
            // the states: by a question
            extensions: _,
            ir_base_exts,
            ext_gens,
            tracked_gen,
            header,
            _p: _,
        } = kernels.view();
        add!(
            parts,
            "the kernel's environment",
            diagnostics,
            ir_base_exts,
            ext_gens,
            tracked_gen,
            header;
            quot_init
        );
    }
}

/// What of `Core`'s context and state a step can read.
fn of_core(ctx: &CoreContext, state: &CoreState, parts: &mut Vec<Part>) {
    let CoreContextView {
        to_cold,
        curr_rec_depth,
        r#ref,
        option_flags,
        suppress_elab_errors,
        is_recording_deps,
        _p: _,
    } = ctx.view();
    let ColdView {
        file_name,
        file_map,
        options,
        max_rec_depth,
        curr_namespace,
        open_decls,
        max_heartbeats,
        quot_context,
        inherited_trace_options,
        // where the heartbeats began, and the macro scope: whoever reads them says so; and whether the work is still wanted
        init_heartbeats: _,
        curr_macro_scope: _,
        cancel_tk_q: _,
        _p: _,
    } = to_cold.view();
    add!(
        parts,
        "Core's context",
        options,
        max_rec_depth,
        curr_rec_depth,
        max_heartbeats,
        curr_namespace,
        open_decls,
        quot_context,
        inherited_trace_options,
        file_name,
        file_map,
        r#ref;
        option_flags,
        suppress_elab_errors,
        is_recording_deps
    );
    let CoreStateView {
        ngen,
        trace_state,
        recorded_deps,
        info_state,
        // by a question
        env: _,
        // (whoever takes a declaration's name or a macro scope moves its count on; [`left_beside`])
        next_macro_scope: _,
        aux_decl_n_gen: _,
        // (empty)
        cache: _,
        // what is only added to
        messages: _,
        snapshot_tasks: _,
        _p: _,
    } = state.view();
    let (names, trees) = (ngen.name_prefix(), info_state.enabled());
    add!(parts, "Core's state", names, trace_state, recorded_deps; trees);
}

impl Start {
    /// The start of `goal` in `m`, or why nothing is kept.
    fn of(m: &mut GrindM<'_>, goal: &Goal) -> Res<Result<Start, &'static str>> {
        if slean_record::active() || slean_base::natives::foreign_code() || step::now() != 0 {
            return Ok(Err("the reads are recorded, or a library's code may read"));
        }
        // The hypotheses are read in the goal's context, as the step reads them.
        let ctx = meta(m).with_mvar_context(goal.mvar_id(), |mm| Ok(mm.ctx().clone()))?;
        let mm = meta(m);
        let core = mm.inner().ctx();
        let opts = core.to_cold().options();
        let env = mm.env();
        // (`diagnostics` and the profiler tell of each step; an option of `trace` prints it)
        let told = opts.has_trace()
            || crate::data::util::profile::is_on(opts)
            || crate::core::rt::imports::kernel_is_diagnostics_enabled(&env);
        if told || core.is_recording_deps() || env.is_exporting() || env.is_recording_deps() {
            return Ok(Err(
                "an option tells of each step, or the environment exports",
            ));
        }
        let (meta_state, core_state) = (mm.get_state(), mm.inner().get_state());
        let caches = (meta_state.cache(), core_state.cache());
        let mut maps = maps_of_meta(caches.0)
            .into_iter()
            .chain(maps_of_core(caches.1));
        if !maps.all(raw::node_is_empty) {
            return Ok(Err("Meta's caches aren't empty"));
        }
        let mut hypotheses = Vec::new();
        let each = &mut |d: &LOption<LocalDecl>| hypotheses.extend(d.get().cloned());
        crate::data::data::persistent_array::for_each_ref(ctx.lctx().decls(), &Nat::small(0), each);
        let has_mvar = |d: &LocalDecl| {
            use crate::data::vocab::local_context as l;
            l::ty(d).has_mvar() || l::value_q(d, true).get().is_some_and(|v| v.has_mvar())
        };
        if hypotheses.iter().any(has_mvar) {
            return Ok(Err("a hypothesis has a metavariable"));
        }
        // (`Meta`'s and `Core`'s come first: where these are others, that's soon seen)
        let mut parts = vec![("Meta's context", ctx.into_obj())];
        let MetaStateView {
            mctx,
            zeta_delta_f_var_ids,
            postponed,
            diag,
            // (empty)
            cache: _,
            _p: _,
        } = meta_state.view();
        // Of the metavariables the step has none but those that it makes.
        let (depth, level_depth) = (mctx.depth(), mctx.level_assign_depth());
        let of_meta = &mut parts;
        add!(
            of_meta,
            "Meta's state",
            depth,
            level_depth,
            zeta_delta_f_var_ids,
            postponed,
            diag
        );
        of_core(core, &core_state, &mut parts);
        let mut of_env = Vec::new();
        of_the_environment(&env, &mut of_env);
        let registered = super::types_solvers::registered();
        parts.extend(registered.map(|r| ("what's registered", r.get())));
        // What `GrindM` and `SymM` were run with. The goal's state is made of that and of the hypotheses, but for the solvers' states.
        let (grind, sym) = (m.inner(), m.inner().inner());
        parts.extend([
            ("GrindM's context", grind.ctx().as_obj().clone()),
            ("GrindM's state", grind.get_state().into_obj()),
            ("SymM's context", sym.ctx().as_obj().clone()),
        ]);
        let solvers = goal.to_goal_state().sstates();
        parts.push(("the solvers' states", solvers.as_obj().clone()));
        // (`SymM`'s terms aside, whose map goes by the addresses of a term's parts, which are others each time)
        let state = sym.get_state();
        let terms = in_order(state.share());
        let others = state.with_share(crate::sym::sym_store::dummy_share_state());
        parts.push(("SymM's state", others.into_obj()));
        parts.push(("SymM's terms", terms.into_obj()));
        let first = next_name(meta(m));
        Ok(Ok(Start {
            parts,
            of_env,
            imports: imports_at(&env),
            env,
            first,
        }))
    }

    /// The first part of `other` that isn't the same, or none; `most`: how many objects are compared, past which they count as different.
    fn differs(&self, other: &Start, most: usize) -> Option<&'static str> {
        let mut walk = Walk::new(most).closures().thunks();
        let all = |s: &Start| [s.parts.len(), s.of_env.len()];
        let pairs = self.parts.iter().zip(&other.parts);
        let mut pairs = pairs.chain(self.of_env.iter().zip(&other.of_env));
        let differ = pairs.find(|((_, a), (_, b))| !a.ptr_eq(b) && !walk.same(a, b));
        let as_many = all(self) == all(other);
        differ
            .map(|((what, _), _)| *what)
            .or((!as_many).then_some("how many parts there are"))
    }
}

/// The terms that `share` has, by their hashes.
fn in_order(share: &AlphaShareCommonState) -> LArray<Expr> {
    let mut terms = Vec::new();
    raw::foldl(share.set(), (), |(), e, _| {
        terms.push(Expr::cast_ref(e).clone())
    });
    // order: two of one hash can come either way. The lists then count as different, and the step is made
    terms.sort_by_key(|e| e.hash());
    LArray::from_vec(terms)
}

/// The number of the next name.
fn next_name(m: &MetaM<'_>) -> Option<u64> {
    m.inner().with_state(|s| s.ngen().idx().to_u64())
}

/// Whether none of the names that begin with `prefix` and have the numbers `own` is a metavariable's already. (They are, where a program has
/// set the generator back: one that has a value then has it at once.)
fn are_new(mctx: &MetavarContext, prefix: &Name, mut own: Range<u64>) -> bool {
    own.all(|i| {
        let name = Name::num(prefix.clone(), Nat::from_u64(i));
        let (e, l) = (MVarId::mk(name.clone()), LevelMVarId::mk(name));
        !mctx.decls().contains(&e)
            && !mctx.e_assignment().contains(&e)
            && !mctx.d_assignment().contains(&e)
            && !mctx.l_decls().contains(&l)
            && !mctx.l_assignment().contains(&l)
    })
}

/// Why a start isn't taken over.
enum Not {
    /// The step may do something else.
    Same(String),
    /// The step would do the same, but what this one left can't be put in its place.
    Free(&'static str),
}

impl Kept {
    /// This one in place of the step at `start`, in `m`, or why the step may do something else.
    fn stands_for(self, start: &Start, m: &MetaM<'_>) -> Result<Kept, Not> {
        let not = |why: &str| Err(Not::Same(why.into()));
        if let Some(why) = self.differs(start, m) {
            return not(&why);
        }
        let kept = match self.before.is_some() {
            true => self,
            false => {
                let (prefix, own) = (self.prefix.clone(), self.numbers_from(self.first));
                let mut looked = Looked::new(&prefix, own, self.worth(1 + TO_COME.get()));
                let left = self.without_names(&mut looked);
                // (Whoever isn't sure of a key leaves out an entry that somebody can ask for.)
                let left = match looked.unsure() {
                    None => left.ok_or("a name of its own is somewhere else, too"),
                    Some(Unsure::TooMany) => Err("more to look through than it's worth"),
                    Some(Unsure::Closed) => Err("an object that can't be looked into"),
                };
                left.map_err(Not::Free)?
            }
        };
        // The step's names have to be new ones, as this one's were, and nothing else tells them from another time's.
        let its = start.first.map(|first| kept.numbers_from(first));
        let are_new = its.zip(kept.before.as_ref()).is_some_and(|(its, before)| {
            before.range(its.clone()).next().is_none()
                && m.with_mctx_ref(|mctx| are_new(mctx, &kept.prefix, its))
        });
        match are_new {
            true => Ok(kept),
            false => not("a name that's there already"),
        }
    }

    /// The numbers of as many names as the step made, from `first` on.
    fn numbers_from(&self, first: u64) -> Range<u64> {
        first..first.saturating_add(self.names)
    }

    /// How many objects are looked at for what saves the step at so many goals: two for each three heartbeats that it takes at all of them. (An
    /// object takes some 330 instructions, and a step that's taken over saves some 350 for each of its heartbeats.) Past that the step is
    /// made, which is right as well. Two starts are compared at each goal; the names are looked for once, for this goal and those to come, in
    /// the states of an import, too: 140,000 objects without Mathlib.
    fn worth(&self, goals: usize) -> usize {
        match slean_base::debug("grind-starts") {
            true => usize::MAX,
            false => {
                usize::try_from(self.beats)
                    .unwrap_or(usize::MAX)
                    .saturating_mul(goals)
                    / 3
                    * 2
            }
        }
    }

    /// Why the step at `start`, in `m`, may do something else than this one did; `None` where it doesn't.
    fn differs(&self, start: &Start, m: &MetaM<'_>) -> Option<String> {
        // Near the limit the step is made, which says where it was passed.
        let within = !past_the_limit(m.inner().ctx().to_cold(), self.beats);
        let env = &start.env;
        let marked = self.marks.is_some() || env.const_gen() <= env.recording_const_gen();
        let known = match (within, marked) {
            (false, _) => Some("the heartbeats' limit is near"),
            (_, false) => Some("whether the environment is marked"),
            _ => self.start.differs(start, self.worth(1)),
        };
        if let Some(what) = known {
            return Some(what.into());
        }
        match self.start.env.as_obj().ptr_eq(env.as_obj()) {
            true => None,
            false => self.asked.differs_in(env),
        }
    }

    /// Puts what the step left in place, for `goal`.
    fn take_over(&self, m: &mut GrindM<'_>, goal: Goal) -> (Goal, SymContext) {
        let goal = self.goal.clone().with_mvar_id(goal.mvar_id().clone());
        m.inner_mut().state().set(self.grind.clone());
        m.inner_mut().inner_mut().state().set(self.sym.clone());
        let mm = meta(m);
        let now = mm.env().const_gen().clone();
        let cache = found_now(self.cache.clone(), self.start.env.const_gen(), &now);
        mm.state().update(|s| s.with_cache(cache));
        mm.inner_mut().state().update(|s| {
            let ngen = s.ngen().clone();
            let idx = ngen.idx().add(&Nat::from_u64(self.names));
            let s = (s.with_ngen(ngen.with_idx(idx))).with_cache(self.core_cache.clone());
            match self.marks {
                Some(true) => s.update_env(at::mark_recording_start),
                _ => s,
            }
        });
        (goal, self.shared.clone())
    }

    /// Under `SLEAN_DEBUG=recheck`: the step was made although this one stands for it, and left `goal`.
    fn recheck(&self, m: &mut GrindM<'_>, goal: &Goal, start: &Start) {
        let first = start.first;
        let names = next_name(meta(m)).zip(first).map(|(n, first)| n - first);
        let mut walk = Walk::new(usize::MAX).closures().thunks();
        let facts = |g: &Goal| g.to_goal_state().facts().as_obj().clone();
        let exprs = |g: &Goal| LArray::from_vec(super::egraph_store::goal_exprs(g)).into_obj();
        let same = walk.same(&facts(goal), &facts(&self.goal))
            && walk.same(&exprs(goal), &exprs(&self.goal));
        assert!(
            same && names == Some(self.names),
            "slean recheck: `grind`'s hypotheses leave another state than the last time, or take {names:?} names, not {}",
            self.names,
        );
    }
}

/// The instances in `cache` that were found when `constGen` was `then` as found when it's `now`.
fn found_now(cache: MetaCache, then: &Nat, now: &Nat) -> MetaCache {
    use lean_types::lean::core_m::RecordedDepsApi as _;
    use lean_types::lean::meta::basic::SynthInstanceCacheEntryApi as _;
    if then == now {
        return cache;
    }
    let all = cache.synth_instance().clone();
    // order: which key is changed first makes no difference
    let keys = all.foldl(Vec::new(), |mut keys, k, _| {
        keys.push(k.clone());
        keys
    });
    let changed = keys.into_iter().fold(all, |all, k| {
        all.alter(k, |entries| {
            let entries = entries?;
            let entries = entries
                .iter()
                .map(|e| match e.deps().base_const_gen() == then {
                    true => {
                        let deps = e.deps().clone().with_base_const_gen(now.clone());
                        e.clone().with_deps(deps)
                    }
                    false => e.clone(),
                });
            Some(lean_types::List::from_vec(entries.collect()))
        })
    });
    cache.with_synth_instance(changed)
}

/// `processHypotheses` of a goal that `initCore` made: the goal, and the `SymM` context that its terms are shared in, where that
/// isn't `m`'s. (What's compared and kept here isn't in Lean: it doesn't count as heartbeats.)
pub(crate) fn process_hypotheses(
    m: &mut GrindM<'_>,
    goal: Goal,
) -> Res<(Goal, Option<SymContext>)> {
    let imports = imports_at(&meta(m).env());
    let last = LAST.with_fresh(|l| l.take().of(imports));
    let is_of_use = match last {
        Last::Kept(_) => true,
        Last::None => TO_COME.get() > 0,
        Last::NoMore => false,
    };
    let off = OffTheCount::from_here();
    let start = match is_of_use.then(|| Start::of(m, &goal)).transpose()? {
        Some(Ok(start)) => start,
        no => {
            // not a Lean exception: why nothing is kept
            if let Some(Err(why)) = no {
                slean_base::logln!("grind-start", "made and not kept: {why}");
            }
            keep(last);
            let made = off.but_for(|| super::main_hyps::process_hypotheses(m, goal, None))?;
            return Ok((made, None));
        }
    };
    let last = match last {
        Last::Kept(kept) => match kept.stands_for(&start, meta(m)) {
            Ok(kept) => {
                slean_base::logln!(
                    "grind-start",
                    "taken over: {} names, {} heartbeats",
                    kept.names,
                    kept.beats
                );
                if slean_base::rechecking() {
                    let made =
                        off.but_for(|| super::main_hyps::process_hypotheses(m, goal, None))?;
                    kept.recheck(m, &made, &start);
                    return Ok((made, None));
                }
                let (goal, shared) = kept.take_over(m, goal);
                off.but_for(|| slean_rt::alloc::add_heartbeats(kept.beats));
                keep(Last::Kept(kept));
                return Ok((goal, Some(shared)));
            }
            // not a Lean exception: why it's another one
            Err(Not::Same(why)) => {
                slean_base::logln!("grind-start", "another one than the last: {why}");
                Last::None
            }
            // not a Lean exception: why it isn't taken over
            Err(Not::Free(why)) => {
                slean_base::logln!("grind-start", "not taken over: {why}");
                Last::NoMore
            }
        },
        last => last,
    };
    let why_not = match (&last, TO_COME.get()) {
        (Last::NoMore, _) => Some("the next one would be much like the last"),
        (_, 0) => Some("it's the loop's last goal"),
        _ => None,
    };
    keep(last);
    let (goal, kept) = match why_not {
        None => make(m, goal, start, &off)?,
        Some(why) => {
            let made = off.but_for(|| super::main_hyps::process_hypotheses(m, goal, None))?;
            (made, Err(why))
        }
    };
    match kept {
        Ok(kept) => {
            slean_base::logln!("grind-start", "made and kept");
            keep(Last::Kept(kept));
        }
        // not a Lean exception: why nothing is kept
        Err(why) => slean_base::logln!("grind-start", "made and not kept: {why}"),
    }
    Ok((goal, None))
}

/// `last` is what the loop has now, if it has goals to come.
fn keep(last: Last) {
    if TO_COME.get() > 0 {
        // (another one is there where the step ran a loop itself. It goes in there, too)
        LAST.with_fresh(|l| drop(l.replace(last)));
    }
}

/// Makes the step: the goal, and what's to be kept of it, or why nothing is.
fn make(
    m: &mut GrindM<'_>,
    goal: Goal,
    start: Start,
    off: &OffTheCount,
) -> Res<(Goal, Result<Kept, &'static str>)> {
    use slean_leanobj::abi::heartbeats;
    let before = (meta(m).get_state(), meta(m).inner().get_state());
    let ngen = before.1.ngen();
    let (prefix, first) = (ngen.name_prefix().clone(), ngen.idx().to_u64());
    // The cells that the step may read: whether its work is still wanted is no part of what it does, and what was registered is
    // among the start's parts.
    let cold = meta(m).inner().ctx().to_cold().clone();
    let token = cold.cancel_tk_q().get();
    let wanted = token.and_then(|t| Some(t.as_obj().ctor()?.fields().get(1)?.addr()));
    let registered = super::types_solvers::registered();
    let cells = registered.iter().map(|r| r.as_obj().addr()).chain(wanted);
    let cells = cells.collect();
    let ((number, beats, made), spoiled) = step::make(|| {
        let step = || {
            asked::begins(before.1.env());
            let began = heartbeats();
            let made = super::main_hyps::process_hypotheses(m, goal, None);
            (heartbeats().wrapping_sub(began), made)
        };
        let step = || walked::with_names(prefix.clone(), first.unwrap_or(0), || off.but_for(step));
        let (beats, made) = step::compared(cells, step);
        (step::now(), beats, made)
    });
    let asked = asked::taken(number);
    // (one that broke off left nothing whole, and the last start is gone by now)
    let broke_off = |_: &_| slean_base::logln!("grind-start", "broke off: nothing is kept");
    let goal = made.inspect_err(broke_off)?;
    if let Some(why) = spoiled {
        return Ok((goal, Err(why)));
    }
    let after = (meta(m).get_state(), meta(m).inner().get_state());
    let sym = m.inner().inner().get_state();
    let grind = m.inner().get_state();
    if let Some(what) = left_beside(&before, &after) {
        return Ok((goal, Err(what)));
    }
    if !sym.issues().is_nil() {
        // (an issue shows the environment and the metavariables that it was found with)
        return Ok((goal, Err("an issue")));
    }
    let next = after.1.ngen().idx().to_u64();
    let Some((next, first)) = next.zip(first) else {
        return Ok((goal, Err("more names than a word counts")));
    };
    // Past the limit a charge is cut short, so the count isn't the step's own.
    if past_the_limit(&cold, 0) {
        return Ok((goal, Err("the heartbeats' limit was passed")));
    }
    if !are_new(before.0.mctx(), &prefix, first..next) {
        return Ok((goal, Err("a name that was there already")));
    }
    let env = before.1.env();
    let marks = (env.const_gen() > env.recording_const_gen())
        .then(|| env.recording_const_gen() != after.1.env().recording_const_gen());
    let kept = Kept {
        start,
        asked,
        prefix,
        first,
        names: next - first,
        beats,
        marks,
        goal: goal.clone(),
        shared: m.inner().inner().ctx().clone(),
        sym,
        grind,
        cache: after.0.cache().clone(),
        core_cache: after.1.cache().clone(),
        before: None,
    };
    Ok((goal, Ok(kept)))
}

/// What a step did to `Meta`'s and `Core`'s states that [`Kept`] doesn't have of them, or none.
fn left_beside(
    before: &(MetaState, CoreState),
    after: &(MetaState, CoreState),
) -> Option<&'static str> {
    let of_meta = |s: &MetaState| {
        let MetaStateView {
            mctx,
            zeta_delta_f_var_ids,
            postponed,
            diag,
            // (kept)
            cache: _,
            _p: _,
        } = s.view();
        [
            mctx.as_obj(),
            zeta_delta_f_var_ids.as_obj(),
            postponed.as_obj(),
            diag.as_obj(),
        ]
        .map(Obj::clone)
    };
    let of_core = |s: &CoreState| {
        let CoreStateView {
            aux_decl_n_gen,
            trace_state,
            recorded_deps,
            messages,
            info_state,
            snapshot_tasks,
            // (compared by itself)
            env: _,
            // the counts and the caches: kept
            next_macro_scope: _,
            ngen: _,
            cache: _,
            _p: _,
        } = s.view();
        [
            aux_decl_n_gen.as_obj(),
            trace_state.as_obj(),
            recorded_deps.as_obj(),
            messages.as_obj(),
            info_state.as_obj(),
            snapshot_tasks.as_obj(),
        ]
        .map(Obj::clone)
    };
    let same = |a: &[Obj], b: &[Obj]| a.iter().zip(b).all(|(a, b)| a.ptr_eq(b));
    let known = [
        (
            same(&of_meta(&before.0)[..1], &of_meta(&after.0)[..1]),
            "a metavariable",
        ),
        (
            same(&of_meta(&before.0), &of_meta(&after.0)),
            "something in Meta's state",
        ),
        (
            same(&of_core(&before.1), &of_core(&after.1)),
            "something in Core's state",
        ),
        (
            before.1.next_macro_scope() == after.1.next_macro_scope(),
            "a macro scope",
        ),
        (
            before.1.ngen().name_prefix() == after.1.ngen().name_prefix(),
            "names of another kind",
        ),
        (
            same_but_marked(before.1.env(), after.1.env()),
            "another environment",
        ),
    ];
    known
        .into_iter()
        .find(|(same, _)| !same)
        .map(|(_, what)| what)
}

/// Whether `more` heartbeats from here on go past the limit of the elaboration, whose fixed part `cold` is.
fn past_the_limit(cold: &lean_types::lean::core_m::Cold, more: u64) -> bool {
    let max = cold.max_heartbeats();
    let spent = |init| slean_leanobj::abi::heartbeats().saturating_sub(init);
    !max.is_zero()
        && match (cold.init_heartbeats().to_u64(), max.to_u64()) {
            (Some(init), Some(max)) => spent(init).saturating_add(more) > max,
            _ => true,
        }
}

/// What an entry of a cache is asked for by, and what it gives.
type Sides<K, V> = for<'a> fn(&'a K, &'a V) -> (&'a Obj, &'a Obj);

fn by_key<'a, K: Value, V: Value>(k: &'a K, v: &'a V) -> (&'a Obj, &'a Obj) {
    (k.as_obj(), v.as_obj())
}

/// (`Core`'s have a constant's type or value at the levels that were asked for last, which stand beside it.)
fn by_levels<'a>(_: &'a Name, v: &'a Prod<List<Level>, Expr>) -> (&'a Obj, &'a Obj) {
    (v.fst().as_obj(), v.snd().as_obj())
}

/// `map` without the entries that are asked for by a name of the step's; `None` where another one gives such a name.
fn without<K: Key, V: Value>(
    map: &PersistentHashMap<K, V>,
    sides: Sides<K, V>,
    looked: &mut Looked<'_>,
) -> Option<PersistentHashMap<K, V>> {
    let (mut own, mut gives) = (Vec::new(), false);
    // order: each entry is looked at by itself
    map.foldl((), |(), k, v| {
        let (asked, given) = sides(k, v);
        match looked.finds(asked) {
            true => own.push(k.clone()),
            false => gives = gives || looked.finds(given),
        }
    });
    (!gives).then(|| own.iter().fold(map.clone(), PersistentHashMap::erase))
}

/// The same for a `Std.HashMap`.
fn without_in(map: &Obj, looked: &mut Looked<'_>) -> Option<Obj> {
    use slean_rt::containers::hash_map::raw;
    let (mut own, mut gives) = (false, false);
    raw::fold(map, (), |(), k, v| match looked.finds(k) {
        true => own = true,
        false => gives = gives || looked.finds(v),
    });
    (!gives).then(|| match own {
        true => raw::filter(map.clone(), |k, _| !looked.finds(k)),
        false => map.clone(),
    })
}

impl Kept {
    /// This one without the names that it made, or `None` where one of them is anywhere but in the key of an entry of a cache, in what it
    /// began with or in what it left. (Such an entry is found by its key alone, which nobody has any more; a variable that gets the same
    /// name later is another one.)
    fn without_names(self, looked: &mut Looked<'_>) -> Option<Kept> {
        use lean_obj::external::ManagedValue as _;
        let its = self.start.parts.iter().map(|(_, o)| o);
        let before =
            looked.were_there(its.chain(self.asked.with_names()), in_files(&self.prefix))?;
        if before.range(self.numbers_from(self.first)).next().is_some() {
            return None;
        }
        let none = || Obj::boxed(0);
        let simp = self.grind.simp().clone();
        let left = [
            self.goal.to_goal_state().as_obj().clone(),
            self.shared.as_obj().clone(),
            (self.sym.clone().with_canon(Value::from_obj(none()))).into_obj(),
            (self.grind.clone().with_simp(Value::from_obj(none()))).into_obj(),
            (simp.clone().with_cache(none()))
                .with_congr_cache(none())
                .with_dsimp_cache(none())
                .into_obj(),
        ];
        let mut found = left.iter().any(|o| looked.finds(o));
        super::egraph_store::with_egraph_ref(&self.goal, |store| {
            store.visit_objs(&mut |o| found = found || looked.finds(o));
        });
        if found {
            return None;
        }
        let SMapView {
            stage1,
            map1,
            map2,
            _p: _,
        } = SMap::<Expr, Obj>::cast_ref(simp.cache()).view();
        let map2 = PersistentHashMap::<Expr, Obj>::cast_ref(map2);
        let results = SMap::<Expr, Obj>::mk(
            stage1,
            Value::from_obj(without_in(map1.as_obj(), looked)?),
            without(map2, by_key, looked)?.into_obj(),
        );
        let simp = (simp.clone().with_cache(results.into_obj()))
            .with_congr_cache(without_in(simp.congr_cache(), looked)?)
            .with_dsimp_cache(without_in(simp.dsimp_cache(), looked)?);
        let CanonStateView {
            cache: canon,
            cache_in_type,
            _p: _,
        } = self.sym.canon().view();
        let canon = CanonState::mk(
            Value::from_obj(without_in(canon.as_obj(), looked)?),
            Value::from_obj(without_in(cache_in_type.as_obj(), looked)?),
        );
        let MetaCacheView {
            infer_type,
            fun_info,
            synth_instance,
            whnf,
            def_eq_trans,
            def_eq_perm,
            _p: _,
        } = self.cache.view();
        let cache = MetaCache::mk(
            without(infer_type, by_key, looked)?,
            without(fun_info, by_key, looked)?,
            without(synth_instance, by_key, looked)?,
            without(whnf, by_key, looked)?,
            without(def_eq_trans, by_key, looked)?,
            without(def_eq_perm, by_key, looked)?,
        );
        let CoreCacheView {
            inst_level_type,
            inst_level_value,
            _p: _,
        } = self.core_cache.view();
        let core_cache = CoreCache::mk(
            without(inst_level_type, by_levels, looked)?,
            without(inst_level_value, by_levels, looked)?,
        );
        Some(Kept {
            sym: self.sym.clone().with_canon(canon),
            grind: self.grind.clone().with_simp(simp),
            cache,
            core_cache,
            before: Some(before),
            ..self
        })
    }
}

/// Whether two environments are the same but for `recordingConstGen`.
fn same_but_marked(a: &LeanEnvironment, b: &LeanEnvironment) -> bool {
    let b = b
        .clone()
        .with_recording_const_gen(a.recording_const_gen().clone());
    let (Some(x), Some(y)) = (a.as_obj().ctor(), b.as_obj().ctor()) else {
        return false;
    };
    a.is_exporting() == b.is_exporting()
        && a.is_recording_deps() == b.is_recording_deps()
        && x.fields().iter().zip(y.fields()).all(|(p, q)| p.ptr_eq(q))
}
