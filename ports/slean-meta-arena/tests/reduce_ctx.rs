//! The reference checker's reductions under a context other than the kernel's (spec 027 FR22):
//! a Meta-like context with metavariables, foreign free variables, a transparency and
//! `zeta`/`zetaDelta` switches, as a native Meta core plugs into `whnf_core`, `whnf`, `infer`
//! and `is_def_eq`.

use std::collections::{HashMap, HashSet};

use slean_kernel::Failure;
use slean_kernel::error::LocalDecl;
use slean_meta_arena::Checker;
use slean_meta_arena::ctx::{Delta, FOREIGN_FVAR, ReduceCtx};
use slean_term::decl::ConstantInfo;
use slean_term::{
    BinderInfo, ExprId, ExprView, FVarId, LevelId, LevelsId, Local, NameId, Terms, TermsMut,
};

/// `T : Type`, `t : T` and `f : T → T := fun x => x`.
const EXPORT: &str = concat!(
    r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}"#,
    "\n",
    r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
    "\n",
    r#"{"in":2,"str":{"pre":0,"str":"t"}}"#,
    "\n",
    r#"{"in":3,"str":{"pre":0,"str":"f"}}"#,
    "\n",
    r#"{"in":4,"str":{"pre":0,"str":"x"}}"#,
    "\n",
    r#"{"il":1,"succ":0}"#,
    "\n",
    r#"{"ie":0,"sort":1}"#,
    "\n",
    r#"{"const":{"name":1,"us":[]},"ie":1}"#,
    "\n",
    r#"{"forallE":{"binderInfo":"default","body":1,"name":4,"type":1},"ie":2}"#,
    "\n",
    r#"{"bvar":0,"ie":3}"#,
    "\n",
    r#"{"ie":4,"lam":{"binderInfo":"default","body":3,"name":4,"type":1}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#,
    "\n",
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}"#,
    "\n",
    r#"{"def":{"all":[3],"hints":{"regular":1},"levelParams":[],"name":3,"safety":"safe","type":2,"value":4}}"#,
    "\n",
);

/// A Meta-like context: metavariables (by their `MVar` terms) with their types and values,
/// foreign free variables, constants that do not unfold, and the `zeta` switches.
struct Meta {
    mvars: HashMap<ExprId, (ExprId, Option<ExprId>)>,
    fvars: HashMap<u32, LocalDecl>,
    opaque: HashSet<NameId>,
    zeta: bool,
    zeta_have: bool,
    zeta_unused: bool,
    zeta_delta: bool,
    /// Bodies delta unfolds constants to instead of their values (smart unfolding's).
    bodies: HashMap<NameId, ExprId>,
    /// Applications the context reduces itself (a matcher's), and the `beta` and `iota`
    /// switches.
    reduce: HashMap<ExprId, ExprId>,
    beta: bool,
    iota: bool,
    /// What `whnf` does with a term at its delta step, by term: unfold to another, or stop.
    delta: HashMap<ExprId, Option<ExprId>>,
    /// The state of the metavariables, as `MCtx::reduction_generation` names it (`None`: no
    /// reduction of a term with metavariables is kept), and how many values were read.
    generation: Option<u64>,
    values_read: std::cell::Cell<u32>,
    /// The thread's heartbeats, the heartbeats the context's delta step charges for a term, and
    /// applications it reduces to another term's `whnf` (a matcher's application reduced through
    /// `whnfMatcher`), charging a heartbeat count of its own.
    beats: std::cell::Cell<u64>,
    charge: HashMap<ExprId, u64>,
    reduce_by_whnf: HashMap<ExprId, (ExprId, u64)>,
    /// `Meta.Cache.whnf` as the question finds it.
    lean_whnf: HashMap<ExprId, ExprId>,
}

impl ReduceCtx for Meta {
    const MVARS: bool = true;
    const FOREIGN_FVARS: bool = true;

    fn mvar_value(&mut self, _st: &mut Local<'_>, m: ExprId) -> Option<ExprId> {
        self.values_read.set(self.values_read.get() + 1);
        self.mvars.get(&m).and_then(|&(_, v)| v)
    }

    fn reduction_generation(&self) -> Option<[u64; 3]> {
        self.generation.map(|g| [1, g, 0])
    }

    fn mvar_type(&mut self, _st: &mut Local<'_>, m: ExprId) -> Option<ExprId> {
        self.mvars.get(&m).map(|&(t, _)| t)
    }

    fn foreign_local_decl(&mut self, _st: &mut Local<'_>, fv: FVarId) -> Option<LocalDecl> {
        self.fvars.get(&fv.0).copied()
    }

    fn unfold_ok(&self, _st: &Local<'_>, c: &ConstantInfo) -> bool {
        !self.opaque.contains(&c.name())
    }

    fn zeta(&self) -> bool {
        self.zeta
    }

    fn zeta_have(&self) -> bool {
        self.zeta_have
    }

    fn zeta_unused(&self) -> bool {
        self.zeta_unused
    }

    fn zeta_delta(&self) -> bool {
        self.zeta_delta
    }

    fn beta(&self) -> bool {
        self.beta
    }

    fn iota(&self) -> bool {
        self.iota
    }

    fn reduce_app(chk: &mut Checker<'_, Self>, e: ExprId) -> slean_kernel::R<Option<ExprId>> {
        if let Some(&(target, own)) = chk.ctx.reduce_by_whnf.get(&e) {
            chk.ctx.beats.set(chk.ctx.beats.get() + own);
            return chk.whnf(target).map(Some);
        }
        Ok(chk.ctx.reduce.get(&e).copied())
    }

    fn heartbeats(&self) -> u64 {
        self.beats.get()
    }

    fn replay_heartbeats(&self, n: u64) {
        self.beats.set(self.beats.get() + n);
    }

    fn delta(chk: &mut Checker<'_, Self>, e: ExprId) -> slean_kernel::R<Delta> {
        if let Some(&n) = chk.ctx.charge.get(&e) {
            chk.ctx.beats.set(chk.ctx.beats.get() + n);
        }
        Ok(match chk.ctx.delta.get(&e) {
            None => Delta::Kernel,
            Some(Some(x)) => Delta::To(*x),
            Some(None) => Delta::Stop,
        })
    }

    fn lean_whnf_cached(chk: &mut Checker<'_, Self>, e: ExprId) -> Option<ExprId> {
        chk.ctx.lean_whnf.get(&e).copied()
    }

    fn unfold(chk: &mut Checker<'_, Self>, c: ExprId) -> Option<ExprId> {
        match chk.st.expr_view(c) {
            ExprView::Const(n, _) => chk.ctx.bodies.get(&n).copied(),
            _ => None,
        }
    }
}

fn meta() -> Meta {
    Meta {
        mvars: HashMap::new(),
        fvars: HashMap::new(),
        opaque: HashSet::new(),
        zeta: true,
        zeta_have: true,
        zeta_unused: true,
        zeta_delta: true,
        bodies: HashMap::new(),
        reduce: HashMap::new(),
        beta: true,
        iota: true,
        delta: HashMap::new(),
        generation: None,
        values_read: std::cell::Cell::new(0),
        beats: std::cell::Cell::new(0),
        charge: HashMap::new(),
        reduce_by_whnf: HashMap::new(),
        lean_whnf: HashMap::new(),
    }
}

/// Runs `body` with the export's store and environment, on a thread with room for the checker.
fn with_env(body: impl FnOnce(&slean_term::Frozen, &slean_kernel::Env) + Send) {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn_scoped(s, move || {
                let ex =
                    slean_olean::ndjson::read_bytes(EXPORT.as_bytes(), 1).expect("read the export");
                let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
                body(&ex.store, &env);
            })
            .expect("spawn")
            .join()
            .expect("the check thread");
    });
}

/// `T`, `t` and `f` as terms of `st`, and `f`'s name.
fn terms(st: &mut Local<'_>) -> (ExprId, ExprId, ExprId, NameId) {
    let (tn, sn, fname) = (
        st.mk_name_from_dotted("T"),
        st.mk_name_from_dotted("t"),
        st.mk_name_from_dotted("f"),
    );
    let ty = st.mk_const(tn, LevelsId::EMPTY);
    let t = st.mk_const(sn, LevelsId::EMPTY);
    let f = st.mk_const(fname, LevelsId::EMPTY);
    (ty, t, f, fname)
}

fn declines<T: std::fmt::Debug>(r: slean_kernel::R<T>) -> bool {
    matches!(r, Err(e) if e.failure == Failure::Decline)
}

/// spec 027 FR22: the kernel's context unfolds every definition; a context's transparency
/// keeps `f` folded until it allows it again (after clearing the caches).
#[test]
fn transparency_decides_what_unfolds() {
    with_env(|store, env| {
        let mut k = Checker::new(store, env);
        k.set_stack_room(64 << 20);
        let (_, t, f, _) = terms(&mut k.st);
        let ft = k.st.mk_app(f, t);
        assert_eq!(k.whnf(ft).unwrap(), t);
        assert!(k.is_def_eq(ft, t).unwrap());

        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        let (_, t, f, fname) = terms(&mut m.st);
        let ft = m.st.mk_app(f, t);
        m.ctx.opaque.insert(fname);
        assert_eq!(m.whnf(ft).unwrap(), ft);
        assert!(!m.is_def_eq(ft, t).unwrap());
        m.ctx.opaque.clear();
        m.clear_caches();
        assert_eq!(m.whnf(ft).unwrap(), t);
        assert!(m.is_def_eq(ft, t).unwrap());
    });
}

/// spec 027 FR22: an assigned metavariable reduces to its value and has its type; a question
/// an unassigned one decides declines, one it does not decide is answered; a fact about a term
/// with a metavariable is not cached, so an assignment made later is seen.
#[test]
fn metavariables_reduce_decline_and_stay_uncached() {
    with_env(|store, env| {
        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        let (ty, t, f, _) = terms(&mut m.st);
        let (mn, nn) = (m.st.mk_name_from_dotted("m"), m.st.mk_name_from_dotted("n"));
        let (mv, nv) = (m.st.mk_mvar(mn), m.st.mk_mvar(nn));
        m.ctx.mvars.insert(mv, (ty, Some(t)));
        m.ctx.mvars.insert(nv, (ty, None));
        let fm = m.st.mk_app(f, mv);
        assert_eq!(m.whnf_core(mv, false, false).unwrap(), t);
        assert_eq!(m.whnf(fm).unwrap(), t);
        assert!(m.is_def_eq(fm, t).unwrap());
        assert_eq!(m.infer(mv).unwrap(), ty);
        assert_eq!(m.infer(fm).unwrap(), ty);

        assert!(declines(m.is_def_eq(nv, t)));
        assert!(m.is_def_eq(nv, nv).unwrap());
        let fnv = m.st.mk_app(f, nv);
        assert!(m.is_def_eq(fnv, fnv).unwrap());
        assert_eq!(m.whnf(fnv).unwrap(), nv);
        m.ctx.mvars.insert(nv, (ty, Some(t)));
        assert_eq!(m.whnf(fnv).unwrap(), t);
        assert!(m.is_def_eq(fnv, t).unwrap());
    });
}

/// spec 027 FR32: `whnf` of a term with a metavariable is kept for the state of the
/// metavariables the context names: reduced again in that state, it is not worked out again; in
/// another (after an assignment), it is, and sees the assignment.
#[test]
fn whnf_of_a_term_with_metavariables_is_kept_for_one_state() {
    with_env(|store, env| {
        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        m.ctx.generation = Some(0);
        let (ty, t, f, _) = terms(&mut m.st);
        let nn = m.st.mk_name_from_dotted("n");
        let nv = m.st.mk_mvar(nn);
        m.ctx.mvars.insert(nv, (ty, None));
        let fnv = m.st.mk_app(f, nv);
        assert_eq!(m.whnf(fnv).unwrap(), nv);
        let reads = m.ctx.values_read.get();
        assert!(reads > 0, "the metavariable's value was read");
        assert_eq!(m.whnf(fnv).unwrap(), nv);
        assert_eq!(m.ctx.values_read.get(), reads, "the same state: kept");
        m.ctx.mvars.insert(nv, (ty, Some(t)));
        m.ctx.generation = Some(1);
        assert_eq!(m.whnf(fnv).unwrap(), t);
        assert!(
            m.ctx.values_read.get() > reads,
            "another state: worked out again"
        );
    });
}

/// spec 001 FR5: a hit of `whnf` of a term with free variables, which Meta does not cache,
/// charges what Lean's run of it counts: not the closed terms' `whnf` inside it, which Meta's
/// cache answers, but the hits inside it of other terms Meta does not cache, which Lean computes
/// again. Positive control: recording the closed terms' too, each level of a recursion through
/// `reduceMatcher?` (whose alternatives are free variables) charged the last level's count again,
/// and Physlib's `decide` proofs ran out of 200000 heartbeats; leaving out the hits inside, a
/// search Lean stops at 400 heartbeats ran on (tests/elab/isDefEqProjIssue.lean).
#[test]
fn a_whnf_hit_charges_what_a_run_counts() {
    with_env(|store, env| {
        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        let (ty, t, f, _) = terms(&mut m.st);
        let (xn, yn) = (m.st.mk_name_from_dotted("x"), m.st.mk_name_from_dotted("y"));
        for (k, n) in [(1, xn), (2, yn)] {
            m.ctx.fvars.insert(
                FOREIGN_FVAR | k,
                LocalDecl {
                    name: n,
                    ty,
                    value: None,
                    bi: BinderInfo::Default,
                },
            );
        }
        let x = m.st.mk_fvar(FVarId(FOREIGN_FVAR | 1));
        let y = m.st.mk_fvar(FVarId(FOREIGN_FVAR | 2));
        // `f t`, closed, costs 100; `f x` costs 10 and reduces through `whnf (f t)`; `f y` costs
        // 5 and reduces through `whnf (f x)`.
        let (ft, fx, fy) = (m.st.mk_app(f, t), m.st.mk_app(f, x), m.st.mk_app(f, y));
        m.ctx.charge.insert(ft, 100);
        m.ctx.reduce_by_whnf.insert(fx, (ft, 10));
        m.ctx.reduce_by_whnf.insert(fy, (fx, 5));
        let spent = |m: &mut Checker<'_, Meta>, e: ExprId| {
            let b0 = m.ctx.beats.get();
            assert_eq!(m.whnf(e).unwrap(), t);
            m.ctx.beats.get() - b0
        };
        assert_eq!(
            spent(&mut m, fx),
            110,
            "a run: its own 10 and the closed term's 100"
        );
        assert_eq!(
            spent(&mut m, fx),
            10,
            "a hit: the closed term's 100 hit Meta's cache"
        );
        assert_eq!(
            spent(&mut m, fy),
            15,
            "a run: its own 5 and the hit of `f x`"
        );
        assert_eq!(
            spent(&mut m, fy),
            15,
            "a hit: `f x` inside it, which Lean computes again"
        );
    });
}

/// spec 027 FR43: Meta's `whnf` cache is asked before a closed term is reduced (`whnfImp`'s `cached?`), so a
/// checker without the caches of the one that filed the answer reduces nothing again: on a new overlay a
/// long evaluation was worked out a second time and only then looked up. A term with a free variable is not
/// Meta's cache's.
#[test]
fn metas_whnf_cache_is_asked_before_a_closed_term_is_reduced() {
    with_env(|store, env| {
        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        let (ty, t, f, _) = terms(&mut m.st);
        let name = m.st.mk_name_from_dotted("x");
        m.ctx.fvars.insert(
            FOREIGN_FVAR | 1,
            LocalDecl {
                name,
                ty,
                value: None,
                bi: BinderInfo::Default,
            },
        );
        let x = m.st.mk_fvar(FVarId(FOREIGN_FVAR | 1));
        let (ft, fx) = (m.st.mk_app(f, t), m.st.mk_app(f, x));
        let fft = m.st.mk_app(f, ft);
        // Each reduction charges. Meta's cache has `f t`, with an answer of its own to tell it by.
        for e in [ft, fx, fft] {
            m.ctx.charge.insert(e, 100);
        }
        m.ctx.lean_whnf.insert(ft, ty);
        m.ctx.lean_whnf.insert(fx, ty);
        assert_eq!(m.whnf(ft).unwrap(), ty);
        assert_eq!(m.ctx.beats.get(), 0, "nothing was reduced");
        assert_eq!(m.whnf(fx).unwrap(), x);
        assert_eq!(m.ctx.beats.get(), 100, "`f x` has a free variable");
        // `f (f t)`, which it lacks, is reduced: to `f t`, and that by itself, as `whnfCore` asks no cache.
        assert_eq!(m.whnf(fft).unwrap(), t);
        assert_eq!(m.ctx.beats.get(), 300);
    });
}

/// spec 027 FR22: a comparison of universes that fails with a universe metavariable in it
/// declines; one that succeeds is answered.
#[test]
fn universe_metavariables_decline_failing_comparisons() {
    with_env(|store, env| {
        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        let un = m.st.mk_name_from_dotted("u");
        let u = m.st.mk_level_mvar(un);
        let one = m.st.mk_succ(LevelId::ZERO);
        let (su, s1) = (m.st.mk_sort(u), m.st.mk_sort(one));
        assert!(declines(m.is_def_eq(su, s1)));
        assert!(m.is_def_eq(su, su).unwrap());
    });
}

/// spec 027 FR22: a foreign `let` variable reduces to its value with `zetaDelta` and stays
/// without it, and has its type; a `let` term reduces with `zeta` and stays without it.
#[test]
fn foreign_lets_follow_zeta_delta_and_lets_follow_zeta() {
    with_env(|store, env| {
        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        let (ty, t, _, _) = terms(&mut m.st);
        let xn = m.st.mk_name_from_dotted("x");
        let id = FOREIGN_FVAR | 7;
        m.ctx.fvars.insert(
            id,
            LocalDecl {
                name: xn,
                ty,
                value: Some(t),
                bi: BinderInfo::Default,
            },
        );
        let x = m.st.mk_fvar(FVarId(id));
        assert_eq!(m.whnf_core(x, false, false).unwrap(), t);
        assert_eq!(m.infer(x).unwrap(), ty);
        let b = m.st.mk_bvar(0);
        let l = m.st.mk_let(xn, ty, t, b, false);
        assert_eq!(m.whnf_core(l, false, false).unwrap(), t);

        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        m.ctx.zeta = false;
        m.ctx.zeta_delta = false;
        let (ty, t, _, _) = terms(&mut m.st);
        let xn = m.st.mk_name_from_dotted("x");
        m.ctx.fvars.insert(
            id,
            LocalDecl {
                name: xn,
                ty,
                value: Some(t),
                bi: BinderInfo::Default,
            },
        );
        let x = m.st.mk_fvar(FVarId(id));
        assert_eq!(m.whnf_core(x, false, false).unwrap(), x);
        let b = m.st.mk_bvar(0);
        let l = m.st.mk_let(xn, ty, t, b, false);
        assert_eq!(m.whnf_core(l, false, false).unwrap(), l);
    });
}

/// spec 027 FR23: a checker reused declaration after declaration gives back the room a large
/// declaration grew its overlay to, and checks the next declaration's terms as before.
#[test]
fn a_reset_declaration_gives_back_its_room() {
    with_env(|store, env| {
        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        let (ty, t, f, _) = terms(&mut m.st);
        let mut e = t;
        for _ in 0..100_000 {
            e = m.st.mk_app(f, e);
        }
        assert_eq!(m.infer(e).unwrap(), ty);
        let large = m.st.local_bytes();
        assert!(large > 2 << 20, "{large} bytes");
        m.reset_declaration(1 << 10);
        assert!(m.st.local_bytes() < 1 << 20, "{} bytes", m.st.local_bytes());
        let (_, t, f, _) = terms(&mut m.st);
        let ft = m.st.mk_app(f, t);
        assert_eq!(m.whnf(ft).unwrap(), t);
    });
}

/// spec 027 FR22: a context's unfolding of a constant (smart unfolding's body) replaces the
/// definition's value, the application's arguments applied to it.
#[test]
fn a_context_unfolds_constants_to_its_own_bodies() {
    with_env(|store, env| {
        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        let (ty, t, f, fname) = terms(&mut m.st);
        let yn = m.st.mk_name_from_dotted("y");
        let id = FOREIGN_FVAR | 3;
        m.ctx.fvars.insert(
            id,
            LocalDecl {
                name: yn,
                ty,
                value: None,
                bi: BinderInfo::Default,
            },
        );
        let y = m.st.mk_fvar(FVarId(id));
        let fy = m.st.mk_app(f, y);
        assert_eq!(m.whnf(fy).unwrap(), y);
        let xn = m.st.mk_name_from_dotted("x");
        let const_t = m.st.mk_lam(xn, ty, t, BinderInfo::Default);
        m.ctx.bodies.insert(fname, const_t);
        m.clear_caches();
        assert_eq!(m.whnf(fy).unwrap(), t);
    });
}

/// spec 027 FR22: without `beta` a `fun` applied stays; without `iota` the context's own
/// reductions of an application are not asked; with them, both apply.
#[test]
fn beta_and_iota_follow_the_context() {
    with_env(|store, env| {
        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        let (ty, t, f, fname) = terms(&mut m.st);
        let xn = m.st.mk_name_from_dotted("x");
        let b = m.st.mk_bvar(0);
        let id = m.st.mk_lam(xn, ty, b, BinderInfo::Default);
        let redex = m.st.mk_app(id, t);
        assert_eq!(m.whnf_core(redex, false, false).unwrap(), t);
        m.ctx.beta = false;
        m.clear_caches();
        assert_eq!(m.whnf_core(redex, false, false).unwrap(), redex);

        m.ctx.beta = true;
        m.ctx.opaque.insert(fname);
        let ft = m.st.mk_app(f, t);
        m.ctx.reduce.insert(ft, t);
        m.clear_caches();
        assert_eq!(m.whnf_core(ft, false, false).unwrap(), t);
        m.ctx.iota = false;
        m.clear_caches();
        assert_eq!(m.whnf_core(ft, false, false).unwrap(), ft);
    });
}

/// spec 027 FR22: `unfold_head_definition` unfolds the definition at an application's head
/// whatever the context's transparency (Meta's auxiliary recursors and matchers), its
/// arguments applied (or given apart, `unfold_head_value`), and leaves anything else.
#[test]
fn a_head_definition_unfolds_whatever_the_transparency() {
    with_env(|store, env| {
        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        let (ty, t, f, fname) = terms(&mut m.st);
        m.ctx.opaque.insert(fname);
        let ft = m.st.mk_app(f, t);
        assert_eq!(m.whnf(ft).unwrap(), ft);
        let xn = m.st.mk_name_from_dotted("x");
        let b = m.st.mk_bvar(0);
        let id = m.st.mk_lam(xn, ty, b, BinderInfo::Default);
        let unfolded = m.st.mk_app(id, t);
        assert_eq!(m.unfold_head_definition(ft), Some(unfolded));
        assert_eq!(m.unfold_head_definition(t), None);
        // the value and the arguments apart, for a caller that beta-reduces them
        let mut args = Vec::new();
        assert_eq!(m.unfold_head_value(ft, &mut args), Some(id));
        assert_eq!(args, [t]);
        assert_eq!(m.instantiate_body(b, t), t);
    });
}

/// spec 027 FR22: a context decides `whnf`'s delta step: the kernel's unfolding, another term
/// (which `whnf` goes on reducing), or none (the term is the normal form).
#[test]
fn a_context_decides_whnfs_delta() {
    with_env(|store, env| {
        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        let (ty, t, f, _) = terms(&mut m.st);
        let ft = m.st.mk_app(f, t);
        assert_eq!(m.whnf(ft).unwrap(), t);
        m.ctx.delta.insert(ft, None);
        m.clear_caches();
        assert_eq!(m.whnf(ft).unwrap(), ft);
        let xn = m.st.mk_name_from_dotted("x");
        let b = m.st.mk_bvar(0);
        let id = m.st.mk_lam(xn, ty, b, BinderInfo::Default);
        let fft = m.st.mk_app(f, ft);
        let redex = m.st.mk_app(id, ft);
        m.ctx.delta.insert(fft, Some(redex));
        m.clear_caches();
        // `fft` goes to `(fun x => x) ft`, whose head reduces to `ft`, which stops.
        assert_eq!(m.whnf(fft).unwrap(), ft);
    });
}

/// spec 027 FR22: a constant is found once loaded, and a term's universe parameters are
/// replaced (none here: the term is itself).
#[test]
fn constants_load_and_level_parameters_instantiate() {
    with_env(|store, env| {
        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        let (_, t, _, fname) = terms(&mut m.st);
        assert!(m.find_or_load_const(fname).is_some());
        let un = m.st.mk_name_from_dotted("u");
        assert_eq!(m.instantiate_level_params(t, &[un], &[LevelId::ZERO]), t);
        assert_eq!(m.instantiate_level_params(t, &[], &[]), t);
    });
}

/// spec 027 FR22: `whnf_core` honors `zeta_have`, `zeta_unused`, and beta reduction when the head
/// reduced to a lambda (`!beta` still reduces `(let g := fun x => x; g) t`).
#[test]
fn zeta_have_zeta_unused_and_beta_follow_the_context() {
    with_env(|store, env| {
        let mut m = Checker::with_ctx(store, env, meta());
        m.set_stack_room(64 << 20);
        let (ty, t, _, _) = terms(&mut m.st);
        let xn = m.st.mk_name_from_dotted("x");
        let b0 = m.st.mk_bvar(0);
        // `have x : T := t; x` (`nondep = true`, used)
        let used_have = m.st.mk_let(xn, ty, t, b0, true);
        // `let x : T := t; t` (`nondep = false`, unused)
        let unused_let = m.st.mk_let(xn, ty, t, t, false);
        // `have x : T := t; t` (`nondep = true`, unused)
        let unused_have = m.st.mk_let(xn, ty, t, t, true);

        // `zeta = true, zeta_have = false`: used `have` stays, unused `have` consumes when `zeta_unused = true`.
        m.ctx.zeta_have = false;
        m.clear_caches();
        assert_eq!(m.whnf_core(used_have, false, false).unwrap(), used_have);
        assert_eq!(m.whnf_core(unused_have, false, false).unwrap(), t);

        // `zeta = false, zeta_unused = true`: unused `let` still consumes.
        m.ctx.zeta = false;
        m.clear_caches();
        assert_eq!(m.whnf_core(unused_let, false, false).unwrap(), t);

        // `zeta = false, zeta_unused = false`: unused `let` stays.
        m.ctx.zeta_unused = false;
        m.clear_caches();
        assert_eq!(m.whnf_core(unused_let, false, false).unwrap(), unused_let);

        // `beta = false`: direct `(fun x => x) t` stays, while `(let g := fun x => x; g) t`
        // reduces because `f0` was not originally a lambda (`WHNF.lean`: `cfg.beta || !f.isLambda`).
        m.ctx.zeta = true;
        m.ctx.zeta_have = true;
        m.ctx.zeta_unused = true;
        m.ctx.beta = false;
        m.clear_caches();
        let id = m.st.mk_lam(xn, ty, b0, BinderInfo::Default);
        let direct = m.st.mk_app(id, t);
        let fn_ty = m.st.mk_pi(xn, ty, ty, BinderInfo::Default);
        let let_id = m.st.mk_let(xn, fn_ty, id, b0, false);
        let indirect = m.st.mk_app(let_id, t);
        assert_eq!(m.whnf_core(direct, false, false).unwrap(), direct);
        assert_eq!(m.whnf_core(indirect, false, false).unwrap(), t);
    });
}
