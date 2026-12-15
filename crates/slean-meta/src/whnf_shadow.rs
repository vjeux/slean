//! Step 3 Phase 3.1.a (spec 027 FR15): shadows of `whnfCore` and `whnf` on the reference
//! checker's reductions under a Meta context (spec 014 FR18), to measure how far a native Meta
//! core agrees before it answers anything. Off unless `SLEAN_DEBUG=whnf-core-shadow` (or
//! `whnf-shadow`); a measurement, not a behavior: the object result is always the one returned.
//!
//! At each outermost call on a term without metavariables, after the real call: the term and the
//! declarations of its free variables (closed over their types and values) are decoded into a
//! checker's overlay over the fast kernel's store for the environment
//! (`slean_kernel_lean::nbe_bridge::with_meta_checker`, falling back to Meta's environment for
//! this file's constants the kernel has not received yet), the checker redoes the call under
//! [`MetaCtx`] (Meta's transparency and `beta`/`iota`/`zeta`/`zetaDelta`/`proj` settings,
//! matchers, auxiliary recursors), and its result is compared with the real result, decoded the
//! same way. The counts go to standard error every 10 seconds and when the process exits.

use crate::basic::{MetaM, MetaOps};
use lean_containers::PersistentHashMapExt as _;
use lean_obj::{Obj, Value};
use lean_types::lean::expr::Expr;
use lean_types::lean::local_context::{LocalContextApi as _, LocalDeclView};
use slean_core::rt::views::*;
use slean_kernel::ctx::{FOREIGN_FVAR, ReduceCtx};
use slean_kernel::tc::LocalDecl;
use slean_leanobj::fx::FxHashMap;
use slean_term::Terms as _;
use slean_term::{
    BinderInfo as TBinderInfo, ExprId, ExprView as TExprView, FVarId, KVMap, LevelId,
    LevelView as TLevelView, Local, NameId, NameView as TNameView, TermsMut,
};
use std::cell::{Cell, RefCell};

/// Whether the `whnf` shadow runs (`SLEAN_DEBUG=whnf-shadow`).
pub fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| slean_config::debug("whnf-shadow"))
}

/// Whether the `whnfCore` shadow runs (`SLEAN_DEBUG=whnf-core-shadow`, Step 3 Phase 3.1.a).
pub fn core_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| slean_config::debug("whnf-core-shadow"))
}

/// Whether the reports add a few differing terms per head (`SLEAN_DEBUG=whnf-shadow-samples`).
fn samples_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| slean_config::debug("whnf-shadow-samples"))
}

/// Which reduction a shadow redoes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    Whnf = 0,
    WhnfCore = 1,
}

thread_local! {
    static DEPTH: Cell<u32> = const { Cell::new(0) };
}

/// The counts of every thread, reported every 10 seconds and when the process exits.
static STATS: std::sync::Mutex<[Stats; 2]> =
    std::sync::Mutex::new([Stats::new("whnf"), Stats::new("whnfCore")]);

fn with_stats<T>(f: impl FnOnce(&mut [Stats; 2]) -> T) -> T {
    static HOOKED: std::sync::Once = std::sync::Once::new();
    HOOKED.call_once(|| {
        slean_rt::io::at_exit(|| {
            let all = STATS.lock().unwrap_or_else(|e| e.into_inner());
            all.iter().for_each(report);
        })
    });
    f(&mut STATS.lock().unwrap_or_else(|e| e.into_inner()))
}

struct Stats {
    class: &'static str,
    agree: u64,
    /// Skipped for a custom `canUnfold?` predicate (a Lean closure the checker cannot ask).
    skipped_custom: u64,

    differ: u64,
    declined: u64,
    skipped: u64,
    /// Nanoseconds of the real calls that agreed, and of the checker on them.
    obj_ns: u64,
    native_ns: u64,
    /// Nanoseconds of all real calls shadowed, and of decoding.
    obj_all_ns: u64,
    decode_ns: u64,
    /// The heads of the first differing inputs, for the report.
    samples: Vec<String>,
    /// Differences by the input's head.
    heads: Option<FxHashMap<String, u64>>,
    last: Option<std::time::Instant>,
}

impl Stats {
    const fn new(class: &'static str) -> Stats {
        Stats {
            class,
            agree: 0,
            skipped_custom: 0,

            differ: 0,
            declined: 0,
            skipped: 0,
            obj_ns: 0,
            native_ns: 0,
            obj_all_ns: 0,
            decode_ns: 0,
            samples: Vec::new(),
            heads: None,
            last: None,
        }
    }
}

fn report(s: &Stats) {
    if s.agree + s.differ + s.declined + s.skipped + s.skipped_custom == 0 {
        return;
    }
    let mut heads: Vec<(&String, &u64)> = s.heads.iter().flatten().collect();
    heads.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
    heads.truncate(12);
    eprintln!(
        "{}-shadow: all threads (reporting {:?}): agree {} differ {} declined {} skipped {} (custom canUnfold {}); agreeing: real {:.1} ms, checker {:.1} ms; all real {:.1} ms, decoding {:.1} ms; differing heads: {:?}",
        s.class,
        std::thread::current().id(),
        s.agree,
        s.differ,
        s.declined,
        s.skipped,
        s.skipped_custom,
        s.obj_ns as f64 / 1e6,
        s.native_ns as f64 / 1e6,
        s.obj_all_ns as f64 / 1e6,
        s.decode_ns as f64 / 1e6,
        heads
    );
    if samples_enabled() {
        for x in &s.samples {
            eprintln!("{}-shadow sample: {x}", s.class);
        }
    }
}

/// The Meta context the checker reduces under: the free variables of the shadowed term (foreign
/// to the checker, [`FOREIGN_FVAR`]) with their declarations, and Meta's `zeta` switches.
struct MetaCtx {
    fvars: Vec<LocalDecl>,
    zeta: bool,
    zeta_delta: bool,
    /// What decides delta: Meta's transparency over the environment's reducibility statuses
    /// (`canUnfoldDefault`, or `canUnfoldAtMatcher`).
    env: lean_types::lean::environment::LeanEnvironment,
    transparency: crate::basic::TransparencyMode,
    at_matcher: bool,
    /// How a projection's structure is reduced (Meta's `proj`).
    proj: ProjMode,
    /// Meta's `beta` and `iota`.
    beta: bool,
    iota: bool,
    /// The checker's constant names as Lean's, and the answers, by name.
    names: RefCell<FxHashMap<NameId, Name>>,
    unfold: RefCell<FxHashMap<NameId, bool>>,
}

/// Meta's `ProjReductionKind`: `no`, `yes` (`whnfCore`), `yesWithDelta` (`whnf`),
/// `yesWithDeltaI` (`whnfAtMostI`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum ProjMode {
    No,
    WhnfCore,
    Whnf,
    AtMostInstances,
}

impl MetaCtx {
    /// Runs `f` at transparency `t` (and `canUnfold` predicate `at_matcher`), the caches the
    /// answers of [`ReduceCtx::unfold_ok`] fed cleared before and after.
    fn with_transparency<T>(
        chk: &mut slean_kernel::Checker<'_, MetaCtx>,
        t: crate::basic::TransparencyMode,
        at_matcher: bool,
        f: impl FnOnce(&mut slean_kernel::Checker<'_, MetaCtx>) -> T,
    ) -> T {
        let saved = (chk.ctx.transparency, chk.ctx.at_matcher);
        if saved == (t, at_matcher) {
            return f(chk);
        }
        chk.ctx.transparency = t;
        chk.ctx.at_matcher = at_matcher;
        chk.ctx.unfold.borrow_mut().clear();
        chk.clear_caches();
        let r = f(chk);
        chk.ctx.transparency = saved.0;
        chk.ctx.at_matcher = saved.1;
        chk.ctx.unfold.borrow_mut().clear();
        chk.clear_caches();
        r
    }

    fn name_obj(&self, st: &Local<'_>, n: NameId) -> Name {
        if let Some(x) = self.names.borrow().get(&n) {
            return x.clone();
        }
        let x = match st.name_view(n) {
            TNameView::Anonymous => Name::anonymous(),
            TNameView::Str(p, s) => {
                let p = self.name_obj(st, p);
                Name::str(p, lean_obj::LString::new(st.str(s)))
            }
            TNameView::Num(p, k) => {
                let p = self.name_obj(st, p);
                Name::num(p, lean_obj::Nat::from_u64(k))
            }
        };
        self.names.borrow_mut().insert(n, x.clone());
        x
    }
}

impl ReduceCtx for MetaCtx {
    const FOREIGN_FVARS: bool = true;

    fn foreign_local_decl(&self, fv: FVarId) -> Option<LocalDecl> {
        self.fvars.get((fv.0 & !FOREIGN_FVAR) as usize).copied()
    }

    fn unfold_ok(&self, st: &Local<'_>, c: &slean_term::decl::ConstantInfo) -> bool {
        let n = c.name();
        if let Some(&b) = self.unfold.borrow().get(&n) {
            return b;
        }
        let name = self.name_obj(st, n);
        let b = crate::get_unfoldable_const::can_unfold_name_env(
            &self.env,
            self.transparency,
            self.at_matcher,
            &name,
        );
        self.unfold.borrow_mut().insert(n, b);
        b
    }

    /// Meta's `whnfCore` reductions the kernel does not know: a matcher's application
    /// (`reduceMatcher?`), and an auxiliary recursor's or `noConfusion`'s unfolded
    /// (`isAuxDef`, `deltaBetaDefinition`).
    fn reduce_app(
        chk: &mut slean_kernel::Checker<'_, Self>,
        e: ExprId,
    ) -> slean_kernel::R<Option<ExprId>> {
        let mut args = Vec::new();
        let f = chk.st.app_spine(e, &mut args);
        let TExprView::Const(c, _) = chk.st.expr_view(f) else {
            return Ok(None);
        };
        let name = chk.ctx.name_obj(&chk.st, c);
        if crate::imports::may_be_matcher_name(&name)
            && let Some(info) = crate::imports::get_matcher_info_q(&chk.ctx.env, &name)
        {
            return reduce_matcher(chk, f, &args, &info);
        }
        if crate::completion_name::is_aux_recursor(&chk.ctx.env, &name) {
            return Ok(chk.unfold_head_definition(e));
        }
        Ok(None)
    }

    /// Meta's `proj` setting: `whnfCore` of the structure, or `whnfAtMostI` (`whnf` at
    /// `instances` transparency when the current one is `default` or `all`).
    fn proj_struct(
        chk: &mut slean_kernel::Checker<'_, Self>,
        x: ExprId,
    ) -> slean_kernel::R<Option<ExprId>> {
        use crate::basic::TransparencyMode as T;
        match chk.ctx.proj {
            ProjMode::Whnf | ProjMode::No => Ok(None),
            ProjMode::WhnfCore => chk.whnf_core(x, false, false).map(Some),
            ProjMode::AtMostInstances => {
                if matches!(chk.ctx.transparency, T::All | T::Default) {
                    let m = chk.ctx.at_matcher;
                    MetaCtx::with_transparency(chk, T::Instances, m, |chk| chk.whnf(x)).map(Some)
                } else {
                    Ok(None)
                }
            }
        }
    }

    fn beta(&self) -> bool {
        self.beta
    }

    fn iota(&self) -> bool {
        self.iota
    }

    fn proj(&self) -> bool {
        self.proj != ProjMode::No
    }

    fn zeta(&self) -> bool {
        self.zeta
    }

    fn zeta_delta(&self) -> bool {
        self.zeta_delta
    }
}

/// `reduceMatcher? e` on the checker, `e` the application of the matcher `f` to `args`: the
/// matcher's value applied to its parameters, motive and discriminants, then to one free
/// variable per alternative, is reduced by `whnfMatcher` (`whnf`, with `canUnfoldAtMatcher` at
/// the reducible transparencies); a result headed by an alternative's variable selects it.
/// `None`: a partial application, or stuck. Not mirrored yet: `unfoldNestedDIte` of the
/// matcher's value at the reducible transparencies.
fn reduce_matcher(
    chk: &mut slean_kernel::Checker<'_, MetaCtx>,
    f: ExprId,
    args: &[ExprId],
    info: &lean_types::lean::meta::r#match::matcher_info::MatcherInfo,
) -> slean_kernel::R<Option<ExprId>> {
    use crate::basic::TransparencyMode as T;
    let small = |n: &lean_obj::Nat| n.to_small().unwrap_or(usize::MAX);
    let num_params = small(info.num_params());
    let num_discrs = small(info.num_discrs());
    // `info.numAlts`.
    let num_alts = info.alt_infos().len();
    let prefix = num_params + 1 + num_discrs;
    if args.len() < prefix.saturating_add(num_alts) {
        return Ok(None);
    }
    let partial = chk.st.mk_apps(f, &args[..prefix]);
    let Some(aux) = chk.unfold_head_definition(partial) else {
        return Ok(None);
    };
    let mut ty = chk.infer(aux)?;
    let mut hs = Vec::with_capacity(num_alts);
    for _ in 0..num_alts {
        let t = chk.whnf(ty)?;
        let TExprView::Pi(n, dom, body, bi) = chk.st.expr_view(t) else {
            return Ok(None);
        };
        let k = chk.ctx.fvars.len() as u32;
        chk.ctx.fvars.push(LocalDecl {
            name: n,
            ty: dom,
            value: None,
            bi,
        });
        let h = chk.st.mk_fvar(FVarId(FOREIGN_FVAR | k));
        hs.push(h);
        ty = chk.instantiate_body(body, h);
    }
    let app = chk.st.mk_apps(aux, &hs);
    let t = chk.ctx.transparency;
    let at_matcher = chk.ctx.at_matcher || matches!(t, T::Reducible | T::Instances | T::Implicit);
    let r = MetaCtx::with_transparency(chk, t, at_matcher, |chk| chk.whnf(app))?;
    let mut rargs = Vec::new();
    let rf = chk.st.app_spine(r, &mut rargs);
    for (j, h) in hs.iter().enumerate() {
        if rf == *h {
            let res = chk.st.mk_apps(args[prefix + j], &rargs);
            return Ok(Some(chk.st.mk_apps(res, &args[prefix + num_alts..])));
        }
    }
    Ok(None)
}

/// `whnf e`, shadowed: `f` is the real call.
pub fn whnf(
    m: &mut MetaM<'_>,
    e: Expr,
    f: impl FnOnce(&mut MetaM<'_>, Expr) -> crate::imports::MetaResult<Expr>,
) -> crate::imports::MetaResult<Expr> {
    if !enabled() {
        return f(m, e);
    }
    shadowed(m, e, Class::Whnf, f)
}

/// `whnfCore e`, shadowed: `f` is the real call (Step 3 Phase 3.1.a).
pub fn whnf_core(
    m: &mut MetaM<'_>,
    e: Expr,
    f: impl FnOnce(&mut MetaM<'_>, Expr) -> crate::imports::MetaResult<Expr>,
) -> crate::imports::MetaResult<Expr> {
    if !core_enabled() {
        return f(m, e);
    }
    shadowed(m, e, Class::WhnfCore, f)
}

/// The outermost shadowed call (of either class) is redone; nested ones run as they are.
fn shadowed(
    m: &mut MetaM<'_>,
    e: Expr,
    class: Class,
    f: impl FnOnce(&mut MetaM<'_>, Expr) -> crate::imports::MetaResult<Expr>,
) -> crate::imports::MetaResult<Expr> {
    let d = DEPTH.with(|d| {
        let v = d.get();
        d.set(v + 1);
        v
    });
    struct Leave;
    impl Drop for Leave {
        fn drop(&mut self) {
            DEPTH.with(|d| d.set(d.get() - 1));
        }
    }
    let _leave = Leave;
    if d > 0 {
        return f(m, e);
    }
    if e.has_expr_mvar() || e.has_level_mvar() {
        with_stats(|s| s[class as usize].skipped += 1);
        return f(m, e);
    }
    let input = e.clone();
    let t0 = std::time::Instant::now();
    let r = f(m, e);
    let obj_ns = t0.elapsed().as_nanos() as u64;
    if let Ok(out) = &r {
        // Nothing the shadow reads is a read of the elaboration (slean-record, spec 030).
        slean_record::unrecorded(|| shadow(m, class, &input, out, obj_ns));
    }
    r
}

fn shadow(m: &MetaM<'_>, class: Class, input: &Expr, out: &Expr, obj_ns: u64) {
    use lean_types::lean::meta::basic::ConfigWithKeyApi as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    // A custom `canUnfold?` predicate is a Lean closure in `MetaM`: the checker cannot ask it.
    let custom = slean_version::if_else_ge_4_34!({
        m.context().custom_can_unfold_predicate_q().get().is_some()
    } else {
        m.context().can_unfold_q().get().is_some()
    });
    if custom {
        with_stats(|s| s[class as usize].skipped_custom += 1);
        return;
    }
    let kenv = m.inner().with_state(|s| {
        // `Environment.base.private`: the kernel environment of everything this branch added.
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
    let cfg = m.context().keyed_config().config();
    // Configurations the checker has no switch for: no beta or iota, another projection
    // reduction.
    use lean_types::lean::meta::basic::ProjReductionKind as PK;
    let proj = cfg.proj();
    let at_matcher = slean_version::if_else_ge_4_34!({
        cfg.can_unfold_predicate_config()
    } else {
        false
    });
    let ctx = MetaCtx {
        fvars: Vec::new(),
        zeta: cfg.zeta(),
        zeta_delta: cfg.zeta_delta(),
        env: m.with_env_ref(|e| e.clone()),
        transparency: cfg.transparency(),
        at_matcher,
        proj: match proj {
            PK::No => ProjMode::No,
            PK::Yes => ProjMode::WhnfCore,
            PK::YesWithDeltaI => ProjMode::AtMostInstances,
            _ => ProjMode::Whnf,
        },
        beta: cfg.beta(),
        iota: cfg.iota(),
        names: RefCell::new(FxHashMap::default()),
        unfold: RefCell::new(FxHashMap::default()),
    };
    let lctx = m.lctx().clone();
    let samples = samples_enabled();
    // A constant Meta's environment has that its kernel environment lacks (this file's, not
    // checked yet) is decoded from Meta's.
    let menv = ctx.env.clone();
    let fallback = move |n: &Obj| -> Option<Obj> {
        slean_env::environment::find(&menv, <Name as Value>::cast_ref(n), false)
            .map(|c| c.into_obj())
    };
    let outcome = slean_kernel_lean::nbe_bridge::with_meta_checker(&kenv, &fallback, ctx, |chk| {
        let t0 = std::time::Instant::now();
        let mut dec = Dec::new(&lctx);
        let Some(id) = dec.expr(&mut chk.st, input.as_obj()) else {
            return Outcome::Skipped;
        };
        let Some(rid) = dec.expr(&mut chk.st, out.as_obj()) else {
            return Outcome::Skipped;
        };
        let Some(decls) = dec.decls(&mut chk.st) else {
            return Outcome::Skipped;
        };
        chk.ctx.fvars = decls;
        let decode_ns = t0.elapsed().as_nanos() as u64;
        let t1 = std::time::Instant::now();
        let res = match class {
            Class::Whnf => chk.whnf(id),
            Class::WhnfCore => chk.whnf_core(id, false, false),
        };
        let native_ns = t1.elapsed().as_nanos() as u64;
        match res {
            Ok(x) if x == rid => Outcome::Agree {
                decode_ns,
                native_ns,
            },
            Ok(x) => Outcome::Differ {
                decode_ns,
                sample: samples.then(|| {
                    format!(
                        "IN {} | REAL {} | NATIVE {}",
                        clip(chk.pp(id)),
                        clip(chk.pp(rid)),
                        clip(chk.pp(x))
                    )
                }),
            },
            Err(_) => Outcome::Declined { decode_ns },
        }
    });
    with_stats(|all| {
        let s = &mut all[class as usize];
        s.obj_all_ns += obj_ns;
        match outcome {
            Outcome::Agree {
                decode_ns,
                native_ns,
            } => {
                s.agree += 1;
                s.obj_ns += obj_ns;
                s.native_ns += native_ns;
                s.decode_ns += decode_ns;
            }
            Outcome::Differ { decode_ns, sample } => {
                s.differ += 1;
                s.decode_ns += decode_ns;
                let h = head_name(input);
                let seen = s
                    .heads
                    .get_or_insert_default()
                    .entry(h.clone())
                    .or_insert(0);
                *seen += 1;
                if let Some(x) = sample
                    && *seen <= 3
                    && s.samples.len() < 80
                {
                    s.samples.push(format!("{h}: {x}"));
                }
            }
            Outcome::Declined { decode_ns } => {
                s.declined += 1;
                s.decode_ns += decode_ns;
            }
            Outcome::Skipped => s.skipped += 1,
        }
        let now = std::time::Instant::now();
        if s.last.is_none_or(|t| now.duration_since(t).as_secs() >= 10) {
            s.last = Some(now);
            report(s);
        }
    });
}

/// At most 400 characters of `s`.
fn clip(mut s: String) -> String {
    if s.len() > 400 {
        let mut k = 400;
        while !s.is_char_boundary(k) {
            k -= 1;
        }
        s.truncate(k);
        s.push('…');
    }
    s
}

enum Outcome {
    Agree {
        decode_ns: u64,
        native_ns: u64,
    },
    Differ {
        decode_ns: u64,
        sample: Option<String>,
    },
    Declined {
        decode_ns: u64,
    },
    Skipped,
}

/// The name of `e`'s head constant, or its kind.
fn head_name(e: &Expr) -> String {
    let mut x = e;
    loop {
        match x.view() {
            ExprView::App { r#fn, .. } => x = r#fn,
            ExprView::Const { decl_name, .. } => return name_string(decl_name),
            ExprView::Fvar { .. } => return "<fvar>".to_string(),
            ExprView::Proj { .. } => return "<proj>".to_string(),
            ExprView::Lam { .. } => return "<lam>".to_string(),
            ExprView::LetE { .. } => return "<let>".to_string(),
            ExprView::Mdata { expr, .. } => x = expr,
            _ => return "<other>".to_string(),
        }
    }
}

/// `n` dotted.
fn name_string(n: &Name) -> String {
    match n.view() {
        NameView::Anonymous => String::new(),
        NameView::Str { pre, str: s } => {
            let p = name_string(pre);
            if p.is_empty() {
                s.as_str().to_string()
            } else {
                format!("{p}.{}", s.as_str())
            }
        }
        NameView::Num { pre, i } => format!("{}.{}", name_string(pre), i.to_u64().unwrap_or(0)),
    }
}

/// Decoding into a checker's overlay: Lean's terms by address (within one call), free variables
/// as foreign ones numbered in order, with their declarations decoded on request.
struct Dec<'l> {
    lctx: &'l lean_types::lean::local_context::LocalContext,
    names: FxHashMap<usize, NameId>,
    levels: FxHashMap<usize, LevelId>,
    exprs: FxHashMap<usize, ExprId>,
    /// Free variable name (by address) -> index; the variables in order.
    fvars: FxHashMap<usize, u32>,
    fvar_objs: Vec<Obj>,
}

impl<'l> Dec<'l> {
    fn new(lctx: &'l lean_types::lean::local_context::LocalContext) -> Self {
        Dec {
            lctx,
            names: FxHashMap::default(),
            levels: FxHashMap::default(),
            exprs: FxHashMap::default(),
            fvars: FxHashMap::default(),
            fvar_objs: Vec::new(),
        }
    }

    fn name(&mut self, st: &mut Local<'_>, n: &Obj) -> NameId {
        if let Some(&id) = self.names.get(&n.addr()) {
            return id;
        }
        let nn = <Name as Value>::cast_ref(n);
        let id = match nn.view() {
            NameView::Anonymous => NameId::ANONYMOUS,
            NameView::Str { pre, str: s } => {
                let p = self.name(st, pre.as_obj());
                let sid = st.intern_str(s.as_str());
                st.intern_name(TNameView::Str(p, sid))
            }
            NameView::Num { pre, i } => {
                let p = self.name(st, pre.as_obj());
                st.intern_name(TNameView::Num(p, i.to_u64().unwrap_or(u64::MAX)))
            }
        };
        self.names.insert(n.addr(), id);
        id
    }

    fn level(&mut self, st: &mut Local<'_>, l: &Level) -> LevelId {
        if let Some(&id) = self.levels.get(&l.as_obj().addr()) {
            return id;
        }
        let v = match l.view() {
            LevelView::Zero => TLevelView::Zero,
            LevelView::Succ { a0 } => TLevelView::Succ(self.level(st, a0)),
            LevelView::Max { a0, a1 } => {
                let (a, b) = (self.level(st, a0), self.level(st, a1));
                TLevelView::Max(a, b)
            }
            LevelView::Imax { a0, a1 } => {
                let (a, b) = (self.level(st, a0), self.level(st, a1));
                TLevelView::IMax(a, b)
            }
            LevelView::Param { a0 } => TLevelView::Param(self.name(st, a0.as_obj())),
            LevelView::Mvar { a0 } => TLevelView::MVar(self.name(st, a0.as_obj())),
        };
        let id = st.intern_level(v);
        self.levels.insert(l.as_obj().addr(), id);
        id
    }

    /// The term, children first (an explicit stack); `None` on a free variable missing from the
    /// local context.
    fn expr(&mut self, st: &mut Local<'_>, root: &Obj) -> Option<ExprId> {
        if let Some(&id) = self.exprs.get(&root.addr()) {
            return Some(id);
        }
        let mut stack: Vec<(&Obj, bool)> = vec![(root, false)];
        let mut done: Vec<ExprId> = Vec::new();
        while let Some((o, expanded)) = stack.pop() {
            let e = <Expr as Value>::cast_ref(o);
            if !expanded {
                if let Some(&id) = self.exprs.get(&o.addr()) {
                    done.push(id);
                    continue;
                }
                stack.push((o, true));
                match e.view() {
                    ExprView::App { r#fn, arg } => {
                        stack.push((arg.as_obj(), false));
                        stack.push((r#fn.as_obj(), false));
                    }
                    ExprView::Lam {
                        binder_type, body, ..
                    }
                    | ExprView::ForallE {
                        binder_type, body, ..
                    } => {
                        stack.push((body.as_obj(), false));
                        stack.push((binder_type.as_obj(), false));
                    }
                    ExprView::LetE {
                        r#type,
                        value,
                        body,
                        ..
                    } => {
                        stack.push((body.as_obj(), false));
                        stack.push((value.as_obj(), false));
                        stack.push((r#type.as_obj(), false));
                    }
                    ExprView::Mdata { expr, .. } => stack.push((expr.as_obj(), false)),
                    ExprView::Proj { r#struct, .. } => stack.push((r#struct.as_obj(), false)),
                    _ => {}
                }
                continue;
            }
            let pop = |done: &mut Vec<ExprId>, n: usize| -> [ExprId; 3] {
                let base = done.len() - n;
                let mut k = [ExprId::NONE; 3];
                k[..n].copy_from_slice(&done[base..]);
                done.truncate(base);
                k
            };
            let v = match e.view() {
                ExprView::Bvar { de_bruijn_index } => {
                    TExprView::BVar(de_bruijn_index.to_u64().unwrap_or(u64::MAX) as u32)
                }
                ExprView::Fvar { fvar_id } => {
                    let k = self.fvar(fvar_id.as_obj())?;
                    TExprView::FVar(FVarId(FOREIGN_FVAR | k))
                }
                ExprView::Mvar { mvar_id } => TExprView::MVar(self.name(st, mvar_id.as_obj())),
                ExprView::Sort { u } => TExprView::Sort(self.level(st, u)),
                ExprView::Const { decl_name, us } => {
                    let n = self.name(st, decl_name.as_obj());
                    let ls: Vec<LevelId> = us.iter().map(|l| self.level(st, l)).collect();
                    TExprView::Const(n, st.intern_levels(&ls))
                }
                ExprView::App { .. } => {
                    let k = pop(&mut done, 2);
                    TExprView::App(k[0], k[1])
                }
                ExprView::Lam {
                    binder_name,
                    binder_info,
                    ..
                }
                | ExprView::ForallE {
                    binder_name,
                    binder_info,
                    ..
                } => {
                    let k = pop(&mut done, 2);
                    let n = self.name(st, binder_name.as_obj());
                    let bi = binder_info_of(binder_info as u8);
                    if matches!(e.view(), ExprView::Lam { .. }) {
                        TExprView::Lam(n, k[0], k[1], bi)
                    } else {
                        TExprView::Pi(n, k[0], k[1], bi)
                    }
                }
                ExprView::LetE {
                    decl_name, nondep, ..
                } => {
                    let k = pop(&mut done, 3);
                    let n = self.name(st, decl_name.as_obj());
                    TExprView::Let(n, k[0], k[1], k[2], nondep)
                }
                ExprView::Lit { a0 } => match a0.view() {
                    lean_types::lean::expr::LiteralView::NatVal { val } => match val.to_u64() {
                        Some(v) => TExprView::NatSmall(v),
                        None => {
                            let limbs = val.limbs().expect("a big numeral's limbs");
                            let id = st.mk_nat_from_limbs(limbs);
                            self.exprs.insert(o.addr(), id);
                            done.push(id);
                            continue;
                        }
                    },
                    lean_types::lean::expr::LiteralView::StrVal { val } => {
                        TExprView::Str(st.intern_str(val.as_str()))
                    }
                },
                // The checker reads through metadata: the map's contents do not matter here.
                ExprView::Mdata { .. } => {
                    let k = pop(&mut done, 1);
                    let m = st.intern_mdata(KVMap(Vec::new()));
                    TExprView::MData(m, k[0])
                }
                ExprView::Proj { type_name, idx, .. } => {
                    let k = pop(&mut done, 1);
                    let s = self.name(st, type_name.as_obj());
                    TExprView::Proj(s, idx.to_u64().unwrap_or(u64::MAX) as u32, k[0])
                }
            };
            let id = st.intern_expr(v);
            self.exprs.insert(o.addr(), id);
            done.push(id);
        }
        done.pop()
    }

    /// The index of free variable `fv` (its name), `None` when the local context lacks it.
    fn fvar(&mut self, fv: &Obj) -> Option<u32> {
        if let Some(&k) = self.fvars.get(&fv.addr()) {
            return Some(k);
        }
        let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(fv);
        self.lctx.fvar_id_to_decl().find(id)?;
        let k = self.fvar_objs.len() as u32;
        self.fvars.insert(fv.addr(), k);
        self.fvar_objs.push(fv.clone());
        Some(k)
    }

    /// The declarations of the free variables decoded so far, and of those their types and
    /// values name, in index order.
    fn decls(&mut self, st: &mut Local<'_>) -> Option<Vec<LocalDecl>> {
        let mut out: Vec<LocalDecl> = Vec::new();
        let mut i = 0;
        while i < self.fvar_objs.len() {
            let fv = self.fvar_objs[i].clone();
            let id = <lean_types::lean::expr::FVarId as Value>::cast_ref(&fv);
            let d = self.lctx.fvar_id_to_decl().find(id)?.clone();
            let decl = match d.view() {
                LocalDeclView::Cdecl {
                    user_name,
                    r#type,
                    bi,
                    ..
                } => LocalDecl {
                    name: self.name(st, user_name.as_obj()),
                    ty: self.expr(st, r#type.as_obj())?,
                    value: None,
                    bi: binder_info_of(bi as u8),
                },
                LocalDeclView::Ldecl {
                    user_name,
                    r#type,
                    value,
                    ..
                } => LocalDecl {
                    name: self.name(st, user_name.as_obj()),
                    ty: self.expr(st, r#type.as_obj())?,
                    value: Some(self.expr(st, value.as_obj())?),
                    bi: TBinderInfo::Default,
                },
            };
            out.push(decl);
            i += 1;
        }
        Some(out)
    }
}

fn binder_info_of(b: u8) -> TBinderInfo {
    match b {
        0 => TBinderInfo::Default,
        1 => TBinderInfo::Implicit,
        2 => TBinderInfo::StrictImplicit,
        _ => TBinderInfo::InstImplicit,
    }
}
