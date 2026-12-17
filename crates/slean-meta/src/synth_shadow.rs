//! LOCAL ONLY, never on main (spec 006 DEC-8, the coordinator's Step 3 guardrail): native type
//! class resolution (slean-meta-arena's `synth`) beside Lean's, on the same questions, with
//! `PELAB_SYNTH_SHADOW=1`. At each outermost `SynthInstance.main` (the new metavariable context
//! depth already entered), the question is decoded into a checker's overlay (the context before
//! the search, its unassigned metavariables, the local instances, the name generator), the
//! native engine runs, and its answer (`AbstractMVarsResult`) and the names it took are compared
//! with Lean's. Nothing is written back.

use super::*;
use lean_types::compat::{CompatTrieView as ObjTrieView, discr_trie_force, discr_trie_view};
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Key as ObjKey, KeyView, Trie};
use slean_meta_arena::discr::{Key, LitKey, TrieSource, TrieView};
use slean_meta_arena::synth::{AbstractResult, InstanceEntry, SynthHost};
use std::collections::HashSet as StdHashSet;
use std::sync::atomic::Ordering::Relaxed;

slean_core::static_name! {
    C_SYNTH = "Meta.synthInstance";
}

/// Whether the harness runs (`PELAB_SYNTH_SHADOW=1`), read once.
pub(crate) fn native() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("PELAB_SYNTH_NATIVE").is_some())
}

pub(crate) fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| {
        std::env::var_os("PELAB_SYNTH_SHADOW").is_some()
            || std::env::var_os("PELAB_SYNTH_NATIVE").is_some()
    })
}

/// The question's type class resolution state the engine reads through [`SynthHost`].
pub(crate) struct SynthState {
    local_insts: Vec<(NameId, ExprId)>,
    scope: std::rc::Rc<[u32]>,
    user_names: FxHashMap<ExprId, NameId>,
    canon: bool,
    env: lean_types::lean::environment::LeanEnvironment,
    erased: Obj,
    exporting: bool,
    tree: Option<InstTree>,
    steps: u64,
    /// Nanoseconds spent in `getUnify` (decoding the instance tree's nodes and walking them).
    getunify_ns: u64,
    /// The cache entries Lean would add that the question computed (funInfo, inferType): what a
    /// flip replays.
    fresh_fun_info: u64,
    fresh_infer: u64,
    /// `synthInstance.maxSize`: a nested resolution's maximum answer size.
    max_size: usize,
    /// The nested resolutions' cache ([`SynthHost::nested_cache`]).
    nested: slean_meta_arena::FxHashMap<slean_meta_arena::synth::NestedKey, Option<AbstractResult>>,
}

/// The instance index's tree, its root decoded once per question, its nodes on request.
pub(crate) struct InstTree {
    /// Lean's tree: the root map is searched with the key encoded (Lean's hash map), decoded
    /// whole only for a star query.
    d: DiscrTree<lean_types::lean::meta::instances::InstanceEntry>,
    root_all: Option<Vec<(Key, Obj)>>,
    unknown_fvars: u32,
}

fn decode_key(
    chk: &mut slean_kernel::Checker<'_, MetaCtx>,
    k: &ObjKey,
    unknown_fvars: &mut u32,
) -> Key {
    match k.view() {
        KeyView::Const { a0, a1 } => {
            let n = chk.ctx.name_id(&mut chk.st, a0);
            Key::Const(n, a1.to_u64().unwrap_or(u64::MAX) as u32)
        }
        KeyView::Fvar { a0, a1 } => {
            let arity = a1.to_u64().unwrap_or(u64::MAX) as u32;
            let pos = chk
                .ctx
                .fvar_objs
                .iter()
                .position(|o| <lean_types::lean::expr::FVarId as Value>::cast_ref(o) == a0);
            let id = match pos {
                Some(i) => chk.st.mk_fvar(FVarId(FOREIGN_FVAR | i as u32)),
                None => {
                    // A free variable the question does not have: a key no term of it gives.
                    *unknown_fvars += 1;
                    chk.st.mk_fvar(FVarId((1 << 29) | *unknown_fvars))
                }
            };
            Key::FVar(id, arity)
        }
        KeyView::Lit { a0 } => match a0.view() {
            lean_types::lean::expr::LiteralView::NatVal { val } => {
                let v = match val.to_u64() {
                    Some(v) => slean_term::BigUint::from(v),
                    None => slean_term::BigUint::parse_bytes(val.to_string().as_bytes(), 10)
                        .unwrap_or_default(),
                };
                Key::Lit(LitKey::Nat(v))
            }
            lean_types::lean::expr::LiteralView::StrVal { val } => {
                Key::Lit(LitKey::Str(chk.st.intern_str(val.as_str())))
            }
        },
        KeyView::Star => Key::Star,
        KeyView::Other => Key::Other,
        KeyView::Arrow => Key::Arrow,
        KeyView::Proj { a0, a1, a2 } => {
            let n = chk.ctx.name_id(&mut chk.st, a0);
            Key::Proj(
                n,
                a1.to_u64().unwrap_or(u64::MAX) as u32,
                a2.to_u64().unwrap_or(u64::MAX) as u32,
            )
        }
    }
}

fn decode_entry(
    chk: &mut slean_kernel::Checker<'_, MetaCtx>,
    e: &lean_types::lean::meta::instances::InstanceEntry,
) -> InstanceEntry {
    use lean_types::lean::meta::instances::InstanceEntryApi as _;
    let (name, num_levels) = match e.val().view() {
        ExprView::Const { decl_name, us } => (
            chk.ctx.name_id(&mut chk.st, decl_name),
            us.iter().count() as u32,
        ),
        _ => panic!("global instance is not a constant"),
    };
    InstanceEntry {
        name,
        num_levels,
        priority: e.priority().to_u64().unwrap_or(u64::MAX) as u32,
        synth_order: e
            .synth_order()
            .iter()
            .map(|n| n.to_u64().unwrap_or(u64::MAX) as u32)
            .collect(),
    }
}

impl InstTree {
    fn new(d: &DiscrTree<lean_types::lean::meta::instances::InstanceEntry>) -> InstTree {
        InstTree {
            d: d.clone(),
            root_all: None,
            unknown_fvars: 0,
        }
    }
}

/// Lean's key for `k` (`None` for a free variable the question did not decode: no root key
/// of Lean's tree is it).
fn encode_key(chk: &slean_kernel::Checker<'_, MetaCtx>, k: &Key) -> Option<ObjKey> {
    use lean_types::lean::expr::{Literal, LiteralApi as _};
    use lean_types::lean::meta::discr_tree::types::KeyApi as _;
    let nat = |n: u32| lean_obj::Nat::small(n as usize);
    Some(match k {
        Key::Const(n, a) => ObjKey::r#const(chk.ctx.name_obj(&chk.st, *n), nat(*a)),
        Key::FVar(x, a) => {
            let TExprView::FVar(FVarId(i)) = chk.st.expr_view(*x) else {
                return None;
            };
            if i & FOREIGN_FVAR == 0 {
                return None;
            }
            let o = chk.ctx.fvar_objs.get((i & !FOREIGN_FVAR) as usize)?;
            ObjKey::fvar(
                <lean_types::lean::expr::FVarId as Value>::cast_ref(o).clone(),
                nat(*a),
            )
        }
        Key::Lit(LitKey::Nat(v)) => ObjKey::lit(Literal::nat_val(lean_obj::Nat::from_limbs(
            &v.to_u64_digits(),
        ))),
        Key::Lit(LitKey::Str(s)) => {
            ObjKey::lit(Literal::str_val(lean_obj::LString::new(chk.st.str(*s))))
        }
        Key::Star => ObjKey::star(),
        Key::Other => ObjKey::other(),
        Key::Arrow => ObjKey::arrow(),
        Key::Proj(n, i, a) => ObjKey::proj(chk.ctx.name_obj(&chk.st, *n), nat(*i), nat(*a)),
    })
}

impl TrieSource<MetaCtx> for InstTree {
    type Node = Obj;
    type Value = InstanceEntry;

    fn root_find(&mut self, chk: &mut slean_kernel::Checker<'_, MetaCtx>, k: &Key) -> Option<Obj> {
        let ok = encode_key(chk, k)?;
        self.d.root().find(&ok).map(|c| c.as_obj().clone())
    }

    fn root_all(&mut self, chk: &mut slean_kernel::Checker<'_, MetaCtx>) -> Vec<(Key, Obj)> {
        if self.root_all.is_none() {
            let mut entries: Vec<(ObjKey, Obj)> = Vec::new();
            self.d
                .root()
                .foldl((), |(), k, c| entries.push((k.clone(), c.as_obj().clone())));
            let mut unknown = self.unknown_fvars;
            let all = entries
                .into_iter()
                .map(|(k, c)| (decode_key(chk, &k, &mut unknown), c))
                .collect();
            self.unknown_fvars = unknown;
            self.root_all = Some(all);
        }
        self.root_all.clone().expect("decoded above")
    }

    fn view(
        &mut self,
        chk: &mut slean_kernel::Checker<'_, MetaCtx>,
        n: &Obj,
    ) -> TrieView<Obj, InstanceEntry> {
        type T = Trie<lean_types::lean::meta::instances::InstanceEntry>;
        let t = discr_trie_force(<T as Value>::cast_ref(n));
        match discr_trie_view(&t) {
            ObjTrieView::Chain { key, child } => {
                let k = decode_key(chk, key, &mut self.unknown_fvars);
                TrieView::Chain(k, child.as_obj().clone())
            }
            ObjTrieView::Node { vs, children } => {
                let vs = vs.iter().map(|e| decode_entry(chk, e)).collect();
                let cs = children
                    .iter()
                    .map(|kc| {
                        let k = decode_key(chk, kc.fst(), &mut self.unknown_fvars);
                        (k, kc.snd().as_obj().clone())
                    })
                    .collect();
                TrieView::Node(vs, cs)
            }
        }
    }
}

fn state<'c>(chk: &'c mut slean_kernel::Checker<'_, MetaCtx>) -> &'c mut SynthState {
    chk.ctx
        .synth
        .as_mut()
        .expect("a type class resolution question")
}

impl SynthHost for MetaCtx {
    fn check_system(chk: &mut slean_kernel::Checker<'_, Self>) -> slean_kernel::R<()> {
        let s = state(chk);
        s.steps += 1;
        if s.steps > 1_000_000 {
            return slean_meta_arena::decline("synth shadow: step budget");
        }
        Ok(())
    }

    fn canon_instances(chk: &mut slean_kernel::Checker<'_, Self>) -> bool {
        state(chk).canon
    }

    fn global_instances(
        chk: &mut slean_kernel::Checker<'_, Self>,
        ty: ExprId,
    ) -> slean_kernel::R<Vec<InstanceEntry>> {
        let mut tree = state(chk).tree.take().expect("the instance tree");
        let t0 = std::time::Instant::now();
        let r = slean_meta_arena::discr::get_unify(chk, &mut tree, ty);
        let s = state(chk);
        s.getunify_ns += t0.elapsed().as_nanos() as u64;
        s.tree = Some(tree);
        if std::env::var_os("PELAB_SYNTH_DEBUG").is_some()
            && let Ok(es) = &r
        {
            let names: Vec<String> = es
                .iter()
                .map(|e| format!("{}@{}", chk.st.name_to_string(e.name), e.priority))
                .collect();
            eprintln!("synth-debug getUnify {} -> {}", chk.pp(ty), names.join(" "));
        }
        r
    }

    fn instance_hidden(chk: &mut slean_kernel::Checker<'_, Self>, name: NameId) -> bool {
        let n = chk.ctx.name_obj(&chk.st, name);
        let s = state(chk);
        crate::imports::name_set_contains(&s.erased, &n)
            || (s.exporting && !crate::imports::environment_contains(&s.env, &n, true))
    }

    fn local_instances<'c>(
        chk: &'c mut slean_kernel::Checker<'_, Self>,
    ) -> &'c mut Vec<(NameId, ExprId)> {
        &mut state(chk).local_insts
    }

    fn scope(chk: &mut slean_kernel::Checker<'_, Self>) -> std::rc::Rc<[u32]> {
        state(chk).scope.clone()
    }

    fn mvar_user_name(chk: &mut slean_kernel::Checker<'_, Self>, m: ExprId) -> NameId {
        state(chk)
            .user_names
            .get(&m)
            .copied()
            .unwrap_or(NameId::ANONYMOUS)
    }

    fn mvar_at_depth(chk: &mut slean_kernel::Checker<'_, Self>, m: ExprId) -> bool {
        let depth = chk.ctx.arena.depth;
        chk.ctx.arena.decl(m).is_some_and(|d| d.depth == depth)
    }

    fn out_level_param_positions(
        chk: &mut slean_kernel::Checker<'_, Self>,
        c: NameId,
    ) -> Option<Vec<u32>> {
        let n = chk.ctx.name_obj(&chk.st, c);
        let pos = slean_env::class::get_out_level_param_positions_q(chk.ctx.env.clone(), &n);
        pos.get().map(|a| {
            a.iter()
                .map(|k| k.to_u64().unwrap_or(u64::MAX) as u32)
                .collect()
        })
    }

    fn max_result_size(chk: &mut slean_kernel::Checker<'_, Self>) -> usize {
        state(chk).max_size
    }

    fn nested_cache<'c>(
        chk: &'c mut slean_kernel::Checker<'_, Self>,
    ) -> &'c mut slean_meta_arena::FxHashMap<
        slean_meta_arena::synth::NestedKey,
        Option<AbstractResult>,
    > {
        &mut state(chk).nested
    }

    fn level_mvar_at_depth(chk: &mut slean_kernel::Checker<'_, Self>, l: LevelId) -> bool {
        chk.ctx.arena.level_depth(l) == chk.ctx.arena.depth
    }
}

// ---------------------------------------------------------------------------------------------
// The comparison.

#[derive(Default)]
struct Counts {
    agree: u64,
    agree_names: u64,
    differ: u64,
    declined: u64,
    skipped: u64,
    obj_ns: u64,
    native_ns: u64,
    decline_reasons: FxHashMap<String, u64>,
    samples: Vec<String>,
}

static COUNTS: std::sync::Mutex<Option<Counts>> = std::sync::Mutex::new(None);
/// Nanoseconds, all questions: decoding and setup, the native engine, its `getUnify` part.
static SETUP_NS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static NATIVE_ALL_NS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static GETUNIFY_NS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static OBJ_ALL_NS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
/// Setup steps (ns): enter, reset, begin, roots, collect, hints, lctx + mvars, mctx, kept, dropped, exit.
static STEP_NS: [std::sync::atomic::AtomicU64; 11] =
    [const { std::sync::atomic::AtomicU64::new(0) }; 11];
static FRESH_FUN_INFO: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static FRESH_INFER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static QUESTIONS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn with_counts(f: impl FnOnce(&mut Counts)) {
    static HOOKED: std::sync::Once = std::sync::Once::new();
    HOOKED.call_once(|| {
        slean_rt::io::at_exit(|| {
            let g = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(c) = g.as_ref() {
                eprintln!(
                    "synth-shadow: agree {} (names too {}), differ {}, declined {}, skipped {}; obj {:.1} ms, native {:.1} ms (agreeing)",
                    c.agree,
                    c.agree_names,
                    c.differ,
                    c.declined,
                    c.skipped,
                    c.obj_ns as f64 / 1e6,
                    c.native_ns as f64 / 1e6
                );
                let mut rs: Vec<_> = c.decline_reasons.iter().collect();
                rs.sort_by(|a, b| b.1.cmp(a.1));
                for (r, n) in rs.iter().take(15) {
                    eprintln!("synth-shadow declined {n}: {r}");
                }
                for s in &c.samples {
                    eprintln!("synth-shadow sample: {s}");
                }
                use std::sync::atomic::Ordering::Relaxed;
                eprintln!(
                    "synth-shadow time (all questions): obj {:.1} ms, setup {:.1} ms, native {:.1} ms (getUnify {:.1} ms)",
                    OBJ_ALL_NS.load(Relaxed) as f64 / 1e6,
                    SETUP_NS.load(Relaxed) as f64 / 1e6,
                    NATIVE_ALL_NS.load(Relaxed) as f64 / 1e6,
                    GETUNIFY_NS.load(Relaxed) as f64 / 1e6
                );
                let ms = |i: usize| STEP_NS[i].load(Relaxed) as f64 / 1e6;
                eprintln!(
                    "synth-shadow setup steps: enter {:.1}, reset {:.1}, begin {:.1}, roots {:.1}, collect {:.1}, hints {:.1}, lctx+mvars {:.1}, mctx {:.1}, exit {:.1} ms; kept {} dropped {}",
                    ms(0), ms(1), ms(2), ms(3), ms(4), ms(5), ms(6), ms(7), ms(10),
                    STEP_NS[8].load(Relaxed), STEP_NS[9].load(Relaxed)
                );
                eprintln!(
                    "synth-shadow replay: {} questions, fresh funInfo {} inferType {}",
                    QUESTIONS.load(Relaxed),
                    FRESH_FUN_INFO.load(Relaxed),
                    FRESH_INFER.load(Relaxed)
                );
            }
        })
    });
    let mut g = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
    f(g.get_or_insert_with(Counts::default))
}

/// Runs the native engine on the question Lean's `SynthInstance.main ty maxResultSize` just
/// answered (`result`), from the metavariable context and name generator it started from.
#[allow(clippy::too_many_arguments)]
pub(crate) fn shadow(
    m: &mut MetaM<'_>,
    ty: &Expr,
    max_result_size: usize,
    before: lean_types::lean::metavar_context::MetavarContext,
    ngen_before: lean_types::init::meta_types::NameGenerator,
    want: Want<'_>,
    obj_ns: u64,
    caches: LeanCaches,
) -> Option<Native> {
    use lean_types::init::meta_types::NameGeneratorApi as _;
    use lean_types::lean::meta::basic::AbstractMVarsResultApi as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    // Traces and diagnostics are the Obj engine's own (the native one has none).
    if slean_core::rt::trace::is_tracing_enabled_for(m.inner(), C_SYNTH.get())
        || m.inner().is_diagnostics_enabled()
    {
        with_counts(|c| c.skipped += 1);
        return None;
    }
    let custom = slean_version::if_else_ge_4_34!({
        m.context().custom_can_unfold_predicate_q().get().is_some()
    } else {
        m.context().can_unfold_q().get().is_some()
    });
    if custom {
        with_counts(|c| c.skipped += 1);
        return None;
    }
    let ngen_after = m.inner().with_state(|s| s.ngen().idx().clone());
    let globals = match crate::imports::get_global_instances_index(m.inner_mut()) {
        Ok(g) => g,
        Err(_) => {
            with_counts(|c| c.skipped += 1);
            return None;
        }
    };
    let erased = match crate::imports::get_erased_instances(m.inner_mut()) {
        Ok(e) => e,
        Err(_) => {
            with_counts(|c| c.skipped += 1);
            return None;
        }
    };
    let (canon_name, canon_default) = crate::imports::canon_instances_option();
    let canon =
        slean_data::data::options::get_bool(&m.inner().options(), &canon_name, canon_default);
    let env = m.env();
    let exporting = env.is_exporting();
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
    let mut ctx = new_meta_ctx(m);
    let lctx = m.lctx().clone();
    let local_insts: Vec<(Name, Expr)> = m
        .local_instances()
        .iter()
        .map(|li| (li.class_name().clone(), li.fvar().clone()))
        .collect();
    ctx.lean_caches = Some(Box::new(caches));
    ctx.synth = Some(Box::new(SynthState {
        local_insts: Vec::new(),
        scope: Default::default(),
        user_names: FxHashMap::default(),
        canon,
        env: env.clone(),
        erased,
        exporting,
        tree: None,
        steps: 0,
        getunify_ns: 0,
        fresh_fun_info: 0,
        fresh_infer: 0,
        max_size: {
            let (name, default) = crate::imports::synth_instance_max_size_option();
            slean_data::data::options::get_nat(&m.inner().options(), &name, default as u64)
                .to_u64()
                .map_or(usize::MAX, |v| v as usize)
        },
        nested: slean_meta_arena::FxHashMap::default(),
    }));
    let menv = ctx.env.clone();
    let fallback = move |n: &Obj| -> Option<Obj> {
        slean_env::environment::find(&menv, <Name as Value>::cast_ref(n), false)
            .map(|c| c.into_obj())
    };
    enum Out {
        Agree(bool, u64),
        Differ(String),
        Declined(String),
        Skipped,
    }
    OBJ_ALL_NS.fetch_add(obj_ns, std::sync::atomic::Ordering::Relaxed);
    let setup_t0 = std::time::Instant::now();
    // The arena and the decoder's records, shared with the isDefEq shadow on this thread.
    let mut persist = PERSIST
        .with(|p| p.borrow_mut().take())
        .unwrap_or_else(|| Persist {
            arena: Default::default(),
            dec: Dec::new(lctx.clone()),
            session: None,
        });
    let Persist {
        arena,
        dec: pdec,
        session,
    } = &mut persist;
    // The native answer, encoded, and the generator's index after it (when promoted).
    let mut promoted: Option<(
        Option<lean_types::lean::meta::basic::AbstractMVarsResult>,
        u64,
    )> = None;
    let mut promoted_stuck = false;
    let mut exit_t0: Option<std::time::Instant> = None;
    let mut too_big = false;
    let out = slean_kernel_lean::nbe_bridge::with_persistent_meta_checker(
        &kenv,
        &fallback,
        arena,
        ctx,
        |chk, kept| {
            STEP_NS[0].fetch_add(setup_t0.elapsed().as_nanos() as u64, Relaxed);
            STEP_NS[if kept { 8 } else { 9 }].fetch_add(1, Relaxed);
            let t = std::time::Instant::now();
            if !kept {
                *pdec = Dec::new(lctx.clone());
                // The isDefEq shadow's session was on the emptied overlay.
                *session = None;
            }
            let dec = &mut *pdec;
            let mut moved = false;
            let mut ran = false;
            let out = (|| {
                STEP_NS[1].fetch_add(t.elapsed().as_nanos() as u64, Relaxed);
                let t = std::time::Instant::now();
                dec.begin(lctx.clone(), Some(before.clone()));
                STEP_NS[2].fetch_add(t.elapsed().as_nanos() as u64, Relaxed);
                let t = std::time::Instant::now();
                let Some(tid) = dec.expr(&mut chk.st, ty.as_obj()) else {
                    return Out::Skipped;
                };
                let mut li = Vec::new();
                for (c, fv) in &local_insts {
                    let Some(fid) = dec.expr(&mut chk.st, fv.as_obj()) else {
                        return Out::Skipped;
                    };
                    let cid = chk.ctx.name_id(&mut chk.st, c);
                    li.push((cid, fid));
                }
                let mut roots = vec![tid];
                roots.extend(li.iter().map(|&(_, f)| f));
                STEP_NS[3].fetch_add(t.elapsed().as_nanos() as u64, Relaxed);
                let t = std::time::Instant::now();
                if dec.collect(&mut chk.st, &roots).is_none() {
                    return Out::Skipped;
                }
                // The unification hints' tree.
                STEP_NS[4].fetch_add(t.elapsed().as_nanos() as u64, Relaxed);
                let t = std::time::Instant::now();
                chk.ctx.hints = Some(crate::unification_hint::recorded_hints_tree(&chk.ctx.env));
                STEP_NS[5].fetch_add(t.elapsed().as_nanos() as u64, Relaxed);
                let t = std::time::Instant::now();
                // The question's local context, ordered as Lean's (the decoded free variables numbered
                // as decoded, the others after them): new metavariables of the ambient context get it.
                let scope = dec.lctx_list(&mut chk.st, &lctx);
                let mut mdecls = Vec::with_capacity(dec.mvars.len());
                let mut ids = Vec::new();
                let mut user_names = FxHashMap::default();
                for i in std::mem::take(&mut dec.mvars) {
                    let mlctx = dec.lctx_list(&mut chk.st, &i.lctx);
                    let mscope = mlctx.iter().copied().collect();
                    if let Some(d) = crate::meta_basic::mctx_find_decl(&before, &i.id) {
                        use lean_types::lean::metavar_context::MetavarDeclApi as _;
                        let un = chk.ctx.name_id(&mut chk.st, d.user_name());
                        user_names.insert(i.term, un);
                    }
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
                STEP_NS[6].fetch_add(t.elapsed().as_nanos() as u64, Relaxed);
                let t = std::time::Instant::now();
                let ldecls = std::mem::take(&mut dec.lmvars)
                    .into_iter()
                    .map(|i| slean_meta_arena::LMVarDecl {
                        level: i.level,
                        depth: i.depth,
                    })
                    .collect();
                let (depth, level_assign_depth) = (
                    before.depth().to_u64().unwrap_or(0) as u32,
                    before.level_assign_depth().to_u64().unwrap_or(0) as u32,
                );
                // The decoder's tables lent to the checker (after the last `lctx_list`).
                dec.fvar_decls.resize(dec.fvar_objs.len(), None);
                chk.ctx.fvars = std::mem::take(&mut dec.fvar_decls);
                chk.ctx.fvar_objs = std::mem::take(&mut dec.fvar_objs);
                moved = true;
                ran = true;
                // The previous question's session (the loader's constants, the names, closed
                // FunInfos) continues while Meta's environment is the same.
                if let Some(prev) = session.take()
                    && prev.env == chk.ctx.env.as_obj().addr()
                {
                    prev.put(chk);
                }
                chk.ctx.arena = slean_meta_arena::MCtx::new(
                    depth,
                    level_assign_depth,
                    mdecls,
                    ldecls,
                    std::mem::take(&mut dec.eassigned),
                    std::mem::take(&mut dec.lassigned),
                );
                chk.ctx.mvar_ids = ids;
                // The context new metavariables of `isDefEqBinding`'s and the hints' telescopes extend.
                chk.ctx.arena.base_lctx = scope.clone();
                let prefix = chk.ctx.name_id(&mut chk.st, ngen_before.name_prefix());
                chk.ctx.arena.ngen = slean_meta_arena::NameGen {
                    prefix,
                    idx: ngen_before.idx().to_u64().unwrap_or(0),
                };
                STEP_NS[7].fetch_add(t.elapsed().as_nanos() as u64, Relaxed);
                let tree = InstTree::new(&globals);
                {
                    let s = state(chk);
                    s.local_insts = li;
                    s.scope = scope;
                    s.user_names = user_names;
                    s.tree = Some(tree);
                }
                SETUP_NS.fetch_add(
                    setup_t0.elapsed().as_nanos() as u64,
                    std::sync::atomic::Ordering::Relaxed,
                );
                let t0 = std::time::Instant::now();
                let debug = std::env::var_os("PELAB_SYNTH_DEBUG").is_some();
                let (r, steps) = if debug {
                    slean_meta_arena::with_trace(
                        std::env::var("PELAB_SYNTH_DEBUG_LINES")
                            .ok()
                            .and_then(|v| v.parse().ok())
                            .unwrap_or(300),
                        || slean_meta_arena::synth::main(chk, tid, max_result_size),
                    )
                } else {
                    (
                        slean_meta_arena::synth::main(chk, tid, max_result_size),
                        Vec::new(),
                    )
                };
                let steps = steps.join("\n    ");
                let native_ns = t0.elapsed().as_nanos() as u64;
                NATIVE_ALL_NS.fetch_add(native_ns, std::sync::atomic::Ordering::Relaxed);
                GETUNIFY_NS.fetch_add(state(chk).getunify_ns, std::sync::atomic::Ordering::Relaxed);
                FRESH_FUN_INFO.fetch_add(
                    state(chk).fresh_fun_info,
                    std::sync::atomic::Ordering::Relaxed,
                );
                FRESH_INFER.fetch_add(state(chk).fresh_infer, std::sync::atomic::Ordering::Relaxed);
                QUESTIONS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let r = match r {
                    Ok(r) => r,
                    Err(e) => {
                        if slean_meta_arena::is_stuck(&e) {
                            match want {
                                Want::Promote => {
                                    promoted_stuck = true;
                                    return Out::Agree(true, native_ns);
                                }
                                Want::Stuck => return Out::Agree(true, native_ns),
                                Want::Answer(_) => {}
                            }
                        }
                        if debug && std::env::var_os("PELAB_SYNTH_DEBUG_DECLINES").is_some() {
                            eprintln!(
                                "synth-declined: {} for {}\n    {}",
                                e.msg,
                                clip(chk.pp(tid)),
                                steps
                            );
                        }
                        return Out::Declined(e.msg.clone());
                    }
                };
                let result = match want {
                    Want::Answer(result) => result,
                    Want::Stuck => {
                        return Out::Differ(format!(
                            "{} | LEAN isDefEqStuck | NATIVE answered",
                            clip(chk.pp(tid))
                        ));
                    }
                    Want::Promote => {
                        // The native answer, encoded while the free variables are lent.
                        let Some(enc) = encode_result(chk, &r) else {
                            return Out::Declined("encode: the answer".to_string());
                        };
                        promoted = Some((enc, chk.ctx.arena.ngen.idx));
                        return Out::Agree(true, native_ns);
                    }
                };
                if moved {
                    // The decoder's tables back before decoding Lean's answer.
                    dec.fvar_objs = std::mem::take(&mut chk.ctx.fvar_objs);
                    dec.fvar_decls = std::mem::take(&mut chk.ctx.fvars);
                    dec.fvar_decls.truncate(dec.fvar_objs.len());
                    moved = false;
                }
                let names_agree = Some(chk.ctx.arena.ngen.idx) == ngen_after.to_u64();
                if !names_agree && std::env::var_os("PELAB_SYNTH_DEBUG").is_some() {
                    let base = ngen_before.idx().to_u64().unwrap_or(0);
                    if step_log_on() {
                        eprintln!("synth-lean-steps:\n    {}", step_log_take().join("\n    "));
                    }
                    eprintln!(
                        "synth-names: lean +{} native +{} for {}\n    {}",
                        ngen_after.to_u64().unwrap_or(0).wrapping_sub(base),
                        chk.ctx.arena.ngen.idx.wrapping_sub(base),
                        clip(chk.pp(tid)),
                        if std::env::var_os("PELAB_SYNTH_DEBUG_STEPS").is_some() {
                            steps.as_str()
                        } else {
                            ""
                        }
                    );
                }
                match (result, r) {
                    (None, None) => Out::Agree(names_agree, native_ns),
                    (Some(want), Some(got)) => {
                        let want_expr = dec.expr(&mut chk.st, want.expr().as_obj());
                        let want_params: Vec<NameId> = want
                            .param_names()
                            .iter()
                            .map(|n| chk.ctx.name_id(&mut chk.st, n))
                            .collect();
                        let want_num = want.mvars().len();
                        let ok = want_expr == Some(got.expr)
                            && want_params == got.param_names
                            && want_num == got.num_mvars;
                        if ok {
                            Out::Agree(names_agree, native_ns)
                        } else {
                            let diff = want_expr.map_or(String::new(), |w| {
                                let (x, y) = first_diff(chk, w, got.expr);
                                format!(
                                    " | FIRST DIFF lean {} vs native {}",
                                    clip(chk.pp(x)),
                                    clip(chk.pp(y))
                                )
                            });
                            Out::Differ(format!(
                                "{} | LEAN {} | NATIVE {}{diff}{}{}",
                                clip(chk.pp(tid)),
                                want_expr.map_or("?".to_string(), |e| clip(chk.pp(e))),
                                clip(chk.pp(got.expr)),
                                if debug { "\n    " } else { "" },
                                steps
                            ))
                        }
                    }
                    (Some(_), None) => Out::Differ(format!(
                        "{} | LEAN some | NATIVE none{}{}",
                        clip(chk.pp(tid)),
                        if debug { "\n    " } else { "" },
                        steps
                    )),
                    (None, Some(got)) => Out::Differ(format!(
                        "{} | LEAN none | NATIVE {}",
                        clip(chk.pp(tid)),
                        clip(chk.pp(got.expr))
                    )),
                }
            })();
            if moved {
                // The decoder's tables back from the checker (which may have added variables).
                dec.fvar_objs = std::mem::take(&mut chk.ctx.fvar_objs);
                dec.fvar_decls = std::mem::take(&mut chk.ctx.fvars);
                dec.fvar_decls.truncate(dec.fvar_objs.len());
            }
            if ran {
                *session = Some(GlueSession::take(chk));
            }
            too_big =
                chk.st.num_local_exprs() > ARENA_EXPRS_MAX || dec.roots.len() > ARENA_ROOTS_MAX;
            exit_t0 = Some(std::time::Instant::now());
            out
        },
    );
    STEP_NS[10].fetch_add(
        exit_t0.map_or(0, |t: std::time::Instant| t.elapsed().as_nanos() as u64),
        Relaxed,
    );
    if !too_big {
        PERSIST.with(|p| *p.borrow_mut() = Some(persist));
    }
    let _ = AbstractResult::clone;
    let _: Option<StdHashSet<u32>> = None;
    with_counts(|c| match out {
        Out::Agree(names, native_ns) => {
            c.agree += 1;
            if names {
                c.agree_names += 1;
            }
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
        Out::Skipped => c.skipped += 1,
    });
    // The native answer stands for Lean's: its generator continues past the names the engine took.
    if let Some((_, idx)) = &promoted
        && *idx > ngen_after.to_u64().unwrap_or(0)
    {
        let idx = *idx;
        m.inner_mut().state().update(|s| {
            let g = s.ngen().clone().with_idx(lean_obj::Nat::from_u64(idx));
            s.with_ngen(g)
        });
    }
    if promoted_stuck {
        return Some(Native::Stuck);
    }
    promoted.map(|(r, _)| Native::Answer(r))
}

/// Lean's universe level for `l` (the inverse of the decoding: names as Lean's).
fn encode_level(
    chk: &slean_kernel::Checker<'_, MetaCtx>,
    l: LevelId,
) -> lean_types::lean::level::Level {
    use lean_types::lean::level::{Level, LevelApi as _};
    match chk.st.level_view(l) {
        TLevelView::Zero => Level::zero(),
        TLevelView::Succ(a) => Level::succ(encode_level(chk, a)),
        TLevelView::Max(a, b) => Level::max(encode_level(chk, a), encode_level(chk, b)),
        TLevelView::IMax(a, b) => Level::imax(encode_level(chk, a), encode_level(chk, b)),
        TLevelView::Param(n) => Level::param(chk.ctx.name_obj(&chk.st, n)),
        TLevelView::MVar(n) => Level::mvar(lean_types::lean::level::LevelMVarId::mk(
            chk.ctx.name_obj(&chk.st, n),
        )),
    }
}

/// Lean's expression for a function head the FunInfo cache is keyed by: a constant, a decoded
/// free variable or a decoded metavariable (`None` otherwise: Lean's cache cannot hold it).
fn encode_head(chk: &slean_kernel::Checker<'_, MetaCtx>, f: ExprId) -> Option<Expr> {
    match chk.st.expr_view(f) {
        TExprView::Const(c, ls) => {
            let us: Vec<lean_types::lean::level::Level> = chk
                .st
                .levels(ls)
                .iter()
                .map(|&l| encode_level(chk, l))
                .collect();
            Some(Expr::r#const(
                chk.ctx.name_obj(&chk.st, c),
                lean_types::List::from_vec(us),
            ))
        }
        TExprView::FVar(FVarId(i)) if i == slean_meta_arena::synth::WILD_FVAR => {
            use lean_types::lean::expr::FVarIdApi as _;
            Some(Expr::fvar(lean_types::lean::expr::FVarId::mk(Name::str(
                Name::anonymous(),
                lean_obj::LString::new("__wild__"),
            ))))
        }
        TExprView::FVar(FVarId(i)) if i & FOREIGN_FVAR != 0 => {
            let o = chk.ctx.fvar_objs.get((i & !FOREIGN_FVAR) as usize)?;
            Some(Expr::fvar(
                <lean_types::lean::expr::FVarId as Value>::cast_ref(o).clone(),
            ))
        }
        TExprView::MVar(n) => {
            use lean_types::lean::expr::MVarIdApi as _;
            match chk.ctx.mvar_ids.iter().find(|(t, _)| *t == f) {
                Some((_, id)) => Some(Expr::mvar(id.clone())),
                // One the engine made: its name is the generator's.
                None => Some(Expr::mvar(lean_types::lean::expr::MVarId::mk(
                    chk.ctx.name_obj(&chk.st, n),
                ))),
            }
        }
        _ => None,
    }
}

/// [`slean_meta_arena::ArenaCtx::fun_info_cached`] for a type class resolution question: Lean's
/// `getFunInfoNArgs` takes no names when its cache (`Meta.Cache.funInfo`) holds the key, or when
/// the function is a constant without universe metavariables (`realizeValue` computes it in a
/// context of its own).
pub(super) fn fun_info_cached(
    chk: &mut slean_kernel::Checker<'_, MetaCtx>,
    f: ExprId,
    nargs: Option<u32>,
) -> bool {
    if chk.ctx.lean_caches.is_none() {
        return false;
    }
    // `realizeValue`: a constant without universe metavariables whose realizations are enabled
    // (imported, or in `localRealizationCtxMap`) computes it in a context of its own.
    let realize = match chk.st.expr_view(f) {
        TExprView::Const(c, ls)
            if !chk
                .st
                .levels(ls)
                .iter()
                .any(|&l| chk.st.level(l).has_mvar()) =>
        {
            let n = chk.ctx.name_obj(&chk.st, c);
            let s = chk.ctx.lean_caches.as_ref().expect("checked above");
            slean_env::environment::are_realizations_enabled_for_const(&s.env, &n)
        }
        _ => false,
    };
    // Meta's key is the function as it is (a projection, a free variable, ...).
    let Some(e) = encode_expr(chk, f, &mut FxHashMap::default()) else {
        count_fresh(chk, true);
        return realize;
    };
    let t = chk.ctx.transparency as u64;
    let s = chk.ctx.lean_caches.as_ref().expect("checked above");
    let key = lean_types::lean::meta::basic::InfoCacheKey::mk(
        ((s.config_key >> 3) << 3) | t,
        e,
        lean_types::Option::from_option(nargs.map(|n| lean_obj::Nat::small(n as usize))),
    );
    let hit = s.fun_info.find(&key).is_some();
    if !hit {
        count_fresh(chk, true);
    }
    hit || realize
}

/// The first subterms where `a` and `b` differ (walking both in parallel), for the report.
fn first_diff(chk: &slean_kernel::Checker<'_, MetaCtx>, a: ExprId, b: ExprId) -> (ExprId, ExprId) {
    use TExprView as V;
    let children = |e: ExprId| -> Vec<ExprId> {
        match chk.st.expr_view(e) {
            V::App(f, x) => vec![f, x],
            V::Lam(_, d, x, _) | V::Pi(_, d, x, _) => vec![d, x],
            V::Let(_, t, v, x, _) => vec![t, v, x],
            V::MData(_, x) | V::Proj(_, _, x) => vec![x],
            _ => Vec::new(),
        }
    };
    let same_shape = std::mem::discriminant(&chk.st.expr_view(a))
        == std::mem::discriminant(&chk.st.expr_view(b));
    let (ca, cb) = (children(a), children(b));
    if same_shape && !ca.is_empty() && ca.len() == cb.len() {
        for (x, y) in ca.into_iter().zip(cb) {
            if x != y {
                return first_diff(chk, x, y);
            }
        }
    }
    (a, b)
}

/// The configuration key `inferType` runs under from the question's (`withInferTypeConfig`: at
/// least `default` transparency, and beta, iota, zeta, `proj := .yesWithDelta`, `etaStruct :=
/// .all`).
fn infer_type_config_key(m: &MetaM<'_>) -> u64 {
    use lean_types::init::meta_types::{EtaStructMode, TransparencyMode as T};
    use lean_types::lean::meta::basic::ProjReductionKind as PK;
    use lean_types::lean::meta::basic::{ConfigApi as _, ConfigWithKeyApi as _, ContextApi as _};
    let mut cfg = m.context().keyed_config().config().clone();
    if matches!(cfg.transparency(), T::Reducible | T::Instances) {
        cfg = cfg.with_transparency(T::Default);
    }
    let strong = cfg.beta()
        && cfg.iota()
        && cfg.zeta()
        && cfg.zeta_have()
        && cfg.zeta_delta()
        && matches!(cfg.proj(), PK::YesWithDelta)
        && matches!(cfg.eta_struct(), EtaStructMode::All);
    if !strong {
        cfg = cfg
            .with_beta(true)
            .with_iota(true)
            .with_zeta(true)
            .with_zeta_have(true)
            .with_zeta_delta(true)
            .with_proj(PK::YesWithDelta)
            .with_eta_struct(EtaStructMode::All);
    }
    crate::basic_state::config_to_key(&cfg)
}

/// Lean's expression for `e`: names, levels and decoded free variables and metavariables as
/// Lean's (`None` for a term with checker-local free variables or metadata).
fn encode_expr(
    chk: &slean_kernel::Checker<'_, MetaCtx>,
    e: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Expr> {
    use lean_types::lean::expr::{BinderInfo as LBI, ExprApi as _, Literal, LiteralApi as _};
    if let Some(x) = memo.get(&e) {
        return Some(x.clone());
    }
    let bi = |b: TBinderInfo| match b {
        TBinderInfo::Default => LBI::Default,
        TBinderInfo::Implicit => LBI::Implicit,
        TBinderInfo::StrictImplicit => LBI::StrictImplicit,
        TBinderInfo::InstImplicit => LBI::InstImplicit,
    };
    let r = match chk.st.expr_view(e) {
        TExprView::BVar(i) => Expr::bvar(lean_obj::Nat::small(i as usize)),
        TExprView::FVar(_) | TExprView::MVar(_) | TExprView::Const(..) => encode_head(chk, e)?,
        TExprView::Sort(l) => Expr::sort(encode_level(chk, l)),
        TExprView::App(f, a) => Expr::app(encode_expr(chk, f, memo)?, encode_expr(chk, a, memo)?),
        TExprView::Lam(n, d, b, i) => Expr::lam(
            chk.ctx.name_obj(&chk.st, n),
            encode_expr(chk, d, memo)?,
            encode_expr(chk, b, memo)?,
            bi(i),
        ),
        TExprView::Pi(n, d, b, i) => Expr::forall_e(
            chk.ctx.name_obj(&chk.st, n),
            encode_expr(chk, d, memo)?,
            encode_expr(chk, b, memo)?,
            bi(i),
        ),
        TExprView::Let(n, t, v, b, nondep) => Expr::let_e(
            chk.ctx.name_obj(&chk.st, n),
            encode_expr(chk, t, memo)?,
            encode_expr(chk, v, memo)?,
            encode_expr(chk, b, memo)?,
            nondep,
        ),
        TExprView::NatSmall(v) => Expr::lit(Literal::nat_val(lean_obj::Nat::from_u64(v))),
        TExprView::NatBig(n) => {
            let limbs = chk.st.nat(n).to_u64_digits();
            Expr::lit(Literal::nat_val(lean_obj::Nat::from_limbs(&limbs)))
        }
        TExprView::Str(s) => Expr::lit(Literal::str_val(lean_obj::LString::new(chk.st.str(s)))),
        TExprView::Proj(n, i, x) => Expr::proj(
            chk.ctx.name_obj(&chk.st, n),
            lean_obj::Nat::small(i as usize),
            encode_expr(chk, x, memo)?,
        ),
        TExprView::MData(..) => return None,
    };
    memo.insert(e, r.clone());
    Some(r)
}

/// [`slean_meta_arena::ArenaCtx::infer_type_cached`] for a type class resolution question:
/// Lean's `checkInferTypeCache` key for `e` in its inferType cache as the question started.
pub(super) fn infer_type_cached(chk: &mut slean_kernel::Checker<'_, MetaCtx>, e: ExprId) -> bool {
    if chk.ctx.lean_caches.is_none() {
        return false;
    }
    let Some(x) = encode_expr(chk, e, &mut FxHashMap::default()) else {
        return false;
    };
    let s = chk.ctx.lean_caches.as_ref().expect("checked above");
    let key = lean_types::lean::meta::basic::ExprConfigCacheKey::mk(x, s.infer_key);
    let hit = s.infer_cache.find(&key).is_some();
    if !hit {
        count_fresh(chk, false);
    }
    hit
}

/// Lean's Meta caches as a question started (before the call adds to them), with the keys of
/// the question's configuration: a computation Lean answers from them takes no names. Both
/// shadows fill it ([`MetaCtx::lean_caches`]).
pub(crate) struct LeanCaches {
    /// `Meta.Cache.funInfo`, and the question's configuration key.
    fun_info: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
        lean_types::lean::meta::basic::InfoCacheKey,
        lean_types::lean::meta::basic::FunInfo,
    >,
    config_key: u64,
    /// `Meta.Cache.inferType`, and `inferType`'s configuration key (`withInferTypeConfig` of the
    /// question's).
    infer_cache: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
        lean_types::lean::meta::basic::ExprConfigCacheKey,
        Expr,
    >,
    infer_key: u64,
    /// The environment before the call (`areRealizationsEnabledForConst`).
    env: lean_types::lean::environment::LeanEnvironment,
}

impl LeanCaches {
    /// `m`'s caches and configuration keys now (before the call the question shadows).
    pub(crate) fn capture(m: &MetaM<'_>) -> LeanCaches {
        use lean_types::lean::meta::basic::{
            CacheApi as _, ConfigWithKeyApi as _, ContextApi as _, StateApi as _,
        };
        let (fun_info, infer_cache) =
            m.with_state(|s| (s.cache().fun_info().clone(), s.cache().infer_type().clone()));
        LeanCaches {
            fun_info,
            config_key: m.context().keyed_config().key(),
            infer_cache,
            infer_key: infer_type_config_key(m),
            env: m.env(),
        }
    }
}

/// A cache entry Lean adds that the question computed (funInfo or inferType), counted for a type
/// class resolution question (what a flip writes back).
fn count_fresh(chk: &mut slean_kernel::Checker<'_, MetaCtx>, fun_info: bool) {
    if chk.ctx.arena.quiet != 0 {
        return;
    }
    if let Some(s) = chk.ctx.synth.as_mut() {
        if fun_info {
            s.fresh_fun_info += 1;
        } else {
            s.fresh_infer += 1;
        }
    }
}

thread_local! {
    /// Lean's search steps with its name generator's index (PELAB_SYNTH_DEBUG_STEPS), one frame per
    /// search (nested ones included), printed beside the engine's trace when the names differ.
    static STEP_LOG: std::cell::RefCell<Vec<Vec<String>>> = const { std::cell::RefCell::new(Vec::new()) };
    /// The frame of the search that just ended.
    static STEP_LAST: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Whether Lean's search steps are logged.
pub(crate) fn step_log_on() -> bool {
    enabled() && std::env::var_os("PELAB_SYNTH_DEBUG_STEPS").is_some()
}

/// A step of Lean's search ([`STEP_LOG`]).
pub(crate) fn step_log(s: String) {
    STEP_LOG.with(|l| {
        if let Some(f) = l.borrow_mut().last_mut() {
            f.push(s);
        }
    });
}

/// A search starts: a frame of its own.
pub(crate) fn step_log_push() {
    STEP_LOG.with(|l| l.borrow_mut().push(Vec::new()));
}

/// A search ended: its frame kept for the shadow.
pub(crate) fn step_log_pop() {
    let f = STEP_LOG.with(|l| {
        let mut l = l.borrow_mut();
        let f = l.pop().unwrap_or_default();
        // A nested search's steps also go to the enclosing one's, indented.
        if let Some(p) = l.last_mut() {
            p.push("  [nested search]".to_string());
            p.extend(f.iter().map(|s| format!("    {s}")));
        }
        f
    });
    STEP_LAST.with(|l| *l.borrow_mut() = f);
}

pub(crate) fn step_log_take() -> Vec<String> {
    STEP_LAST.with(|l| std::mem::take(&mut *l.borrow_mut()))
}

/// LOCAL debugging: a name Lean's search takes, with its Rust call sites, in the step log.
pub(crate) fn lean_name_site(idx: &lean_obj::Nat) {
    if !step_log_on() || STEP_LOG.with(|l| l.borrow().is_empty()) {
        return;
    }
    let bt = std::backtrace::Backtrace::force_capture().to_string();
    let frames: Vec<String> = bt
        .lines()
        .filter_map(|l| {
            let l = l.trim();
            let f = l.split_once(": ").map(|(_, f)| f)?;
            (f.starts_with("slean_meta::")
                && !f.contains("lean_name_site")
                && !f.contains("mk_fresh")
                && !f.contains("::basic::"))
            .then(|| {
                f.split("::<")
                    .next()
                    .unwrap_or(f)
                    .replace("slean_meta::", "")
            })
        })
        .take(14)
        .collect();
    step_log(format!(
        "  NAME {} at {}",
        idx.to_u64().unwrap_or(0),
        frames.join(" < ")
    ));
}

/// The native answer as Lean's `AbstractMVarsResult` (`None` when a part cannot be encoded).
fn encode_result(
    chk: &slean_kernel::Checker<'_, MetaCtx>,
    r: &Option<AbstractResult>,
) -> Option<Option<lean_types::lean::meta::basic::AbstractMVarsResult>> {
    use lean_types::lean::meta::basic::AbstractMVarsResultApi as _;
    let Some(a) = r else {
        return Some(None);
    };
    let params: Vec<Name> = a
        .param_names
        .iter()
        .map(|&n| chk.ctx.name_obj(&chk.st, n))
        .collect();
    let mut memo = FxHashMap::default();
    let mut mvars = Vec::with_capacity(a.mvars.len());
    for &mv in &a.mvars {
        mvars.push(encode_expr(chk, mv, &mut memo)?);
    }
    let expr = encode_expr(chk, a.expr, &mut memo)?;
    Some(Some(
        lean_types::lean::meta::basic::AbstractMVarsResult::mk(
            lean_obj::LArray::from_vec(params),
            lean_obj::LArray::from_vec(mvars),
            expr,
        ),
    ))
}

/// What Lean's search gave on a question the shadow runs, or `Promote`: the native answer stands
/// (Lean's search runs only where the engine declines).
pub(crate) enum Want<'a> {
    Answer(&'a Option<lean_types::lean::meta::basic::AbstractMVarsResult>),
    /// Lean's search threw `isDefEqStuck`.
    Stuck,
    Promote,
}

/// A promoted question's native outcome.
pub(crate) enum Native {
    Answer(Option<lean_types::lean::meta::basic::AbstractMVarsResult>),
    /// `isDefEqStuck`, thrown as Lean's.
    Stuck,
}

/// Whether `e` is Meta's `isDefEqStuck` exception.
pub(crate) fn is_lean_stuck(e: &lean_types::lean::exception::Exception) -> bool {
    use lean_types::lean::exception::ExceptionView;
    use lean_types::lean::internal_exception_id::InternalExceptionIdApi as _;
    match e.view() {
        ExceptionView::Internal { id, .. } => {
            id.idx()
                == crate::lean_globals::lean::meta::basic::IS_DEF_EQ_STUCK_EXCEPTION_ID
                    .get()
                    .idx()
        }
        _ => false,
    }
}
