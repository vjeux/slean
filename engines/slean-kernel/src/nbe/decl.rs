//! Checking declarations with the evaluation-based checker, and the parallel driver.
//!
//! Axioms, definitions, theorems and opaque constants, of any safety, are checked by [`Vk`].
//! Inductive blocks and quotient constants go to the reference port ([`crate::tc::Checker`]),
//! which each worker keeps next to its [`Vk`]: the evaluation-based checker decides an inductive
//! block's terms for it.

use slean_term::decl::*;
use slean_term::*;

use super::Vk;
use super::value::*;
use crate::env::Env;
use crate::tc::{Checker, Failure, KernelError, R, reject};
use crate::{CheckError, CheckOptions, CheckReport};

/// Options of [`check_export_nbe`] (the same as the reference checker's).
pub type NbeOptions = CheckOptions;

/// Whether `SLEAN_LOG=nbe-stats-decl` asks for the operation counts of each declaration.
fn per_decl_stats() -> bool {
    static S: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *S.get_or_init(|| slean_base::log("nbe-stats-decl").is_some())
}

/// Whether `SLEAN_LOG=nbe-heavy` asks for the declarations after which a worker holds
/// [`heavy_bytes`] or more (spec 014 FR17).
fn heavy_log() -> bool {
    static S: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *S.get_or_init(|| slean_base::log("nbe-heavy").is_some())
}

/// The bytes a worker holds after a check that `SLEAN_LOG=nbe-heavy` reports
/// (`SLEAN_TUNE=nbe-heavy-mib`, default 256 MiB).
fn heavy_bytes() -> usize {
    static S: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *S.get_or_init(|| slean_base::tune::<usize>("nbe-heavy-mib").unwrap_or(256) << 20)
}

/// Whether `SLEAN_DEBUG=decl` asks to print each declaration's type and value (read once:
/// a lookup of the environment per declaration is measurable on Mathlib).
fn debug_decl() -> bool {
    static S: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *S.get_or_init(|| slean_base::debug("decl"))
}

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// Starts checking a declaration with universe parameters `ps`.
    fn begin(&mut self, ps: &[NameId]) {
        let levels: smallvec::SmallVec<[LevelId; 4]> =
            ps.iter().map(|&p| self.st.mk_param(p)).collect();
        self.uparams = self.st.intern_levels(&levels);
        self.uparam_names.clear();
        self.uparam_names.extend_from_slice(ps);
        self.eager = false;
    }

    fn check_header(&mut self, cv: &ConstantVal) -> R<LevelId> {
        // A constant the loader holds is declared already, though the check holds its own copy
        // of the declaration (spec 014 FR20).
        if L::LOADS
            && self.env.get(cv.name).is_none()
            && let Some(loading) = self.loading
        {
            match loading.loader().load(cv.name, &mut self.st) {
                Ok(Some(_)) => {
                    return reject(format!(
                        "constant has already been declared '{}'",
                        self.name_str(cv.name)
                    ));
                }
                Ok(None) => {}
                Err(m) => {
                    return crate::tc::decline(format!(
                        "constant '{}' could not be loaded: {m}",
                        self.name_str(cv.name)
                    ));
                }
            }
        }
        if self.decl(cv.name).is_some() {
            return reject(format!(
                "constant has already been declared '{}'",
                self.name_str(cv.name)
            ));
        }
        for (i, p) in cv.level_params.iter().enumerate() {
            if cv.level_params[..i].contains(p) {
                return reject(format!(
                    "failed to add declaration to environment, duplicate universe level parameter: '{}'",
                    self.name_str(*p)
                ));
            }
        }
        self.check_closed(cv.name, cv.ty)?;
        self.begin(&cv.level_params);
        let s = self.infer(cv.ty, EnvId::EMPTY, Sub::ID, false)?;
        self.ensure_sort(s)
    }

    fn check_closed(&self, n: NameId, e: ExprId) -> R<()> {
        let node = self.ex(e);
        if node.has_mvar() {
            return reject(format!(
                "declaration has metavariables '{}'",
                self.name_str(n)
            ));
        }
        if node.has_fvar() {
            return reject(format!(
                "declaration has free variables '{}'",
                self.name_str(n)
            ));
        }
        if node.loose_bvar_range() > 0 {
            return reject(format!(
                "declaration '{}' has loose bound variables",
                self.name_str(n)
            ));
        }
        Ok(())
    }

    fn check_value(&mut self, cv: &ConstantVal, value: ExprId) -> R<()> {
        self.check_closed(cv.name, value)?;
        let t = self.eval(cv.ty, EnvId::EMPTY, Sub::ID)?;
        let ok = if self.ex(value).kind() == ExprKind::Lam && self.node(t).tag == Tag::Pi {
            super::dbg_scope!(
                self,
                "check-value",
                self.check_lam(value, EnvId::EMPTY, Sub::ID, t)
            )?
        } else {
            let vt = super::dbg_scope!(
                self,
                "infer-value",
                self.infer(value, EnvId::EMPTY, Sub::ID, false)
            )?;
            super::dbg_scope!(self, "value-deq", self.def_eq(vt, t))?
        };
        if !ok {
            return reject(format!(
                "declaration type mismatch, '{}'",
                self.name_str(cv.name)
            ));
        }
        Ok(())
    }

    /// Checks an axiom, safe definition, theorem or safe opaque constant.
    pub(crate) fn check_constant(&mut self, c: &ConstantInfo) -> R<()> {
        let before = per_decl_stats().then_some(self.stats);
        let r = self.check_constant_inner(c);
        if let Some(b) = before {
            let s = self.stats;
            slean_base::logln!(
                "nbe-stats-decl",
                "nbe-decl {} evals {} eval_misses {} new_values {} pushes {} new_envs {} infers {} infer_misses {} def_eqs {} def_eq_misses {} whnfs {} unfolds {}",
                self.name_str(c.cval().name),
                s.evals - b.evals,
                s.eval_misses - b.eval_misses,
                s.new_values - b.new_values,
                s.pushes - b.pushes,
                s.new_envs - b.new_envs,
                s.infers - b.infers,
                s.infer_misses - b.infer_misses,
                s.def_eqs - b.def_eqs,
                s.def_eq_misses - b.def_eq_misses,
                s.whnfs - b.whnfs,
                s.unfolds - b.unfolds,
            );
        }
        if self.debug && !self.debug_unfold_counts.is_empty() {
            let mut counts: Vec<(u64, NameId)> = self
                .debug_unfold_counts
                .drain()
                .map(|(n, k)| (k, n))
                .collect();
            counts.sort_unstable_by(|a, b| b.cmp(a));
            eprintln!("unfolds in {}:", self.name_str(c.cval().name));
            for (k, n) in counts.iter().take(25) {
                eprintln!("  {k:>9}  {}", self.name_str(*n));
            }
        }
        r
    }

    fn check_constant_inner(&mut self, c: &ConstantInfo) -> R<()> {
        match c {
            ConstantInfo::Axiom(a) => {
                self.safety = if a.is_unsafe {
                    DefinitionSafety::Unsafe
                } else {
                    DefinitionSafety::Safe
                };
                self.check_header(&a.cval)?;
                Ok(())
            }
            ConstantInfo::Defn(d) if d.safety != DefinitionSafety::Safe => {
                // Lean adds unsafe and partial definitions with `add_mutual` (spec 014 FR15): the
                // header is checked, the whole block added, then the value checked in the block's
                // safety mode (a partial `_unsafe_rec` calls itself). An export does not say
                // whether Lean added it alone or as a block, so it sees itself and its block: the
                // definitions of `all` of its safety, universe parameters and `all` (Mathlib's
                // `compile_inductive` gives its partial definitions their inductive types' `all`).
                self.safety = d.safety;
                self.check_header(&d.cval)?;
                self.block_defs.clear();
                self.block_defs.push(d.cval.name);
                for &n in &d.all {
                    if n != d.cval.name
                        && let Some(ConstantInfo::Defn(m)) = self.decl_any(n)
                        && m.safety == d.safety
                        && m.cval.level_params == d.cval.level_params
                        && m.all == d.all
                    {
                        self.block_defs.push(n);
                    }
                }
                // What the check learns from the block's visibility and the safety mode is kept
                // for this declaration alone (`Vk::infer_slow`, spec 014 FR20).
                let r = self.check_value(&d.cval, d.value);
                self.block_defs.clear();
                r
            }
            ConstantInfo::Defn(d) => {
                self.safety = DefinitionSafety::Safe;
                self.check_header(&d.cval)?;
                self.check_value(&d.cval, d.value)
            }
            ConstantInfo::Thm(t) => {
                self.safety = DefinitionSafety::Safe;
                let l = self.check_header(&t.cval)?;
                if !crate::level::LevelOps::normalizes_to_zero(&self.st, l) {
                    return reject(format!(
                        "type of theorem '{}' is not a proposition",
                        self.name_str(t.cval.name)
                    ));
                }
                let v = self.theorem_value(t.cval.name, t.value)?;
                self.check_value(&t.cval, v)
            }
            // Checked safe, unsafe or not, as the reference port checks it.
            ConstantInfo::Opaque(o) => {
                self.safety = DefinitionSafety::Safe;
                self.check_header(&o.cval)?;
                self.check_value(&o.cval, o.value)
            }
            _ => reject("internal error: not a constant for the evaluation-based checker"),
        }
    }
}

/// The reference port's inductive blocks ask the evaluation-based checker to type-check
/// their own terms (`Checker::check_inductive_block_with`), in the environment Lean's kernel
/// checks each in: the constants before the block for the types of its types, those and its
/// inductive types for its constructors' types, the whole block for its recursors' types.
/// A term the evaluation-based checker declines on is left to the reference port. The port's
/// terms are copied into this checker's overlay first (an export's are the store's, the same in
/// both).
impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    crate::inductive::BlockChecker for Vk<'_, OVERLAY, FLAT, L>
{
    fn check_block_term(
        &mut self,
        src: &slean_term::Local<'_>,
        e: ExprId,
        lparams: &[NameId],
        vis: crate::inductive::BlockVis,
    ) -> R<bool> {
        self.make_room();
        let Some(e) = self.port_term(src, e) else {
            return Ok(false);
        };
        let lparams = self.port_names(src, lparams);
        let saved = self.block_scope(&lparams, vis);
        let r = self.infer(e, EnvId::EMPTY, Sub::ID, false);
        (self.limit, self.block_types) = saved;
        match r {
            Ok(_) => Ok(true),
            // After a lookup the loader did not answer, a rejection is no verdict (spec 014 FR15).
            Err(err) if err.failure == Failure::Decline || (L::LOADS && self.missed.get()) => {
                // A resource limit, possibly mid-way through an operation: a new session.
                self.reset_session();
                Ok(false)
            }
            Err(err) => Err(err),
        }
    }

    fn begin_block(&mut self, src: &slean_term::Local<'_>, d: &crate::inductive::IndDecl) {
        self.block_safety = if d.is_unsafe {
            DefinitionSafety::Unsafe
        } else {
            DefinitionSafety::Safe
        };
        // A loader's check holds the block as the port has it; an export's environment holds it.
        self.port_block = L::LOADS.then(|| (d.clone(), Vec::new()));
        self.copied_in = u64::MAX;
        self.sync_port(src);
    }

    fn declare_generated(&mut self, src: &slean_term::Local<'_>, generated: &[ConstantInfo]) {
        if let Some((_, g)) = &mut self.port_block {
            *g = generated.to_vec();
            self.copied_in = u64::MAX;
            self.sync_port(src);
        }
    }

    fn params_differ(
        &mut self,
        src: &slean_term::Local<'_>,
        a: ExprId,
        b: ExprId,
        n: usize,
        b_whnf: bool,
        lparams: &[NameId],
        vis: crate::inductive::BlockVis,
    ) -> R<Option<Option<usize>>> {
        self.make_room();
        let (Some(a), Some(b)) = (self.port_term(src, a), self.port_term(src, b)) else {
            return Ok(None);
        };
        let lparams = self.port_names(src, lparams);
        let saved = self.block_scope(&lparams, vis);
        let mut opened: smallvec::SmallVec<[V; 8]> = smallvec::SmallVec::new();
        let r = self.params_differ_walk(a, b, n, b_whnf, &mut opened);
        for &x in opened.iter().rev() {
            self.close(x);
        }
        (self.limit, self.block_types) = saved;
        match r {
            // After a lookup the loader did not answer, a difference is no verdict.
            Ok(Some(_)) if L::LOADS && self.missed.get() => Ok(None),
            Ok(d) => Ok(Some(d)),
            // The terms were checked first: a failure here is a resource limit or a constant
            // out of reach, and the reference port decides.
            Err(_) => {
                self.reset_session();
                Ok(None)
            }
        }
    }
}

/// How deep a term of the reference port's overlay is copied (deeper: the port decides).
const PORT_TERM_DEPTH: usize = 4096;

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// Term `e` of the reference port's overlay `src`, in this checker's (spec 014 FR9); `None`
    /// when it is too deep to copy.
    fn port_term(&mut self, src: &slean_term::Local<'_>, e: ExprId) -> Option<ExprId> {
        if !e.is_local() {
            return Some(e);
        }
        self.sync_port(src);
        self.copier.expr(src, &mut self.st, e, PORT_TERM_DEPTH)
    }

    /// A new session when this one is full, before a block's terms are copied into it.
    fn make_room(&mut self) {
        if self.session_full() {
            self.reset_session();
        }
    }

    /// Names of the reference port's overlay `src`, in this checker's.
    fn port_names(&mut self, src: &slean_term::Local<'_>, ns: &[NameId]) -> Vec<NameId> {
        self.sync_port(src);
        ns.iter()
            .map(|&n| self.copier.name(src, &mut self.st, n))
            .collect()
    }

    /// Copies made in another session are gone, and the port's block is declared again: its
    /// inductive types (for [`crate::inductive::BlockVis::Types`]), or every constant it generated
    /// once it did, at the block's order.
    fn sync_port(&mut self, src: &slean_term::Local<'_>) {
        if self.copied_in == self.epoch {
            return;
        }
        self.copier.clear();
        self.copied_in = self.epoch;
        let Some(loading) = self.loading else {
            return;
        };
        let Some((d, generated)) = self.port_block.take() else {
            return;
        };
        let mut own: Vec<ConstantInfo> = Vec::new();
        if generated.is_empty() {
            let all: Vec<NameId> = d.types.iter().map(|t| t.name).collect();
            for t in &d.types {
                own.push(ConstantInfo::Induct(InductiveVal {
                    cval: ConstantVal {
                        name: t.name,
                        level_params: d.lparams.clone(),
                        ty: t.ty,
                    },
                    num_params: d.nparams,
                    num_indices: 0,
                    all: all.clone(),
                    // Its constructors are not declared yet.
                    ctors: Vec::new(),
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: d.is_unsafe,
                    is_reflexive: false,
                }));
            }
        } else {
            own.extend(
                generated
                    .iter()
                    .filter(|c| matches!(c, ConstantInfo::Induct(_) | ConstantInfo::Ctor(_)))
                    .cloned(),
            );
        }
        for c in own {
            // An environment that holds the block has it as it is.
            if self.env.get(c.name()).is_some() {
                continue;
            }
            if let Some(c) = self.port_constant(src, &c) {
                self.own_consts
                    .insert(c.name(), (loading.hold(c), self.block));
            }
        }
        self.port_block = Some((d, generated));
    }

    /// An inductive type or constructor of the reference port's overlay, in this checker's.
    fn port_constant(
        &mut self,
        src: &slean_term::Local<'_>,
        c: &ConstantInfo,
    ) -> Option<ConstantInfo> {
        let cval = |w: &mut Self, v: &ConstantVal| -> Option<ConstantVal> {
            Some(ConstantVal {
                name: w.copier.name(src, &mut w.st, v.name),
                level_params: v
                    .level_params
                    .iter()
                    .map(|&n| w.copier.name(src, &mut w.st, n))
                    .collect(),
                ty: w.copier.expr(src, &mut w.st, v.ty, PORT_TERM_DEPTH)?,
            })
        };
        Some(match c {
            ConstantInfo::Induct(v) => ConstantInfo::Induct(InductiveVal {
                cval: cval(self, &v.cval)?,
                all: v
                    .all
                    .iter()
                    .map(|&n| self.copier.name(src, &mut self.st, n))
                    .collect(),
                ctors: v
                    .ctors
                    .iter()
                    .map(|&n| self.copier.name(src, &mut self.st, n))
                    .collect(),
                ..v.clone()
            }),
            ConstantInfo::Ctor(v) => ConstantInfo::Ctor(ConstructorVal {
                cval: cval(self, &v.cval)?,
                induct: self.copier.name(src, &mut self.st, v.induct),
                ..v.clone()
            }),
            _ => return None,
        })
    }

    /// Sets up a check of an inductive block's term with universe parameters `lparams`, seeing
    /// the constants `vis` names ([`crate::inductive::BlockChecker`]): the visibility it replaces,
    /// for the caller to put back.
    fn block_scope(&mut self, lparams: &[NameId], vis: crate::inductive::BlockVis) -> (u32, u32) {
        use crate::inductive::BlockVis;
        let k = self.block;
        let (limit, types) = match vis {
            BlockVis::Before => (k, u32::MAX),
            BlockVis::Types => (k, k),
            BlockVis::All => (k.saturating_add(1), u32::MAX),
        };
        let saved = (self.limit, self.block_types);
        self.limit = limit;
        self.block_types = types;
        self.begin(lparams);
        self.safety = self.block_safety;
        if L::LOADS {
            self.missed.set(false);
        }
        saved
    }

    /// [`crate::inductive::BlockChecker::params_differ`]'s walk, the locals it opens pushed on
    /// `opened`.
    fn params_differ_walk(
        &mut self,
        a: ExprId,
        b: ExprId,
        n: usize,
        b_whnf: bool,
        opened: &mut smallvec::SmallVec<[V; 8]>,
    ) -> R<Option<usize>> {
        let mut va = self.eval(a, EnvId::EMPTY, Sub::ID)?;
        let mut vb = self.eval(b, EnvId::EMPTY, Sub::ID)?;
        for i in 0..n {
            va = self.whnf(va)?;
            if b_whnf {
                vb = self.whnf(vb)?;
            }
            // Fewer binders than parameters: the reference port's walk reports it.
            if self.tag(va) != Tag::Pi || self.tag(vb) != Tag::Pi {
                return Ok(None);
            }
            let (da, db) = (self.dom(va)?, self.dom(vb)?);
            if !self.def_eq(db, da)? {
                return Ok(Some(i));
            }
            let x = self.open_local(da, V::NONE);
            opened.push(x);
            va = self.inst(va, x)?;
            vb = self.inst(vb, x)?;
        }
        Ok(None)
    }
}

/// Whether the evaluation-based checker decides a declaration: every axiom, definition, theorem
/// and opaque constant, of any safety (spec 014 FR15). The reference port checks the quotient
/// package's constants, and inductive blocks with the evaluation-based checker deciding their
/// terms (FR9).
fn handled(d: &ExportDecl) -> bool {
    matches!(
        d,
        ExportDecl::Constant(
            ConstantInfo::Axiom(_)
                | ConstantInfo::Defn(_)
                | ConstantInfo::Thm(_)
                | ConstantInfo::Opaque(_)
        )
    )
}

/// One kernel thread: the evaluation-based checker and the reference port.
pub struct Worker<
    'a,
    const OVERLAY: bool = false,
    const FLAT: bool = false,
    L: crate::loader::EnvLoader = crate::loader::NoLoader,
> {
    pub(crate) vk: Vk<'a, OVERLAY, FLAT, L>,
    pub(crate) tc: Checker<'a>,
}

/// Local terms the reference port keeps before starting a new session, at most.
const REF_SESSION_EXPRS: usize = 1 << 22;

/// How many times [`Worker::check_decoded`] checks a declaration again after loading the constants
/// its check looked up unloaded: each time loads at least one more.
const MISSED_RETRIES: u32 = 8;

impl<'a, const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    Worker<'a, OVERLAY, FLAT, L>
{
    /// The local terms past which the worker's reference port starts a new session: four of the
    /// evaluation-based checker's sessions, from 2^20 to [`REF_SESSION_EXPRS`] (spec 014 FR17:
    /// on the RH export, at 2^22 for every worker, each kept a 227 MiB reference overlay).
    fn ref_limit(&self) -> usize {
        (4 * self.vk.session).clamp(1 << 20, REF_SESSION_EXPRS)
    }

    /// The local terms the reference port keeps room for after a session it grew past
    /// [`Worker::ref_limit`].
    fn ref_keep(&self) -> usize {
        self.vk.session.max(1 << 18)
    }

    /// A worker for the declarations of `env` (built by [`crate::build_env`]).
    pub fn new(store: &'a Frozen, env: &'a Env) -> Worker<'a, OVERLAY, FLAT, L> {
        Worker {
            vk: Vk::new(store, env),
            tc: Checker::new(store, env),
        }
    }

    /// [`Worker::new`] over the buffers of an earlier worker ([`Worker::into_buffers`]): a worker
    /// made per declaration (the kernel on `addDecl`, spec 014 FR15) reuses memory the process
    /// already has rather than faulting in fresh pages.
    pub fn with_buffers(
        store: &'a Frozen,
        env: &'a Env,
        buffers: super::Buffers,
    ) -> Worker<'a, OVERLAY, FLAT, L> {
        Worker {
            vk: Vk::with_buffers(store, env, buffers),
            tc: Checker::new(store, env),
        }
    }

    /// [`Worker::with_buffers`] over an environment that holds only some of the constants its
    /// declarations name (spec 014 FR15): a constant `env` does not hold comes from
    /// `loading`, its terms decoded into the worker's overlay the first time a check names it
    /// in a session, with order 0 (visible to every declaration); its reference port loads
    /// from it too ([`crate::Checker::set_loader`]). A rejection after a lookup the loader did
    /// not answer is a decline. The worker reads overlay terms (`OVERLAY`).
    pub fn with_loader(
        store: &'a Frozen,
        env: &'a Env,
        buffers: super::Buffers,
        loading: &'a crate::loader::Loading<L>,
    ) -> Worker<'a, OVERLAY, FLAT, L> {
        assert!(OVERLAY, "a worker with a loader reads overlay terms");
        let mut w = Worker::with_buffers(store, env, buffers);
        w.vk.loading = Some(loading);
        w.tc.set_loader(loading);
        w
    }

    /// The worker's large allocations, for the next worker.
    pub fn into_buffers(self) -> super::Buffers {
        self.vk.into_buffers()
    }

    /// Uses `values` for the theorem values left out of the store (spec 014 FR12).
    pub fn set_theorem_values(&mut self, values: Option<crate::TheoremSource>) {
        self.vk.set_theorem_values(values.clone());
        self.tc.set_theorem_values(values);
    }

    /// Bounds the checks that follow, both checkers' ([`Vk::set_limits`], [`crate::Checker::set_limits`]):
    /// at most `steps` counted steps each, and `cancel` polled; past either, a check declines.
    pub fn set_limits(&mut self, steps: Option<u64>, cancel: Option<fn() -> bool>) {
        self.vk.set_limits(steps, cancel);
        self.tc.set_limits(steps);
    }

    /// Declares the room left on the current thread's stack.
    pub fn set_stack_room(&mut self, bytes: usize) {
        self.vk.set_stack_room(bytes);
        self.tc
            .set_stack_room(bytes.saturating_sub(crate::tc::STACK_MARGIN));
    }

    /// Checks declaration `k` of an export whose constants are all in the environment (or
    /// come from the worker's loader, [`Worker::with_loader`]).
    pub fn check(&mut self, decls: &[ExportDecl], k: usize) -> R<()> {
        crate::decline_if_too_deep(&self.tc.st, &decls[k])?;
        // An export with Lean 4.38's flags (spec 014 FR27): the reference port checks it as
        // Lean 4.38 does.
        if self.tc.env.renovated() {
            self.tc.limit = k as u32;
            return crate::check_decl(&mut self.tc, decls, k);
        }
        if let ExportDecl::Inductive { types, ctors, recs } = &decls[k] {
            // The reference port checks the block; the evaluation-based checker type-checks
            // the block's own terms for it, with its session's caches.
            if self.tc.st.num_local_exprs() > self.ref_limit() {
                // Giving back what a heavy block grew the overlay and caches to (gruszka-verify on
                // FLT: 0.86 GiB held after them).
                self.tc.reset_declaration(self.ref_keep());
            }
            #[cfg(feature = "nbe-stats")]
            let t = std::time::Instant::now();
            self.tc.limit = k as u32;
            self.vk.block = k as u32;
            let r = self
                .tc
                .check_inductive_block_with(types, ctors, recs, Some(&mut self.vk));
            #[cfg(feature = "nbe-stats")]
            {
                self.vk.stats.ref_decls += 1;
                self.vk.stats.ref_ns += t.elapsed().as_nanos() as u64;
            }
            return r;
        }
        if handled(&decls[k]) {
            if self.vk.session_full() {
                self.vk.reset_session();
            }
            self.vk.limit = k as u32;
            let ExportDecl::Constant(c) = &decls[k] else {
                unreachable!()
            };
            if debug_decl() {
                eprintln!("type: {}", self.tc.pp(c.cval().ty));
                if let Some(v) = c.value()
                    && v != ExprId::NONE
                {
                    eprintln!("value: {}", self.tc.pp(v));
                }
            }
            if L::LOADS {
                self.vk.missed.set(false);
            }
            let r = self.vk.check_constant(c);
            // With a loader, a rejection that followed a lookup the loader did not answer is no
            // verdict (spec 014 FR15).
            let r = match r {
                Err(mut e) if L::LOADS && e.failure != Failure::Decline && self.vk.missed.get() => {
                    e.failure = Failure::Decline;
                    Err(e)
                }
                r => r,
            };
            match r {
                // The evaluation-based checker gave up (out of its stack, out of steps or
                // cancelled, [`Worker::set_limits`]): no verdict, and no second checker (vjeux,
                // Dec 17, 2026). The worker's state may be mid-way through an operation, so it
                // starts a new session.
                Err(e) if e.failure == Failure::Decline => {
                    self.vk.reset_session();
                    Err(e)
                }
                r => r,
            }
        } else {
            if self.tc.st.num_local_exprs() > self.ref_limit() {
                // Giving back what a heavy block grew the overlay and caches to (gruszka-verify on
                // FLT: 0.86 GiB held after them).
                self.tc.reset_declaration(self.ref_keep());
            }
            #[cfg(feature = "nbe-stats")]
            let t = std::time::Instant::now();
            let r = crate::check_decl(&mut self.tc, decls, k);
            #[cfg(feature = "nbe-stats")]
            {
                self.vk.stats.ref_decls += 1;
                self.vk.stats.ref_ns += t.elapsed().as_nanos() as u64;
            }
            r
        }
    }

    /// The reference port, for what a caller sets up and reads around
    /// [`Worker::add_inductive_decoded`] (its limits, its unfolding counts, the store its generated
    /// constants are in) and for the quotient package (`Checker::add_quot`).
    pub fn port(&mut self) -> &mut Checker<'a> {
        &mut self.tc
    }

    /// Counts the definitions the evaluation-based checker unfolds from now on, by constant
    /// (Lean's `diagnostics`, spec 014 FR15).
    pub fn count_unfolds(&mut self) {
        self.vk.diag_unfolds = Some(Default::default());
    }

    /// The unfoldings counted since [`Worker::count_unfolds`], which stops counting, and the
    /// evaluation-based checker's overlay of the store, which holds their names.
    pub fn take_unfolds(&mut self) -> (Vec<(NameId, u64)>, &slean_term::Local<'a>) {
        let counts = self.vk.diag_unfolds.take().unwrap_or_default();
        (counts.into_iter().collect(), &self.vk.st)
    }

    /// Lean's `add_inductive` for the inductive declaration `decode` writes into the reference
    /// port's overlay (spec 014 FR9, FR15): the port builds the constants the block generates,
    /// which it returns, and the evaluation-based checker decides on copies of the block's terms
    /// (its types', its constructors' and the generated recursors' types, whether their
    /// parameters match), the port deciding what it declines. Needs a loader
    /// ([`Worker::with_loader`]).
    pub fn add_inductive_decoded(
        &mut self,
        decode: impl FnOnce(&mut slean_term::Local<'a>) -> crate::inductive::IndDecl,
    ) -> R<Vec<ConstantInfo>> {
        let loading = self
            .vk
            .loading
            .expect("add_inductive_decoded needs a worker with a loader (Worker::with_loader)");
        let d = decode(&mut self.tc.st);
        // The block is the check's only own declaration, at order 1.
        self.vk.set_own(&[], loading);
        self.vk.block = 1;
        let r = self.add_inductive_on_both(&d);
        self.vk.port_block = None;
        r
    }

    fn add_inductive_on_both(&mut self, d: &crate::inductive::IndDecl) -> R<Vec<ConstantInfo>> {
        use crate::inductive::BlockChecker;
        let (generated, deferred) = self.tc.add_inductive_with(d, Some(&mut self.vk))?;
        if deferred {
            // The generated recursors' types, which Lean's kernel checks once the whole block is
            // declared (inductive.cpp's `check_recursors`).
            self.vk.declare_generated(&self.tc.st, &generated);
            for c in &generated {
                if let ConstantInfo::Rec(r) = c {
                    let (ty, lps) = (r.cval.ty, &r.cval.level_params);
                    let vis = crate::inductive::BlockVis::All;
                    if !self.vk.check_block_term(&self.tc.st, ty, lps, vis)? {
                        self.tc.fresh_for_counts();
                        self.tc.check(ty, lps)?;
                    }
                }
            }
        }
        Ok(generated)
    }

    /// Checks declarations `1..` of what `decode` writes into this worker's overlay, each at its
    /// order (entry 0 is never checked), as [`Worker::check`] would with them in the environment,
    /// and drops their terms with the session (spec 014 FR15): a check holds only the
    /// declarations in flight. The worker decodes after starting a new session if the current
    /// one is full, and again, into whichever overlay checks next, after a session ends: the
    /// reference port's for a declaration it checks (an inductive block, the quotient package),
    /// the evaluation-based checker's after a new session. `decode` must write the same
    /// declarations each time. Stops at the first failure. Needs a loader
    /// ([`Worker::with_loader`]).
    pub fn check_decoded(
        &mut self,
        mut decode: impl FnMut(&mut slean_term::Local<'a>) -> Vec<ExportDecl>,
    ) -> R<()> {
        let loading = self
            .vk
            .loading
            .expect("check_decoded needs a worker with a loader (Worker::with_loader)");
        let mut decls: Vec<ExportDecl> = Vec::new();
        // The session the evaluation-based checker's copy is of, and the port's copy.
        let mut vk_epoch = None;
        let mut port: Option<(Vec<ExportDecl>, u64)> = None;
        let mut r = Ok(());
        if self.vk.session_full() {
            self.vk.reset_session();
        }
        let (mut k, mut retries) = (1, 0);
        loop {
            // Decoded terms last until the session ends (a declined declaration ends it).
            if vk_epoch != Some(self.vk.epoch) {
                decls = decode(&mut self.vk.st);
                self.vk.set_own(&decls, loading);
                vk_epoch = Some(self.vk.epoch);
            }
            if k >= decls.len() {
                break;
            }
            r = self.check_decoded_one(&decls, k, &mut port, &mut decode);
            if r.is_err() {
                // A decline that followed lookups the loader had not answered (spec 014 FR15):
                // the declaration is checked again, on a new session, with those constants
                // loaded (no second checker takes it, vjeux, Dec 17, 2026).
                if retries < MISSED_RETRIES && self.load_missed()? {
                    retries += 1;
                    continue;
                }
                break;
            }
            k += 1;
        }
        // The closed constants' values the check noted, for the checks after it (spec 014 FR23).
        if r.is_ok() {
            self.vk.keep_closed();
        }
        self.vk.clear_own();
        self.tc.clear_own();
        r
    }

    /// Starts a new session with the constants the last check looked up without asking the
    /// loader for them loaded: whether there was one to load.
    fn load_missed(&mut self) -> R<bool> {
        let names = std::mem::take(&mut *self.vk.missed_names.borrow_mut());
        if names.is_empty() {
            return Ok(false);
        }
        self.vk.reset_session();
        let mut loaded = false;
        for n in names {
            self.vk.ensure_const(n)?;
            loaded |= self.vk.decl_any(n).is_some();
        }
        Ok(loaded)
    }

    /// [`Worker::check_decoded`] of declaration `k` of `decls` (the evaluation-based checker's
    /// copy); `port` is the reference port's copy and the session it is of.
    fn check_decoded_one(
        &mut self,
        decls: &[ExportDecl],
        k: usize,
        port: &mut Option<(Vec<ExportDecl>, u64)>,
        decode: &mut impl FnMut(&mut slean_term::Local<'a>) -> Vec<ExportDecl>,
    ) -> R<()> {
        crate::decline_if_too_deep(&self.vk.st, &decls[k])?;
        if handled(&decls[k]) {
            self.vk.limit = k as u32;
            let ExportDecl::Constant(c) = &decls[k] else {
                unreachable!()
            };
            self.vk.missed.set(false);
            self.vk.missed_names.borrow_mut().clear();
            let r = match self.vk.check_constant(c) {
                Err(mut e) if e.failure != Failure::Decline && self.vk.missed.get() => {
                    e.failure = Failure::Decline;
                    Err(e)
                }
                r => r,
            };
            // As in [`Worker::check`]: a decline is no verdict.
            if matches!(&r, Err(e) if e.failure == Failure::Decline) {
                self.vk.reset_session();
            }
            return r;
        }
        if self.tc.st.num_local_exprs() > self.ref_limit() {
            self.tc.reset_session();
        }
        if !matches!(port, Some((_, e)) if *e == self.tc.epoch) {
            let d = decode(&mut self.tc.st);
            self.tc.set_own(&d);
            *port = Some((d, self.tc.epoch));
        }
        let (d, _) = port.as_ref().expect("decoded just above");
        // An inductive block is checked without the evaluation-based checker's help: its terms
        // are the port's overlay terms, which that checker does not read.
        crate::check_decl(&mut self.tc, d, k)
    }

    /// Drops everything learnt (after a failure: later declarations may depend on it).
    pub fn reset(&mut self) {
        self.vk.reset_session();
        self.tc.reset_session();
    }
}

/// Checks the declarations of an export selected by `opts` with the evaluation-based
/// checker, on `opts.threads` threads.
///
/// The declarations are checked in namespace order (grouped by the first two components
/// of their namespace, groups in order of first appearance, file order within a group,
/// as gruszka does; `SLEAN_TUNE=check-order=file` keeps file order), so related declarations meet
/// the same worker's caches. Each worker starts with a contiguous part of that order (a
/// quarter with four workers). A worker whose part is done takes the second half of the
/// largest part left, preferring one after the declarations it took.
///
/// A worker keeps what it learnt from one declaration to the next. Facts about the terms
/// of a declaration do not depend on the order: they only involve the constants those
/// terms name and the constants before them. A term of an invalid export can name a
/// constant declared after its declaration, though, and a worker that checked that
/// constant's declaration could answer for it. So a worker that checks a declaration
/// after a later one first drops everything it learnt if the declaration names a
/// constant declared at or after it (after it, for an inductive block, whose
/// constructors name its types).
pub fn check_export_nbe(store: &Frozen, decls: &[ExportDecl], opts: &CheckOptions) -> CheckReport {
    let mut env = match crate::build_env(store, decls) {
        Ok(env) => env,
        Err(e) => {
            return CheckReport {
                result: Err(e.clone()),
                slowest: Vec::new(),
                errors: vec![e],
            };
        }
    };
    env.set_renovation(opts.renovation.clone());
    check_nbe_with_env(store, &env, decls, opts)
}

/// [`check_export_nbe`] in an environment already built from `decls`
/// ([`crate::build_env`]).
pub fn check_nbe_with_env(
    store: &Frozen,
    env: &Env,
    decls: &[ExportDecl],
    opts: &CheckOptions,
) -> CheckReport {
    // Only a check with theorem values outside the store reads overlay terms (spec 014 FR12),
    // and a store with its expressions in one block is read with no test of its layout.
    let flat = store.expr_table().flat().is_some();
    let none: Option<&fn() -> crate::loader::NoLoader> = None;
    match (opts.theorem_values.is_some(), flat) {
        (true, true) => check_nbe_impl::<true, true, _, _>(store, env, decls, opts, none),
        (true, false) => check_nbe_impl::<true, false, _, _>(store, env, decls, opts, none),
        (false, true) => check_nbe_impl::<false, true, _, _>(store, env, decls, opts, none),
        (false, false) => check_nbe_impl::<false, false, _, _>(store, env, decls, opts, none),
    }
}

/// [`check_nbe_with_env`] in an environment that holds only some of the constants the
/// declarations name (spec 014 FR16: `leanchecker` on a few modules of a large closure decodes
/// only theirs): each worker loads the others from a loader of its own (`make()`, wrapped in
/// a [`crate::Loading`]), as the kernel on `addDecl` does ([`Worker::with_loader`], FR15).
pub fn check_nbe_with_loader<L: crate::loader::EnvLoader, F: Fn() -> L + Sync>(
    store: &Frozen,
    env: &Env,
    decls: &[ExportDecl],
    opts: &CheckOptions,
    make: &F,
) -> CheckReport {
    if store.expr_table().flat().is_some() {
        check_nbe_impl::<true, true, L, F>(store, env, decls, opts, Some(make))
    } else {
        check_nbe_impl::<true, false, L, F>(store, env, decls, opts, Some(make))
    }
}

fn check_nbe_impl<
    const OVERLAY: bool,
    const FLAT: bool,
    L: crate::loader::EnvLoader,
    F: Fn() -> L + Sync,
>(
    store: &Frozen,
    env: &Env,
    decls: &[ExportDecl],
    opts: &CheckOptions,
    make: Option<&F>,
) -> CheckReport {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    let todo: Vec<usize> = match &opts.only {
        Some(v) => {
            let mut v = v.clone();
            v.sort_unstable();
            v.dedup();
            v
        }
        None => (0..decls.len()).collect(),
    };
    let todo = if slean_base::tune::<String>("check-order").as_deref() == Some("file") {
        todo
    } else {
        namespace_order(store, decls, todo)
    };
    let threads = opts.threads.clamp(1, 1024);
    // Each worker starts with a contiguous part of the declarations.
    let chunks: Vec<Chunk> = (0..threads)
        .map(|i| {
            let c = Chunk::default();
            let (a, b) = (i * todo.len() / threads, (i + 1) * todo.len() / threads);
            if a < b {
                c.set(a, b);
            }
            c
        })
        .collect();
    let chunks = &chunks;
    let stop = AtomicBool::new(false);
    let errors: Mutex<Vec<CheckError>> = Mutex::new(Vec::new());
    let times: Mutex<Vec<(f64, usize)>> = Mutex::new(Vec::new());
    let stats: Mutex<super::Stats> = Mutex::new(super::Stats::default());
    // Per worker: the declaration in flight (index + 1, 0 when idle) and when it started.
    let current: Vec<AtomicUsize> = (0..threads).map(|_| AtomicUsize::new(0)).collect();
    let started: Vec<std::sync::atomic::AtomicU64> = (0..threads)
        .map(|_| std::sync::atomic::AtomicU64::new(0))
        .collect();
    let checked = AtomicUsize::new(0);
    // Declarations whose check the heavy budget deferred (spec 014 FR28): (declaration, ticket, bytes
    // reached), and the checks in flight (which may defer more).
    let deferred: Mutex<std::collections::VecDeque<(usize, u64, usize)>> =
        Mutex::new(Default::default());
    let in_flight = AtomicUsize::new(0);
    let finished = AtomicBool::new(false);
    let orders = super::ConstOrders::new(store);
    // A theorem whose value is left out names only earlier constants when its source says so
    // (spec 014 FR20): then checking it after a later declaration keeps what was learnt.
    let values_name_only_earlier = opts
        .theorem_values
        .as_ref()
        .is_some_and(|s| s.0.names_only_earlier());
    let orders = &orders;
    let t0 = std::time::Instant::now();
    std::thread::scope(|s| {
        // The constants of every term, in one pass beside the workers (only a worker
        // that checks a declaration after a later one needs them). One worker checking
        // the whole export runs the pass first: it is a tenth of what finding them term
        // by term costs. One worker checking most of a closure's declarations (an `.olean`
        // closure's check names them all) runs it beside: term by term, its lookups took 2%
        // of its time on Init (3% on Apple Silicon, Dec 15).
        let most = opts
            .only
            .as_ref()
            .is_some_and(|o| 2 * o.len() >= decls.len());
        if threads > 1 || most {
            s.spawn(move || orders.fill(store, env));
        } else if opts.only.is_none() {
            orders.fill(store, env);
        }
        // The heavy declarations of a run of many workers share a budget (spec 014 FR28).
        let gate = if threads > 1 {
            super::heavy::HeavyGate::for_run().map(std::sync::Arc::new)
        } else {
            None
        };
        if let Some(every) = opts.progress {
            let (current, started, checked, finished) = (&current, &started, &checked, &finished);
            let total = todo.len();
            let gate = gate.clone();
            s.spawn(move || {
                let mut last = std::time::Instant::now();
                while !finished.load(Ordering::Relaxed) {
                    std::thread::sleep(std::time::Duration::from_millis(100));
                    if last.elapsed().as_secs() < every.max(1) {
                        continue;
                    }
                    last = std::time::Instant::now();
                    let now = t0.elapsed().as_millis() as u64;
                    let mut busy: Vec<(u64, usize)> = Vec::new();
                    for (c, t) in current.iter().zip(started) {
                        let k = c.load(Ordering::Relaxed);
                        if k > 0 {
                            busy.push((now.saturating_sub(t.load(Ordering::Relaxed)), k - 1));
                        }
                    }
                    busy.sort_by_key(|b| std::cmp::Reverse(b.0));
                    let names: Vec<String> = busy
                        .iter()
                        .take(3)
                        .map(|&(ms, k)| {
                            let n = crate::decl_name(&decls[k])
                                .map_or_else(String::new, |n| store.name_to_string(n));
                            format!("#{k} {n} ({:.1} s)", ms as f64 / 1000.0)
                        })
                        .collect();
                    // What the heavy workers hold, of their budget (spec 014 FR28).
                    let heavy = gate.as_ref().map_or_else(String::new, |g| {
                        let (used, n) = g.held();
                        format!(
                            ", heavy: {n} holding {} of {} MiB",
                            used >> 20,
                            g.budget() >> 20
                        )
                    });
                    eprintln!(
                        "progress: {:.0} s, {}/{total} declarations{heavy}, longest: {}",
                        now as f64 / 1000.0,
                        checked.load(Ordering::Relaxed),
                        names.join(", ")
                    );
                }
            });
        }
        let mut handles = Vec::new();
        for i in 0..threads {
            let (env, stop, errors, times, todo, stats) =
                (env, &stop, &errors, &times, &todo, &stats);
            let (deferred, in_flight) = (&deferred, &in_flight);
            let gate = gate.clone();
            let (current, started, checked) = (&current[i], &started[i], &checked);
            let h = std::thread::Builder::new()
                .name(format!("slean-kernel-{i}"))
                .stack_size(crate::tc::STACK_SIZE)
                .spawn_scoped(s, move || {
                    // Sessions sized to this worker's share (spec 014 FR17); a loader of its own
                    // when the environment does not hold every constant.
                    let loading = make.map(|f| crate::loader::Loading::new(f()));
                    let buffers = super::Buffers::for_workers_within(threads, opts.session_budget);
                    let mut w = match &loading {
                        Some(l) => Worker::<OVERLAY, FLAT, L>::with_loader(store, env, buffers, l),
                        None => Worker::<OVERLAY, FLAT, L>::with_buffers(store, env, buffers),
                    };
                    w.set_theorem_values(opts.theorem_values.clone());
                    w.set_stack_room(crate::tc::STACK_SIZE);
                    w.vk.set_heavy_gate(gate);
                    let mut mine: Vec<(f64, usize)> = Vec::new();
                    // The latest declaration (in file order) this worker checked since it last
                    // dropped what it learnt.
                    let mut latest: Option<usize> = None;
                    // The position (in `todo`) of the last declaration this worker took.
                    let mut last_pos: Option<usize> = None;
                    loop {
                        if stop.load(Ordering::Relaxed) {
                            break;
                        }
                        // A deferred declaration first, when the heavy budget has room for the bytes
                        // it reached (spec 014 FR28).
                        let retry = w.vk.heavy_gate().and_then(|g| {
                            let mut q = deferred.lock().unwrap_or_else(|p| p.into_inner());
                            let r = super::heavy::take_deferred(&mut q, g)?;
                            in_flight.fetch_add(1, Ordering::SeqCst);
                            Some(r)
                        });
                        let k = match retry {
                            Some((k, _, _)) => k,
                            None => {
                                let pos = match chunks[i].take() {
                                    Some(p) => p,
                                    None => {
                                        // This worker's part is done: take half of the largest
                                        // part left, or the last declaration of one.
                                        match steal(chunks, i, last_pos) {
                                            Some(p) => p,
                                            None => {
                                                // Only deferred declarations are left, or may
                                                // be (the checks in flight may defer theirs):
                                                // wait for room, holding nothing.
                                                let left = !deferred
                                                    .lock()
                                                    .unwrap_or_else(|p| p.into_inner())
                                                    .is_empty();
                                                if !left && in_flight.load(Ordering::SeqCst) == 0 {
                                                    break;
                                                }
                                                std::thread::sleep(std::time::Duration::from_millis(20));
                                                continue;
                                            }
                                        }
                                    }
                                };
                                in_flight.fetch_add(1, Ordering::SeqCst);
                                last_pos = Some(pos);
                                todo[pos]
                            }
                        };
                        // After a later declaration, keep what was learnt only if this one names
                        // no constant after it (an invalid export can), so that no fact about a
                        // constant it must not see answers for it. An inductive block names its
                        // own types; its constructors' types are checked with its constructors
                        // and recursors hidden, so a block whose types or constructors' types
                        // name one of those (an invalid export) also starts afresh.
                        // The types of a block's types name only constants before it: one that
                        // names the block (an inductive-inductive block, an invalid export) must
                        // not meet what was learnt about the block's types after it (spec 014 FR20).
                        if latest.is_some_and(|l| k < l)
                            && (decl_terms(&decls[k]).iter().enumerate().any(|(i, &e)| {
                                orders.of(store, env, e) > k as u32 + own_ok(&decls[k], i)
                            }) || names_own_ctor_or_rec(store, &decls[k])
                                || (value_left_out(&decls[k]) && !values_name_only_earlier))
                        {
                            w.reset();
                            latest = None;
                        }
                        latest = Some(latest.map_or(k, |l| l.max(k)));
                        {
                            let t = (opts.slowest > 0).then(std::time::Instant::now);
                            started.store(t0.elapsed().as_millis() as u64, Ordering::Relaxed);
                            current.store(k + 1, Ordering::Relaxed);
                            // A deferred declaration starts a session, with the room it reached.
                            if let Some((_, ticket, bytes)) = retry {
                                w.vk.reset_session();
                                w.vk.heavy_resume(ticket, bytes);
                            }
                            let held: usize = w.vk.held_bytes().iter().sum();
                            let mut r = w.check(decls, k);
                            // Deferred having met an older session's bytes: checked again at once on
                            // a session of its own (spec 014 FR28).
                            if r.is_err()
                                && retry.is_none()
                                && !super::heavy::defer_from(held)
                                && w.vk.take_deferral().is_some()
                            {
                                w.vk.reset_session();
                                r = w.check(decls, k);
                            }
                            current.store(0, Ordering::Relaxed);
                            if r.is_err()
                                && let Some((ticket, bytes)) = w.vk.take_deferral()
                            {
                                deferred
                                    .lock()
                                    .unwrap_or_else(|p| p.into_inner())
                                    .push_back((k, ticket, bytes));
                                in_flight.fetch_sub(1, Ordering::SeqCst);
                                continue;
                            }
                            if heavy_log() {
                                let [v, e, o, c] = w.vk.held_bytes();
                                let r = w.tc.st.local_bytes();
                                if v + e + o + c + r >= heavy_bytes() {
                                    let (vals, terms) = w.vk.held();
                                    let name = crate::decl_name(&decls[k])
                                        .map_or_else(String::new, |n| store.name_to_string(n));
                                    slean_base::logln!(
                                        "nbe-heavy",
                                        "nbe-heavy {name} (#{k}): its worker holds {} MiB: values {} MiB ({vals}), environments {} MiB, overlay {} MiB ({terms} terms), caches {} MiB ({}), reference checker {} MiB, regions rolled back {} ({} values given back)",
                                        (v + e + o + c + r) >> 20,
                                        v >> 20,
                                        e >> 20,
                                        o >> 20,
                                        c >> 20,
                                        w.vk.largest_caches(),
                                        r >> 20
                                        , w.vk.region_rollbacks,
                                        w.vk.region_freed
                                    );
                                    if slean_base::log("nbe-heavy-kinds").is_some() {
                                        slean_base::logln!(
                                            "nbe-heavy-kinds",
                                            "nbe-heavy-kinds {name} (#{k}): {}",
                                            w.vk.value_kinds(24)
                                        );
                                    }
                                }
                            }
                            checked.fetch_add(1, Ordering::Relaxed);
                            // A session past its size is dropped now rather than at the next
                            // check, its grown room given back (spec 014 FR17): a worker that
                            // checked a heavy declaration may take no other for long (the last
                            // of a run), and held its memory meanwhile (gruszka-verify, FLT at
                            // 32 workers, Dec 14). So is the session of a declaration holding room of
                            // the heavy gate, which gives it back: a deferred declaration checked
                            // again in a session under its size kept its reservation for the rest
                            // of the run (17 such held 38 GiB of a 45 GiB budget while one worker
                            // ran, the CFSG check, gruszka-verify, Dec 16).
                            if w.vk.session_full() || w.vk.holds_heavy() {
                                w.vk.reset_session();
                            }
                            if let Some(t) = t {
                                mine.push((t.elapsed().as_secs_f64(), k));
                                if mine.len() >= 4 * opts.slowest + 64 {
                                    crate::keep_slowest(&mut mine, opts.slowest);
                                }
                            }
                            if let Err(e) = r {
                                let name = crate::decl_name(&decls[k])
                                    .map_or_else(String::new, |n| store.name_to_string(n));
                                if e.failure == Failure::Reject && !opts.keep_going {
                                    stop.store(true, Ordering::Relaxed);
                                }
                                errors
                                    .lock()
                                    .unwrap_or_else(|p| p.into_inner())
                                    .push(CheckError {
                                        decl: k,
                                        name,
                                        error: *e,
                                    });
                                w.reset();
                                latest = None;
                            }
                            in_flight.fetch_sub(1, Ordering::SeqCst);
                            if stop.load(Ordering::Relaxed) {
                                break;
                            }
                        }
                    }
                    w.vk.heavy_release();
                    crate::keep_slowest(&mut mine, opts.slowest);
                    times.lock().unwrap_or_else(|p| p.into_inner()).extend(mine);
                    stats
                        .lock()
                        .unwrap_or_else(|p| p.into_inner())
                        .add(&w.vk.stats);
                })
                .expect("spawn a kernel thread");
            handles.push(h);
        }
        for h in handles {
            if h.join().is_err() {
                errors
                    .lock()
                    .unwrap_or_else(|p| p.into_inner())
                    .push(CheckError {
                        decl: 0,
                        name: String::new(),
                        error: KernelError {
                            failure: Failure::Decline,
                            msg: "internal error: the kernel panicked".into(),
                            detail: None,
                        },
                    });
            }
        }
        finished.store(true, Ordering::Relaxed);
    });
    let errors = errors.into_inner().unwrap_or_else(|p| p.into_inner());
    // `SLEAN_LOG=nbe-stats`, or `nbe-stats-decl`, which implies it (spec 007 FR4).
    if let Some(t) = slean_base::log("nbe-stats").or_else(|| slean_base::log("nbe-stats-decl")) {
        t.write(&format!(
            "nbe: {:?}\n",
            stats.into_inner().unwrap_or_else(|p| p.into_inner())
        ));
    }
    let best = errors
        .iter()
        .filter(|e| e.error.failure == Failure::Reject)
        .min_by_key(|e| e.decl)
        .or_else(|| errors.iter().min_by_key(|e| e.decl));
    let mut slowest = times.into_inner().unwrap_or_else(|p| p.into_inner());
    crate::keep_slowest(&mut slowest, opts.slowest);
    let result = match best {
        Some(e) => Err(e.clone()),
        None => Ok(()),
    };
    let mut errors = errors;
    errors.sort_by_key(|e| e.decl);
    CheckReport {
        result,
        slowest,
        errors,
    }
}

/// A worker's part of the declarations (positions in the list to check): the next one
/// to take and the end, packed in one word, so that the owner taking declarations and
/// another worker taking half of the part never take the same one.
#[derive(Default)]
struct Chunk(std::sync::atomic::AtomicU64);

fn pack(next: usize, end: usize) -> u64 {
    debug_assert!(next <= end && end <= u32::MAX as usize);
    ((next as u64) << 32) | end as u64
}

fn unpack(w: u64) -> (usize, usize) {
    ((w >> 32) as usize, (w & 0xffff_ffff) as usize)
}

impl Chunk {
    /// Takes the next declaration of the part, if any is left.
    fn take(&self) -> Option<usize> {
        use std::sync::atomic::Ordering;
        let mut cur = self.0.load(Ordering::Acquire);
        loop {
            let (next, end) = unpack(cur);
            if next >= end {
                return None;
            }
            match self.0.compare_exchange_weak(
                cur,
                pack(next + 1, end),
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return Some(next),
                Err(c) => cur = c,
            }
        }
    }

    /// Makes `start..end` the part (by its owner, when its previous part is done).
    fn set(&self, start: usize, end: usize) {
        self.0
            .store(pack(start, end), std::sync::atomic::Ordering::Release);
    }
}

/// For worker `me`, whose part is done: the second half of the largest part left, whose
/// first declaration it returns (the owner keeps the first half), or the last
/// declaration of a part; `None` when every part is done.
fn steal(chunks: &[Chunk], me: usize, last: Option<usize>) -> Option<usize> {
    use std::sync::atomic::Ordering;
    // A part after the last declaration checked first (no reset), then the largest.
    let key = |w: u64| {
        let (n, e) = unpack(w);
        (last.is_none_or(|l| n + (e - n) / 2 > l), e - n)
    };
    loop {
        let mut best: Option<(usize, u64)> = None;
        for (j, c) in chunks.iter().enumerate() {
            if j == me {
                continue;
            }
            let cur = c.0.load(Ordering::Acquire);
            let (n, e) = unpack(cur);
            if n < e && best.is_none_or(|(_, b)| key(cur) > key(b)) {
                best = Some((j, cur));
            }
        }
        let (j, cur) = best?;
        let (n, e) = unpack(cur);
        if e - n == 1 {
            if let Some(p) = chunks[j].take() {
                return Some(p);
            }
            continue;
        }
        let mid = n + (e - n) / 2;
        if chunks[j]
            .0
            .compare_exchange(cur, pack(n, mid), Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
        {
            chunks[me].set(mid + 1, e);
            return Some(mid);
        }
    }
}

/// The declarations grouped by the first two components of their namespace, groups in
/// order of first appearance, file order within a group (gruszka's namespace order).
fn namespace_order(store: &Frozen, decls: &[ExportDecl], todo: Vec<usize>) -> Vec<usize> {
    let group = |n: NameId| -> NameId {
        let mut chain: smallvec::SmallVec<[NameId; 8]> = smallvec::SmallVec::new();
        let mut x = n;
        loop {
            match store.name(x).view() {
                NameView::Anonymous => break,
                NameView::Str(p, _) | NameView::Num(p, _) => {
                    chain.push(x);
                    x = p;
                }
            }
        }
        let depth = chain.len().saturating_sub(1);
        if depth == 0 {
            return NameId::ANONYMOUS;
        }
        chain[chain.len() - depth.min(2)]
    };
    let mut first: rustc_hash::FxHashMap<NameId, usize> = Default::default();
    let mut keyed: Vec<(usize, usize)> = todo
        .into_iter()
        .map(|k| {
            let g = crate::decl_name(&decls[k]).map_or(NameId::ANONYMOUS, group);
            let n = first.len();
            (*first.entry(g).or_insert(n), k)
        })
        .collect();
    keyed.sort_unstable();
    keyed.into_iter().map(|(_, k)| k).collect()
}

/// Whether an inductive block's types or constructors' types name one of its constructors
/// or recursors (which Lean's kernel rejects: they are not declared yet when those types are
/// checked).
fn names_own_ctor_or_rec(store: &Frozen, d: &ExportDecl) -> bool {
    let ExportDecl::Inductive { types, ctors, recs } = d else {
        return false;
    };
    let own: rustc_hash::FxHashSet<NameId> = ctors
        .iter()
        .map(|c| c.cval.name)
        .chain(recs.iter().map(|r| r.cval.name))
        .collect();
    let mut seen: rustc_hash::FxHashSet<ExprId> = Default::default();
    let mut stack: Vec<ExprId> = types
        .iter()
        .map(|t| t.cval.ty)
        .chain(ctors.iter().map(|c| c.cval.ty))
        .collect();
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        match store.expr(e).view() {
            ExprView::Const(c, _) => {
                if own.contains(&c) {
                    return true;
                }
            }
            ExprView::App(f, a) => stack.extend([f, a]),
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => stack.extend([t, b]),
            ExprView::Let(_, t, v, b, _) => stack.extend([t, v, b]),
            ExprView::Proj(s, _, x) => {
                if own.contains(&s) {
                    return true;
                }
                stack.push(x);
            }
            ExprView::MData(_, x) => stack.push(x),
            _ => {}
        }
    }
    false
}

/// The terms of a declaration: types, values and recursor rules.
pub(crate) fn decl_terms(d: &ExportDecl) -> smallvec::SmallVec<[ExprId; 8]> {
    let mut v = smallvec::SmallVec::new();
    match d {
        ExportDecl::Constant(c) => {
            v.push(c.cval().ty);
            // A theorem value left out of the store is checked when it is loaded.
            v.extend(c.value().filter(|&v| v != ExprId::NONE));
        }
        ExportDecl::Inductive { types, ctors, recs } => {
            v.extend(types.iter().map(|t| t.cval.ty));
            v.extend(ctors.iter().map(|c| c.cval.ty));
            for r in recs {
                v.push(r.cval.ty);
                v.extend(r.rules.iter().map(|x| x.rhs));
            }
        }
    }
    v
}

/// Whether `d` is a theorem whose value the store left out (spec 014 FR12): what its value
/// names is not known before it is loaded, so a worker drops what it learnt before checking it
/// after a later declaration.
fn value_left_out(d: &ExportDecl) -> bool {
    matches!(d, ExportDecl::Constant(ConstantInfo::Thm(t)) if t.value == ExprId::NONE)
}

/// How far past its own position the `i`th term of [`decl_terms`] of `d` may name constants
/// for a worker to keep what it learnt after a later declaration: an inductive block's
/// constructors and recursors name its types (1), its types' types only the constants before
/// it (0), as Lean's kernel checks them.
fn own_ok(d: &ExportDecl, i: usize) -> u32 {
    match d {
        ExportDecl::Inductive { types, .. } => u32::from(i >= types.len()),
        ExportDecl::Constant(_) => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inductive::{BlockChecker, BlockVis};

    /// spec 014 FR9: whether an inductive block's parameters match is the evaluation-based
    /// checker's decision, made definitionally: a constructor's parameter whose type is the
    /// block's written as a redex matches, one of another type does not (at its index), and with
    /// no parameter to compare nothing differs.
    #[test]
    fn a_block_s_parameters_are_compared_definitionally() {
        let store = slean_term::Store::new();
        let (a, good, bad) = {
            let mut b = store.builder();
            let x = b.mk_name_str(NameId::ANONYMOUS, "x");
            let one = b.mk_succ(LevelId::ZERO);
            let two = b.mk_succ(one);
            let (s0, s1, s2) = (b.mk_sort(LevelId::ZERO), b.mk_sort(one), b.mk_sort(two));
            // The block's first type, `(x : Sort 1) → Sort 1`.
            let a = b.mk_pi(x, s1, s1, BinderInfo::Default);
            // `(x : (fun y : Sort 2 => y) (Sort 1)) → Sort 1`, and `(x : Sort 0) → Sort 1`.
            let v0 = b.mk_bvar(0);
            let id = b.mk_lam(x, s2, v0, BinderInfo::Default);
            let redex = b.mk_app(id, s1);
            let good = b.mk_pi(x, redex, s1, BinderInfo::Default);
            let bad = b.mk_pi(x, s0, s1, BinderInfo::Default);
            (a, good, bad)
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        // The port's overlay: the terms are the store's, the same in every overlay.
        let src = store.local();
        let differ = |w: &mut Vk<'_>, b, n| {
            w.params_differ(&src, a, b, n, false, &[], BlockVis::Before)
                .expect("no failure")
        };
        assert_eq!(differ(&mut w, good, 1), Some(None));
        assert_eq!(differ(&mut w, bad, 1), Some(Some(0)));
        assert_eq!(differ(&mut w, bad, 0), Some(None));
        // The other kind of read (`b_whnf`) agrees here.
        let r = w.params_differ(&src, a, bad, 1, true, &[], BlockVis::Before);
        assert_eq!(r.expect("no failure"), Some(Some(0)));
    }

    /// spec 036 FR3: Lean v4.37's structure eta against a partially applied constructor (Lean
    /// v4.37's tests/elab/12520_1.lean): `T.mk (x True.intro).val =?= x` (`x : True → T`, `T`
    /// a structure of a `Bool` and a proof of `True`) holds, both ways; `f =?= Box.mk`
    /// (`f : Bool → Box`, `Box` a structure of one `Bool`) does not (12520_1's declarations that
    /// must be rejected).
    #[test]
    fn a_partially_applied_constructor_is_eta_expanded() {
        use slean_term::decl::{AxiomVal, ConstantVal, ConstructorVal, InductiveVal};
        let store = slean_term::Store::new();
        let (decls, lhs, x, f, box_mk) = {
            let mut b = store.builder();
            let n = |b: &mut slean_term::Builder<'_>, s: &str| b.mk_name_str(NameId::ANONYMOUS, s);
            let sub = |b: &mut slean_term::Builder<'_>, p: NameId, s: &str| b.mk_name_str(p, s);
            let (t_true, t_bool, t_t, t_box) = (
                n(&mut b, "True"),
                n(&mut b, "Bool"),
                n(&mut b, "T"),
                n(&mut b, "Box"),
            );
            let (intro, bfalse, btrue, mk, bmk) = (
                sub(&mut b, t_true, "intro"),
                sub(&mut b, t_bool, "false"),
                sub(&mut b, t_bool, "true"),
                sub(&mut b, t_t, "mk"),
                sub(&mut b, t_box, "mk"),
            );
            let (nx, nf, h) = (n(&mut b, "x"), n(&mut b, "f"), n(&mut b, "h"));
            let one = b.mk_succ(LevelId::ZERO);
            let (prop, ty) = (b.mk_sort(LevelId::ZERO), b.mk_sort(one));
            let c = |b: &mut slean_term::Builder<'_>, n: NameId| b.mk_const(n, LevelsId::EMPTY);
            let (e_true, e_bool, e_t, e_box) = (
                c(&mut b, t_true),
                c(&mut b, t_bool),
                c(&mut b, t_t),
                c(&mut b, t_box),
            );
            let pi = |b: &mut slean_term::Builder<'_>, d: ExprId, r: ExprId| {
                b.mk_pi(h, d, r, BinderInfo::Default)
            };
            let true_t = pi(&mut b, e_true, e_t);
            let mk_ty = {
                let r = pi(&mut b, e_true, e_t);
                pi(&mut b, e_bool, r)
            };
            let bool_box = pi(&mut b, e_bool, e_box);
            let cval = |name, ty| ConstantVal {
                name,
                level_params: vec![],
                ty,
            };
            let ind = |name, ty, ctors: Vec<NameId>| InductiveVal {
                cval: cval(name, ty),
                num_params: 0,
                num_indices: 0,
                all: vec![name],
                ctors,
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            };
            let ctor = |name, ty, induct, cidx, num_fields| ConstructorVal {
                cval: cval(name, ty),
                induct,
                cidx,
                num_params: 0,
                num_fields,
                is_unsafe: false,
            };
            let block = |types, ctors| ExportDecl::Inductive {
                types,
                ctors,
                recs: vec![],
            };
            let axiom = |name, ty| {
                ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
                    cval: cval(name, ty),
                    is_unsafe: false,
                }))
            };
            let decls = vec![
                block(
                    vec![ind(t_true, prop, vec![intro])],
                    vec![ctor(intro, e_true, t_true, 0, 0)],
                ),
                block(
                    vec![ind(t_bool, ty, vec![bfalse, btrue])],
                    vec![
                        ctor(bfalse, e_bool, t_bool, 0, 0),
                        ctor(btrue, e_bool, t_bool, 1, 0),
                    ],
                ),
                block(
                    vec![ind(t_t, ty, vec![mk])],
                    vec![ctor(mk, mk_ty, t_t, 0, 2)],
                ),
                block(
                    vec![ind(t_box, ty, vec![bmk])],
                    vec![ctor(bmk, bool_box, t_box, 0, 1)],
                ),
                axiom(nx, true_t),
                axiom(nf, bool_box),
            ];
            // `T.mk (x True.intro).val`
            let (e_x, e_intro, e_mk) = (c(&mut b, nx), c(&mut b, intro), c(&mut b, mk));
            let app = b.mk_app(e_x, e_intro);
            let val = b.mk_proj(t_t, 0, app);
            let lhs = b.mk_app(e_mk, val);
            let (e_f, e_bmk) = (c(&mut b, nf), c(&mut b, bmk));
            (decls, lhs, e_x, e_f, e_bmk)
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("the environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let mut eq = |a: ExprId, b: ExprId| {
            let (a, b) = (
                w.eval(a, EnvId::EMPTY, Sub::ID).expect("a value"),
                w.eval(b, EnvId::EMPTY, Sub::ID).expect("a value"),
            );
            w.def_eq(a, b).expect("no failure")
        };
        assert!(eq(lhs, x));
        assert!(eq(x, lhs));
        assert!(!eq(f, box_mk));
        assert!(!eq(box_mk, f));
    }

    /// spec 036 FR3: Lean v4.37's recursor reduction on a major premise that is an opaque proof of
    /// a structure-like proposition eliminating into every universe (Lean v4.37.0's
    /// src/kernel/inductive.h, `inductive_reduce_rec` and `to_cnstr_when_structure`): the major
    /// is left as it is (no `whnf`) and eta-expanded, so `P.rec (fun _ => Bool) (fun _ =>
    /// Bool.true) p` is `Bool.true` for an axiom `p : P` (`P : Prop`, `P.mk : True → P`,
    /// `P.rec.{u}` into `Sort u`). Lean v4.36 left it stuck: its eta skipped propositions.
    #[test]
    fn a_proof_major_of_a_large_eliminating_structure_is_eta_expanded() {
        use slean_term::decl::{
            AxiomVal, ConstantVal, ConstructorVal, InductiveVal, RecursorRule, RecursorVal,
        };
        let store = slean_term::Store::new();
        let (decls, lhs, rhs) = {
            let mut b = store.builder();
            let n = |b: &mut slean_term::Builder<'_>, s: &str| b.mk_name_str(NameId::ANONYMOUS, s);
            let sub = |b: &mut slean_term::Builder<'_>, p: NameId, s: &str| b.mk_name_str(p, s);
            let (t_true, t_bool, t_p) = (n(&mut b, "True"), n(&mut b, "Bool"), n(&mut b, "P"));
            let (intro, bfalse, btrue, pmk, prec) = (
                sub(&mut b, t_true, "intro"),
                sub(&mut b, t_bool, "false"),
                sub(&mut b, t_bool, "true"),
                sub(&mut b, t_p, "mk"),
                sub(&mut b, t_p, "rec"),
            );
            let (np, nh, nt, nmotive, nminor, nu) = (
                n(&mut b, "p"),
                n(&mut b, "h"),
                n(&mut b, "t"),
                n(&mut b, "motive"),
                n(&mut b, "minor"),
                n(&mut b, "u"),
            );
            let one = b.mk_succ(LevelId::ZERO);
            let (prop, ty) = (b.mk_sort(LevelId::ZERO), b.mk_sort(one));
            let c = |b: &mut slean_term::Builder<'_>, n: NameId| b.mk_const(n, LevelsId::EMPTY);
            let (e_true, e_bool, e_p, e_pmk) = (
                c(&mut b, t_true),
                c(&mut b, t_bool),
                c(&mut b, t_p),
                c(&mut b, pmk),
            );
            let d = BinderInfo::Default;
            let mk_ty = b.mk_pi(nh, e_true, e_p, d);
            // `P.rec.{u} : {motive : P → Sort u} → ((h : True) → motive (P.mk h)) → (t : P) →
            // motive t`
            let lu = b.mk_param(nu);
            let sort_u = b.mk_sort(lu);
            let motive_ty = b.mk_pi(nt, e_p, sort_u, d);
            let minor_ty = {
                let (v0, v1) = (b.mk_bvar(0), b.mk_bvar(1));
                let mk_h = b.mk_app(e_pmk, v0);
                let body = b.mk_app(v1, mk_h);
                b.mk_pi(nh, e_true, body, d)
            };
            let rec_ty = {
                let (v0, v2) = (b.mk_bvar(0), b.mk_bvar(2));
                let body = b.mk_app(v2, v0);
                let tail = b.mk_pi(nt, e_p, body, d);
                let r = b.mk_pi(nminor, minor_ty, tail, d);
                b.mk_pi(nmotive, motive_ty, r, BinderInfo::Implicit)
            };
            // The rule: `fun motive minor (h : True) => minor h`.
            let rule_rhs = {
                let (v0, v1) = (b.mk_bvar(0), b.mk_bvar(1));
                let body = b.mk_app(v1, v0);
                let l3 = b.mk_lam(nh, e_true, body, d);
                let l2 = b.mk_lam(nminor, minor_ty, l3, d);
                b.mk_lam(nmotive, motive_ty, l2, BinderInfo::Implicit)
            };
            let cval = |name, level_params, ty| ConstantVal {
                name,
                level_params,
                ty,
            };
            let ind = |name, ty, ctors: Vec<NameId>| InductiveVal {
                cval: cval(name, vec![], ty),
                num_params: 0,
                num_indices: 0,
                all: vec![name],
                ctors,
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            };
            let ctor = |name, ty, induct, cidx, num_fields| ConstructorVal {
                cval: cval(name, vec![], ty),
                induct,
                cidx,
                num_params: 0,
                num_fields,
                is_unsafe: false,
            };
            let decls = vec![
                ExportDecl::Inductive {
                    types: vec![ind(t_true, prop, vec![intro])],
                    ctors: vec![ctor(intro, e_true, t_true, 0, 0)],
                    recs: vec![],
                },
                ExportDecl::Inductive {
                    types: vec![ind(t_bool, ty, vec![bfalse, btrue])],
                    ctors: vec![
                        ctor(bfalse, e_bool, t_bool, 0, 0),
                        ctor(btrue, e_bool, t_bool, 1, 0),
                    ],
                    recs: vec![],
                },
                ExportDecl::Inductive {
                    types: vec![ind(t_p, prop, vec![pmk])],
                    ctors: vec![ctor(pmk, mk_ty, t_p, 0, 1)],
                    recs: vec![RecursorVal {
                        cval: cval(prec, vec![nu], rec_ty),
                        all: vec![t_p],
                        num_params: 0,
                        num_indices: 0,
                        num_motives: 1,
                        num_minors: 1,
                        rules: vec![RecursorRule {
                            ctor: pmk,
                            nfields: 1,
                            rhs: rule_rhs,
                        }],
                        k: false,
                        is_unsafe: false,
                    }],
                },
                ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
                    cval: cval(np, vec![], e_p),
                    is_unsafe: false,
                })),
            ];
            // `@P.rec.{1} (fun _ : P => Bool) (fun _ : True => Bool.true) p`
            let ones = b.intern_levels(&[one]);
            let e_rec = b.mk_const(prec, ones);
            let motive = b.mk_lam(nt, e_p, e_bool, d);
            let e_btrue = c(&mut b, btrue);
            let minor = b.mk_lam(nh, e_true, e_btrue, d);
            let e_ax = c(&mut b, np);
            let lhs = b.mk_apps(e_rec, &[motive, minor, e_ax]);
            (decls, lhs, e_btrue)
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("the environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let mut eq = |a: ExprId, b: ExprId| {
            let (a, b) = (
                w.eval(a, EnvId::EMPTY, Sub::ID).expect("a value"),
                w.eval(b, EnvId::EMPTY, Sub::ID).expect("a value"),
            );
            w.def_eq(a, b).expect("no failure")
        };
        assert!(eq(lhs, rhs));
        assert!(eq(rhs, lhs));
    }
}
