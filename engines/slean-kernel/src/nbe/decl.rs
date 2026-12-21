//! Checking declarations with the evaluation-based checker, and the parallel driver.
//!
//! Axioms, definitions, theorems and opaque constants, of any safety, are checked by [`Vk`].
//! Inductive blocks and quotient constants go to each worker's block checker, an evaluation-based
//! kernel of its own on the terms of the constants they generate ([`super::block::BlockTc`]).

use slean_term::decl::*;
use slean_term::*;

use super::Vk;
use super::value::*;
use crate::env::Env;
use crate::error::{Detail, Failure, KernelError, R, reject, reject_as};
use crate::{CheckError, CheckOptions, CheckReport};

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
    pub(super) fn begin(&mut self, ps: &[NameId]) {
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
                    return crate::error::decline(format!(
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
        // spec 014 DEC-21: the type's value is checked. `check_constant_val`'s `ensure_sort(sort,
        // type)`: Lean's `typeExpected` names the type.
        let tv = self.eval(cv.ty, EnvId::EMPTY, Sub::ID)?;
        let s = self.check_v(tv)?;
        match self.ensure_sort(s) {
            Ok(l) => Ok(l),
            Err(err) => self.type_expected_value(err, tv),
        }
    }

    fn check_closed(&self, n: NameId, e: ExprId) -> R<()> {
        if e == ExprId::NONE {
            return reject(format!(
                "declaration '{}' is missing a required expression",
                self.name_str(n)
            ));
        }
        let node = self.ex(e);
        if node.has_mvar() {
            return reject_as(
                format!("declaration has metavariables '{}'", self.name_str(n)),
                Detail::DeclHasMVars(n, e),
                false,
            );
        }
        if node.has_fvar() {
            return reject_as(
                format!("declaration has free variables '{}'", self.name_str(n)),
                Detail::DeclHasFVars(n, e),
                false,
            );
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
        // spec 014 DEC-21: the value's value is checked against the type's.
        let v = self.eval(value, EnvId::EMPTY, Sub::ID)?;
        let (ok, vt) = if self.tag(v) == Tag::Lam && self.tag(t) == Tag::Pi {
            let ok = super::dbg_scope!(self, "check-value", self.check_against_v(v, t))?;
            (ok, None)
        } else {
            let vt = super::dbg_scope!(self, "infer-value", self.check_v(v))?;
            (
                vt == t || super::dbg_scope!(self, "value-deq", self.def_eq(vt, t))?,
                Some(vt),
            )
        };
        if !ok {
            return self.decl_type_mismatch(cv.name, value, vt);
        }
        Ok(())
    }

    /// spec 014 FR31: Lean's `declTypeMismatch`, with the value's type read back: the type its
    /// check inferred, or, when it checked a function against its type, the one inferred now for
    /// the report (the verdict stands; a failure there leaves the message alone).
    #[cold]
    #[inline(never)]
    fn decl_type_mismatch(&mut self, n: NameId, value: ExprId, vt: Option<V>) -> R<()> {
        let msg = format!("declaration type mismatch, '{}'", self.name_str(n));
        let given = (|| {
            let vt = match vt {
                Some(vt) => vt,
                None => {
                    let v = self.eval(value, EnvId::EMPTY, Sub::ID)?;
                    self.check_v(v)?
                }
            };
            let mut rb = super::terms::ReadBack::new(Default::default());
            let g = self.term_of(vt, &mut rb)?;
            self.with_lets(g, &mut rb)
        })();
        match given {
            Ok(g) => reject_as(
                msg,
                Detail::DeclTypeMismatch(g),
                !self.block_defs.is_empty(),
            ),
            Err(_) => reject(msg),
        }
    }

    /// Checks an axiom, safe definition, theorem or safe opaque constant. Its rejections where
    /// Lean's kernel throws an exception on the terms it checks (an argument that does not fit its
    /// function, a function or a type expected, an invalid projection, a `let` value of another
    /// type) carry that exception, built by this check: its terms read back, in the local context
    /// of the binders and `let`s they name (spec 014 FR31).
    pub(crate) fn check_constant(&mut self, c: &ConstantInfo) -> R<()> {
        let before = per_decl_stats().then_some(self.stats);
        // An inductive block's checker reads its constants' terms back over the block's free
        // variables ([`super::block::BlockTc`]): its read-back state stays.
        let own_rb = self.query_rb.is_none();
        if own_rb {
            self.query_rb = Some(super::terms::ReadBack::new(Default::default()));
        }
        let exceptions = std::mem::replace(&mut self.exceptions, true);
        let holed = std::mem::replace(&mut self.holed, false);
        let mut r = self.check_constant_inner(c);
        if self.holed && r.as_ref().is_err_and(|e| e.detail.is_some()) {
            // spec 014 FR31: Lean's kernel opens a local for every binder, and its exception's
            // local context holds them all (one whose body does not read it still shadows another
            // of its name: `x✝`). The check that built the exception is made again with a local
            // for every binder ([`Vk::with_binder_var`]); a rejection is rare.
            self.holes_off = true;
            r = self.check_constant_inner(c);
            self.holes_off = false;
        }
        self.holed |= holed;
        if own_rb {
            self.query_rb = None;
        }
        self.exceptions = exceptions;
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

    /// The constants `value` names, each once, in the order a depth-first walk meets them.
    fn value_constants(&self, value: ExprId) -> Vec<NameId> {
        let mut out = Vec::new();
        if value == ExprId::NONE {
            return out;
        }
        let mut seen: rustc_hash::FxHashSet<ExprId> = rustc_hash::FxHashSet::default();
        let mut stack = vec![value];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.ex(e).shape() {
                Shape::Const(c, _) => {
                    if !out.contains(&c) {
                        out.push(c);
                    }
                }
                Shape::App(f, a) => {
                    stack.push(a);
                    stack.push(f);
                }
                Shape::Lam(t, b) | Shape::Pi(t, b) => {
                    stack.push(b);
                    stack.push(t);
                }
                Shape::Let(t, v) => {
                    stack.push(self.st.let_body(e));
                    stack.push(v);
                    stack.push(t);
                }
                Shape::MData(_, x) | Shape::Proj(_, x) => stack.push(x),
                _ => {}
            }
        }
        out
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
                // Mathlib's `compile_inductive` gives the members of its blocks (`Foo.rec✝`,
                // `Foo.rec_1✝`, calling each other) their inductive types' `all`, none of them
                // in it: in an export, the definitions the value names that share `d`'s
                // safety, universe parameters and `all` are of its block. (A declaration's
                // members get the block itself for `all`: `nbe_bridge`.)
                for n in self.value_constants(d.value) {
                    if n != d.cval.name
                        && !self.block_defs.contains(&n)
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
                // `add_mutual` checks the value with the block added: the environment of its
                // exceptions (spec 014 FR31).
                r.map_err(|mut e| {
                    if let Some(rej) = e.detail.as_mut() {
                        rej.in_value = true;
                    }
                    e
                })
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
                    return reject_as(
                        format!(
                            "type of theorem '{}' is not a proposition",
                            self.name_str(t.cval.name)
                        ),
                        Detail::ThmTypeIsNotProp(t.cval.name, t.cval.ty),
                        false,
                    );
                }
                let v = self.theorem_value(t.cval.name, t.value)?;
                self.check_value(&t.cval, v)
            }
            // Checked safe, unsafe or not, as Lean's kernel checks it.
            ConstantInfo::Opaque(o) => {
                self.safety = DefinitionSafety::Safe;
                self.check_header(&o.cval)?;
                self.check_value(&o.cval, o.value)
            }
            _ => reject("internal error: not a constant for the evaluation-based checker"),
        }
    }
}

/// Whether the worker's evaluation-based checker decides a declaration itself: every axiom,
/// definition, theorem and opaque constant, of any safety (spec 014 FR15). The quotient package's
/// constants and inductive blocks, whose constants Lean's kernel generates, go to its block checker
/// (FR9).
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

/// One kernel thread: the evaluation-based kernel, and the evaluation-based kernel that checks its
/// inductive blocks and the quotient package (spec 014 FR9), on terms of an overlay of its own
/// (those of the constants they generate), made the first time one is checked.
pub struct Worker<
    'a,
    const OVERLAY: bool = false,
    const FLAT: bool = false,
    L: crate::loader::EnvLoader = crate::loader::NoLoader,
> {
    pub(crate) vk: Vk<'a, OVERLAY, FLAT, L>,
    blk: Option<Box<Vk<'a, true, FLAT, L>>>,
    store: &'a Frozen,
    env: &'a Env<'a>,
    /// What the block checker is made with ([`Worker::set_limits`], [`Worker::set_stack_room`],
    /// [`Worker::set_theorem_values`], [`Worker::count_unfolds`]).
    steps: Option<u64>,
    cancel: Option<fn() -> bool>,
    stack_room: Option<usize>,
    theorem_values: Option<crate::TheoremSource>,
    counting: bool,
}

/// Local terms the block checker keeps before starting a new session, at most.
const BLOCK_SESSION_EXPRS: usize = 1 << 22;

/// How many times [`Worker::check_decoded`] checks a declaration again after loading the constants
/// its check looked up unloaded: each time loads at least one more.
const MISSED_RETRIES: u32 = 8;

impl<'a, const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    Worker<'a, OVERLAY, FLAT, L>
{
    /// The local terms past which the block checker starts a new session: four of the
    /// evaluation-based checker's sessions, from 2^20 to [`BLOCK_SESSION_EXPRS`] (spec 014 FR17).
    fn block_limit(&self) -> usize {
        (4 * self.vk.session).clamp(1 << 20, BLOCK_SESSION_EXPRS)
    }

    /// A worker for the declarations of `env` (built by [`crate::build_env`]), over `buffers`, an
    /// earlier worker's ([`Worker::into_buffers`]) or new ones: a worker made per declaration (the
    /// kernel on `addDecl`, spec 014 FR15) reuses memory the process already has rather than
    /// faulting in fresh pages. A constant `env` does not hold comes from `loading`, its terms
    /// decoded into the worker's overlay the first time a check names it in a session, with order
    /// 0 (visible to every declaration); a rejection after a lookup the loader did not answer is a
    /// decline. A worker whose loader loads reads overlay terms (`OVERLAY`). `loading` also holds
    /// the constants the worker's inductive blocks and quotient package generate (spec 014 FR9):
    /// [`crate::loader::NoLoader`]'s, for an environment that holds every constant.
    pub fn with_loader(
        store: &'a Frozen,
        env: &'a Env,
        buffers: super::Buffers,
        loading: &'a crate::loader::Loading<L>,
    ) -> Worker<'a, OVERLAY, FLAT, L> {
        assert!(
            OVERLAY || !L::LOADS,
            "a worker whose loader loads reads overlay terms"
        );
        let mut vk = Vk::with_buffers(store, env, buffers);
        vk.loading = Some(loading);
        Worker {
            vk,
            blk: None,
            store,
            env,
            steps: None,
            cancel: None,
            stack_room: None,
            theorem_values: None,
            counting: false,
        }
    }

    /// The block checker, made the first time.
    fn blk(&mut self) -> &mut Vk<'a, true, FLAT, L> {
        if self.blk.is_none() {
            let mut b = Box::new(Vk::with_buffers(
                self.store,
                self.env,
                super::Buffers::small(),
            ));
            b.loading = self.vk.loading;
            b.set_limits(self.steps, self.cancel);
            if let Some(room) = self.stack_room {
                b.set_stack_room(room);
            }
            b.set_theorem_values(self.theorem_values.clone());
            if self.counting {
                b.diag_unfolds = Some(Default::default());
            }
            self.blk = Some(b);
        }
        self.blk.as_mut().expect("made just above")
    }

    /// The block checker with room for a block: a new session when the last ones grew it past
    /// [`Worker::block_limit`] (giving back what a heavy block grew it to).
    fn blk_with_room(&mut self) -> &mut Vk<'a, true, FLAT, L> {
        let limit = self.block_limit();
        let b = self.blk();
        if b.session_full() || b.st.num_local_exprs() > limit {
            b.reset_session();
        }
        b
    }

    /// Checks, on the block checker, the inductive block or quotient constant that is declaration
    /// `k` of `decls` (in the block checker's overlay, or the store's), each constant the kernel
    /// generates checked to be the one `decls` states (spec 014 FR9).
    fn check_generated(&mut self, decls: &[ExportDecl], k: usize) -> R<()> {
        let loading = self.vk.loading.expect("a worker's loading");
        let b = self.blk();
        let mut tc = super::block::BlockTc::new(b, loading, k as u32);
        let r = tc.check_generated(&decls[k]);
        let r = tc.finish(r);
        if matches!(&r, Err(e) if e.failure == Failure::Decline) {
            self.blk().reset_session();
        }
        r
    }

    /// The bytes of the block checker's overlay terms.
    fn block_bytes(&self) -> usize {
        self.blk.as_ref().map_or(0, |b| b.st.local_bytes())
    }

    /// The terms of the block checker's overlay: those of the constants
    /// [`Worker::add_inductive_decoded`] and [`Worker::add_quot`] give back, and of their
    /// rejections' exceptions.
    pub fn block_terms(&mut self) -> &slean_term::Local<'a> {
        &self.blk().st
    }

    /// The worker's large allocations, for the next worker.
    pub fn into_buffers(self) -> super::Buffers {
        self.vk.into_buffers()
    }

    /// The terms of the worker's overlay: a query's decoded terms and its answer
    /// ([`Worker::query`]).
    pub fn terms(&self) -> &slean_term::Local<'a> {
        &self.vk.st
    }

    /// spec 014 FR29: query `q` on the terms `decode` gives (decoded into the worker's overlay),
    /// answered by the evaluation-based kernel. The local context's declarations become its own
    /// locals, in order; a term the answer reads back names them by their terms.
    pub fn query(
        &mut self,
        q: super::Query,
        decode: impl FnOnce(&mut slean_term::Local<'a>) -> super::QueryTerms,
    ) -> R<super::QueryAnswer> {
        // A query's session serves queries alone (spec 014 FR79).
        self.vk.enter_mode(super::SessionMode::Query);
        let terms = decode(&mut self.vk.st);
        self.vk.query = true;
        self.vk.exceptions = true;
        let mut opened: Vec<super::value::V> = Vec::with_capacity(terms.locals.len());
        let r = self.query_in(q, &terms, &mut opened);
        for &x in opened.iter().rev() {
            self.vk.close(x);
        }
        self.vk.query = false;
        self.vk.exceptions = false;
        r
    }

    /// [`Worker::query`] once decoded: the locals opened go to `opened`.
    fn query_in(
        &mut self,
        q: super::Query,
        terms: &super::QueryTerms,
        opened: &mut Vec<super::value::V>,
    ) -> R<super::QueryAnswer> {
        use super::value::{EnvId, Sub, V};
        let mut env = EnvId::EMPTY;
        let mut fvars: Vec<ExprId> = Vec::with_capacity(terms.locals.len());
        let mut locals: rustc_hash::FxHashMap<u32, ExprId> = rustc_hash::FxHashMap::default();
        // The variables of no declaration first: locals of no known type.
        for &fv in &terms.outside {
            let x = self.vk.open_local(V::NONE, V::NONE);
            opened.push(x);
            locals.insert(self.vk.node(x).a, fv);
            env = self.vk.push(env, x);
            fvars.push(fv);
        }
        for &(fv, ty, val) in &terms.locals {
            let ty = crate::expr::abstract_fvars(&mut self.vk.st, ty, &fvars);
            let ty = self.vk.eval(ty, env, Sub::ID)?;
            let val = match val {
                Some(v) => {
                    let v = crate::expr::abstract_fvars(&mut self.vk.st, v, &fvars);
                    self.vk.eval(v, env, Sub::ID)?
                }
                None => V::NONE,
            };
            let x = self.vk.open_local(ty, val);
            opened.push(x);
            locals.insert(self.vk.node(x).a, fv);
            env = self.vk.push(env, x);
            fvars.push(fv);
        }
        let args: Vec<ExprId> = terms
            .args
            .iter()
            .map(|&a| crate::expr::abstract_fvars(&mut self.vk.st, a, &fvars))
            .collect();
        self.vk.answer(q, &args, env, locals)
    }

    /// Uses `values` for the theorem values left out of the store (spec 014 FR12).
    pub fn set_theorem_values(&mut self, values: Option<crate::TheoremSource>) {
        self.vk.set_theorem_values(values.clone());
        if let Some(b) = self.blk.as_mut() {
            b.set_theorem_values(values.clone());
        }
        self.theorem_values = values;
    }

    /// Bounds the checks that follow ([`Vk::set_limits`]): at most `steps` counted steps each, and
    /// `cancel` polled; past either, a check declines.
    pub fn set_limits(&mut self, steps: Option<u64>, cancel: Option<fn() -> bool>) {
        self.vk.set_limits(steps, cancel);
        if let Some(b) = self.blk.as_mut() {
            b.set_limits(steps, cancel);
        }
        (self.steps, self.cancel) = (steps, cancel);
    }

    /// Declares the room left on the current thread's stack.
    pub fn set_stack_room(&mut self, bytes: usize) {
        self.vk.set_stack_room(bytes);
        if let Some(b) = self.blk.as_mut() {
            b.set_stack_room(bytes);
        }
        self.stack_room = Some(bytes);
    }

    /// Checks declaration `k` of an export whose constants are all in the environment (or
    /// come from the worker's loader, [`Worker::with_loader`]).
    pub fn check(&mut self, decls: &[ExportDecl], k: usize) -> R<()> {
        // A check's session serves declarations' checks alone (spec 014 FR79).
        self.vk.enter_mode(super::SessionMode::Check);
        crate::decline_if_too_deep(&self.vk.st, &decls[k])?;
        if handled(&decls[k]) {
            if self.vk.session_full() {
                self.vk.reset_session();
            }
            self.vk.limit = k as u32;
            let ExportDecl::Constant(c) = &decls[k] else {
                unreachable!()
            };
            if debug_decl() {
                if let Ok(t) = self.vk.eval(c.cval().ty, EnvId::EMPTY, Sub::ID) {
                    eprintln!("type: {}", self.vk.pp(t, 12));
                }
                if let Some(v) = c.value()
                    && v != ExprId::NONE
                    && let Ok(v) = self.vk.eval(v, EnvId::EMPTY, Sub::ID)
                {
                    eprintln!("value: {}", self.vk.pp(v, 12));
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
            #[cfg(feature = "nbe-stats")]
            let t = std::time::Instant::now();
            let r = self.check_generated(decls, k);
            #[cfg(feature = "nbe-stats")]
            {
                self.vk.stats.ref_decls += 1;
                self.vk.stats.ref_ns += t.elapsed().as_nanos() as u64;
            }
            r
        }
    }

    /// Counts the definitions the worker unfolds from now on, by constant (Lean's `diagnostics`,
    /// spec 014 FR15).
    pub fn count_unfolds(&mut self) {
        self.vk.diag_unfolds = Some(Default::default());
        if let Some(b) = self.blk.as_mut() {
            b.diag_unfolds = Some(Default::default());
        }
        self.counting = true;
    }

    /// The unfoldings counted since [`Worker::count_unfolds`], which stops counting, by the
    /// worker's checkers, each with the overlay that holds their names.
    pub fn take_unfolds(&mut self) -> Vec<(Vec<(NameId, u64)>, &slean_term::Local<'a>)> {
        self.counting = false;
        let mut out = Vec::with_capacity(2);
        let counts = self.vk.diag_unfolds.take().unwrap_or_default();
        out.push((counts.into_iter().collect(), &self.vk.st));
        if let Some(b) = self.blk.as_mut() {
            let counts = b.diag_unfolds.take().unwrap_or_default();
            out.push((counts.into_iter().collect(), &b.st));
        }
        out
    }

    /// Lean's `add_inductive` for the inductive declaration `decode` writes into the block
    /// checker's overlay (spec 014 FR9, FR15): the constants the block generates, checked, their
    /// terms the block checker's ([`Worker::block_terms`]). Needs a loader
    /// ([`Worker::with_loader`]).
    pub fn add_inductive_decoded(
        &mut self,
        decode: impl FnOnce(&mut slean_term::Local<'a>) -> super::inductive::IndDecl,
    ) -> R<Vec<ConstantInfo>> {
        let loading = self
            .vk
            .loading
            .expect("add_inductive_decoded needs a worker with a loader (Worker::with_loader)");
        let b = self.blk_with_room();
        b.clear_own();
        let d = decode(&mut b.st);
        // The block is the check's only own declaration, after every constant of the environment.
        let mut tc = super::block::BlockTc::new(b, loading, u32::MAX);
        let r = super::inductive::add_inductive(&mut tc, &d);
        let r = tc.finish(r);
        self.blk_settle(r)
    }

    /// Lean's `add_quot` (spec 014 FR15): the quotient package's constants, checked, their terms
    /// the block checker's ([`Worker::block_terms`]). Needs a loader ([`Worker::with_loader`]).
    pub fn add_quot(&mut self) -> R<Vec<ConstantInfo>> {
        let loading = self
            .vk
            .loading
            .expect("add_quot needs a worker with a loader (Worker::with_loader)");
        let b = self.blk_with_room();
        b.clear_own();
        let mut tc = super::block::BlockTc::new(b, loading, u32::MAX);
        let r = super::quot::add_quot(&mut tc);
        let r = tc.finish(r);
        self.blk_settle(r)
    }

    /// `r`, the block checker's session ended after a decline (it may be mid-way through an
    /// operation).
    fn blk_settle<T>(&mut self, r: R<T>) -> R<T> {
        if matches!(&r, Err(e) if e.failure == Failure::Decline) {
            self.blk().reset_session();
        }
        r
    }

    /// Checks declarations `1..` of what `decode` writes into this worker's overlay, each at its
    /// order (entry 0 is never checked), as [`Worker::check`] would with them in the environment,
    /// and drops their terms with the session (spec 014 FR15): a check holds only the
    /// declarations in flight. The worker decodes after starting a new session if the current
    /// one is full, and again, into whichever overlay checks next, after a session ends: the
    /// block checker's for a declaration it checks (an inductive block, the quotient package),
    /// the evaluation-based checker's after a new session. `decode` must write the same
    /// declarations each time. Stops at the first failure. Needs a loader
    /// ([`Worker::with_loader`]).
    pub fn check_decoded(
        &mut self,
        mut decode: impl FnMut(&mut slean_term::Local<'a>) -> Vec<ExportDecl>,
    ) -> R<()> {
        // A check's session serves declarations' checks alone (spec 014 FR79).
        self.vk.enter_mode(super::SessionMode::Check);
        let loading = self
            .vk
            .loading
            .expect("check_decoded needs a worker with a loader (Worker::with_loader)");
        let mut decls: Vec<ExportDecl> = Vec::new();
        // The session the evaluation-based checker's copy is of, and the block checker's copy.
        let mut vk_epoch = None;
        let mut port: Option<(Vec<ExportDecl>, u64)> = None;
        let mut r = Ok(());
        if self.vk.session_full() {
            self.vk.reset_session();
        }
        let (mut k, mut retries) = (1, 0);
        // Cumulative missed constant names across retries (spec 014 FR15): preserved across
        // `reset_session()` so a second retry never forgets constants loaded by an earlier retry,
        // and overlay-local `NameId`s are captured as owned paths before `reset_session()` drops
        // the overlay.
        let mut pinned_vk: Vec<SavedName> = Vec::new();
        let mut pinned_blk: Vec<SavedName> = Vec::new();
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
                // accumulate the missed names before resetting, then reload ALL pinned names on a
                // fresh session (no second checker takes it).
                if retries < MISSED_RETRIES && self.load_missed(&mut pinned_vk, &mut pinned_blk)? {
                    retries += 1;
                    continue;
                }
                if matches!(&r, Err(e) if e.failure == Failure::Decline) {
                    self.vk.reset_session();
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
        if let Some(b) = self.blk.as_mut() {
            b.clear_own();
        }
        r
    }

    /// Starts a new session with every constant missed across retries loaded: whether at least one
    /// new constant was loaded.
    fn load_missed(
        &mut self,
        pinned_vk: &mut Vec<SavedName>,
        pinned_blk: &mut Vec<SavedName>,
    ) -> R<bool> {
        let mut loaded = load_missed_into(&mut self.vk, pinned_vk)?;
        if let Some(b) = self.blk.as_mut() {
            loaded |= load_missed_into(b, pinned_blk)?;
        }
        Ok(loaded)
    }

    /// [`Worker::check_decoded`] of declaration `k` of `decls` (the evaluation-based checker's
    /// copy); `port` is the block checker's copy and the session it is of.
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
            // Leave `self.vk`'s overlay intact until `load_missed` captures any overlay-local
            // `missed_names` before calling `reset_session()`.
            return r;
        }
        let loading = self.vk.loading.expect("check_decoded needs a loader");
        let b = self.blk_with_room();
        if !matches!(port, Some((_, e)) if *e == b.epoch) {
            let d = decode(&mut b.st);
            b.set_own(&d, loading);
            *port = Some((d, b.epoch));
        }
        let (d, _) = port.as_ref().expect("decoded just above");
        self.check_generated(d, k)
    }

    /// Drops everything learnt (after a failure: later declarations may depend on it).
    pub fn reset(&mut self) {
        self.vk.reset_session();
        if let Some(b) = self.blk.as_mut() {
            b.reset_session();
        }
    }
}

/// A missed constant name captured before `reset_session()` wipes the overlay: store-resident ids
/// stay valid across resets, while overlay-local ids are saved as their path components and
/// re-interned into the fresh overlay.
#[derive(Clone, PartialEq, Eq)]
enum SavedName {
    Store(NameId),
    Local(Vec<NameSeg>),
}

#[derive(Clone, PartialEq, Eq)]
enum NameSeg {
    Str(String),
    Num(u64),
}

fn save_name<T: Terms>(st: &T, id: NameId) -> SavedName {
    if !id.is_local() {
        return SavedName::Store(id);
    }
    let mut segs = Vec::new();
    let mut cur = id;
    loop {
        match st.name(cur).view() {
            NameView::Anonymous => break,
            NameView::Str(p, s) => {
                segs.push(NameSeg::Str(st.str(s).to_owned()));
                cur = p;
            }
            NameView::Num(p, k) => {
                segs.push(NameSeg::Num(k));
                cur = p;
            }
        }
    }
    segs.reverse();
    SavedName::Local(segs)
}

fn restore_name<T: TermsMut>(st: &mut T, saved: &SavedName) -> NameId {
    match saved {
        SavedName::Store(id) => *id,
        SavedName::Local(segs) => {
            let mut cur = NameId::ANONYMOUS;
            for seg in segs {
                cur = match seg {
                    NameSeg::Str(s) => st.mk_name_str(cur, s),
                    NameSeg::Num(k) => st.mk_name_num(cur, *k),
                };
            }
            cur
        }
    }
}

/// [`Worker::load_missed`] for one of the worker's checkers.
fn load_missed_into<const O: bool, const F: bool, L: crate::loader::EnvLoader>(
    vk: &mut Vk<'_, O, F, L>,
    pinned: &mut Vec<SavedName>,
) -> R<bool> {
    let names = std::mem::take(&mut *vk.missed_names.borrow_mut());
    if names.is_empty() {
        return Ok(false);
    }
    let mut grew = false;
    for n in names {
        let saved = save_name(&vk.st, n);
        if !pinned.contains(&saved) {
            pinned.push(saved);
            grew = true;
        }
    }
    if !grew {
        return Ok(false);
    }
    vk.reset_session();
    let mut loaded = false;
    for saved in pinned.iter() {
        let id = restore_name(&mut vk.st, saved);
        vk.ensure_const(id)?;
        loaded |= vk.decl_any(id).is_some();
    }
    Ok(loaded)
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
    let env = match crate::build_env(store, decls) {
        Ok(env) => env,
        Err(e) => {
            return CheckReport {
                result: Err(e.clone()),
                slowest: Vec::new(),
                errors: vec![e],
                workers: 0,
            };
        }
    };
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
    let none = &|| crate::loader::NoLoader;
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
        check_nbe_impl::<true, true, L, F>(store, env, decls, opts, make)
    } else {
        check_nbe_impl::<true, false, L, F>(store, env, decls, opts, make)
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
    make: &F,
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
    let orders = if opts.names_only_earlier {
        super::ConstOrders::sparse(store)
    } else {
        super::ConstOrders::new(store)
    };
    // A theorem whose value is left out names only earlier constants when its source says so
    // (spec 014 FR20): then checking it after a later declaration keeps what was learnt.
    let values_name_only_earlier = opts
        .theorem_values
        .as_ref()
        .is_some_and(|s| s.0.names_only_earlier());
    let orders = &orders;
    // Whether the declarations name only constants before them (spec 014 FR57).
    let early = AtomicBool::new(opts.names_only_earlier);
    let t0 = std::time::Instant::now();
    let mut workers = 0;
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
        let few = todo.len() < FEW_DECLARATIONS;
        // spec 014 FR57: an export whose declarations name only constants before them (all of
        // Lean's) needs the table for its inductive blocks alone, filled term by term.
        let early = &early;
        let fill = move || {
            if orders.names_only_earlier(store, env, decls) {
                early.store(true, Ordering::Release);
            } else {
                orders.fill(store, env);
            }
        };
        if opts.names_only_earlier {
            // Known from the export's reader: no pass.
        } else if (threads > 1 && !few) || most {
            s.spawn(fill);
        } else if opts.only.is_none() {
            fill();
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
        let mut handles: Vec<std::thread::ScopedJoinHandle<'_, ()>> = Vec::new();
        for i in 0..threads {
            // spec 014 FR48: the workers past the first of a check of few declarations start
            // only if the first has not finished them in its head start.
            if i == 1 && few {
                let until = std::time::Instant::now() + HEAD_START;
                while !handles[0].is_finished() && std::time::Instant::now() < until {
                    std::thread::sleep(std::time::Duration::from_micros(100));
                }
                if handles[0].is_finished() {
                    break;
                }
            }
            let (env, stop, errors, times, todo, stats) =
                (env, &stop, &errors, &times, &todo, &stats);
            let (deferred, in_flight) = (&deferred, &in_flight);
            let gate = gate.clone();
            let (current, started, checked) = (&current[i], &started[i], &checked);
            let h = std::thread::Builder::new()
                .name(format!("slean-kernel-{i}"))
                .stack_size(crate::limits::STACK_SIZE)
                .spawn_scoped(s, move || {
                    // Sessions sized to this worker's share (spec 014 FR17); a loader of its own
                    // (when the environment does not hold every constant), which holds what its
                    // inductive blocks generate.
                    let loading = crate::loader::Loading::new(make());
                    let buffers = super::Buffers::for_workers_within(threads, opts.session_budget);
                    let mut w =
                        Worker::<OVERLAY, FLAT, L>::with_loader(store, env, buffers, &loading);
                    w.set_theorem_values(opts.theorem_values.clone());
                    w.set_stack_room(crate::limits::STACK_SIZE);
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
                            && ((!(early.load(Ordering::Acquire)
                                && matches!(decls[k], ExportDecl::Constant(_)))
                                && decl_terms(&decls[k]).iter().enumerate().any(|(i, &e)| {
                                    orders.of(store, env, e) > k as u32 + own_ok(&decls[k], i)
                                }))
                                || names_own_ctor_or_rec(store, &decls[k])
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
                                let r = w.block_bytes();
                                if v + e + o + c + r >= heavy_bytes() {
                                    let (vals, terms) = w.vk.held();
                                    let name = crate::decl_name(&decls[k])
                                        .map_or_else(String::new, |n| store.name_to_string(n));
                                    slean_base::logln!(
                                        "nbe-heavy",
                                        "nbe-heavy {name} (#{k}): its worker holds {} MiB: values {} MiB ({vals}), environments {} MiB, overlay {} MiB ({terms} terms), caches {} MiB ({}), block checker {} MiB, regions rolled back {} ({} values given back)",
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
                            if let Some(h) = &opts.checked {
                                (h.0)(k);
                            }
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
        workers = handles.len();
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
        workers,
    }
}

/// spec 014 FR48: a check of fewer declarations than this (most of the Lean Kernel Arena's
/// tests) starts its workers past the first only once the first has checked for
/// [`HEAD_START`] without finishing, and runs the pass over the constants of every term
/// itself: starting three more workers, each with its tables, took longer than checking such
/// an export.
const FEW_DECLARATIONS: usize = 64;

/// The time the first worker of a check of few declarations checks alone (spec 014 FR48).
const HEAD_START: std::time::Duration = std::time::Duration::from_millis(3);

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
        match store.expr_view(e) {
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
    use crate::nbe::inductive::{IndDecl, IndType};

    /// spec 014 DEC-21: a binder whose body does not read its variable opens no local (an arrow's
    /// codomain and an unused binder's body are checked under the placeholder, the same value for
    /// every such binder): checking an axiom whose type is 64 arrows opens none, and one of a
    /// dependent function type opens its one.
    #[test]
    fn a_binder_its_body_does_not_read_opens_no_local() {
        let store = slean_term::Store::new();
        let (arrows, dependent, a, d) = {
            let mut b = store.builder();
            let x = b.mk_name_str(NameId::ANONYMOUS, "x");
            let a = b.mk_name_str(NameId::ANONYMOUS, "arrows");
            let d = b.mk_name_str(NameId::ANONYMOUS, "dependent");
            let prop = b.mk_sort(LevelId::ZERO);
            let mut arrows = prop;
            for _ in 0..64 {
                arrows = b.mk_pi(x, prop, arrows, BinderInfo::Default);
            }
            let v0 = b.mk_bvar(0);
            let dependent = b.mk_pi(x, prop, v0, BinderInfo::Default);
            (arrows, dependent, a, d)
        };
        let axiom = |name, ty| {
            ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
                cval: ConstantVal {
                    name,
                    level_params: Vec::new(),
                    ty,
                },
                is_unsafe: false,
            }))
        };
        let decls = vec![axiom(a, arrows), axiom(d, dependent)];
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("the environment");
        let loading = crate::loader::Loading::new(crate::loader::NoLoader);
        let mut w: Worker<'_> =
            Worker::with_loader(&store, &env, super::super::Buffers::small(), &loading);
        w.check(&decls, 0).expect("the arrows are a type");
        assert_eq!(w.vk.lctx.len(), 0, "no local for an arrow");
        w.check(&decls, 1).expect("a dependent function type");
        assert_eq!(w.vk.lctx.len(), 1, "the dependent binder's local");
    }

    /// spec 014 FR79: a session serves queries or declarations' checks, never both. A query on a
    /// worker whose session checked declarations starts a session of its own, and so does a check
    /// after a query, so no memo made in one mode answers the other. Two checks, or two queries,
    /// share their session.
    #[test]
    fn a_session_serves_queries_or_checks_never_both() {
        let store = slean_term::Store::new();
        let (decls, prop) = {
            let mut b = store.builder();
            let n = b.mk_name_str(NameId::ANONYMOUS, "p");
            let m = b.mk_name_str(NameId::ANONYMOUS, "q");
            let prop = b.mk_sort(LevelId::ZERO);
            let axiom = |name| {
                ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
                    cval: ConstantVal {
                        name,
                        level_params: Vec::new(),
                        ty: prop,
                    },
                    is_unsafe: false,
                }))
            };
            (vec![axiom(n), axiom(m)], prop)
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("the environment");
        let loading = crate::loader::Loading::new(crate::loader::NoLoader);
        let mut w: Worker<'_> =
            Worker::with_loader(&store, &env, super::super::Buffers::small(), &loading);
        let query = |w: &mut Worker<'_>| {
            w.query(super::super::Query::Check, |_| super::super::QueryTerms {
                locals: vec![],
                outside: vec![],
                args: vec![prop],
            })
            .expect("Prop is a type");
        };
        w.check(&decls, 0).expect("an axiom");
        let checked = w.vk.epoch;
        w.check(&decls, 1).expect("an axiom");
        assert_eq!(w.vk.epoch, checked, "two checks share a session");
        query(&mut w);
        let queried = w.vk.epoch;
        assert!(queried > checked, "a query after a check starts a session");
        query(&mut w);
        assert_eq!(w.vk.epoch, queried, "two queries share a session");
        w.check(&decls, 1).expect("an axiom");
        assert!(
            w.vk.epoch > queried,
            "a check after a query starts a session"
        );
    }
    /// spec 014 FR9: whether an inductive block's parameters match is decided definitionally, by
    /// the evaluation-based kernel: a mutual block whose second type's parameter has the first's
    /// type written as a redex is accepted, one whose parameter has another type is rejected.
    #[test]
    fn a_block_s_parameters_are_compared_definitionally() {
        let store = slean_term::Store::new();
        let (a, b_name, first, good, bad) = {
            let mut b = store.builder();
            let x = b.mk_name_str(NameId::ANONYMOUS, "x");
            let a = b.mk_name_str(NameId::ANONYMOUS, "A");
            let b_name = b.mk_name_str(NameId::ANONYMOUS, "B");
            let one = b.mk_succ(LevelId::ZERO);
            let two = b.mk_succ(one);
            let (s0, s1, s2) = (b.mk_sort(LevelId::ZERO), b.mk_sort(one), b.mk_sort(two));
            // The block's first type, `(x : Sort 1) → Sort 1`.
            let first = b.mk_pi(x, s1, s1, BinderInfo::Default);
            // `(x : (fun y : Sort 2 => y) (Sort 1)) → Sort 1`, and `(x : Sort 0) → Sort 1`.
            let v0 = b.mk_bvar(0);
            let id = b.mk_lam(x, s2, v0, BinderInfo::Default);
            let redex = b.mk_app(id, s1);
            let good = b.mk_pi(x, redex, s1, BinderInfo::Default);
            let bad = b.mk_pi(x, s0, s1, BinderInfo::Default);
            (a, b_name, first, good, bad)
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let loading = crate::loader::Loading::new(crate::loader::NoLoader);
        let mut w: Worker<'_> =
            Worker::with_loader(&store, &env, super::super::Buffers::small(), &loading);
        let block = |second| IndDecl {
            lparams: Vec::new(),
            nparams: 1,
            types: vec![
                IndType {
                    name: a,
                    ty: first,
                    ctors: Vec::new(),
                },
                IndType {
                    name: b_name,
                    ty: second,
                    ctors: Vec::new(),
                },
            ],
            is_unsafe: false,
        };
        let generated = w
            .add_inductive_decoded(|_| block(good))
            .expect("a redex of the first type's parameter type matches it");
        assert_eq!(generated.len(), 4);
        let e = w
            .add_inductive_decoded(|_| block(bad))
            .expect_err("a parameter of another type does not match");
        assert_eq!(e.failure, Failure::Reject);
        assert_eq!(e.msg, "parameters of all inductive datatypes must match");
    }

    /// spec 014 FR45: a wide application of a definition of the shape of a `casesOn` (here an
    /// enumeration's of 20 constructors, as Lean makes it) on a constructor is its constructor's
    /// minor premise, applied to the arguments past the definition's lambdas, without the
    /// application's spine or the recursor's being made; on a major premise that reduces to a
    /// constructor (a definition), without the recursor's; on one that does not (an axiom), the
    /// application unfolds as before.
    #[test]
    fn a_wide_cases_on_a_constructor_is_its_minor_premise_alone() {
        const N: usize = 20;
        let store = slean_term::Store::new();
        let (decls, c, ctors, queries) = {
            let mut b = store.builder();
            let name = |b: &mut slean_term::Builder<'_>, s: &str| b.mk_name_from_dotted(s);
            let e = name(&mut b, "E");
            let rec = name(&mut b, "E.rec");
            let cases = name(&mut b, "E.casesOn");
            let a = name(&mut b, "a");
            let d = name(&mut b, "d");
            let (x, motive, t) = (name(&mut b, "x"), name(&mut b, "motive"), name(&mut b, "t"));
            let ctors: Vec<NameId> = (0..N).map(|j| name(&mut b, &format!("E.c{j}"))).collect();
            let u = name(&mut b, "u");
            let pu = b.mk_param(u);
            let us = b.intern_levels(&[pu]);
            let one = b.mk_succ(LevelId::ZERO);
            let ones = b.intern_levels(&[one]);
            let (sort_u, type0) = (b.mk_sort(pu), b.mk_sort(one));
            let ec = b.mk_const(e, LevelsId::EMPTY);
            let ctor_exprs: Vec<ExprId> = ctors
                .iter()
                .map(|&k| b.mk_const(k, LevelsId::EMPTY))
                .collect();
            let motive_ty = b.mk_pi(x, ec, sort_u, BinderInfo::Default);
            let def = BinderInfo::Default;
            // `motive c_j`, under `d` binders past the motive's.
            let minor_ty = |b: &mut slean_term::Builder<'_>, j: usize, d: u32| {
                let m = b.mk_bvar(d);
                b.mk_app(m, ctor_exprs[j])
            };
            // E.rec.{u} : (motive : E → Sort u) → motive c0 → … → motive c19 → (t : E) → motive t
            let mut rec_ty = {
                let m = b.mk_bvar(N as u32 + 1);
                let t0 = b.mk_bvar(0);
                b.mk_app(m, t0)
            };
            rec_ty = b.mk_pi(t, ec, rec_ty, def);
            for j in (0..N).rev() {
                let ty = minor_ty(&mut b, j, j as u32);
                rec_ty = b.mk_pi(x, ty, rec_ty, def);
            }
            rec_ty = b.mk_pi(motive, motive_ty, rec_ty, def);
            // Rule j: `fun motive m0 … m19 => m_j`.
            let rules: Vec<RecursorRule> = (0..N)
                .map(|j| {
                    let mut rhs = b.mk_bvar((N - 1 - j) as u32);
                    for i in (0..N).rev() {
                        let ty = minor_ty(&mut b, i, i as u32);
                        rhs = b.mk_lam(x, ty, rhs, def);
                    }
                    rhs = b.mk_lam(motive, motive_ty, rhs, def);
                    RecursorRule {
                        ctor: ctors[j],
                        nfields: 0,
                        rhs,
                    }
                })
                .collect();
            // E.casesOn.{u} := fun motive t m0 … m19 => E.rec.{u} motive m0 … m19 t
            let mut body = b.mk_const(rec, us);
            let m = b.mk_bvar(N as u32 + 1);
            body = b.mk_app(body, m);
            for j in 0..N {
                let mj = b.mk_bvar((N - 1 - j) as u32);
                body = b.mk_app(body, mj);
            }
            let tv = b.mk_bvar(N as u32);
            body = b.mk_app(body, tv);
            let mut cases_ty = {
                let m = b.mk_bvar(N as u32 + 1);
                let t0 = b.mk_bvar(N as u32);
                b.mk_app(m, t0)
            };
            let mut value = body;
            for j in (0..N).rev() {
                let ty = minor_ty(&mut b, j, j as u32 + 1);
                cases_ty = b.mk_pi(x, ty, cases_ty, def);
                value = b.mk_lam(x, ty, value, def);
            }
            cases_ty = b.mk_pi(t, ec, cases_ty, def);
            value = b.mk_lam(t, ec, value, def);
            cases_ty = b.mk_pi(motive, motive_ty, cases_ty, def);
            value = b.mk_lam(motive, motive_ty, value, def);
            let induct = InductiveVal {
                cval: ConstantVal {
                    name: e,
                    level_params: Vec::new(),
                    ty: type0,
                },
                num_params: 0,
                num_indices: 0,
                all: vec![e],
                ctors: ctors.clone(),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            };
            let ctor_vals: Vec<ConstructorVal> = (0..N)
                .map(|j| ConstructorVal {
                    cval: ConstantVal {
                        name: ctors[j],
                        level_params: Vec::new(),
                        ty: ec,
                    },
                    induct: e,
                    cidx: j as u32,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                })
                .collect();
            let recursor = RecursorVal {
                cval: ConstantVal {
                    name: rec,
                    level_params: vec![u],
                    ty: rec_ty,
                },
                all: vec![e],
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: N as u32,
                rules,
                k: false,
                is_unsafe: false,
            };
            let cases_on = ConstantInfo::Defn(DefinitionVal {
                cval: ConstantVal {
                    name: cases,
                    level_params: vec![u],
                    ty: cases_ty,
                },
                value,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![cases],
            });
            let axiom = ConstantInfo::Axiom(AxiomVal {
                cval: ConstantVal {
                    name: a,
                    level_params: Vec::new(),
                    ty: ec,
                },
                is_unsafe: false,
            });
            // `E.casesOn.{1} (fun _ => E → E) major (fun _ => c19) … (fun _ => c0) c3`: minor j
            // is `fun _ => c_(19-j)`, applied to the argument past the lambdas.
            let arrow = b.mk_pi(x, ec, ec, def);
            let motive_val = b.mk_lam(x, ec, arrow, def);
            let query = |b: &mut slean_term::Builder<'_>, major: ExprId| {
                let mut q = b.mk_const(cases, ones);
                q = b.mk_app(q, motive_val);
                q = b.mk_app(q, major);
                for j in 0..N {
                    let minor = b.mk_lam(x, ec, ctor_exprs[N - 1 - j], def);
                    q = b.mk_app(q, minor);
                }
                b.mk_app(q, ctor_exprs[3])
            };
            let mut queries: Vec<ExprId> = (0..N).map(|j| query(&mut b, ctor_exprs[j])).collect();
            let dc = b.mk_const(d, LevelsId::EMPTY);
            queries.push(query(&mut b, dc));
            let ax = b.mk_const(a, LevelsId::EMPTY);
            queries.push(query(&mut b, ax));
            // `d : E := c5`.
            let five = ConstantInfo::Defn(DefinitionVal {
                cval: ConstantVal {
                    name: d,
                    level_params: Vec::new(),
                    ty: ec,
                },
                value: ctor_exprs[5],
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![d],
            });
            let decls = vec![
                ExportDecl::Inductive {
                    types: vec![induct],
                    ctors: ctor_vals,
                    recs: vec![recursor],
                },
                ExportDecl::Constant(cases_on),
                ExportDecl::Constant(axiom),
                ExportDecl::Constant(five),
            ];
            (decls, rec, ctors, queries)
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("the environment");
        let loading = crate::loader::Loading::new(crate::loader::NoLoader);
        let mut w: Worker<'_, true> =
            Worker::with_loader(&store, &env, super::super::Buffers::small(), &loading);
        let whnf = |w: &mut Worker<'_, true>, q: ExprId| {
            let answer = w
                .query(super::super::Query::Whnf, |_| super::super::QueryTerms {
                    args: vec![q],
                    ..Default::default()
                })
                .expect("an answer");
            let super::super::QueryAnswer::Term(t) = answer else {
                panic!("a term");
            };
            t
        };
        for (j, &q) in queries[..N].iter().enumerate() {
            let t = whnf(&mut w, q);
            match w.terms().expr_view(t) {
                ExprView::Const(k, _) => assert_eq!(k, ctors[N - 1 - j], "case {j}"),
                v => panic!("case {j}: {v:?}"),
            }
            let kinds = w.vk.value_kinds(64);
            // spec 014 DEC-21: a value keeps the application (whnf's `cases_unfold` jumps), no
            // recursor's spine is made.
            assert!(
                !kinds.contains("E.rec"),
                "case {j}: no spine of the recursor: {kinds}"
            );
        }
        // On `d`, which reduces to `c5`: case 5's minor premise, without the recursor's spine.
        let t = whnf(&mut w, queries[N]);
        assert!(
            matches!(w.terms().expr_view(t), ExprView::Const(k, _) if k == ctors[N - 1 - 5]),
            "case 5 through `d`"
        );
        let kinds = w.vk.value_kinds(64);
        assert!(
            !kinds.contains("E.rec"),
            "no spine of the recursor: {kinds}"
        );
        // On an axiom, the application unfolds to the recursor's, which is stuck.
        let t = whnf(&mut w, queries[N + 1]);
        let head = w.terms().app_head(t);
        assert!(
            matches!(w.terms().expr_view(head), ExprView::Const(k, _) if k == c),
            "the recursor's application"
        );
    }

    /// spec 014 FR29: a term read back from a closure gives the closure's universe substitution to
    /// the closure's body alone: `whnf` of `f.{succ u} (Sort u)`, with `f.{u} (α : Sort u) := α → α`,
    /// is `Sort u → Sort u`, the argument's `u` left as it is.
    #[test]
    fn a_closure_s_universe_substitution_is_its_body_s() {
        let store = slean_term::Store::new();
        let (f, decl, query, want) = {
            let mut b = store.builder();
            let u = b.mk_name_str(NameId::ANONYMOUS, "u");
            let alpha = b.mk_name_str(NameId::ANONYMOUS, "α");
            let f = b.mk_name_str(NameId::ANONYMOUS, "f");
            let pu = b.mk_param(u);
            let sort_u = b.mk_sort(pu);
            // `fun (α : Sort u) => α → α` and its type `Sort u → Sort u`.
            let (v0, v1) = (b.mk_bvar(0), b.mk_bvar(1));
            let arrow = b.mk_pi(alpha, v0, v1, BinderInfo::Default);
            let value = b.mk_lam(alpha, sort_u, arrow, BinderInfo::Default);
            let ty = b.mk_pi(alpha, sort_u, sort_u, BinderInfo::Default);
            let decl = ConstantInfo::Defn(DefinitionVal {
                cval: ConstantVal {
                    name: f,
                    level_params: vec![u],
                    ty,
                },
                value,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![f],
            });
            let su = b.mk_succ(pu);
            let ls = b.intern_levels(&[su]);
            let fc = b.mk_const(f, ls);
            let query = b.mk_app(fc, sort_u);
            let want = b.mk_pi(alpha, sort_u, sort_u, BinderInfo::Default);
            (f, decl, query, want)
        };
        let _ = f;
        let store = store.freeze();
        let decls = vec![ExportDecl::Constant(decl)];
        let env = crate::build_env(&store, &decls).expect("the environment");
        let loading = crate::loader::Loading::new(crate::loader::NoLoader);
        let mut w: Worker<'_, true> =
            Worker::with_loader(&store, &env, super::super::Buffers::small(), &loading);
        let answer = w
            .query(super::super::Query::Whnf, |_| super::super::QueryTerms {
                args: vec![query],
                ..Default::default()
            })
            .expect("an answer");
        let super::super::QueryAnswer::Term(t) = answer else {
            panic!("a term");
        };
        assert!(crate::expr::expr_eqv(w.terms(), t, want));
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

    /// spec 036 FR3: Lean v4.37's `!is_prop(infer_type(major))` guard before `whnf(major)` in
    /// recursor reduction (`src/kernel/inductive.h:109`, GitHub #25): for a non-K,
    /// non-structure-eta (recursive) `Prop` inductive `R` eliminating into `Sort u` (like `Acc`),
    /// a `Prop` `abbrev` major premise `r0 := R.mk True.intro` is NOT unfolded to `R.mk` by
    /// `reduce_ind_rec` OR by derived rules (`derive::fire` after `HOT = 32` calls), whereas a
    /// direct constructor major `R.mk True.intro` still reduces.
    #[test]
    fn a_prop_major_premise_is_not_unfolded_by_recursor_reduction() {
        use slean_term::decl::{
            ConstantVal, ConstructorVal, DefinitionVal, InductiveVal, RecursorRule, RecursorVal,
            ReducibilityHints,
        };
        let store = slean_term::Store::new();
        let (decls, f_r0, f_ctor, e_btrue) = {
            let mut b = store.builder();
            let n = |b: &mut slean_term::Builder<'_>, s: &str| b.mk_name_str(NameId::ANONYMOUS, s);
            let sub = |b: &mut slean_term::Builder<'_>, p: NameId, s: &str| b.mk_name_str(p, s);
            let (t_true, t_bool, t_r) = (n(&mut b, "True"), n(&mut b, "Bool"), n(&mut b, "R"));
            let (intro, bfalse, btrue, rmk, rrec) = (
                sub(&mut b, t_true, "intro"),
                sub(&mut b, t_bool, "false"),
                sub(&mut b, t_bool, "true"),
                sub(&mut b, t_r, "mk"),
                sub(&mut b, t_r, "rec"),
            );
            let (nr0, nf, nh, nt, nmotive, nminor, nu) = (
                n(&mut b, "r0"),
                n(&mut b, "f"),
                n(&mut b, "h"),
                n(&mut b, "t"),
                n(&mut b, "motive"),
                n(&mut b, "minor"),
                n(&mut b, "u"),
            );
            let one = b.mk_succ(LevelId::ZERO);
            let (prop, ty) = (b.mk_sort(LevelId::ZERO), b.mk_sort(one));
            let c = |b: &mut slean_term::Builder<'_>, n: NameId| b.mk_const(n, LevelsId::EMPTY);
            let (e_true, e_intro, e_bool, e_btrue, e_r, e_rmk) = (
                c(&mut b, t_true),
                c(&mut b, intro),
                c(&mut b, t_bool),
                c(&mut b, btrue),
                c(&mut b, t_r),
                c(&mut b, rmk),
            );
            let d = BinderInfo::Default;
            let mk_ty = b.mk_pi(nh, e_true, e_r, d);
            let lu = b.mk_param(nu);
            let sort_u = b.mk_sort(lu);
            let motive_ty = b.mk_pi(nt, e_r, sort_u, d);
            let minor_ty = {
                let (v0, v1) = (b.mk_bvar(0), b.mk_bvar(1));
                let mk_h = b.mk_app(e_rmk, v0);
                let body = b.mk_app(v1, mk_h);
                b.mk_pi(nh, e_true, body, d)
            };
            let rec_ty = {
                let (v0, v2) = (b.mk_bvar(0), b.mk_bvar(2));
                let body = b.mk_app(v2, v0);
                let tail = b.mk_pi(nt, e_r, body, d);
                let r = b.mk_pi(nminor, minor_ty, tail, d);
                b.mk_pi(nmotive, motive_ty, r, BinderInfo::Implicit)
            };
            let rule_rhs = {
                let (v0, v1) = (b.mk_bvar(0), b.mk_bvar(1));
                let body = b.mk_app(v1, v0);
                let l3 = b.mk_lam(nh, e_true, body, d);
                let l2 = b.mk_lam(nminor, minor_ty, l3, d);
                b.mk_lam(nmotive, motive_ty, l2, BinderInfo::Implicit)
            };
            let ones = b.intern_levels(&[one]);
            let e_rec = b.mk_const(rrec, ones);
            let motive = b.mk_lam(nt, e_r, e_bool, d);
            let minor = b.mk_lam(nh, e_true, e_btrue, d);
            let f_ty = b.mk_pi(nh, e_r, e_bool, d);
            let f_val = {
                let v0 = b.mk_bvar(0);
                let body = b.mk_apps(e_rec, &[motive, minor, v0]);
                b.mk_lam(nh, e_r, body, d)
            };
            let r0_val = b.mk_app(e_rmk, e_intro);
            let cval = |name, level_params, ty| ConstantVal {
                name,
                level_params,
                ty,
            };
            let decls = vec![
                ExportDecl::Constant(ConstantInfo::Induct(InductiveVal {
                    cval: cval(t_true, vec![], prop),
                    num_params: 0,
                    num_indices: 0,
                    all: vec![t_true],
                    ctors: vec![intro],
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                })),
                ExportDecl::Constant(ConstantInfo::Ctor(ConstructorVal {
                    cval: cval(intro, vec![], e_true),
                    induct: t_true,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                })),
                ExportDecl::Constant(ConstantInfo::Induct(InductiveVal {
                    cval: cval(t_bool, vec![], ty),
                    num_params: 0,
                    num_indices: 0,
                    all: vec![t_bool],
                    ctors: vec![bfalse, btrue],
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                })),
                ExportDecl::Constant(ConstantInfo::Ctor(ConstructorVal {
                    cval: cval(bfalse, vec![], e_bool),
                    induct: t_bool,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                })),
                ExportDecl::Constant(ConstantInfo::Ctor(ConstructorVal {
                    cval: cval(btrue, vec![], e_bool),
                    induct: t_bool,
                    cidx: 1,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                })),
                // Recursive `Prop` inductive (like `Acc`): non-K and no structure eta.
                ExportDecl::Constant(ConstantInfo::Induct(InductiveVal {
                    cval: cval(t_r, vec![], prop),
                    num_params: 0,
                    num_indices: 0,
                    all: vec![t_r],
                    ctors: vec![rmk],
                    num_nested: 0,
                    is_rec: true,
                    is_unsafe: false,
                    is_reflexive: false,
                })),
                ExportDecl::Constant(ConstantInfo::Ctor(ConstructorVal {
                    cval: cval(rmk, vec![], mk_ty),
                    induct: t_r,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 1,
                    is_unsafe: false,
                })),
                ExportDecl::Constant(ConstantInfo::Rec(RecursorVal {
                    cval: cval(rrec, vec![nu], rec_ty),
                    all: vec![t_r],
                    num_params: 0,
                    num_indices: 0,
                    num_motives: 1,
                    num_minors: 1,
                    rules: vec![RecursorRule {
                        ctor: rmk,
                        nfields: 1,
                        rhs: rule_rhs,
                    }],
                    k: false,
                    is_unsafe: false,
                })),
                ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
                    cval: cval(nr0, vec![], e_r),
                    value: r0_val,
                    hints: ReducibilityHints::Abbrev,
                    safety: DefinitionSafety::Safe,
                    all: vec![nr0],
                })),
                ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
                    cval: cval(nf, vec![], f_ty),
                    value: f_val,
                    hints: ReducibilityHints::Regular(1),
                    safety: DefinitionSafety::Safe,
                    all: vec![nf],
                })),
            ];
            let (e_f, e_r0) = (c(&mut b, nf), c(&mut b, nr0));
            let f_r0 = b.mk_app(e_f, e_r0);
            let f_ctor = b.mk_app(e_f, r0_val);
            (decls, f_r0, f_ctor, e_btrue)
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
        // Exercise both direct `reduce_ind_rec` and derived-rule `derive::fire` (`HOT = 32`).
        for _ in 0..40 {
            assert!(eq(f_ctor, e_btrue));
            assert!(!eq(f_r0, e_btrue));
            assert!(!eq(e_btrue, f_r0));
        }
    }

    /// spec 036 FR3: Lean v4.37+ (`src/kernel/type_checker.cpp`, `is_def_eq_core`) checks proof
    /// irrelevance on the original `t, s` before `whnf_core`. A projection `Box.0 loop` whose
    /// `whnf_core` diverges on `def loop : Box := loop` still equals `True.intro` under a small
    /// step budget because `proof_irrel` infers `True` without calling `whnf_core`.
    #[test]
    fn proof_irrelevance_runs_before_whnf_core() {
        use slean_term::decl::{
            ConstantVal, ConstructorVal, DefinitionVal, InductiveVal, ReducibilityHints,
        };
        let store = slean_term::Store::new();
        let (decls, proj_loop, e_intro) = {
            let mut b = store.builder();
            let n = |b: &mut slean_term::Builder<'_>, s: &str| b.mk_name_str(NameId::ANONYMOUS, s);
            let sub = |b: &mut slean_term::Builder<'_>, p: NameId, s: &str| b.mk_name_str(p, s);
            let (t_true, t_box) = (n(&mut b, "True"), n(&mut b, "Box"));
            let (intro, bmk) = (sub(&mut b, t_true, "intro"), sub(&mut b, t_box, "mk"));
            let (nh, nloop) = (n(&mut b, "h"), n(&mut b, "loop"));
            let one = b.mk_succ(LevelId::ZERO);
            let (prop, ty) = (b.mk_sort(LevelId::ZERO), b.mk_sort(one));
            let c = |b: &mut slean_term::Builder<'_>, n: NameId| b.mk_const(n, LevelsId::EMPTY);
            let (e_true, e_intro, e_box, e_loop) = (
                c(&mut b, t_true),
                c(&mut b, intro),
                c(&mut b, t_box),
                c(&mut b, nloop),
            );
            let mk_ty = b.mk_pi(nh, e_true, e_box, BinderInfo::Default);
            let cval = |name, ty| ConstantVal {
                name,
                level_params: vec![],
                ty,
            };
            let decls = vec![
                ExportDecl::Constant(ConstantInfo::Induct(InductiveVal {
                    cval: cval(t_true, prop),
                    num_params: 0,
                    num_indices: 0,
                    all: vec![t_true],
                    ctors: vec![intro],
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                })),
                ExportDecl::Constant(ConstantInfo::Ctor(ConstructorVal {
                    cval: cval(intro, e_true),
                    induct: t_true,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                })),
                ExportDecl::Constant(ConstantInfo::Induct(InductiveVal {
                    cval: cval(t_box, ty),
                    num_params: 0,
                    num_indices: 0,
                    all: vec![t_box],
                    ctors: vec![bmk],
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                })),
                ExportDecl::Constant(ConstantInfo::Ctor(ConstructorVal {
                    cval: cval(bmk, mk_ty),
                    induct: t_box,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 1,
                    is_unsafe: false,
                })),
                // Self-referential `def loop : Box := loop`: `whnf_core(Box.0 loop)` exhausts the
                // step budget if called before `proof_irrel`.
                ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
                    cval: cval(nloop, e_box),
                    value: e_loop,
                    hints: ReducibilityHints::Regular(1),
                    safety: DefinitionSafety::Safe,
                    all: vec![nloop],
                })),
            ];
            let proj_loop = b.mk_proj(t_box, 0, e_loop);
            (decls, proj_loop, e_intro)
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("the environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        w.step_budget = 500;
        let a = w.eval(proj_loop, EnvId::EMPTY, Sub::ID).expect("a value");
        let b = w.eval(e_intro, EnvId::EMPTY, Sub::ID).expect("a value");
        assert!(w.def_eq(a, b).expect("proof_irrel before whnf_core"));
        assert!(
            w.def_eq(b, a)
                .expect("symmetric proof_irrel before whnf_core")
        );
    }

    /// spec 014 FR31: a theorem whose value has another type is rejected with Lean's
    /// `declTypeMismatch` and the value's type read back. A program can match on that exception:
    /// Lean v4.37's tests/elab/12520_1 does. `bad : False := True.intro` gives `True`, inferred by
    /// the check; `bad2 : True → False := fun h => h` gives `True → True`, inferred for the report
    /// (the check compared the function's body with `False`).
    #[test]
    fn a_value_of_another_type_is_a_decl_type_mismatch_with_the_value_s_type() {
        let store = slean_term::Store::new();
        let (decls, cases) = {
            let mut b = store.builder();
            let n = |b: &mut slean_term::Builder<'_>, s: &str| b.mk_name_str(NameId::ANONYMOUS, s);
            let (t_true, t_false, nh, bad, bad2) = (
                n(&mut b, "True"),
                n(&mut b, "False"),
                n(&mut b, "h"),
                n(&mut b, "bad"),
                n(&mut b, "bad2"),
            );
            let intro = b.mk_name_str(t_true, "intro");
            let prop = b.mk_sort(LevelId::ZERO);
            let (e_true, e_false, e_intro) = (
                b.mk_const(t_true, LevelsId::EMPTY),
                b.mk_const(t_false, LevelsId::EMPTY),
                b.mk_const(intro, LevelsId::EMPTY),
            );
            let d = BinderInfo::Default;
            let cval = |name, ty| ConstantVal {
                name,
                level_params: vec![],
                ty,
            };
            let ind = |name, ctors: Vec<NameId>| InductiveVal {
                cval: cval(name, prop),
                num_params: 0,
                num_indices: 0,
                all: vec![name],
                ctors,
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            };
            let decls = vec![
                ExportDecl::Inductive {
                    types: vec![ind(t_true, vec![intro])],
                    ctors: vec![ConstructorVal {
                        cval: cval(intro, e_true),
                        induct: t_true,
                        cidx: 0,
                        num_params: 0,
                        num_fields: 0,
                        is_unsafe: false,
                    }],
                    recs: vec![],
                },
                ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
                    cval: cval(t_false, prop),
                    is_unsafe: false,
                })),
            ];
            let thm = |name, ty, value| {
                ConstantInfo::Thm(TheoremVal {
                    cval: cval(name, ty),
                    value,
                    all: vec![name],
                })
            };
            let v0 = b.mk_bvar(0);
            let true_to_false = b.mk_pi(nh, e_true, e_false, d);
            let id_true = b.mk_lam(nh, e_true, v0, d);
            let true_to_true = b.mk_pi(nh, e_true, e_true, d);
            let cases = vec![
                (thm(bad, e_false, e_intro), e_true),
                (thm(bad2, true_to_false, id_true), true_to_true),
            ];
            (decls, cases)
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("the environment");
        for (decl, want) in cases {
            let mut w: Vk<'_> = Vk::new(&store, &env);
            let e = w.check_constant(&decl).expect_err("a type mismatch");
            let Some(rej) = e.detail.as_deref() else {
                panic!("no exception of Lean's: {}", e.msg);
            };
            let Detail::DeclTypeMismatch(given) = rej.detail else {
                panic!("{}: {:?}", e.msg, rej.detail);
            };
            assert!(crate::expr::expr_eqv(&w.st, given, want), "{}", e.msg);
        }
    }

    /// spec 014 FR31: a declaration rejected where Lean's kernel throws an exception on the terms
    /// it checks carries that exception, its terms read back and the local context of the binders
    /// they name: an argument of another type (`appTypeMismatch`, closed and under a binder), an
    /// application of a non-function (`funExpected`), a binder's or the declaration's type that is
    /// not a type (`typeExpected`).
    #[test]
    fn an_exception_on_the_checked_terms_carries_them() {
        let store = slean_term::Store::new();
        let (decls, cases, names) = {
            let mut b = store.builder();
            let n = |b: &mut slean_term::Builder<'_>, s: &str| b.mk_name_str(NameId::ANONYMOUS, s);
            let (t_true, t_false, nf, np, nh) = (
                n(&mut b, "True"),
                n(&mut b, "False"),
                n(&mut b, "f"),
                n(&mut b, "p"),
                n(&mut b, "h"),
            );
            let intro = b.mk_name_str(t_true, "intro");
            let prop = b.mk_sort(LevelId::ZERO);
            let (e_true, e_false, e_intro, e_f, e_p) = (
                b.mk_const(t_true, LevelsId::EMPTY),
                b.mk_const(t_false, LevelsId::EMPTY),
                b.mk_const(intro, LevelsId::EMPTY),
                b.mk_const(nf, LevelsId::EMPTY),
                b.mk_const(np, LevelsId::EMPTY),
            );
            let d = BinderInfo::Default;
            let cval = |name, ty| ConstantVal {
                name,
                level_params: vec![],
                ty,
            };
            let axiom = |name, ty| {
                ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
                    cval: cval(name, ty),
                    is_unsafe: false,
                }))
            };
            let true_to_true = b.mk_pi(nh, e_true, e_true, d);
            let decls = vec![
                ExportDecl::Inductive {
                    types: vec![InductiveVal {
                        cval: cval(t_true, prop),
                        num_params: 0,
                        num_indices: 0,
                        all: vec![t_true],
                        ctors: vec![intro],
                        num_nested: 0,
                        is_rec: false,
                        is_unsafe: false,
                        is_reflexive: false,
                    }],
                    ctors: vec![ConstructorVal {
                        cval: cval(intro, e_true),
                        induct: t_true,
                        cidx: 0,
                        num_params: 0,
                        num_fields: 0,
                        is_unsafe: false,
                    }],
                    recs: vec![],
                },
                axiom(t_false, prop),
                axiom(nf, true_to_true),
                axiom(np, e_false),
            ];
            let thm = |b: &mut slean_term::Builder<'_>, s: &str, ty, value| {
                ConstantInfo::Thm(TheoremVal {
                    cval: cval(n(b, s), ty),
                    value,
                    all: vec![],
                })
            };
            let v0 = b.mk_bvar(0);
            let f_p = b.mk_app(e_f, e_p);
            let f_v0 = b.mk_app(e_f, v0);
            let lam_f = b.mk_lam(nh, e_false, f_v0, d);
            let false_to_true = b.mk_pi(nh, e_false, e_true, d);
            let intro_intro = b.mk_app(e_intro, e_intro);
            let lam_bad = b.mk_lam(nh, e_intro, v0, d);
            let cases = vec![
                (thm(&mut b, "bad1", e_true, f_p), "app", f_p),
                (
                    thm(&mut b, "bad2", false_to_true, lam_f),
                    "app under h",
                    f_v0,
                ),
                (thm(&mut b, "bad3", e_true, intro_intro), "fun", intro_intro),
                (thm(&mut b, "bad4", true_to_true, lam_bad), "type", e_intro),
                (thm(&mut b, "bad5", e_intro, e_intro), "type", e_intro),
            ];
            (decls, cases, (e_true, e_false, nh))
        };
        let (e_true, e_false, nh) = names;
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("the environment");
        for (decl, kind, want) in cases {
            let mut w: Vk<'_> = Vk::new(&store, &env);
            let e = w.check_constant(&decl).expect_err("a rejection");
            let Some(rej) = e.detail.as_deref() else {
                panic!("{kind}: no exception of Lean's: {}", e.msg);
            };
            match (kind, rej.detail) {
                ("app", Detail::AppTypeMismatch(app, fty, aty)) => {
                    assert!(crate::expr::expr_eqv(&w.st, app, want));
                    let true_to_true = w.st.mk_pi(nh, e_true, e_true, BinderInfo::Default);
                    assert!(crate::expr::expr_eqv(&w.st, fty, true_to_true));
                    assert!(crate::expr::expr_eqv(&w.st, aty, e_false));
                    assert!(rej.lctx.is_empty());
                }
                ("app under h", Detail::AppTypeMismatch(app, _, aty)) => {
                    // `f h`, `h` the variable of the local context's one declaration.
                    let [(i, ld)] = rej.lctx[..] else {
                        panic!("{:?}", rej.lctx);
                    };
                    assert_eq!(ld.name, nh);
                    assert!(crate::expr::expr_eqv(&w.st, ld.ty, e_false));
                    let ExprView::App(f, x) = w.st.expr_view(app) else {
                        panic!("not an application");
                    };
                    let ExprView::App(wf, _) = w.st.expr_view(want) else {
                        unreachable!()
                    };
                    assert!(crate::expr::expr_eqv(&w.st, f, wf));
                    assert!(matches!(w.st.expr_view(x), ExprView::FVar(FVarId(j)) if j == i));
                    assert!(crate::expr::expr_eqv(&w.st, aty, e_false));
                }
                ("fun", Detail::FunExpected(app)) | ("type", Detail::TypeExpected(app)) => {
                    assert!(crate::expr::expr_eqv(&w.st, app, want), "{kind}");
                }
                (k, d) => panic!("{k}: {}: {d:?}", e.msg),
            }
        }
    }
}
