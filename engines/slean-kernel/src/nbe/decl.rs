//! Checking one declaration with the evaluation-based checker.
//!
//! Axioms, definitions, theorems and opaque constants, of any safety, are checked by [`Vk`].
//! Inductive blocks and quotient constants go to each worker's block checker, an evaluation-based
//! kernel of its own on the terms of the constants they generate ([`super::block::BlockTc`]).

use slean_base::names::Name;
use slean_term::decl::*;
use slean_term::*;

use super::Vk;
use super::value::*;
use crate::env::Env;
use crate::error::{
    Detail, Exception, Failure, KernelError, Kind, Limit, R, Rejection, reject, reject_as,
};

/// Whether `SLEAN_LOG=nbe-stats-decl` asks for the operation counts of each declaration.
fn per_decl_stats() -> bool {
    static S: slean_base::sync::OnceLock<bool> = slean_base::sync::OnceLock::new();
    *S.get_or_init(|| slean_base::log("nbe-stats-decl").is_some())
}

/// Whether `SLEAN_LOG=nbe-heavy` asks for the declarations after which a worker holds
/// [`heavy_bytes`] or more (spec 014 FR17).
fn heavy_log() -> bool {
    static S: slean_base::sync::OnceLock<bool> = slean_base::sync::OnceLock::new();
    *S.get_or_init(|| slean_base::log("nbe-heavy").is_some())
}

/// The bytes a worker holds after a check that `SLEAN_LOG=nbe-heavy` reports
/// (`SLEAN_TUNE=nbe-heavy-mib`, default 256 MiB).
fn heavy_bytes() -> usize {
    static S: slean_base::sync::OnceLock<usize> = slean_base::sync::OnceLock::new();
    *S.get_or_init(|| slean_base::tune::<usize>("nbe-heavy-mib").unwrap_or(256) << 20)
}

/// Whether `SLEAN_DEBUG=decl` asks to print each declaration's type and value (read once:
/// a lookup of the environment per declaration is measurable on Mathlib).
fn debug_decl() -> bool {
    static S: slean_base::sync::OnceLock<bool> = slean_base::sync::OnceLock::new();
    *S.get_or_init(|| slean_base::debug("decl"))
}

/// Lean's `check_duplicated_univ_params` (environment.cpp): of several universe parameters that are there twice, it names the one
/// whose first place comes first.
pub(super) fn check_duplicated_univ_params(
    mut ls: &[NameId],
    mut name_str: impl FnMut(NameId) -> String,
) -> R<()> {
    while let [p, rest @ ..] = ls {
        if rest.contains(p) {
            return reject(format!(
                "failed to add declaration to environment, duplicate universe level parameter: '{}'",
                name_str(*p)
            ));
        }
        ls = rest;
    }
    Ok(())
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

    /// Lean's `check_constant_val` (environment.cpp, v4.36.0).
    fn check_header(&mut self, cv: &ConstantVal) -> R<LevelId> {
        self.ensure_const(cv.name)?;
        if self.own_taken.contains(&cv.name) || self.decl(cv.name).is_some() {
            return reject_as(Rejection::closed(Detail::AlreadyDeclared(cv.name)));
        }
        check_duplicated_univ_params(&cv.level_params, |p| self.name_str(p))?;
        self.check_closed(cv.name, cv.ty)?;
        self.begin(&cv.level_params);
        // spec 014 DEC-21: the type's value is checked. `check_constant_val`'s `ensure_sort(sort,
        // type)`: Lean's `typeExpected` names the type.
        let tv = self.eval(cv.ty, EnvId::EMPTY, Sub::ID)?;
        let s = self.check_v(tv)?;
        match self.ensure_sort(s)? {
            Some(l) => Ok(l),
            None => self.type_expected(tv),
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
            return reject_as(Rejection::closed(Detail::DeclHasMVars(n, e)));
        }
        if node.has_fvar() {
            return reject_as(Rejection::closed(Detail::DeclHasFVars(n, e)));
        }
        // The first thing `infer_type_core` asks of it.
        if node.loose_bvar_range() > 0 {
            return reject(super::terms::LOOSE_BVARS);
        }
        Ok(())
    }

    fn check_value(&mut self, cv: &ConstantVal, value: ExprId) -> R<()> {
        self.check_closed(cv.name, value)?;
        let t = self.eval(cv.ty, EnvId::EMPTY, Sub::ID)?;
        // spec 014 DEC-21: the value's value is checked against the type's.
        let v = self.eval(value, EnvId::EMPTY, Sub::ID)?;
        // The value's whole type first, then the comparison, as Lean's kernel (spec 014 FR86).
        let vt = super::dbg_scope!(self, "infer-value", self.check_v(v))?;
        if vt != t && !super::dbg_scope!(self, "value-deq", self.def_eq(vt, t))? {
            return self.decl_type_mismatch(vt);
        }
        Ok(())
    }

    /// spec 014 FR31: Lean's `declTypeMismatch`, with the value's type `vt` read back.
    #[cold]
    #[inline(never)]
    fn decl_type_mismatch(&mut self, vt: V) -> R<()> {
        let mut rb = super::terms::ReadBack::new(Default::default());
        let given = self
            .term_of(vt, &mut rb)
            .and_then(|g| self.with_lets(g, &mut rb));
        match given {
            Ok(g) => reject_as(Rejection {
                in_value: !self.block_defs.is_empty(),
                ..Rejection::closed(Detail::DeclTypeMismatch(g))
            }),
            Err(e) if matches!(*e, KernelError::Stopped(_)) => Err(e),
            Err(_) => Err(Box::new(KernelError::Reject(Exception::Bare(
                Kind::DeclTypeMismatch,
            )))),
        }
    }

    /// Checks an axiom, safe definition, theorem or safe opaque constant. Its rejections where
    /// Lean's kernel throws an exception on the terms it checks (an argument that does not fit its
    /// function, a function or a type expected, an invalid projection, a `let` value of another
    /// type) carry that exception, built by this check: its terms read back, in the local context
    /// of the binders and `let`s they name (spec 014 FR31).
    pub(crate) fn check_constant(&mut self, c: &ConstantInfo) -> R<()> {
        self.check_constant_part(c, Part::Whole, &Before::NONE)
    }

    /// [`Vk::check_constant`] of `part` of it, `block` being what's before it in its block.
    fn check_constant_part(&mut self, c: &ConstantInfo, part: Part, block: &Before) -> R<()> {
        let before = per_decl_stats().then_some(self.stats);
        // An inductive block's checker reads its constants' terms back over the block's free
        // variables ([`super::block::BlockTc`]): its read-back state stays.
        let own_rb = self.query_rb.is_none();
        if own_rb {
            self.query_rb = Some(super::terms::ReadBack::new(Default::default()));
        }
        let exceptions = std::mem::replace(&mut self.exceptions, true);
        // One of a block is checked with what was found of those before it, as in Lean, so it isn't made again from nothing: it keeps all.
        let keeps_all = self.keeps_all;
        self.keeps_all |= part != Part::Whole;
        let r = self.with_whole_context(Some(c.cval().name), |k| {
            // One that starts from nothing finds first what those before it had left: Lean has one `type_checker` for all of them.
            if k.epoch != block.known_in {
                (block.decls.iter().filter_map(constant))
                    .try_for_each(|b| k.check_constant_inner(b, part))?;
            }
            k.check_constant_inner(c, part)
        });
        self.keeps_all = keeps_all;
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
            // (what a debugging run prints)
            // order: each constant is there once
            counts.sort_unstable_by_key(|&(k, n)| (std::cmp::Reverse(k), n.any_order()));
            slean_base::eprintln!("unfolds in {}:", self.name_str(c.cval().name));
            for (k, n) in counts.iter().take(25) {
                slean_base::eprintln!("  {k:>9}  {}", self.name_str(*n));
            }
        }
        r
    }

    /// What `check` gives, a check from nothing of the declaration `n` (or of a query's terms).
    ///
    /// spec 014 FR31: a check that rejected is made again for the exception ([`Vk::holes_off`]), and takes the steps of Lean's kernel that decide nothing but show there: it opens
    /// a local for every binder (one whose body does not read it still shadows another of its name: `x✝`), and
    /// checks an application argument by argument. A rejection is rare. From nothing, as the first time (spec
    /// 014 FR85): what the check found by the time it failed could settle the comparison that failed. Its
    /// verdict is the one that stands, a whole check's.
    pub(super) fn with_whole_context<T>(
        &mut self,
        n: Option<NameId>,
        mut check: impl FnMut(&mut Self) -> R<T>,
    ) -> R<T> {
        let mut check = |k: &mut Self| k.with_the_rules(&mut check);
        let mut check = |k: &mut Self| k.with_lean_s_depth(&mut check);
        let mut r = check(self);
        #[cfg(test)]
        if self.first_rejects {
            r = reject("rejected for the test");
        }
        if let Err(first) = &r
            && first.failure() == Failure::Reject
        {
            let first = first.to_string();
            self.forget_values();
            // (What the first one took of the steps is no reason to stop this one: it takes as many, and a few more.)
            self.steps = 0;
            self.next_poll();
            self.holes_off = true;
            r = check(self);
            self.holes_off = false;
            // A rejection after a lookup the loader had not answered was no verdict (spec 014 FR15).
            if r.is_ok() && !self.has_missed() {
                self.note_reversed(n, &first);
            }
        }
        r
    }

    /// What `check` gives, a check from nothing. It's made again, from nothing, and keeps the form of all that Lean's kernel keeps (spec 014 FR109), where
    /// it comes to the limit of nested calls, since Lean's makes none for a form that it has and this one can have made them again; or to a place
    /// where what it passed could have come out otherwise by now ([`Vk::with_all_kept`]).
    pub(super) fn with_lean_s_depth<T>(
        &mut self,
        check: &mut impl FnMut(&mut Self) -> R<T>,
    ) -> R<T> {
        let taken = (self.steps, self.poll_left, self.poll_interval);
        let r = check(self);
        let is_deep = matches!(&r, Err(e) if matches!(**e, KernelError::Stopped(Limit::RecDepth)));
        if !is_deep || self.keeps_all() {
            return r;
        }
        self.forget_values();
        (self.steps, self.poll_left, self.poll_interval) = taken;
        self.keeps_all = true;
        let r = check(self);
        self.keeps_all = false;
        r
    }

    /// Reports that `n` was rejected (`first`), then accepted when it was checked again
    /// ([`Vk::with_whole_context`]): the two checks differ in the locals of binders nothing reads
    /// alone, so one of them is wrong. A build with debug assertions stops.
    #[cold]
    #[inline(never)]
    fn note_reversed(&self, n: Option<NameId>, first: &str) {
        super::REVERSED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let n = n.map_or_else(
            || "a question".into(),
            |n| format!("'{}'", self.name_str(n)),
        );
        let what = format!(
            "slean-kernel: {n} was rejected ({first}), then accepted when it was checked again"
        );
        assert!(!cfg!(debug_assertions), "{what}");
        slean_base::eprintln!("{what}");
    }

    /// The constants `value` names, each once, in the order a depth-first walk meets them.
    fn value_constants(&self, value: ExprId) -> Vec<NameId> {
        let mut out = Vec::new();
        if value == ExprId::NONE {
            return out;
        }
        let mut walk: crate::walk::Walk = crate::walk::Walk::new(value);
        while let Some(e) = walk.next(&self.st, |_, _| true) {
            if let Shape::Const(c, _) = self.ex(e).shape()
                && !out.contains(&c)
            {
                out.push(c);
            }
        }
        out
    }

    fn check_constant_inner(&mut self, c: &ConstantInfo, part: Part) -> R<()> {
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
                match part {
                    Part::Type => return self.check_header(&d.cval).map(|_| ()),
                    Part::Value => self.begin(&d.cval.level_params),
                    Part::Whole => {
                        self.check_header(&d.cval)?;
                        // The value's `type_checker` is another one, made with the block added.
                        self.forget_values();
                        self.begin(&d.cval.level_params);
                    }
                }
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
                // for this declaration alone, as its session is (spec 014 FR15, FR85).
                let r = self.check_value(&d.cval, d.value);
                self.block_defs.clear();
                // `add_mutual` checks the value with the block added: the environment of its
                // exceptions (spec 014 FR31).
                r.map_err(|mut e| {
                    if let Some(rej) = e.held_mut() {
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
                    let detail = Detail::ThmTypeIsNotProp(t.cval.name, t.cval.ty);
                    return reject_as(Rejection::closed(detail));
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

/// What of a declaration a check covers: all of it, or, for the definitions of a partial or unsafe
/// block, their types and then their values ([`Worker::check_decoded`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Part {
    Whole,
    Type,
    Value,
}

/// The definitions of a block before the one that's checked, and the session ([`Vk::epoch`]) that has checked the same part of each, whose finds the next
/// one goes by.
struct Before<'d> {
    decls: &'d [ExportDecl],
    known_in: u64,
}

impl Before<'_> {
    /// A declaration by itself.
    const NONE: Before<'static> = Before {
        decls: &[],
        known_in: 0,
    };
}

/// The checks `add_mutual` makes of a block's definition `d` before its header's (environment.cpp,
/// v4.36.0), `before` being the definitions before it in the block.
fn check_member<T: Terms>(st: &T, before: &[&DefinitionVal], d: &DefinitionVal) -> R<()> {
    let first = before.first().unwrap_or(&d);
    if d.safety != first.safety {
        return reject(
            "invalid mutual definition, declarations must have the same safety annotation",
        );
    }
    if d.cval.level_params != first.cval.level_params {
        return reject(
            "invalid mutual definition, declarations must have the same universe level parameters",
        );
    }
    if before.iter().any(|b| b.cval.name == d.cval.name) {
        return reject(format!(
            "invalid mutual definition, duplicate declaration name '{}'",
            st.name_to_string(d.cval.name)
        ));
    }
    Ok(())
}

/// The constant that `d` declares, unless it's an inductive block.
fn constant(d: &ExportDecl) -> Option<&ConstantInfo> {
    match d {
        ExportDecl::Constant(c) => Some(c),
        ExportDecl::Inductive { .. } => None,
    }
}

/// The definition `d` is.
fn definition(d: &ExportDecl) -> Option<&DefinitionVal> {
    match constant(d)? {
        ConstantInfo::Defn(d) => Some(d),
        _ => None,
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
    /// What the block checker is made with ([`Worker::set_limits`], [`Worker::set_texts`], [`Worker::set_stack_room`],
    /// [`Worker::set_theorem_values`], [`Worker::count_unfolds`]).
    limits: super::Limits<'a>,
    texts: bool,
    stack_room: Option<usize>,
    theorem_values: Option<crate::TheoremSource>,
    counting: bool,
}

/// Local terms the block checker keeps before starting a new session, at most.
const BLOCK_SESSION_EXPRS: usize = 1 << 22;

/// How many times [`Worker::check_decoded`] checks a declaration again after asking the loader for the
/// constants that its check looked up and nobody had asked for: each time for one more at least.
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
            limits: super::Limits::default(),
            texts: true,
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
            // Its forms are read back, and go into the constants that it makes: with the names that Lean's have ([`Vk::keeps_all`]).
            b.keeps_all = true;
            b.set_limits(self.limits);
            b.set_texts(self.texts);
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

    /// Ends a session past a normal one's size now rather than at the next check, its grown room
    /// given back (spec 014 FR17): a worker that checked a heavy declaration may take no other for
    /// long (the last of a run), and held its memory meanwhile (gruszka-verify, FLT at 32 workers,
    /// Dec 14). So is the session of a declaration holding room of the heavy gate, which gives it
    /// back: a declaration put off and checked again in a session under its size kept its reservation
    /// for the rest of the run (17 such held 38 GiB of a 45 GiB budget while one worker ran, the
    /// CFSG check, gruszka-verify, Dec 16).
    pub(super) fn end_large_sessions(&mut self) {
        if self.vk.session_full() || self.vk.holds_heavy() {
            self.vk.reset_session();
        }
        let limit = self.block_limit();
        if let Some(b) = self.blk.as_mut()
            && (b.session_full() || b.st.num_local_exprs() > limit)
        {
            b.reset_session();
        }
    }

    /// Checks, on the block checker, the inductive block or quotient constant that is declaration
    /// `k` of `decls` (in the block checker's overlay, or the store's), each constant the kernel
    /// generates checked to be the one `decls` states (spec 014 FR9).
    #[allow(clippy::indexing_slicing)] // `k` is a declaration of `decls` (the caller's contract)
    fn check_generated(&mut self, decls: &[ExportDecl], k: usize) -> R<()> {
        let loading = self.vk.loading.expect("a worker's loading");
        let b = self.blk();
        let mut tc = super::block::BlockTc::new(b, loading, k as u32);
        let r = tc.check_generated(&decls[k]);
        let r = tc.finish(r);
        if matches!(&r, Err(e) if e.failure() == Failure::Decline) {
            self.blk().reset_session();
        }
        r
    }

    /// The bytes of the block checker's overlay terms.
    fn block_bytes(&self) -> usize {
        self.blk.as_ref().map_or(0, |b| b.st.local_bytes())
    }

    /// About the heap bytes that the worker holds.
    pub fn holds(&self) -> usize {
        self.vk.held_bytes().iter().sum::<usize>() + self.block_bytes()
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
        self.vk.begin_session();
        let terms = decode(&mut self.vk.st);
        self.vk.query = true;
        self.vk.exceptions = true;
        let r = self
            .vk
            .with_whole_context(None, |k| k.query_terms(q, &terms));
        self.vk.query = false;
        self.vk.exceptions = false;
        r
    }

    /// Uses `values` for the theorem values left out of the store (spec 014 FR12).
    pub fn set_theorem_values(&mut self, values: Option<crate::TheoremSource>) {
        self.vk.set_theorem_values(values.clone());
        if let Some(b) = self.blk.as_mut() {
            b.set_theorem_values(values.clone());
        }
        self.theorem_values = values;
    }

    /// Bounds the checks that follow ([`Vk::set_limits`]).
    pub fn set_limits(&mut self, limits: super::Limits<'a>) {
        self.vk.set_limits(limits);
        if let Some(b) = self.blk.as_mut() {
            b.set_limits(limits);
        }
        self.limits = limits;
    }

    /// Whether the checks that follow may take a text apart ([`Vk::set_texts`]).
    pub(super) fn set_texts(&mut self, may: bool) {
        self.vk.set_texts(may);
        if let Some(b) = self.blk.as_mut() {
            b.set_texts(may);
        }
        self.texts = may;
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
    #[allow(clippy::indexing_slicing)] // `k` is a declaration of `decls` (the caller's contract)
    pub fn check(&mut self, decls: &[ExportDecl], k: usize) -> R<()> {
        if handled(&decls[k]) {
            self.vk.begin_session();
            self.vk.limit = k as u32;
            let ExportDecl::Constant(c) = &decls[k] else {
                unreachable!()
            };
            if debug_decl() {
                if let Ok(t) = self.vk.eval(c.cval().ty, EnvId::EMPTY, Sub::ID) {
                    slean_base::eprintln!("type: {}", self.vk.pp(t, 12));
                }
                if let Some(v) = c.value()
                    && v != ExprId::NONE
                    && let Ok(v) = self.vk.eval(v, EnvId::EMPTY, Sub::ID)
                {
                    slean_base::eprintln!("value: {}", self.vk.pp(v, 12));
                }
            }
            if L::LOADS {
                self.vk.missed.borrow_mut().clear();
            }
            let r = self.vk.check_constant(c);
            // With a loader, a rejection that followed a lookup the loader did not answer is no
            // verdict (spec 014 FR15).
            let r = match r {
                Err(e) if L::LOADS && self.vk.has_missed() => Err(Box::new(e.undecided())),
                r => r,
            };
            match r {
                // The evaluation-based checker gave up (out of its stack, out of steps or
                // cancelled, [`Worker::set_limits`]): no verdict, and no second checker (vjeux,
                // Dec 17, 2026). The worker's state may be mid-way through an operation, so it
                // starts a new session.
                Err(e) if e.failure() == Failure::Decline => {
                    self.vk.reset_session();
                    Err(e)
                }
                r => r,
            }
        } else {
            #[cfg(feature = "nbe-stats")]
            let t = std::time::Instant::now();
            self.blk().begin_session();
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
        let b = self.blk();
        b.begin_session();
        let d = decode(&mut b.st);
        // The block is the check's only own declaration, after every constant of the environment.
        let r = b.with_whole_context(d.types.first().map(|t| t.name), |b| {
            let mut tc = super::block::BlockTc::new(b, loading, u32::MAX);
            let r = super::inductive::add_inductive(&mut tc, &d);
            tc.finish(r)
        });
        self.blk_settle(r)
    }

    /// Lean's `add_quot` (spec 014 FR15): the quotient package's constants, checked, their terms
    /// the block checker's ([`Worker::block_terms`]). Needs a loader ([`Worker::with_loader`]).
    pub fn add_quot(&mut self) -> R<Vec<ConstantInfo>> {
        let loading = self
            .vk
            .loading
            .expect("add_quot needs a worker with a loader (Worker::with_loader)");
        let b = self.blk();
        b.begin_session();
        let mut tc = super::block::BlockTc::new(b, loading, u32::MAX);
        let r = super::quot::add_quot(&mut tc);
        let r = tc.finish(r);
        self.blk_settle(r)
    }

    /// `r`, the block checker's session ended after a decline (it may be mid-way through an
    /// operation).
    fn blk_settle<T>(&mut self, r: R<T>) -> R<T> {
        if matches!(&r, Err(e) if e.failure() == Failure::Decline) {
            self.blk().reset_session();
        }
        r
    }

    /// Checks declarations `1..` of what `decode` writes into this worker's overlay, each at its
    /// order (entry 0 is never checked), as [`Worker::check`] would with them in the environment,
    /// and drops their terms with the session (spec 014 FR15): a check holds only the
    /// declarations in flight. The worker decodes into whichever overlay checks next: the
    /// block checker's for a declaration it checks (an inductive block, the quotient package),
    /// the evaluation-based checker's again after a new session. `decode` must write the same
    /// declarations each time. Stops at the first failure. Needs a loader
    /// ([`Worker::with_loader`]).
    ///
    /// Each is checked from an empty state (spec 014 FR85), but for the definitions of a block
    /// (`mutual`), whose types Lean checks with one `type_checker`, none of them visible, and whose
    /// values, the block added, with a second (`environment::add_mutual`, environment.cpp, v4.36.0,
    /// lines 235 and 259).
    pub fn check_decoded(
        &mut self,
        mutual: bool,
        mut decode: impl FnMut(&mut slean_term::Local<'a>) -> Vec<ExportDecl>,
    ) -> R<()> {
        self.vk.begin_session();
        let loading = self
            .vk
            .loading
            .expect("check_decoded needs a worker with a loader (Worker::with_loader)");
        let mut decls: Vec<ExportDecl> = Vec::new();
        // The session the evaluation-based checker's copy is of, and the block checker's copy.
        let mut vk_epoch = None;
        let mut port: Option<(Vec<ExportDecl>, u64)> = None;
        let mut r = Ok(());
        let (mut k, mut retries) = (1, 0);
        // The part checked now of the definitions of a block, or of each declaration.
        let mut now = if mutual { Part::Type } else { Part::Whole };
        // The session that has checked this part of the definitions before `k`.
        let mut known_in = self.vk.epoch;
        // Cumulative missed constant names across retries (spec 014 FR15): preserved across
        // `reset_session()`, which drops the overlay and its `NameId`s, so a second retry never
        // forgets constants loaded by an earlier retry.
        let mut pinned_vk: Vec<Name> = Vec::new();
        let mut pinned_blk: Vec<Name> = Vec::new();
        loop {
            // Decoded terms last until the session ends (a declined declaration ends it).
            if vk_epoch != Some(self.vk.epoch) {
                decls = decode(&mut self.vk.st);
                r = self.vk.set_own(&decls, loading);
                if r.is_err() {
                    break;
                }
                vk_epoch = Some(self.vk.epoch);
            }
            if k >= decls.len() {
                if now != Part::Type {
                    break;
                }
                (now, k) = (Part::Value, 1);
                self.vk.forget_values();
                vk_epoch = Some(self.vk.epoch);
                continue;
            }
            let part = (now, known_in);
            r = self.check_decoded_one(&decls, k, part, &mut port, &mut decode);
            if r.is_err() {
                // A decline that followed lookups the loader had not answered (spec 014 FR15):
                // accumulate the missed names before resetting, then ask for ALL pinned names on a
                // fresh session (no second checker takes it). One that the loader doesn't have is
                // unknown from then on, and what's said after such a lookup is a verdict (FR113).
                if retries < MISSED_RETRIES && self.load_missed(&mut pinned_vk, &mut pinned_blk)? {
                    retries += 1;
                    continue;
                }
                if matches!(&r, Err(e) if e.failure() == Failure::Decline) {
                    self.vk.reset_session();
                }
                break;
            }
            k += 1;
            known_in = self.vk.epoch;
            if now == Part::Whole && k < decls.len() {
                self.vk.forget_values();
                vk_epoch = Some(self.vk.epoch);
            }
        }
        self.vk.clear_own();
        if let Some(b) = self.blk.as_mut() {
            b.clear_own();
        }
        r
    }

    /// Starts a new session with the loader asked for every constant missed across retries: whether
    /// for a new one at least.
    fn load_missed(&mut self, pinned_vk: &mut Vec<Name>, pinned_blk: &mut Vec<Name>) -> R<bool> {
        let mut asked = load_missed_into(&mut self.vk, pinned_vk)?;
        if let Some(b) = self.blk.as_mut() {
            asked |= load_missed_into(b, pinned_blk)?;
        }
        Ok(asked)
    }

    /// [`Worker::check_decoded`] of `part` of declaration `k` of `decls` (the evaluation-based
    /// checker's copy), which the session `known_in` has checked of a block's definitions before it;
    /// `port` is the block checker's copy and the session it is of.
    #[allow(clippy::indexing_slicing)] // `k` is a declaration of `decls` (the caller's contract)
    fn check_decoded_one(
        &mut self,
        decls: &[ExportDecl],
        k: usize,
        (part, known_in): (Part, u64),
        port: &mut Option<(Vec<ExportDecl>, u64)>,
        decode: &mut impl FnMut(&mut slean_term::Local<'a>) -> Vec<ExportDecl>,
    ) -> R<()> {
        if handled(&decls[k]) {
            // No definition of a block is visible to its types.
            self.vk.limit = if part == Part::Type { 1 } else { k as u32 };
            let ExportDecl::Constant(c) = &decls[k] else {
                unreachable!()
            };
            let block = match part {
                Part::Whole => Before::NONE,
                Part::Type | Part::Value => Before {
                    decls: &decls[1..k],
                    known_in,
                },
            };
            if part == Part::Type
                && let ConstantInfo::Defn(d) = c
            {
                let before: Vec<&DefinitionVal> =
                    block.decls.iter().filter_map(definition).collect();
                check_member(&self.vk.st, &before, d)?;
            }
            self.vk.missed.borrow_mut().clear();
            let r = match self.vk.check_constant_part(c, part, &block) {
                Err(e) if self.vk.has_missed() => Err(Box::new(e.undecided())),
                r => r,
            };
            // Leave `self.vk`'s overlay intact until `load_missed` captures any overlay-local
            // `missed` names before calling `reset_session()`.
            return r;
        }
        let loading = self.vk.loading.expect("check_decoded needs a loader");
        let b = self.blk();
        if matches!(port, Some((_, e)) if *e == b.epoch) {
            b.forget_values();
        } else {
            b.begin_session();
            let d = decode(&mut b.st);
            b.set_own(&d, loading)?;
            *port = Some((d, 0));
        }
        let (d, epoch) = port.as_mut().expect("decoded just above");
        *epoch = b.epoch;
        self.check_generated(d, k)
    }

    /// [`Worker::check`] in a run whose heavy declarations share a budget (spec 014 FR28),
    /// `reserved` the bytes of it kept for a declaration put off before. One that must wait for room
    /// declines, and [`Worker::take_put_off`] says so.
    pub(super) fn check_in_run(
        &mut self,
        decls: &[ExportDecl],
        k: usize,
        reserved: Option<usize>,
    ) -> R<()> {
        if reserved.is_some() {
            self.vk.reset_session();
        }
        self.vk.heavy_begin(k, reserved.unwrap_or(0));
        self.check(decls, k)
    }

    /// The bytes the declaration just checked had reached when it was put off for them.
    pub fn take_put_off(&mut self) -> Option<usize> {
        self.vk.heavy_put_off.take()
    }

    /// Makes this worker one of a run whose heavy declarations share `gate` (spec 014 FR28).
    pub(super) fn set_heavy_gate(&mut self, gate: Option<std::sync::Arc<super::heavy::HeavyGate>>) {
        self.vk.set_heavy_gate(gate);
    }

    /// The check that follows is one of several beside one another, and this is its claim on what they share (spec 014 FR28, FR107): where they hold
    /// too much together, it's put off ([`Worker::take_put_off`]).
    pub fn share(&mut self, claim: super::Claim) {
        self.vk.share(claim);
    }

    /// From now on this worker's checks keep all that Lean's kernel keeps (spec 014 FR109).
    pub(super) fn keep_all(&mut self) {
        self.vk.keeps_all = true;
    }

    /// From now on this worker's checks go their own way to its end at each closed `Bool`, and hold what the rules say against it (spec 014 FR111).
    pub fn ask_apart(&mut self) {
        self.vk.asks_apart = true;
    }

    /// The steps that this worker's checks took so far, about: they're counted at each poll.
    pub(super) fn steps_taken(&self) -> u64 {
        self.vk.steps
    }

    /// What the check that just ended knows. (Nothing where a term is too deep to be read for that.)
    pub(super) fn knows(&mut self) -> super::both::Knows {
        self.vk.knows().unwrap_or_default()
    }

    pub(super) fn stats(&self) -> &super::Stats {
        &self.vk.stats
    }

    /// `SLEAN_LOG=nbe-heavy`: what this worker holds after the check of the declaration `name` says,
    /// when it is much.
    pub(super) fn log_heavy(&self, name: impl Fn() -> String) {
        if !heavy_log() {
            return;
        }
        let [v, e, o, c] = self.vk.held_bytes();
        let r = self.block_bytes();
        if v + e + o + c + r < heavy_bytes() {
            return;
        }
        let (vals, terms) = self.vk.held();
        slean_base::logln!(
            "nbe-heavy",
            "nbe-heavy {}: its worker holds {} MiB: values {} MiB ({vals}), environments {} MiB, overlay {} MiB ({terms} terms), caches {} MiB ({}), block checker {} MiB",
            name(),
            (v + e + o + c + r) >> 20,
            v >> 20,
            e >> 20,
            o >> 20,
            c >> 20,
            self.vk.largest_caches(),
            r >> 20
        );
        if slean_base::log("nbe-heavy-kinds").is_some() {
            slean_base::logln!(
                "nbe-heavy-kinds",
                "nbe-heavy-kinds {}: {}",
                name(),
                self.vk.value_kinds(24)
            );
        }
    }
}

/// [`Worker::load_missed`] for one of the worker's checkers.
fn load_missed_into<const O: bool, const F: bool, L: crate::loader::EnvLoader>(
    vk: &mut Vk<'_, O, F, L>,
    pinned: &mut Vec<Name>,
) -> R<bool> {
    let names = std::mem::take(&mut *vk.missed.borrow_mut());
    if names.is_empty() {
        return Ok(false);
    }
    let mut grew = false;
    for n in names {
        let saved = vk.st.kept_name(n);
        if !pinned.contains(&saved) {
            pinned.push(saved);
            grew = true;
        }
    }
    if !grew {
        return Ok(false);
    }
    vk.reset_session();
    for saved in pinned.iter() {
        let id = vk.st.mk_kept_name(saved);
        vk.ensure_const(id)?;
    }
    Ok(true)
}

#[cfg(test)]
#[allow(clippy::indexing_slicing)] // tests index what they built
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

    /// spec 014 FR20, FR82: the block checker leaves a projection whose index is near `u32::MAX`
    /// stuck. `num_params + idx` is summed in `usize`: in `u32`, `4294967295` over a structure of
    /// one parameter wrapped to position 0, and the projection reduced to the parameter.
    #[test]
    fn a_projection_index_near_the_end_of_u32_names_no_field() {
        let store = slean_term::Store::new();
        let (decl, projs, field) = {
            let mut b = store.builder();
            let s = b.mk_name_str(NameId::ANONYMOUS, "S");
            let mk = b.mk_name_str(s, "mk");
            let x = b.mk_name_str(NameId::ANONYMOUS, "x");
            let prop = b.mk_sort(LevelId::ZERO);
            let l1 = b.mk_succ(LevelId::ZERO);
            let type0 = b.mk_sort(l1);
            // S : Type -> Type, S.mk : (a : Type) -> a -> S a
            let s_ty = b.mk_pi(x, type0, type0, BinderInfo::Default);
            let ls = b.intern_levels(&[]);
            let s_c = b.mk_const(s, ls);
            let v1 = b.mk_bvar(1);
            let s_a = b.mk_app(s_c, v1);
            let v0 = b.mk_bvar(0);
            let inner = b.mk_pi(x, v0, s_a, BinderInfo::Default);
            let mk_ty = b.mk_pi(x, type0, inner, BinderInfo::Default);
            let cval = |name, ty| ConstantVal {
                name,
                level_params: Vec::new(),
                ty,
            };
            let decl = ExportDecl::Inductive {
                types: vec![InductiveVal {
                    cval: cval(s, s_ty),
                    num_params: 1,
                    num_indices: 0,
                    all: vec![s],
                    ctors: vec![mk],
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }],
                ctors: vec![ConstructorVal {
                    cval: cval(mk, mk_ty),
                    induct: s,
                    cidx: 0,
                    num_params: 1,
                    num_fields: 1,
                    is_unsafe: false,
                }],
                recs: Vec::new(),
            };
            // S.mk Prop Type, its parameter and its field told apart (reduction reads no type).
            let mk_c = b.mk_const(mk, ls);
            let v = b.mk_apps(mk_c, &[prop, type0]);
            let projs = [0, 1, u32::MAX - 1, u32::MAX].map(|i| (i, b.mk_proj(s, i, v)));
            (decl, projs, type0)
        };
        let decls = vec![decl];
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("the environment");
        let loading = crate::loader::Loading::new(crate::loader::NoLoader);
        let mut w: Worker<'_> =
            Worker::with_loader(&store, &env, super::super::Buffers::small(), &loading);
        for (i, e) in projs {
            let mut tc = super::super::block::BlockTc::new(w.blk(), &loading, 1);
            let r = tc.whnf(e);
            let r = tc.finish(r).expect("a weak head normal form");
            assert_eq!(r, if i == 0 { field } else { e }, "field {i}");
        }
    }

    /// spec 014 FR10: a proposition's field that is a proof is read unless a later type names an earlier field that is
    /// none, however many parameters the proposition has. From 63 on, a mask doesn't say what else those types name.
    #[test]
    fn a_proof_is_projected_past_any_number_of_parameters() {
        let sizes = [1, 2, 31, 32, 61, 62, 63, 64, 65, 100, 130];
        for (params, names_q) in sizes.iter().flat_map(|&n| [(n, false), (n, true)]) {
            let store = slean_term::Store::new();
            let (decl, projs) = {
                let mut b = store.builder();
                let s = b.mk_name_str(NameId::ANONYMOUS, "S");
                let mk = b.mk_name_str(s, "mk");
                let x = b.mk_name_str(NameId::ANONYMOUS, "x");
                let prop = b.mk_sort(LevelId::ZERO);
                let ls = b.intern_levels(&[]);
                let s_c = b.mk_const(s, ls);
                // S p ..., under `k` more binders.
                let of_params = |b: &mut Builder<'_>, k| {
                    let vars: Vec<_> = (k..params + k).rev().map(|i| b.mk_bvar(i)).collect();
                    b.mk_apps(s_c, &vars)
                };
                // S : Prop -> ... -> Prop
                let bi = BinderInfo::Default;
                let s_ty = (0..params).fold(prop, |e, _| b.mk_pi(x, prop, e, bi));
                // S.mk : (p ... : Prop) -> (q : Prop) -> (h : p) -> (k : q, or p) -> S p ...
                let k_ty = b.mk_bvar(if names_q { 1 } else { params + 1 });
                let types = [k_ty, b.mk_bvar(params), prop];
                let types = types.into_iter().chain((0..params).map(|_| prop));
                let made = of_params(&mut b, 3);
                let mk_ty = types.fold(made, |e, ty| b.mk_pi(x, ty, e, bi));
                let cval = |name, ty| ConstantVal {
                    name,
                    level_params: Vec::new(),
                    ty,
                };
                let decl = ExportDecl::Inductive {
                    types: vec![InductiveVal {
                        cval: cval(s, s_ty),
                        num_params: params,
                        num_indices: 0,
                        all: vec![s],
                        ctors: vec![mk],
                        num_nested: 0,
                        is_rec: false,
                        is_unsafe: false,
                        is_reflexive: false,
                    }],
                    ctors: vec![ConstructorVal {
                        cval: cval(mk, mk_ty),
                        induct: s,
                        cidx: 0,
                        num_params: params,
                        num_fields: 3,
                        is_unsafe: false,
                    }],
                    recs: Vec::new(),
                };
                // fun (p ... : Prop) (x : S p ...) => x.i
                let of_x = of_params(&mut b, 0);
                let projs = [0, 1, 2].map(|i| {
                    let v = b.mk_bvar(0);
                    let e = b.mk_proj(s, i, v);
                    let e = b.mk_lam(x, of_x, e, bi);
                    (0..params).fold(e, |e, _| b.mk_lam(x, prop, e, bi))
                });
                (decl, projs)
            };
            let decls = vec![decl];
            let store = store.freeze();
            let env = crate::build_env(&store, &decls).expect("the environment");
            let loading = crate::loader::Loading::new(crate::loader::NoLoader);
            let mut w: Worker<'_> =
                Worker::with_loader(&store, &env, super::super::Buffers::small(), &loading);
            let is_read = projs.map(|e| {
                w.query(super::super::Query::Check, |_| super::super::QueryTerms {
                    args: vec![e],
                    ..Default::default()
                })
                .is_ok()
            });
            let proofs = !names_q;
            assert_eq!(is_read, [false, proofs, proofs], "{params} parameters");
        }
    }

    /// spec 014 FR63, FR85: the native operations' definitions are checked before the worker's first
    /// declaration, in a session of their own: a theorem that computes with them holds as many values
    /// checked first as checked again.
    #[test]
    fn the_native_operations_are_checked_before_the_first_declaration() {
        let z = include_bytes!("../../tests/data/bad-prelude/nat-native.ndjson.zst");
        let text = zstd::decode_all(z.as_slice()).expect("decompress the export");
        let ex = slean_olean::ndjson::read_bytes(&text).expect("read the export");
        let env = crate::build_env(&ex.store, &ex.decls).expect("the environment");
        let loading = crate::loader::Loading::new(crate::loader::NoLoader);
        let mut w: Worker<'_> =
            Worker::with_loader(&ex.store, &env, super::super::Buffers::small(), &loading);
        let mut values = |k: usize| {
            w.check(&ex.decls, k).expect("Lean's own prelude");
            w.vk.vals.len()
        };
        let last = ex.decls.len() - 1;
        let first = values(last);
        assert_eq!(
            first,
            values(last),
            "nothing of the operations' check stays"
        );
    }

    /// spec 014 FR31: a declaration its first check rejects and its second accepts is counted and
    /// named, and stops a build with debug assertions.
    #[test]
    fn a_rejection_the_second_check_does_not_repeat_is_reported() {
        let store = slean_term::Store::new();
        let axiom = {
            let mut b = store.builder();
            let (a, prop) = (
                b.mk_name_str(NameId::ANONYMOUS, "a"),
                b.mk_sort(LevelId::ZERO),
            );
            ConstantInfo::Axiom(AxiomVal {
                cval: ConstantVal {
                    name: a,
                    level_params: vec![],
                    ty: prop,
                },
                is_unsafe: false,
            })
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        w.check_constant(&axiom).expect("an axiom");
        let before = super::super::reversed_checks();
        w.first_rejects = true;
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| w.check_constant(&axiom)));
        assert_eq!(super::super::reversed_checks(), before + 1);
        match r {
            Err(why) => {
                let why = why.downcast_ref::<String>().expect("a message");
                assert!(
                    why.contains("'a' was rejected (rejected for the test)"),
                    "{why}"
                );
            }
            Ok(r) => {
                assert!(
                    !cfg!(debug_assertions),
                    "a build with debug assertions stops"
                );
                assert!(r.is_ok(), "the second check's verdict");
            }
        }
    }

    /// spec 014 FR85: every check and every query runs in a session of its own: nothing one learnt
    /// is there for the next.
    #[test]
    fn a_session_serves_one_check_or_query() {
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
        let mut last = w.vk.epoch;
        for round in 0..2 {
            w.check(&decls, 0).expect("an axiom");
            assert!(round == 0 || w.vk.epoch > last, "a check after a query");
            last = w.vk.epoch;
            w.check(&decls, 1).expect("an axiom");
            assert!(w.vk.epoch > last, "a check after a check");
            last = w.vk.epoch;
            for _ in 0..2 {
                w.query(super::super::Query::Check, |_| super::super::QueryTerms {
                    locals: vec![],
                    args: vec![prop],
                    ..Default::default()
                })
                .expect("Prop is a type");
                assert!(
                    w.vk.epoch > last,
                    "a query after a check, then after a query"
                );
                last = w.vk.epoch;
            }
        }
    }

    /// spec 014 FR17: the block checker of an export's check starts a new session once the
    /// blocks before grew its overlay past its limit, as for a block `add_inductive_decoded`
    /// checks: its overlay and values otherwise grew with every block a worker checked.
    #[test]
    fn an_export_s_block_checker_starts_a_new_session_past_its_limit() {
        // On a thread with the stack room a check takes.
        slean_base::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(|| {
                let text = include_str!("../../tests/data/closed-values.ndjson");
                let ex = slean_olean::ndjson::read_bytes(text.as_bytes()).expect("the export");
                let env = crate::build_env(&ex.store, &ex.decls).expect("the environment");
                let loading = crate::loader::Loading::new(crate::loader::NoLoader);
                let mut w: Worker<'_> =
                    Worker::with_loader(&ex.store, &env, super::super::Buffers::small(), &loading);
                w.set_stack_room(128 << 20);
                let blocks: Vec<usize> = (0..ex.decls.len())
                    .filter(|&k| matches!(ex.decls[k], ExportDecl::Inductive { .. }))
                    .collect();
                assert!(blocks.len() >= 2, "two inductive blocks");
                let limit = w.block_limit();
                for k in 0..ex.decls.len() {
                    if k == blocks[1] {
                        // The blocks before left the block checker's overlay past its limit.
                        let b = w.blk();
                        let mut i = 1 << 20;
                        while b.st.num_local_exprs() <= limit {
                            b.st.mk_bvar(i);
                            i += 1;
                        }
                    }
                    w.check(&ex.decls, k).expect("accepted");
                    if k == blocks[1] {
                        let held = w.blk().st.num_local_exprs();
                        assert!(held < limit, "a new session: {held} terms");
                    }
                }
            })
            .expect("a thread")
            .join()
            .expect("the check");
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
            nparams: Some(1),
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
        assert_eq!(e.failure(), Failure::Reject);
        assert_eq!(
            e.to_string(),
            "parameters of all inductive datatypes must match"
        );
    }

    /// spec 014 FR83: the `casesOn` of an enumeration of 20 constructors, as Lean makes it, on a
    /// constructor is its constructor's minor premise, applied to the arguments past the
    /// definition's lambdas; so on a major premise that reduces to a constructor (a definition); on
    /// one that does not (an axiom), the application stays.
    #[test]
    fn a_wide_cases_on_reduces_to_its_constructor_s_minor_premise() {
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
        }
        // On `d`, which reduces to `c5`: case 5's minor premise, without the recursor's spine.
        let t = whnf(&mut w, queries[N]);
        assert!(
            matches!(w.terms().expr_view(t), ExprView::Const(k, _) if k == ctors[N - 1 - 5]),
            "case 5 through `d`"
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
            let Some(rej) = e.held() else {
                panic!("no exception of Lean's: {e}");
            };
            let Detail::DeclTypeMismatch(given) = rej.detail else {
                panic!("{e}: {:?}", rej.detail);
            };
            assert!(crate::expr::expr_eqv(&w.st, given, want), "{e}");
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
            let Some(rej) = e.held() else {
                panic!("{kind}: no exception of Lean's: {e}");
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
                (k, d) => panic!("{k}: {e}: {d:?}"),
            }
        }
    }
}
