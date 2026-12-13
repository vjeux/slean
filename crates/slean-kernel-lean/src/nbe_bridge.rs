//! The fast kernel on `addDecl` (spec 014 FR15): slean-kernel, the slean-term kernel that
//! decides definitional equality by evaluation, checks a declaration the elaborator adds.
//!
//! - `SLEAN_KERNEL=nbe`: the fast kernel's verdict stands. An accepted declaration is added
//!   without checking (an inductive block is still added, and so checked, by the reference, which
//!   generates its constants); a rejected one raises a kernel exception with the fast kernel's
//!   message; one the fast kernel declines or does not handle (the quotient package) goes to the
//!   reference.
//! - `SLEAN_FAST_KERNEL_CHECK=1`: the reference's result stands, and the fast kernel checks the
//!   same declaration beside it; a different verdict (one accepts, the other rejects) is written
//!   to `SLEAN_FAST_KERNEL_LOG` (a file, appended to; standard error when unset), as a line
//!   `slean-kernel disagreement: <decl> reference=<…> fast=<…>`. With
//!   `SLEAN_FAST_KERNEL_LOG_ALL=1`, every checked declaration gets a line, with both times.
//!
//! The declaration and the constants it needs are decoded from the live objects into a fresh
//! slean-term store: the constants its terms name, transitively through types, definitions'
//! values, recursors' rules and inductive blocks (types, constructors, recursors). Theorems'
//! values are left out: the fast kernel declines in the rare check that would unfold one.

use crate::declaration::{
    ConstantInfo as LConstantInfo, ConstantInfoKind, DeclKind, DefinitionSafety as LSafety,
    HintsKind, constructor_name, constructor_type, decl_kind, decl_val, hints_height, hints_kind,
    ind_decl_lparams, ind_decl_nparams, ind_decl_types, ind_type_cnstrs, ind_type_name,
    ind_type_type, rule_cnstr, rule_nfields, rule_rhs,
};
use crate::environment::Environment;
use crate::exception::{KernelError, R};
use crate::expr::*;
use crate::level::{LevelKind, level_kind, level_lhs, level_rhs, param_id, succ_of};
use crate::name::{name_is_anonymous, name_is_string, name_numeral, name_prefix, name_string};
use crate::nat::Nat;
use crate::obj::ObjExt as _;
use crate::obj::{Obj, list_iter, string_to_str};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_term::Frozen;
use slean_term::decl::{self as td, ConstantInfo, ExportDecl};
use slean_term::{
    BinderInfo as TBinderInfo, ExprId, ExprView, FVarId, KVMap, LevelId, LevelView, MDataId,
    NameId, NameView, Store, TermsMut,
};
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

/// Which kernel checks `addDecl`'s declarations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// The reference kernel alone.
    Off,
    /// The reference decides; the fast kernel checks beside it and disagreements are logged.
    Shadow,
    /// The fast kernel decides.
    Nbe,
}

/// The mode from the environment (read once).
pub fn mode() -> Mode {
    static M: OnceLock<Mode> = OnceLock::new();
    *M.get_or_init(|| {
        if std::env::var("SLEAN_KERNEL").is_ok_and(|v| v == "nbe") {
            Mode::Nbe
        } else if std::env::var("SLEAN_FAST_KERNEL_CHECK").is_ok_and(|v| v == "1") {
            Mode::Shadow
        } else {
            Mode::Off
        }
    })
}

/// The fast kernel's verdict on a declaration.
#[derive(Clone, Debug)]
pub enum Verdict {
    Accept,
    Reject(String),
    /// A resource limit or a value left out: no verdict.
    Decline(String),
    /// A declaration the bridge does not hand to the fast kernel.
    Unsupported(&'static str),
}

impl Verdict {
    fn label(&self) -> String {
        match self {
            Verdict::Accept => "accept".into(),
            Verdict::Reject(m) => format!("reject ({})", one_line(m)),
            Verdict::Decline(m) => format!("decline ({})", one_line(m)),
            Verdict::Unsupported(w) => format!("unsupported ({w})"),
        }
    }
}

fn one_line(s: &str) -> String {
    let s: String = s.chars().map(|c| if c == '\n' { ' ' } else { c }).collect();
    if s.len() > 200 {
        let mut end = 200;
        while !s.is_char_boundary(end) {
            end -= 1;
        }
        format!("{}…", &s[..end])
    } else {
        s
    }
}

/// Whether a reference error is a verdict (a rejection) rather than a resource limit.
fn is_rejection(e: &KernelError) -> bool {
    !matches!(
        e,
        KernelError::DeterministicTimeout
            | KernelError::ExcessiveMemory
            | KernelError::DeepRecursion
            | KernelError::Interrupted
    )
}

fn log_line(line: &str) {
    static OUT: OnceLock<Option<Mutex<std::fs::File>>> = OnceLock::new();
    let out = OUT.get_or_init(|| {
        let p = std::env::var_os("SLEAN_FAST_KERNEL_LOG")?;
        std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(p)
            .ok()
            .map(Mutex::new)
    });
    match out {
        Some(f) => {
            use std::io::Write as _;
            let mut f = f.lock().unwrap_or_else(|p| p.into_inner());
            let _ = writeln!(f, "{line}");
        }
        None => eprintln!("{line}"),
    }
}

fn log_all() -> bool {
    static A: OnceLock<bool> = OnceLock::new();
    *A.get_or_init(|| std::env::var("SLEAN_FAST_KERNEL_LOG_ALL").is_ok_and(|v| v == "1"))
}

/// The name of a declaration's first constant, for messages.
fn decl_label(d: &Obj) -> String {
    let n = match decl_kind(d) {
        DeclKind::Quot => return "Quot".into(),
        DeclKind::MutualDefinition => match list_iter(d.field(0)).next() {
            Some(v) => crate::declaration::Val(v).get_name().clone(),
            None => return "(empty mutual block)".into(),
        },
        DeclKind::Inductive => match list_iter(ind_decl_types(d)).next() {
            Some(t) => ind_type_name(t).clone(),
            None => return "(empty inductive block)".into(),
        },
        _ => decl_val(d).get_name().clone(),
    };
    crate::name::name_to_string(&n)
}

/// [`check`], a panic of the fast kernel (a bug in it) logged and taken as no verdict, so that it
/// never takes the elaborator down.
fn check_caught(env: &Environment, d: &Obj) -> Verdict {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| check(env, d))) {
        Ok(v) => v,
        Err(p) => {
            let msg = p
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| p.downcast_ref::<&str>().copied())
                .unwrap_or("a panic");
            log_line(&format!(
                "slean-kernel panic: {}: {}",
                decl_label(d),
                one_line(msg)
            ));
            Verdict::Decline(format!("panic: {}", one_line(msg)))
        }
    }
}

/// `env.add(d, check)` with the fast kernel as the mode says: `reference` is the reference's
/// checked addition.
pub(crate) fn add_checked(
    env: &Environment,
    d: &Obj,
    reference: impl FnOnce() -> R<Environment>,
) -> R<Environment> {
    match mode() {
        Mode::Off => reference(),
        Mode::Shadow => {
            let t = Instant::now();
            let r = reference();
            let t_ref = t.elapsed();
            let t = Instant::now();
            let v = check_caught(env, d);
            let t_fast = t.elapsed();
            let ref_label = match &r {
                Ok(_) => "accept".to_string(),
                Err(e) if is_rejection(e) => "reject".to_string(),
                Err(_) => "resource".to_string(),
            };
            let disagree = matches!(
                (&r, &v),
                (Ok(_), Verdict::Reject(_)) | (Err(_), Verdict::Accept)
            ) && !matches!(&r, Err(e) if !is_rejection(e));
            if disagree {
                log_line(&format!(
                    "slean-kernel disagreement: {} reference={ref_label} fast={}",
                    decl_label(d),
                    v.label()
                ));
            } else if log_all() {
                log_line(&format!(
                    "slean-kernel: {} reference={ref_label} fast={} ref_ms={:.3} fast_ms={:.3}",
                    decl_label(d),
                    v.label(),
                    t_ref.as_secs_f64() * 1e3,
                    t_fast.as_secs_f64() * 1e3
                ));
            }
            r
        }
        Mode::Nbe => {
            // The reference counts unfoldings for `diagnostics` and reports a cancellation
            // itself.
            if env.get_diag().is_enabled() || crate::interrupt::cancel_requested() {
                return reference();
            }
            DEPTH_LIMIT.with(|c| c.set(crate::interrupt::rec_depth_budget()));
            let v = check_caught(env, d);
            DEPTH_LIMIT.with(|c| c.set(None));
            match v {
                Verdict::Accept if decl_kind(d) != DeclKind::Inductive => env.add(d, false),
                // A rejection the reference agrees with is reported as the reference reports it
                // (its exception and message); one it does not is slean-kernel's, and logged.
                Verdict::Reject(m) => match reference() {
                    Err(e) => Err(e),
                    Ok(_) => {
                        log_line(&format!(
                            "slean-kernel disagreement: {} reference=accept fast={}",
                            decl_label(d),
                            Verdict::Reject(m.clone()).label()
                        ));
                        Err(crate::exception::exception(&m))
                    }
                },
                _ => reference(),
            }
        }
    }
}

// ---------------------------------------------------------------------------------------
// Decoding live objects into a slean-term store.

/// A small natural number as a `u32` (`u32::MAX` past it).
fn nat_u32(o: &Obj) -> u32 {
    let k = Nat::view(o);
    if k.is_small() {
        u32::try_from(k.get_small_value()).unwrap_or(u32::MAX)
    } else {
        u32::MAX
    }
}

/// What decoding remembers from one declaration to the next: the ids of the objects decoded
/// (by address), with the objects kept alive while they are in the tables.
#[derive(Default)]
struct Memo {
    names: FxHashMap<usize, NameId>,
    levels: FxHashMap<usize, LevelId>,
    exprs: FxHashMap<usize, ExprId>,
    fvars: FxHashMap<NameId, u32>,
    mdata: Option<MDataId>,
    /// Every object the tables key by address (a freed object's address is reused by the next
    /// allocation: a name made for a lookup and dropped gave its id to another name).
    keep: Vec<Obj>,
}

struct Dec<'s, B: TermsMut> {
    b: &'s mut B,
    m: Memo,
    /// Decode theorems' values too (otherwise left out).
    theorems: bool,
    /// The deepest expression decoded (its nesting).
    max_depth: usize,
    /// Constants named by the decoded terms and not yet looked up.
    pending: Vec<Obj>,
    /// Constants already queued or looked up.
    queued: FxHashSet<NameId>,
}

impl<'s, B: TermsMut> Dec<'s, B> {
    fn new(b: &'s mut B, m: Memo, theorems: bool) -> Self {
        Dec {
            b,
            m,
            theorems,
            max_depth: 0,
            pending: Vec::new(),
            queued: FxHashSet::default(),
        }
    }

    fn name(&mut self, n: &Obj) -> NameId {
        if name_is_anonymous(n) {
            return NameId::ANONYMOUS;
        }
        if let Some(&id) = self.m.names.get(&n.addr()) {
            return id;
        }
        // The chain of prefixes, outermost last.
        let mut chain: Vec<&Obj> = vec![n];
        let mut p = name_prefix(n);
        while !name_is_anonymous(p) && !self.m.names.contains_key(&p.addr()) {
            chain.push(p);
            p = name_prefix(p);
        }
        let mut id = if name_is_anonymous(p) {
            NameId::ANONYMOUS
        } else {
            self.m.names[&p.addr()]
        };
        for c in chain.into_iter().rev() {
            id = if name_is_string(c) {
                let s = string_to_str(name_string(c));
                let sid = self.b.intern_str(s);
                self.b.intern_name(NameView::Str(id, sid))
            } else {
                let k = Nat::view(name_numeral(c));
                let v = if k.is_small() {
                    k.get_small_value() as u64
                } else {
                    // A numeral past a machine word in a name: keep it distinct.
                    k.to_string().parse::<u64>().unwrap_or(u64::MAX)
                };
                self.b.intern_name(NameView::Num(id, v))
            };
            self.m.names.insert(c.addr(), id);
            self.m.keep.push(c.clone());
        }
        id
    }

    fn names(&mut self, l: &Obj) -> Vec<NameId> {
        list_iter(l).map(|n| self.name(n)).collect()
    }

    fn level(&mut self, l: &Obj) -> LevelId {
        if let Some(&id) = self.m.levels.get(&l.addr()) {
            return id;
        }
        let v = match level_kind(l) {
            LevelKind::Zero => LevelView::Zero,
            LevelKind::Succ => LevelView::Succ(self.level(succ_of(l))),
            LevelKind::Max => {
                let (a, b) = (self.level(level_lhs(l)), self.level(level_rhs(l)));
                LevelView::Max(a, b)
            }
            LevelKind::IMax => {
                let (a, b) = (self.level(level_lhs(l)), self.level(level_rhs(l)));
                LevelView::IMax(a, b)
            }
            LevelKind::Param => LevelView::Param(self.name(param_id(l))),
            LevelKind::MVar => LevelView::MVar(self.name(crate::level::level_id(l))),
        };
        let id = self.b.intern_level(v);
        self.m.levels.insert(l.addr(), id);
        self.m.keep.push(l.clone());
        id
    }

    fn expr(&mut self, root: &Obj) -> ExprId {
        if let Some(&id) = self.m.exprs.get(&root.addr()) {
            return id;
        }
        let mut stack: Vec<(&Obj, bool)> = vec![(root, false)];
        while let Some(&(e, expanded)) = stack.last() {
            self.max_depth = self.max_depth.max(stack.len());
            if self.m.exprs.contains_key(&e.addr()) {
                stack.pop();
                continue;
            }
            if !expanded {
                stack.last_mut().expect("nonempty").1 = true;
                let kids: [Option<&Obj>; 3] = match expr_kind(e) {
                    ExprKind::App => [Some(app_fn(e)), Some(app_arg(e)), None],
                    ExprKind::Lambda | ExprKind::Pi => {
                        [Some(binding_domain(e)), Some(binding_body(e)), None]
                    }
                    ExprKind::Let => [Some(let_type(e)), Some(let_value(e)), Some(let_body(e))],
                    ExprKind::MData => [Some(mdata_expr(e)), None, None],
                    ExprKind::Proj => [Some(proj_expr(e)), None, None],
                    _ => [None, None, None],
                };
                for k in kids.into_iter().flatten().rev() {
                    if !self.m.exprs.contains_key(&k.addr()) {
                        stack.push((k, false));
                    }
                }
                continue;
            }
            stack.pop();
            let get = |s: &Self, x: &Obj| s.m.exprs[&x.addr()];
            let v = match expr_kind(e) {
                ExprKind::BVar => ExprView::BVar(nat_u32(bvar_idx(e))),
                ExprKind::FVar => {
                    let n = self.name(fvar_name(e));
                    let next = self.m.fvars.len() as u32;
                    ExprView::FVar(FVarId(*self.m.fvars.entry(n).or_insert(next)))
                }
                ExprKind::MVar => ExprView::MVar(self.name(mvar_name(e))),
                ExprKind::Sort => ExprView::Sort(self.level(sort_level(e))),
                ExprKind::Const => {
                    let n = self.name(const_name(e));
                    if self.queued.insert(n) {
                        self.pending.push(const_name(e).clone());
                    }
                    let ls: Vec<LevelId> =
                        list_iter(const_levels(e)).map(|l| self.level(l)).collect();
                    ExprView::Const(n, self.b.intern_levels(&ls))
                }
                ExprKind::App => ExprView::App(get(self, app_fn(e)), get(self, app_arg(e))),
                ExprKind::Lambda | ExprKind::Pi => {
                    let n = self.name(binding_name(e));
                    let bi = match binding_info(e) {
                        BinderInfo::Default => TBinderInfo::Default,
                        BinderInfo::Implicit => TBinderInfo::Implicit,
                        BinderInfo::StrictImplicit => TBinderInfo::StrictImplicit,
                        BinderInfo::InstImplicit => TBinderInfo::InstImplicit,
                    };
                    let (t, b) = (get(self, binding_domain(e)), get(self, binding_body(e)));
                    if expr_kind(e) == ExprKind::Lambda {
                        ExprView::Lam(n, t, b, bi)
                    } else {
                        ExprView::Pi(n, t, b, bi)
                    }
                }
                ExprKind::Let => {
                    let n = self.name(let_name(e));
                    ExprView::Let(
                        n,
                        get(self, let_type(e)),
                        get(self, let_value(e)),
                        get(self, let_body(e)),
                        let_nondep(e),
                    )
                }
                ExprKind::Lit => {
                    let l = lit_value(e);
                    if literal_is_nat(l) {
                        let k = Nat::view(lit_value_nat(l));
                        if k.is_small() {
                            ExprView::NatSmall(k.get_small_value() as u64)
                        } else {
                            let v = num_bigint::BigUint::parse_bytes(k.to_string().as_bytes(), 10)
                                .unwrap_or_default();
                            ExprView::NatBig(self.b.intern_big_nat(v))
                        }
                    } else {
                        ExprView::Str(self.b.intern_str(string_to_str(lit_value_string(l))))
                    }
                }
                ExprKind::MData => {
                    // The kernel reads through metadata: its contents never matter.
                    let m = match self.m.mdata {
                        Some(m) => m,
                        None => {
                            let m = self.b.intern_mdata(KVMap(Vec::new()));
                            self.m.mdata = Some(m);
                            m
                        }
                    };
                    ExprView::MData(m, get(self, mdata_expr(e)))
                }
                ExprKind::Proj => {
                    let s = self.name(proj_sname(e));
                    if self.queued.insert(s) {
                        self.pending.push(proj_sname(e).clone());
                    }
                    ExprView::Proj(s, nat_u32(proj_idx(e)), get(self, proj_expr(e)))
                }
            };
            let id = self.b.intern_expr(v);
            self.m.exprs.insert(e.addr(), id);
            self.m.keep.push(e.clone());
        }
        self.m.exprs[&root.addr()]
    }

    fn queue_name(&mut self, n: &Obj) {
        let id = self.name(n);
        if self.queued.insert(id) {
            self.pending.push(n.clone());
        }
    }

    fn cval(&mut self, v: crate::declaration::Val<'_>) -> td::ConstantVal {
        td::ConstantVal {
            name: self.name(v.get_name()),
            level_params: self.names(v.get_lparams()),
            ty: self.expr(v.get_type()),
        }
    }

    fn safety(s: LSafety) -> td::DefinitionSafety {
        match s {
            LSafety::Unsafe => td::DefinitionSafety::Unsafe,
            LSafety::Safe => td::DefinitionSafety::Safe,
            LSafety::Partial => td::DefinitionSafety::Partial,
        }
    }

    fn hints(h: &Obj) -> td::ReducibilityHints {
        match hints_kind(h) {
            HintsKind::Opaque => td::ReducibilityHints::Opaque,
            HintsKind::Abbreviation => td::ReducibilityHints::Abbrev,
            HintsKind::Regular => td::ReducibilityHints::Regular(hints_height(h)),
        }
    }

    /// A definition value (`DefinitionVal`).
    fn defn(&mut self, o: &Obj, with_value: bool) -> td::DefinitionVal {
        let v = crate::declaration::Val(o);
        td::DefinitionVal {
            cval: self.cval(v),
            value: if with_value {
                self.expr(v.get_value())
            } else {
                ExprId::NONE
            },
            hints: Self::hints(v.get_hints()),
            safety: Self::safety(v.get_safety()),
            all: self.names(o.field(3)),
        }
    }

    /// A constant of the environment (its value left out for a theorem or opaque constant;
    /// the constants its inductive block holds queued).
    fn constant(&mut self, ci: &LConstantInfo) -> ConstantInfo {
        let o = ci.0.field(0);
        let v = crate::declaration::Val(o);
        match ci.kind() {
            ConstantInfoKind::Axiom => ConstantInfo::Axiom(td::AxiomVal {
                cval: self.cval(v),
                is_unsafe: v.axiom_is_unsafe(),
            }),
            ConstantInfoKind::Definition => ConstantInfo::Defn(self.defn(o, true)),
            ConstantInfoKind::Theorem => ConstantInfo::Thm(td::TheoremVal {
                cval: self.cval(v),
                value: if self.theorems {
                    self.expr(v.get_value())
                } else {
                    ExprId::NONE
                },
                all: self.names(o.field(2)),
            }),
            ConstantInfoKind::Opaque => ConstantInfo::Opaque(td::OpaqueVal {
                cval: self.cval(v),
                value: ExprId::NONE,
                is_unsafe: v.opaque_is_unsafe(),
                all: self.names(o.field(2)),
            }),
            ConstantInfoKind::Quot => {
                let cval = self.cval(v);
                let s = crate::name::name_to_string(v.get_name());
                let kind = match s.as_str() {
                    "Quot.mk" => td::QuotKind::Ctor,
                    "Quot.lift" => td::QuotKind::Lift,
                    "Quot.ind" => td::QuotKind::Ind,
                    _ => td::QuotKind::Type,
                };
                ConstantInfo::Quot(td::QuotVal { cval, kind })
            }
            ConstantInfoKind::Inductive => {
                for n in list_iter(v.ind_all()) {
                    self.queue_name(n);
                }
                for n in list_iter(v.ind_cnstrs()) {
                    self.queue_name(n);
                }
                ConstantInfo::Induct(td::InductiveVal {
                    cval: self.cval(v),
                    num_params: v.ind_nparams() as u32,
                    num_indices: v.ind_nindices() as u32,
                    all: self.names(v.ind_all()),
                    ctors: self.names(v.ind_cnstrs()),
                    num_nested: v.ind_nnested() as u32,
                    is_rec: v.inductive_is_rec(),
                    is_unsafe: v.inductive_is_unsafe(),
                    is_reflexive: v.inductive_is_reflexive(),
                })
            }
            ConstantInfoKind::Constructor => {
                self.queue_name(v.ctor_induct());
                ConstantInfo::Ctor(td::ConstructorVal {
                    cval: self.cval(v),
                    induct: self.name(v.ctor_induct()),
                    cidx: v.ctor_cidx() as u32,
                    num_params: v.ctor_nparams() as u32,
                    num_fields: v.ctor_nfields() as u32,
                    is_unsafe: v.constructor_is_unsafe(),
                })
            }
            ConstantInfoKind::Recursor => {
                for n in list_iter(v.rec_all()) {
                    self.queue_name(n);
                }
                let rules = list_iter(v.rec_rules())
                    .map(|r| {
                        self.queue_name(rule_cnstr(r));
                        td::RecursorRule {
                            ctor: self.name(rule_cnstr(r)),
                            nfields: rule_nfields(r) as u32,
                            rhs: self.expr(rule_rhs(r)),
                        }
                    })
                    .collect();
                ConstantInfo::Rec(td::RecursorVal {
                    cval: self.cval(v),
                    all: self.names(v.rec_all()),
                    num_params: v.rec_nparams() as u32,
                    num_indices: v.rec_nindices() as u32,
                    num_motives: v.rec_nmotives() as u32,
                    num_minors: v.rec_nminors() as u32,
                    rules,
                    k: v.rec_is_k(),
                    is_unsafe: v.recursor_is_unsafe(),
                })
            }
        }
    }

    /// Looks up every queued constant in `env` and brings `known` up to date with it: a
    /// constant decoded before from the same object is kept (with what it named); one new or
    /// changed is decoded (queueing what it names); one `env` no longer has is hidden.
    fn close_over(&mut self, env: &Environment, known: &mut Known, skip: &FxHashSet<NameId>) {
        while let Some(n) = self.pending.pop() {
            let id = self.name(&n);
            if skip.contains(&id) {
                continue;
            }
            match env.find(&n) {
                Some(ci) => {
                    if known.objs.get(&id).is_some_and(|o| o.ptr_eq(&ci.0)) {
                        continue;
                    }
                    let c = self.constant(&ci);
                    if known.env.get(id).is_some() {
                        known.env.replace(c);
                    } else {
                        known.env.add(c, 0);
                    }
                    known.objs.insert(id, ci.0.clone());
                }
                None => {
                    if known.objs.remove(&id).is_some() {
                        known.env.hide(id);
                    }
                }
            }
        }
    }
}

/// The names slean-kernel builds terms with (literals, `Nat` and `String` operations,
/// quotients): looked up whenever the environment has them.
const BUILTINS: &[&[&str]] = &[
    &["Nat"],
    &["Nat", "zero"],
    &["Nat", "succ"],
    &["Bool"],
    &["Bool", "true"],
    &["Bool", "false"],
    &["String"],
    &["String", "ofList"],
    &["String", "mk"],
    &["Char"],
    &["Char", "ofNat"],
    &["List", "nil"],
    &["List", "cons"],
    &["Eq"],
];

/// The constants decoded so far, in a slean-term store that grows from one declaration to the
/// next (the imports a file's declarations name are decoded once), with the slean-kernel
/// environment over them: every constant at order 0, the declaration checked after them.
struct Known {
    /// Frozen between checks; thawed to decode more.
    store: Option<Frozen>,
    /// Theorems are decoded with their values.
    theorems: bool,
    memo: Memo,
    env: slean_kernel::Env,
    /// The object each constant was decoded from (kept alive), by name.
    objs: FxHashMap<NameId, Obj>,
}

thread_local! {
    /// Under `SLEAN_KERNEL=nbe`, the recursion depth the reference allows the current check: a
    /// declaration nested deeper goes to the reference, which reports `deepRecursion`.
    static DEPTH_LIMIT: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// Each thread that adds declarations keeps its own (Lean objects stay on their thread).
    static KNOWN: std::cell::RefCell<Option<Known>> = const { std::cell::RefCell::new(None) };
}

impl Known {
    fn new(theorems: bool) -> Known {
        Known {
            store: Some(Store::new().freeze()),
            theorems,
            memo: Memo::default(),
            env: slean_kernel::Env::new(),
            objs: FxHashMap::default(),
        }
    }
}

/// The fast kernel's verdict on adding `d` to `env`.
pub fn check(env: &Environment, d: &Obj) -> Verdict {
    let kind = decl_kind(d);
    if kind == DeclKind::Quot {
        return Verdict::Unsupported("the quotient package");
    }
    let v = KNOWN.with(|cell| {
        check_with(
            cell.borrow_mut().get_or_insert_with(|| Known::new(false)),
            env,
            d,
            kind,
        )
    });
    match v {
        // A check without the values of theorems can miss an unfolding Lean's kernel does: a
        // rejection is checked again with every value (once, from scratch; rejections are rare).
        Verdict::Reject(_) => check_with(&mut Known::new(true), env, d, kind),
        v => v,
    }
}

fn check_with(known: &mut Known, env: &Environment, d: &Obj, kind: DeclKind) -> Verdict {
    let store = match known.store.take().map(Frozen::thaw) {
        Some(Ok(s)) => s,
        _ => {
            *known = Known::new(known.theorems);
            known
                .store
                .take()
                .expect("a new store")
                .thaw()
                .ok()
                .expect("a heap store thaws")
        }
    };
    let decoded = decode(env, d, kind, &store, known);
    known.store = Some(store.freeze());
    let (own, ind) = match decoded {
        Ok(x) => x,
        Err(v) => return v,
    };
    let frozen = known.store.as_ref().expect("frozen");
    // The declaration's constants after every other (orders 1..), for the check only.
    let base = known.env.len();
    let mut names = Vec::new();
    for (k, c) in own.iter().enumerate() {
        if let ExportDecl::Constant(c) = c {
            names.push(c.name());
            known.env.add(c.clone(), k as u32 + 1);
        }
    }
    let env_ref = &known.env;
    // On a thread of its own, with the stack the kernel's recursion checks count on (the
    // evaluation-based checker runs its workers the same way).
    let r = std::thread::scope(|s| {
        std::thread::Builder::new()
            .name("slean-kernel-addDecl".into())
            .stack_size(slean_kernel::tc::STACK_SIZE)
            .spawn_scoped(s, || -> slean_kernel::R<()> {
                let room = slean_kernel::tc::STACK_SIZE - slean_kernel::tc::STACK_MARGIN;
                if let Some(ind) = &ind {
                    let mut tc = slean_kernel::Checker::new(frozen, env_ref);
                    tc.set_stack_room(room);
                    return tc.add_inductive(ind).map(|_| ());
                }
                let mut w = slean_kernel::nbe::Worker::<false>::new(frozen, env_ref);
                w.set_stack_room(room);
                // Index k of `decls` is the constant of order k: 0 is never checked.
                let mut decls = vec![own[0].clone()];
                decls.extend(own.iter().cloned());
                for k in 1..decls.len() {
                    w.check(&decls, k)?;
                }
                Ok(())
            })
            .map(|h| h.join())
    });
    for n in names {
        known.env.hide(n);
    }
    debug_assert!(known.env.len() >= base);
    match r {
        Ok(Ok(Ok(()))) => Verdict::Accept,
        Ok(Ok(Err(e))) => match e.failure {
            slean_kernel::Failure::Reject => Verdict::Reject(e.msg.clone()),
            slean_kernel::Failure::Decline => Verdict::Decline(e.msg.clone()),
        },
        Ok(Err(p)) => std::panic::resume_unwind(p),
        Err(e) => Verdict::Decline(format!("no thread for the checker: {e}")),
    }
}

/// Decodes `d`'s constants (or inductive block) into `store`, and brings `known` up to date
/// with the constants they name; a verdict when one is known without checking.
#[allow(clippy::type_complexity)]
fn decode(
    env: &Environment,
    d: &Obj,
    kind: DeclKind,
    store: &Store,
    known: &mut Known,
) -> Result<(Vec<ExportDecl>, Option<slean_kernel::inductive::IndDecl>), Verdict> {
    let mut b = store.builder();
    let mut dec = Dec::new(&mut b, std::mem::take(&mut known.memo), known.theorems);
    let r = decode_with(env, d, kind, &mut dec, known);
    known.memo = std::mem::take(&mut dec.m);
    r
}

#[allow(clippy::type_complexity)]
fn decode_with<B: TermsMut>(
    env: &Environment,
    d: &Obj,
    kind: DeclKind,
    dec: &mut Dec<'_, B>,
    known: &mut Known,
) -> Result<(Vec<ExportDecl>, Option<slean_kernel::inductive::IndDecl>), Verdict> {
    // The declaration's own constants, by name, and their declarations.
    let mut own: Vec<ExportDecl> = Vec::new();
    let mut own_names: Vec<Obj> = Vec::new();
    let mut ind: Option<slean_kernel::inductive::IndDecl> = None;
    match kind {
        DeclKind::Axiom => {
            let v = decl_val(d);
            own_names.push(v.get_name().clone());
            own.push(ExportDecl::Constant(ConstantInfo::Axiom(td::AxiomVal {
                cval: dec.cval(v),
                is_unsafe: v.axiom_is_unsafe(),
            })));
        }
        DeclKind::Definition => {
            own_names.push(decl_val(d).get_name().clone());
            own.push(ExportDecl::Constant(ConstantInfo::Defn(
                dec.defn(d.field(0), true),
            )));
        }
        DeclKind::Theorem => {
            let o = d.field(0);
            let v = crate::declaration::Val(o);
            own_names.push(v.get_name().clone());
            let cval = dec.cval(v);
            own.push(ExportDecl::Constant(ConstantInfo::Thm(td::TheoremVal {
                cval,
                value: dec.expr(v.get_value()),
                all: dec.names(o.field(2)),
            })));
        }
        DeclKind::Opaque => {
            let o = d.field(0);
            let v = crate::declaration::Val(o);
            own_names.push(v.get_name().clone());
            let cval = dec.cval(v);
            own.push(ExportDecl::Constant(ConstantInfo::Opaque(td::OpaqueVal {
                cval,
                value: dec.expr(v.get_value()),
                is_unsafe: v.opaque_is_unsafe(),
                all: dec.names(o.field(2)),
            })));
        }
        DeclKind::MutualDefinition => {
            for o in list_iter(d.field(0)) {
                own_names.push(crate::declaration::Val(o).get_name().clone());
                own.push(ExportDecl::Constant(ConstantInfo::Defn(dec.defn(o, true))));
            }
            if own.is_empty() {
                return Err(Verdict::Unsupported("an empty mutual block"));
            }
        }
        DeclKind::Inductive => {
            let lparams = dec.names(ind_decl_lparams(d));
            let nparams = nat_u32(ind_decl_nparams(d));
            let mut types = Vec::new();
            for t in list_iter(ind_decl_types(d)) {
                own_names.push(ind_type_name(t).clone());
                own_names.push(crate::name::name_mk_str(ind_type_name(t), "rec"));
                let mut ctors = Vec::new();
                for c in list_iter(ind_type_cnstrs(t)) {
                    own_names.push(constructor_name(c).clone());
                    ctors.push(slean_kernel::inductive::IndCtor {
                        name: dec.name(constructor_name(c)),
                        ty: dec.expr(constructor_type(c)),
                    });
                }
                types.push(slean_kernel::inductive::IndType {
                    name: dec.name(ind_type_name(t)),
                    ty: dec.expr(ind_type_type(t)),
                    ctors,
                });
            }
            ind = Some(slean_kernel::inductive::IndDecl {
                lparams,
                nparams,
                types,
                is_unsafe: crate::declaration::decl_is_unsafe(d),
            });
        }
        DeclKind::Quot => unreachable!("handled by the caller"),
    }
    // A name the environment already has: Lean's kernel rejects the declaration.
    for n in &own_names {
        if env.find(n).is_some() {
            return Err(Verdict::Reject(format!(
                "already declared '{}'",
                crate::name::name_to_string(n)
            )));
        }
    }
    if let Some(limit) = DEPTH_LIMIT.with(|c| c.get())
        && dec.max_depth > limit / 2
    {
        return Err(Verdict::Unsupported(
            "a term nested near the reference's depth limit",
        ));
    }
    let skip: FxHashSet<NameId> = own_names.iter().map(|n| dec.name(n)).collect();
    // A constant decoded for an earlier declaration under one of these names (one the elaborator
    // added then took back) is out of reach.
    for &n in &skip {
        if known.objs.remove(&n).is_some() {
            known.env.hide(n);
        }
    }
    for path in BUILTINS {
        let n = crate::name::mk_name(path);
        dec.queue_name(&n);
    }
    dec.close_over(env, known, &skip);
    Ok((own, ind))
}
