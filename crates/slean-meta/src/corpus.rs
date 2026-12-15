//! A call corpus of the Meta core for Step 3, Phase 3.0's replay (perf-kernel's P2 native
//! kernels, slean/step3-phase30-design.md): a local measurement, off unless
//! `SLEAN_INTERNAL_META_CORPUS` names a directory, never landed as is.
//!
//! Every distinct call of `whnf`, `whnfCore` and `isExprDefEqAux` whose inputs hold no
//! metavariable is recorded once, with how many times it ran and the time its runs took:
//! - `terms.ndjson`: its terms as lean4export's NDJSON lines (`in`/`il`/`ie`), shared across
//!   calls, plus one line kind of slean's own, `{"fvar":N,"ie":I}` (`N` the free variable's id, an
//!   interned name), as the inputs are open terms; metadata (`mdata`) is left out (its expression
//!   stands for it);
//! - `calls.jsonl`: a header line (toolchain, file), then one record per distinct call: its class,
//!   the configuration (transparency, the reduction flags, `ConfigWithKey`'s key), the local
//!   declarations its inputs read (transitively through their types and values), the inputs' and
//!   the result's term ids (a `Bool` for `isDefEq`), the count, and the runs' total nanoseconds.
//!
//! Terms are interned by object (held, so that an address stays theirs). Records are rewritten
//! every 10 s (the counts then current).

use crate::basic::MetaOps as _;
use lean_obj::{Obj, Value};
use lean_types::expr_data::ExprDataApi as _;
use lean_types::lean::expr::{Expr, ExprApi as _, ExprView, LiteralView};
use lean_types::lean::level::{Level, LevelView};
use lean_types::lean::meta::basic::{ConfigWithKeyApi as _, ContextApi as _};
use lean_types::monad::MetaM;
use slean_core::rt::views::*;
use slean_ndjson::write as w;
use std::cell::RefCell;
use std::collections::HashMap;
use std::io::Write as _;
use std::path::PathBuf;
use std::time::{Duration, Instant};

/// The corpus's directory, when on.
fn dir() -> Option<&'static PathBuf> {
    static DIR: std::sync::OnceLock<Option<PathBuf>> = std::sync::OnceLock::new();
    DIR.get_or_init(|| std::env::var_os("SLEAN_INTERNAL_META_CORPUS").map(PathBuf::from))
        .as_ref()
}

/// Whether the corpus is on.
pub fn enabled() -> bool {
    dir().is_some()
}

/// A local declaration an input reads: its id, user name, type, value and binder info.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Decl {
    fvar: u64,
    user_name: u64,
    ty: u64,
    value: Option<u64>,
    binder_info: &'static str,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct CallKey {
    class: usize,
    config: u64,
    inputs: Vec<u64>,
    decls: Vec<Decl>,
}

struct Record {
    key: CallKey,
    config: String,
    result: Option<String>,
    count: u64,
    ns: u128,
}

/// A name's structure, by its prefix's id.
#[derive(Clone, PartialEq, Eq, Hash)]
enum NKey {
    Str(u64, String),
    Num(u64, u64),
}

/// A level's structure, by its parts' ids.
#[derive(Clone, PartialEq, Eq, Hash)]
enum LKey {
    Succ(u64),
    Max(u64, u64),
    IMax(u64, u64),
    Param(u64),
}

/// An expression's structure, by its parts' ids (binder names and infos included).
#[derive(Clone, PartialEq, Eq, Hash)]
enum EKey {
    BVar(u64),
    FVar(u64),
    Sort(u64),
    Const(u64, Vec<u64>),
    App(u64, u64),
    Lam(u64, u64, u64, u8),
    Pi(u64, u64, u64, u8),
    Let(u64, u64, u64, u64, bool),
    Nat(String),
    Str(String),
    Proj(u64, u64, u64),
}

/// The most objects the pointer caches hold (then cleared: the structural tables keep every id).
const HELD_CAP: usize = 1 << 21;

/// The most distinct calls a thread records (a bounded measurement: past it, only the recorded
/// calls count).
const MAX_RECORDS: usize = 200_000;

#[derive(Default)]
struct Corpus {
    terms: Option<std::io::BufWriter<std::fs::File>>,
    /// `reducibility-<n>.jsonl`: per constant a `const` node names, what Meta's transparency reads.
    reducibility: Option<std::io::BufWriter<std::fs::File>>,
    /// The constants (their name ids and names) of the `const` nodes made since the last commit.
    pending_consts: Vec<(u64, lean_types::init::prelude::Name)>,
    /// The name ids that have their row (a constant is named by a node per universe instance).
    described: std::collections::HashSet<u64>,
    /// Structural tables: the same term always gets the same id, whatever its object.
    name_ids: HashMap<NKey, u64>,
    level_ids: HashMap<LKey, u64>,
    expr_ids: HashMap<EKey, u64>,
    /// Pointer caches in front of them, the objects held so that an address stays theirs.
    names: HashMap<usize, u64>,
    levels: HashMap<usize, u64>,
    exprs: HashMap<usize, u64>,
    held: Vec<Obj>,
    next_name: u64,
    next_level: u64,
    next_expr: u64,
    calls: HashMap<CallKey, usize>,
    records: Vec<Record>,
    last_flush: Option<Instant>,
    /// Set when an input or a declaration it reads holds a metavariable: the call is not recorded.
    has_mvar: bool,
    /// This call's free variables, numbered in the order they are met (a call's terms are
    /// recorded up to the renaming of its free variables, fresh at every telescope): by name id,
    /// and the variables themselves in that order.
    canon: HashMap<u64, u64>,
    canon_fvars: Vec<Obj>,
    /// This call's pointer cache for terms holding free variables (their ids depend on the
    /// numbering), emptied at every call; their objects live through the call.
    call_exprs: HashMap<usize, u64>,
    /// The thread's index (its files' suffix).
    thread: usize,
    /// The lines of the terms interned since the last commit, and how to forget them.
    pending: Vec<u8>,
    undo: Vec<Undo>,
}

/// A table entry made since the last commit (see [`Corpus::rollback`]).
enum Undo {
    Name(NKey),
    Level(LKey),
    Expr(EKey),
    NamePtr(usize),
    LevelPtr(usize),
    ExprPtr(usize),
}

/// The corpus of this thread (terms are objects, which stay on their thread): its files are
/// `terms-<n>.ndjson` and `calls-<n>.jsonl`, `n` the thread's index in first-use order.
fn new_corpus() -> Corpus {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let mut c = Corpus {
        next_name: 1,
        next_level: 1,
        thread: n,
        ..Corpus::default()
    };
    if let Some(d) = dir() {
        let _ = std::fs::create_dir_all(d);
        c.terms = std::fs::File::create(d.join(format!("terms-{n}.ndjson")))
            .ok()
            .map(std::io::BufWriter::new);
        c.reducibility = std::fs::File::create(d.join(format!("reducibility-{n}.jsonl")))
            .ok()
            .map(std::io::BufWriter::new);
    }
    c
}

thread_local! {
    static CORPUS: RefCell<Option<Corpus>> = const { RefCell::new(None) };
}

/// Runs `f` on this thread's corpus.
fn with_corpus<R>(f: impl FnOnce(&mut Corpus) -> R) -> R {
    CORPUS.with(|c| f(c.borrow_mut().get_or_insert_with(new_corpus)))
}

impl Corpus {
    fn line(&mut self, f: impl FnOnce(&mut Vec<u8>)) {
        f(&mut self.pending);
        self.pending.push(b'\n');
    }

    /// Writes the lines of the terms interned since the last commit (a new record needs them), and
    /// the reducibility rows of the constants their `const` nodes name, read from `env`.
    fn commit(&mut self, env: &slean_core::rt::views::Environment) {
        for (nid, name) in std::mem::take(&mut self.pending_consts) {
            if !self.described.insert(nid) {
                continue;
            }
            let row = self.reducibility_row(env, nid, &name);
            if let Some(r) = self.reducibility.as_mut() {
                let _ = r.write_all(row.as_bytes());
            }
        }
        if let Some(t) = self.terms.as_mut() {
            let _ = t.write_all(&self.pending);
        }
        self.pending.clear();
        self.undo.clear();
    }

    /// A constant's row: its name id, `getReducibilityStatus`, `isInstance`, and
    /// `getProjectionFnInfo?` (the constructor's name id, `nparams`, `i`, `fromClass`). The
    /// constructor's name is interned (into the pending lines).
    fn reducibility_row(
        &mut self,
        env: &slean_core::rt::views::Environment,
        nid: u64,
        name: &lean_types::init::prelude::Name,
    ) -> String {
        use lean_types::lean::proj_fns::ProjectionFunctionInfoApi as _;
        use lean_types::lean::reducibility_attrs::ReducibilityStatus as R;
        let status = match slean_env::reducibility_attrs::get_reducibility_status_core(env, name) {
            R::Reducible => "reducible",
            R::Semireducible => "semireducible",
            R::Irreducible => "irreducible",
            R::ImplicitReducible => "implicitReducible",
            R::InstanceReducible => "instanceReducible",
        };
        let instance = crate::instances::is_instance_core(env, name);
        let proj = slean_core::proj_fns::get_projection_fn_info_q(env.clone(), name.clone());
        let projection = match proj.get() {
            None => "null".to_string(),
            Some(info) => {
                let ctor = self.name(info.ctor_name());
                format!(
                    "{{\"ctor\":{ctor},\"nparams\":{},\"i\":{},\"fromClass\":{}}}",
                    info.num_params(),
                    info.i(),
                    info.from_class()
                )
            }
        };
        format!(
            "{{\"name\":{nid},\"reducibility\":\"{status}\",\"instance\":{instance},\"projection\":{projection}}}\n"
        )
    }

    /// Forgets the terms interned since the last commit (a repeat, or a call not recorded): the
    /// file only holds what the records reach.
    fn rollback(&mut self) {
        for u in std::mem::take(&mut self.undo) {
            match u {
                Undo::Name(k) => {
                    self.name_ids.remove(&k);
                }
                Undo::Level(k) => {
                    self.level_ids.remove(&k);
                }
                Undo::Expr(k) => {
                    self.expr_ids.remove(&k);
                }
                Undo::NamePtr(a) => {
                    self.names.remove(&a);
                }
                Undo::LevelPtr(a) => {
                    self.levels.remove(&a);
                }
                Undo::ExprPtr(a) => {
                    self.exprs.remove(&a);
                }
            }
        }
        self.pending.clear();
        self.pending_consts.clear();
    }

    /// Holds `o` for the pointer caches, clearing them all when they are full.
    fn hold(&mut self, o: &Obj) {
        if self.held.len() >= HELD_CAP {
            self.held.clear();
            self.names.clear();
            self.levels.clear();
            self.exprs.clear();
        }
        self.held.push(o.clone());
    }

    fn name(&mut self, n: &lean_types::init::prelude::Name) -> u64 {
        if matches!(n.view(), NameView::Anonymous) {
            return 0;
        }
        let a = n.as_obj().addr();
        if let Some(&id) = self.names.get(&a) {
            return id;
        }
        let key = match n.view() {
            NameView::Str { pre, str } => NKey::Str(self.name(pre), str.as_str().to_string()),
            NameView::Num { pre, i } => NKey::Num(self.name(pre), i.to_u64().unwrap_or(0)),
            _ => return 0,
        };
        let id = match self.name_ids.get(&key) {
            Some(&id) => id,
            None => {
                let id = self.next_name;
                self.next_name += 1;
                match &key {
                    NKey::Str(p, s) => self.line(|o| w::name_str(o, id, *p, s)),
                    NKey::Num(p, i) => self.line(|o| w::name_num(o, id, *p, w::Num::Small(*i))),
                }
                self.undo.push(Undo::Name(key.clone()));
                self.name_ids.insert(key, id);
                id
            }
        };
        self.hold(n.as_obj());
        self.undo.push(Undo::NamePtr(a));
        self.names.insert(a, id);
        id
    }

    fn level(&mut self, l: &Level) -> u64 {
        if matches!(l.view(), LevelView::Zero) {
            return 0;
        }
        let a = l.as_obj().addr();
        if let Some(&id) = self.levels.get(&a) {
            return id;
        }
        let key = match l.view() {
            LevelView::Succ { a0 } => LKey::Succ(self.level(a0)),
            LevelView::Max { a0, a1 } => LKey::Max(self.level(a0), self.level(a1)),
            LevelView::Imax { a0, a1 } => LKey::IMax(self.level(a0), self.level(a1)),
            LevelView::Param { a0 } => LKey::Param(self.name(a0)),
            _ => {
                self.has_mvar = true;
                return 0;
            }
        };
        let id = match self.level_ids.get(&key) {
            Some(&id) => id,
            None => {
                let id = self.next_level;
                self.next_level += 1;
                match &key {
                    LKey::Succ(x) => self.line(|o| w::level_succ(o, id, *x)),
                    LKey::Max(x, y) => self.line(|o| w::level_max(o, id, false, *x, *y)),
                    LKey::IMax(x, y) => self.line(|o| w::level_max(o, id, true, *x, *y)),
                    LKey::Param(n) => self.line(|o| w::level_param(o, id, *n)),
                }
                self.undo.push(Undo::Level(key.clone()));
                self.level_ids.insert(key, id);
                id
            }
        };
        self.hold(l.as_obj());
        self.undo.push(Undo::LevelPtr(a));
        self.levels.insert(a, id);
        id
    }

    fn expr(&mut self, e: &Expr) -> u64 {
        let a = e.as_obj().addr();
        let local = e.has_fvar();
        let cached = if local {
            self.call_exprs.get(&a)
        } else {
            self.exprs.get(&a)
        };
        if let Some(&id) = cached {
            return id;
        }
        let mut const_name = None;
        let key = match e.view() {
            ExprView::Bvar { de_bruijn_index } => EKey::BVar(de_bruijn_index.to_u64().unwrap_or(0)),
            ExprView::Fvar { fvar_id } => {
                let n = self.name(fvar_id.name());
                let k = match self.canon.get(&n) {
                    Some(&k) => k,
                    None => {
                        let k = self.canon.len() as u64;
                        self.canon.insert(n, k);
                        self.canon_fvars.push(fvar_id.as_obj().clone());
                        k
                    }
                };
                EKey::FVar(k)
            }
            ExprView::Mvar { .. } => {
                self.has_mvar = true;
                return u64::MAX;
            }
            ExprView::Sort { u } => EKey::Sort(self.level(u)),
            ExprView::Const { decl_name, us } => {
                let n = self.name(decl_name);
                const_name = Some((n, decl_name.clone()));
                EKey::Const(n, us.iter().map(|u| self.level(u)).collect())
            }
            ExprView::App { r#fn, arg } => EKey::App(self.expr(r#fn), self.expr(arg)),
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => EKey::Lam(
                self.name(binder_name),
                self.expr(binder_type),
                self.expr(body),
                binder_info as u8,
            ),
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => EKey::Pi(
                self.name(binder_name),
                self.expr(binder_type),
                self.expr(body),
                binder_info as u8,
            ),
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => EKey::Let(
                self.name(decl_name),
                self.expr(r#type),
                self.expr(value),
                self.expr(body),
                nondep,
            ),
            ExprView::Lit { a0 } => match a0.view() {
                LiteralView::NatVal { val } => EKey::Nat(val.to_string()),
                LiteralView::StrVal { val } => EKey::Str(val.as_str().to_string()),
                _ => return u64::MAX,
            },
            ExprView::Mdata { expr, .. } => {
                let id = self.expr(expr);
                self.cache_expr(e, a, local, id);
                return id;
            }
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => EKey::Proj(
                self.name(type_name),
                idx.to_u64().unwrap_or(0),
                self.expr(r#struct),
            ),
            _ => return u64::MAX,
        };
        let id = match self.expr_ids.get(&key) {
            Some(&id) => id,
            None => {
                let id = self.next_expr;
                self.next_expr += 1;
                self.emit_expr(id, &key);
                self.undo.push(Undo::Expr(key.clone()));
                self.expr_ids.insert(key, id);
                if let Some(c) = const_name.take() {
                    self.pending_consts.push(c);
                }
                id
            }
        };
        self.cache_expr(e, a, local, id);
        id
    }

    /// Caches `e`'s id `id` by its address `a`: for this call only when it holds free variables
    /// (`local`), else for good (the object held).
    fn cache_expr(&mut self, e: &Expr, a: usize, local: bool, id: u64) {
        if local {
            self.call_exprs.insert(a, id);
        } else {
            self.hold(e.as_obj());
            self.undo.push(Undo::ExprPtr(a));
            self.exprs.insert(a, id);
        }
    }

    fn emit_expr(&mut self, id: u64, key: &EKey) {
        match key {
            EKey::BVar(i) => self.line(|o| w::expr_bvar(o, id, w::Num::Small(*i))),
            EKey::FVar(n) => self.line(|o| {
                o.extend_from_slice(b"{\"fvar\":");
                w::u64(o, *n);
                o.extend_from_slice(b",\"ie\":");
                w::u64(o, id);
                o.push(b'}');
            }),
            EKey::Sort(l) => self.line(|o| w::expr_sort(o, id, *l)),
            EKey::Const(n, us) => self.line(|o| w::expr_const(o, id, *n, us)),
            EKey::App(f, x) => self.line(|o| w::expr_app(o, id, *f, *x)),
            EKey::Lam(n, t, b, bi) => {
                let bi = ndjson_bi(*bi);
                self.line(|o| w::expr_lam(o, id, *n, *t, *b, bi))
            }
            EKey::Pi(n, t, b, bi) => {
                let bi = ndjson_bi(*bi);
                self.line(|o| w::expr_pi(o, id, *n, *t, *b, bi))
            }
            EKey::Let(n, t, v, b, nondep) => {
                self.line(|o| w::expr_let(o, id, *n, *t, *v, *b, *nondep))
            }
            EKey::Nat(s) => self.line(|o| w::expr_nat(o, id, w::Num::Digits(s))),
            EKey::Str(s) => self.line(|o| w::expr_str(o, id, s)),
            EKey::Proj(n, i, s) => self.line(|o| w::expr_proj(o, id, *n, w::Num::Small(*i), *s)),
        }
    }

    /// The declarations of this call's free variables (`canon_fvars`, in their numbering's order),
    /// transitively through their types and values (interning them numbers the variables they
    /// hold in turn).
    fn decls(&mut self, m: &MetaM<'_>) -> Vec<Decl> {
        let mut out: Vec<Decl> = Vec::new();
        let mut i = 0;
        while i < self.canon_fvars.len() {
            let fv = self.canon_fvars[i].clone();
            let k = i as u64;
            i += 1;
            let found = slean_data::vocab::local_context::find_q(
                m.lctx().clone(),
                lean_types::lean::expr::FVarId::from_obj(fv),
            );
            let Some(d) = found.get().cloned() else {
                continue;
            };
            let (user_name, ty, value, bi) = match d.view() {
                LocalDeclView::Cdecl {
                    user_name,
                    r#type,
                    bi,
                    ..
                } => (user_name.clone(), r#type.clone(), None, bi),
                LocalDeclView::Ldecl {
                    user_name,
                    r#type,
                    value,
                    ..
                } => (
                    user_name.clone(),
                    r#type.clone(),
                    Some(value.clone()),
                    lean_types::lean::expr::BinderInfo::Default,
                ),
                _ => continue,
            };
            let has_mvar = |x: &Expr| x.has_expr_mvar() || x.has_level_mvar();
            if has_mvar(&ty) || value.as_ref().is_some_and(has_mvar) {
                // Checked before interning: such a call is not recorded.
                self.has_mvar = true;
                return out;
            }
            let user_name = self.name(&user_name);
            let ty = self.expr(&ty);
            let value = value.map(|v| self.expr(&v));
            out.push(Decl {
                fvar: k,
                user_name,
                ty,
                value,
                binder_info: binder_info_name(bi),
            });
        }
        out
    }
}

fn binder_info_name(bi: lean_types::lean::expr::BinderInfo) -> &'static str {
    use lean_types::lean::expr::BinderInfo as B;
    match bi {
        B::Default => "default",
        B::Implicit => "implicit",
        B::StrictImplicit => "strictImplicit",
        B::InstImplicit => "instImplicit",
    }
}

const CLASSES: [&str; 4] = ["whnf", "whnfCore", "inferType", "isDefEq"];

/// A call being recorded: its record's index, and whether it is the record's first run.
pub struct Handle {
    index: usize,
    start: Instant,
    /// The call's free-variable numbering, to record its result with (its first run only).
    canon: Option<(HashMap<u64, u64>, Vec<Obj>)>,
    /// The environment, which the reducibility rows of the result's constants read.
    env: slean_core::rt::views::Environment,
}

/// Starts recording a call of class `kind` (0 whnf, 1 whnfCore, 3 isDefEq) on `e` (and `s`), unless
/// an input holds a metavariable.
pub fn begin(m: &MetaM<'_>, kind: usize, e: &Expr, s: Option<&Expr>) -> Option<Handle> {
    if !matches!(kind, 0 | 1 | 3) {
        return None;
    }
    let has_mvar = |x: &Expr| x.has_expr_mvar() || x.has_level_mvar();
    if has_mvar(e) || s.is_some_and(has_mvar) {
        return None;
    }
    let env = m.env();
    let cfg = m.context().keyed_config();
    let c = cfg.config();
    let config_key = cfg.key();
    with_corpus(|corpus| {
        corpus.has_mvar = false;
        corpus.canon.clear();
        corpus.canon_fvars.clear();
        corpus.call_exprs.clear();
        let mut inputs = vec![corpus.expr(e)];
        if let Some(s) = s {
            inputs.push(corpus.expr(s));
        }
        let decls = corpus.decls(m);
        if corpus.has_mvar {
            corpus.rollback();
            return None;
        }
        let key = CallKey {
            class: kind,
            config: config_key,
            inputs,
            decls,
        };
        let index = match corpus.calls.get(&key) {
            Some(&i) => {
                corpus.rollback();
                i
            }
            // A bounded corpus: past `MAX_RECORDS` distinct calls, only the recorded ones count.
            None if corpus.records.len() >= MAX_RECORDS => {
                corpus.rollback();
                return None;
            }
            None => {
                corpus.commit(&env);
                let i = corpus.records.len();
                let config = format!(
                    "{{\"transparency\":{},\"zeta\":{},\"zetaDelta\":{},\"proj\":{},\"iota\":{},\"beta\":{},\"etaStruct\":{},\"key\":{}}}",
                    c.transparency() as u8,
                    c.zeta(),
                    c.zeta_delta(),
                    c.proj() as u8,
                    c.iota(),
                    c.beta(),
                    c.eta_struct() as u8,
                    config_key
                );
                corpus.records.push(Record {
                    key: key.clone(),
                    config,
                    result: None,
                    count: 0,
                    ns: 0,
                });
                corpus.calls.insert(key, i);
                i
            }
        };
        // The result is numbered as the inputs were (its first run only: nested calls ran since).
        let first = corpus.records[index].count == 0 && corpus.records[index].result.is_none();
        let canon = first.then(|| (corpus.canon.clone(), corpus.canon_fvars.clone()));
        Some(Handle {
            index,
            start: Instant::now(),
            canon,
            env: env.clone(),
        })
    })
}

/// Finishes recording a call: `result` its result (a term, a `Bool`, or none for an exception).
pub fn end(h: Handle, result: Result<CorpusResult<'_>, ()>) {
    let ns = h.start.elapsed();
    with_corpus(|corpus| {
        if let Some((canon, canon_fvars)) = h.canon {
            let r = match result {
                Ok(CorpusResult::Expr(x)) => {
                    corpus.canon = canon;
                    corpus.canon_fvars = canon_fvars;
                    corpus.call_exprs.clear();
                    corpus.has_mvar = false;
                    let id = corpus.expr(x);
                    if corpus.has_mvar {
                        corpus.rollback();
                        None
                    } else {
                        corpus.commit(&h.env);
                        Some(id.to_string())
                    }
                }
                Ok(CorpusResult::Bool(b)) => Some(b.to_string()),
                Err(()) => None,
            };
            corpus.records[h.index].result = r;
        }
        let rec = &mut corpus.records[h.index];
        rec.count += 1;
        rec.ns += ns.as_nanos();
        flush(corpus, false);
    })
}

/// A call's result, as the corpus records it.
pub enum CorpusResult<'a> {
    Expr(&'a Expr),
    Bool(bool),
}

/// Rewrites `calls.jsonl` (every 10 s, or now when `force`).
fn flush(c: &mut Corpus, force: bool) {
    let now = Instant::now();
    if !force
        && c.last_flush
            .is_some_and(|t| now.duration_since(t) < Duration::from_secs(10))
    {
        return;
    }
    c.last_flush = Some(now);
    let Some(d) = dir() else { return };
    if let Some(r) = c.reducibility.as_mut() {
        let _ = r.flush();
    }
    if let Some(t) = c.terms.as_mut() {
        let _ = t.flush();
    }
    let mut out = String::new();
    out.push_str(&format!(
        "{{\"header\":{{\"toolchain\":\"slean {}\",\"lean\":\"{}\",\"args\":{:?},\"terms\":\"terms-{}.ndjson\"}}}}\n",
        env!("CARGO_PKG_VERSION"),
        "4.36.0",
        std::env::args().collect::<Vec<_>>(),
        c.thread
    ));
    for r in &c.records {
        let Some(result) = &r.result else { continue };
        let decls: Vec<String> = r
            .key
            .decls
            .iter()
            .map(|d| {
                format!(
                    "{{\"fvar\":{},\"userName\":{},\"type\":{},\"value\":{},\"binderInfo\":\"{}\"}}",
                    d.fvar,
                    d.user_name,
                    d.ty,
                    d.value.map_or_else(|| "null".to_string(), |v| v.to_string()),
                    d.binder_info
                )
            })
            .collect();
        out.push_str(&format!(
            "{{\"class\":\"{}\",\"config\":{},\"decls\":[{}],\"inputs\":{:?},\"result\":{},\"count\":{},\"ns\":{}}}\n",
            CLASSES[r.key.class],
            r.config,
            decls.join(","),
            r.key.inputs,
            result,
            r.count,
            r.ns
        ));
    }
    let tmp = d.join(format!("calls-{}.jsonl.tmp", c.thread));
    if std::fs::write(&tmp, out).is_ok() {
        let _ = std::fs::rename(&tmp, d.join(format!("calls-{}.jsonl", c.thread)));
    }
}

/// lean4export's binder info of a `Lean.BinderInfo`'s constructor index.
fn ndjson_bi(bi: u8) -> slean_ndjson::BinderInfo {
    match bi {
        1 => slean_ndjson::BinderInfo::Implicit,
        2 => slean_ndjson::BinderInfo::StrictImplicit,
        3 => slean_ndjson::BinderInfo::InstImplicit,
        _ => slean_ndjson::BinderInfo::Default,
    }
}
