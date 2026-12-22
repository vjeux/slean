//! `slean-corpus DIR --env EXPORT [--show N]` (spec 027 FR24): replays a Step 3 call corpus
//! through the reference checker's reductions with a context (`ReduceCtx`, spec 027 FR22), over
//! an export's environment, and reports how often the kernel's answer is Meta's.
//!
//! The corpus is perf-elab-kernel's recording of Meta's distinct `whnf`, `whnfCore` and
//! `isDefEq` calls while elaborating a file (format (a)): per thread `<n>`, `terms-<n>.ndjson`
//! (lean4export's `in`, `il` and `ie` lines, each before its first use, plus `{"fvar":k,"ie":id}`,
//! the call's `k`th free variable) and `calls-<n>.jsonl` (a header, then one record per distinct
//! call: `class`, Meta's `config`, the free variables' `decls`, `inputs`, Meta's `result`, how
//! many times it ran, `count`). Each record is replayed once, with fresh caches, and counted with
//! its weight: the same answer as Meta's, another (Meta's `whnf` unfolds matchers and smart
//! unfolding bodies, the kernel's definitions as they are), a decline, or an error (a constant
//! the environment lacks, say). The export holds no reducibility attributes, so `reducible` and
//! `instances` transparency unfold `abbrev` definitions only.

use crate::Checker;
use crate::ctx::{FOREIGN_FVAR, ReduceCtx};
use rustc_hash::FxHashMap;
use serde_json::Value;
use slean_kernel::error::LocalDecl;
use slean_kernel::{Env, Failure};
use slean_term::decl::{ConstantInfo, ReducibilityHints};
use slean_term::*;
use std::time::{Duration, Instant};

/// Meta's reducibility status of a constant (`getReducibilityStatus`, `reducibility-<n>.jsonl`):
/// v4.36's `canUnfoldDefault` reads it, not the instance attribute.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Reducibility {
    /// `@[reducible]`.
    pub reducible: bool,
    /// `@[irreducible]`.
    pub irreducible: bool,
    /// `instanceReducible` (what an instance gets).
    pub instance_reducible: bool,
    /// `implicitReducible`.
    pub implicit_reducible: bool,
}

/// A projection function (`getProjectionFnInfo?`): its structure's constructor, the number of
/// parameters and the field it reads.
#[derive(Clone, Copy, Debug)]
pub struct Projection {
    /// The structure's constructor.
    pub ctor: NameId,
    /// Its number of parameters.
    pub nparams: usize,
    /// The field the function reads.
    pub field: usize,
}

/// What a replayed call's context answers: Meta's transparency and `zeta` flags, the call's
/// free variables, and the constants' reducibility (when the corpus has it).
#[derive(Default)]
pub struct CorpusCtx {
    /// `TransparencyMode` by constructor index: 0 all, 1 default, 2 reducible, 3 instances.
    pub transparency: u8,
    /// Meta's `zeta` (a `let`'s value substituted).
    pub zeta: bool,
    /// Meta's `zetaDelta` (a `let` variable's value read).
    pub zeta_delta: bool,
    /// The call's free variables, by their index in its numbering.
    pub decls: FxHashMap<u32, LocalDecl>,
    /// Meta's reducibility of the constants the terms name (empty: emulated from hints).
    pub reducibility: std::rc::Rc<FxHashMap<NameId, Reducibility>>,
    /// The projection functions among the constants the terms name.
    pub projections: std::rc::Rc<FxHashMap<NameId, Projection>>,
    /// Whether the call may unfold definitions (Meta's `whnf` and `isDefEq`; not `whnfCore`,
    /// which leaves a projection function's application as it is).
    pub delta: bool,
}

impl ReduceCtx for CorpusCtx {
    const FOREIGN_FVARS: bool = true;

    fn foreign_local_decl(&mut self, _st: &mut Local<'_>, fv: FVarId) -> Option<LocalDecl> {
        self.decls.get(&(fv.0 & !FOREIGN_FVAR)).copied()
    }

    /// Meta's `canUnfoldDefault`: everything at `all`, all but irreducible constants at `default`,
    /// reducible ones (and instances at `instances`) otherwise. A projection function unfolds only
    /// onto a constructor ([`ReduceCtx::reduce_app`]). Without the corpus's reducibility, `abbrev`
    /// definitions stand for the reducible ones.
    fn unfold_ok(&self, _st: &Local<'_>, c: &ConstantInfo) -> bool {
        if self.reducibility.is_empty() {
            return match self.transparency {
                0 | 1 => true,
                _ => matches!(c, ConstantInfo::Defn(d) if d.hints == ReducibilityHints::Abbrev),
            };
        }
        if self.projections.contains_key(&c.name()) {
            return false;
        }
        let r = self
            .reducibility
            .get(&c.name())
            .copied()
            .unwrap_or_default();
        // TransparencyMode: 0 all, 1 default, 2 reducible, 3 instances, 4 none, 5 implicit
        // (`canUnfoldDefault`, Lean/Meta/GetUnfoldableConst.lean).
        match self.transparency {
            0 => true,
            1 => !r.irreducible,
            4 => false,
            m => {
                r.reducible
                    || (r.instance_reducible && (m == 3 || m == 5))
                    || (r.implicit_reducible && m == 5)
            }
        }
    }

    /// Meta's projection-function unfolding: `f params s args` goes to the field of `s` when `s`
    /// reduces to the structure's constructor, and stays otherwise.
    fn reduce_app(chk: &mut Checker<'_, Self>, e: ExprId) -> slean_kernel::R<Option<ExprId>> {
        let mut args = Vec::new();
        let f = chk.st.app_spine(e, &mut args);
        let ExprView::Const(c, _) = chk.st.expr_view(f) else {
            return Ok(None);
        };
        if !chk.ctx.delta {
            return Ok(None);
        }
        let Some(p) = chk.ctx.projections.get(&c).copied() else {
            return Ok(None);
        };
        if args.len() <= p.nparams {
            return Ok(None);
        }
        let s = chk.whnf(args[p.nparams])?;
        let mut sargs = Vec::new();
        let k = chk.st.app_spine(s, &mut sargs);
        let ExprView::Const(kc, _) = chk.st.expr_view(k) else {
            return Ok(None);
        };
        if kc != p.ctor || sargs.len() <= p.nparams + p.field {
            return Ok(None);
        }
        let x = sargs[p.nparams + p.field];
        Ok(Some(chk.st.mk_apps(x, &args[p.nparams + 1..])))
    }

    fn zeta(&self) -> bool {
        self.zeta
    }

    fn zeta_delta(&self) -> bool {
        self.zeta_delta
    }
}

/// A corpus file's terms interned into a store: its name, level and expression ids.
#[derive(Default)]
struct Ids {
    names: FxHashMap<u64, NameId>,
    levels: FxHashMap<u64, LevelId>,
    exprs: FxHashMap<u64, ExprId>,
}

fn field<'v>(v: &'v Value, k: &str) -> Result<&'v Value, String> {
    v.get(k).ok_or_else(|| format!("missing field {k} in {v}"))
}

fn num(v: &Value, k: &str) -> Result<u64, String> {
    field(v, k)?
        .as_u64()
        .ok_or_else(|| format!("field {k} is not a number in {v}"))
}

impl Ids {
    fn name(&self, id: u64) -> Result<NameId, String> {
        if id == 0 {
            return Ok(NameId::ANONYMOUS);
        }
        self.names
            .get(&id)
            .copied()
            .ok_or_else(|| format!("name {id} used before its line"))
    }

    fn level(&self, id: u64) -> Result<LevelId, String> {
        if id == 0 {
            return Ok(LevelId::ZERO);
        }
        self.levels
            .get(&id)
            .copied()
            .ok_or_else(|| format!("level {id} used before its line"))
    }

    fn expr(&self, id: u64) -> Result<ExprId, String> {
        self.exprs
            .get(&id)
            .copied()
            .ok_or_else(|| format!("expression {id} used before its line"))
    }

    /// Interns one line of a terms file into `st`.
    fn line(&mut self, st: &mut impl TermsMut, v: &Value) -> Result<(), String> {
        let bi = |v: &Value| match v.get("binderInfo").and_then(Value::as_str) {
            Some("implicit") => BinderInfo::Implicit,
            Some("strictImplicit") => BinderInfo::StrictImplicit,
            Some("instImplicit") => BinderInfo::InstImplicit,
            _ => BinderInfo::Default,
        };
        if let Some(id) = v.get("in").and_then(Value::as_u64) {
            let n = if let Some(s) = v.get("str") {
                let pre = self.name(num(s, "pre")?)?;
                let s = field(s, "str")?.as_str().ok_or("a name string")?;
                st.mk_name_str(pre, s)
            } else {
                let s = field(v, "num")?;
                let pre = self.name(num(s, "pre")?)?;
                st.mk_name_num(pre, num(s, "i")?)
            };
            self.names.insert(id, n);
            return Ok(());
        }
        if let Some(id) = v.get("il").and_then(Value::as_u64) {
            let l = if let Some(x) = v.get("succ").and_then(Value::as_u64) {
                let x = self.level(x)?;
                st.mk_succ(x)
            } else if let Some(n) = v.get("param").and_then(Value::as_u64) {
                let n = self.name(n)?;
                st.mk_param(n)
            } else {
                let (ab, max) = match v.get("max") {
                    Some(ab) => (ab, true),
                    None => (field(v, "imax")?, false),
                };
                let a = self.level(ab[0].as_u64().ok_or("a level")?)?;
                let b = self.level(ab[1].as_u64().ok_or("a level")?)?;
                if max {
                    st.mk_max(a, b)
                } else {
                    st.mk_imax(a, b)
                }
            };
            self.levels.insert(id, l);
            return Ok(());
        }
        let id = num(v, "ie")?;
        let e = if let Some(k) = v.get("fvar").and_then(Value::as_u64) {
            st.mk_fvar(FVarId(FOREIGN_FVAR | k as u32))
        } else if let Some(i) = v.get("bvar").and_then(Value::as_u64) {
            st.mk_bvar(i as u32)
        } else if let Some(l) = v.get("sort").and_then(Value::as_u64) {
            let l = self.level(l)?;
            st.mk_sort(l)
        } else if let Some(c) = v.get("const") {
            let n = self.name(num(c, "name")?)?;
            let us = field(c, "us")?
                .as_array()
                .ok_or("universe levels")?
                .iter()
                .map(|u| self.level(u.as_u64().unwrap_or(u64::MAX)))
                .collect::<Result<Vec<_>, _>>()?;
            let ls = st.intern_levels(&us);
            st.mk_const(n, ls)
        } else if let Some(a) = v.get("app") {
            let (f, x) = (self.expr(num(a, "fn")?)?, self.expr(num(a, "arg")?)?);
            st.mk_app(f, x)
        } else if let Some(b) = v.get("lam").or_else(|| v.get("forallE")) {
            let n = self.name(num(b, "name")?)?;
            let (t, body) = (self.expr(num(b, "type")?)?, self.expr(num(b, "body")?)?);
            if v.get("lam").is_some() {
                st.mk_lam(n, t, body, bi(b))
            } else {
                st.mk_pi(n, t, body, bi(b))
            }
        } else if let Some(b) = v.get("letE") {
            let n = self.name(num(b, "name")?)?;
            let t = self.expr(num(b, "type")?)?;
            let x = self.expr(num(b, "value")?)?;
            let body = self.expr(num(b, "body")?)?;
            let nondep = b.get("nondep").and_then(Value::as_bool).unwrap_or(false);
            st.mk_let(n, t, x, body, nondep)
        } else if let Some(s) = v.get("natVal").and_then(Value::as_str) {
            let n: num_bigint::BigUint = s.parse().map_err(|_| format!("a numeral: {s}"))?;
            st.mk_nat_lit(&n)
        } else if let Some(s) = v.get("strVal").and_then(Value::as_str) {
            st.mk_str_lit(s)
        } else if let Some(p) = v.get("proj") {
            let n = self.name(num(p, "typeName")?)?;
            let x = self.expr(num(p, "struct")?)?;
            st.mk_proj(n, num(p, "idx")? as u32, x)
        } else {
            return Err(format!("unknown term line {v}"));
        };
        self.exprs.insert(id, e);
        Ok(())
    }
}

/// A short rendering of term `e` (at most about `budget` characters), for the report.
pub fn render(st: &impl Terms, e: ExprId, budget: usize) -> String {
    fn go(st: &impl Terms, e: ExprId, out: &mut String, budget: usize) {
        if out.len() > budget {
            out.push_str("…");
            return;
        }
        match st.expr_view(e) {
            ExprView::BVar(i) => out.push_str(&format!("#{i}")),
            ExprView::FVar(f) => out.push_str(&format!("x{}", f.0 & !FOREIGN_FVAR)),
            ExprView::Sort(_) => out.push_str("Sort _"),
            ExprView::Const(c, ls) => {
                out.push_str(&st.name_to_string(c));
                if !st.levels(ls).is_empty() {
                    out.push_str(".{…}");
                }
            }
            ExprView::App(..) => {
                let mut args = Vec::new();
                let f = st.app_spine(e, &mut args);
                out.push('(');
                go(st, f, out, budget);
                for a in args {
                    out.push(' ');
                    go(st, a, out, budget);
                }
                out.push(')');
            }
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                out.push_str(if matches!(st.expr_view(e), ExprView::Lam(..)) {
                    "(fun _ : "
                } else {
                    "(∀ _ : "
                });
                go(st, t, out, budget);
                out.push_str(", ");
                go(st, b, out, budget);
                out.push(')');
            }
            ExprView::Let(_, _, v, b, _) => {
                out.push_str("(let _ := ");
                go(st, v, out, budget);
                out.push_str("; ");
                go(st, b, out, budget);
                out.push(')');
            }
            ExprView::NatSmall(n) => out.push_str(&n.to_string()),
            ExprView::NatBig(n) => out.push_str(&st.nat(n).to_string()),
            ExprView::Str(s) => out.push_str(&format!("{:?}", st.str(s))),
            ExprView::Proj(_, i, x) => {
                go(st, x, out, budget);
                out.push_str(&format!(".{}", i + 1));
            }
            ExprView::MData(_, x) => go(st, x, out, budget),
            _ => out.push('?'),
        }
    }
    let mut out = String::new();
    go(st, e, &mut out, budget);
    out
}

/// A call class's tally.
#[derive(Default, Clone)]
pub struct Tally {
    /// The distinct calls replayed.
    pub distinct: u64,
    /// The calls they stand for (each distinct call by its count).
    pub calls: u64,
    /// Calls answered as recorded.
    pub same: u64,
    /// Calls answered otherwise.
    pub other: u64,
    /// Calls the reducer declined.
    pub declined: u64,
    /// Calls that failed.
    pub failed: u64,
    /// One replay of each distinct call.
    pub time: Duration,
    /// The same, weighted by the calls' counts.
    pub weighted: Duration,
}

/// How a replayed call ended.
enum Outcome {
    Same,
    /// The kernel's answer, described.
    Other(String),
    Declined,
    Failed(String),
}

/// The tallies of one corpus directory, by class (`whnf`, `whnfCore`, `isDefEq`), and the first
/// `show` calls whose answers differ from Meta's, described.
pub fn replay(
    store: &Frozen,
    env: &Env,
    dir: &std::path::Path,
    show: usize,
) -> Result<(Vec<(String, Tally)>, Vec<String>), String> {
    let mut tallies: Vec<(String, Tally)> = ["whnf", "whnfCore", "isDefEq"]
        .iter()
        .map(|c| (c.to_string(), Tally::default()))
        .collect();
    let mut shown = Vec::new();
    let mut failures: FxHashMap<String, (u64, String)> = FxHashMap::default();
    let mut n = 0;
    loop {
        let terms = dir.join(format!("terms-{n}.ndjson"));
        let calls = dir.join(format!("calls-{n}.jsonl"));
        if !terms.exists() || !calls.exists() {
            break;
        }
        n += 1;
        let mut chk = Checker::with_ctx(store, env, CorpusCtx::default());
        chk.set_stack_room(crate::corpus::STACK);
        let mut ids = Ids::default();
        let text =
            std::fs::read_to_string(&terms).map_err(|e| format!("{}: {e}", terms.display()))?;
        for (k, line) in text.lines().enumerate() {
            let v: Value = serde_json::from_str(line)
                .map_err(|e| format!("{}:{}: {e}", terms.display(), k + 1))?;
            ids.line(&mut chk.st, &v)
                .map_err(|e| format!("{}:{}: {e}", terms.display(), k + 1))?;
        }
        // Meta's reducibility of the constants, when the recorder wrote it.
        let (reducibility, projections) =
            read_reducibility(&ids, &dir.join(format!("reducibility-{}.jsonl", n - 1)))?;
        let (reducibility, projections) = (
            std::rc::Rc::new(reducibility),
            std::rc::Rc::new(projections),
        );
        let text =
            std::fs::read_to_string(&calls).map_err(|e| format!("{}: {e}", calls.display()))?;
        for (k, line) in text.lines().enumerate() {
            let v: Value = serde_json::from_str(line)
                .map_err(|e| format!("{}:{}: {e}", calls.display(), k + 1))?;
            if v.get("header").is_some() {
                continue;
            }
            let class = field(&v, "class")?.as_str().unwrap_or("").to_string();
            let Some(t) = tallies
                .iter_mut()
                .find(|(c, _)| *c == class)
                .map(|(_, t)| t)
            else {
                continue;
            };
            let count = v.get("count").and_then(Value::as_u64).unwrap_or(1);
            let config = field(&v, "config")?;
            let mut ctx = CorpusCtx {
                transparency: config
                    .get("transparency")
                    .and_then(Value::as_u64)
                    .unwrap_or(1) as u8,
                zeta: config.get("zeta").and_then(Value::as_bool).unwrap_or(true),
                zeta_delta: config
                    .get("zetaDelta")
                    .and_then(Value::as_bool)
                    .unwrap_or(true),
                decls: FxHashMap::default(),
                reducibility: reducibility.clone(),
                projections: projections.clone(),
                delta: class != "whnfCore",
            };
            for d in field(&v, "decls")?.as_array().ok_or("decls")? {
                let value = match d.get("value") {
                    Some(Value::Number(x)) => Some(ids.expr(x.as_u64().unwrap_or(u64::MAX))?),
                    _ => None,
                };
                ctx.decls.insert(
                    num(d, "fvar")? as u32,
                    LocalDecl {
                        name: ids.name(num(d, "userName")?)?,
                        ty: ids.expr(num(d, "type")?)?,
                        value,
                        bi: match d.get("binderInfo").and_then(Value::as_str) {
                            Some("implicit") => BinderInfo::Implicit,
                            Some("strictImplicit") => BinderInfo::StrictImplicit,
                            Some("instImplicit") => BinderInfo::InstImplicit,
                            _ => BinderInfo::Default,
                        },
                    },
                );
            }
            let inputs = field(&v, "inputs")?
                .as_array()
                .ok_or("inputs")?
                .iter()
                .map(|x| ids.expr(x.as_u64().unwrap_or(u64::MAX)))
                .collect::<Result<Vec<_>, _>>()?;
            chk.ctx = ctx;
            chk.clear_caches();
            let t0 = Instant::now();
            let outcome = match class.as_str() {
                "isDefEq" => {
                    let want = field(&v, "result")?.as_bool();
                    match chk.is_def_eq(inputs[0], inputs[1]) {
                        Ok(b) if Some(b) == want => Outcome::Same,
                        Ok(b) => Outcome::Other(format!(
                            "{} =?= {}: Meta {want:?}, the kernel {b}",
                            render(&chk.st, inputs[0], 160),
                            render(&chk.st, inputs[1], 160)
                        )),
                        Err(e) if e.failure() == Failure::Decline => Outcome::Declined,
                        Err(e) => Outcome::Failed(e.msg().to_string()),
                    }
                }
                _ => {
                    let want = ids.expr(num(&v, "result")?)?;
                    let r = if class == "whnf" {
                        chk.whnf(inputs[0])
                    } else {
                        chk.whnf_core(inputs[0], false, false)
                    };
                    match r {
                        Ok(e) if e == want => Outcome::Same,
                        Ok(e) => Outcome::Other(format!(
                            "{}\n      Meta:   {}\n      kernel: {}",
                            render(&chk.st, inputs[0], 200),
                            render(&chk.st, want, 200),
                            render(&chk.st, e, 200)
                        )),
                        Err(e) if e.failure() == Failure::Decline => Outcome::Declined,
                        Err(e) => Outcome::Failed(e.msg().to_string()),
                    }
                }
            };
            let dt = t0.elapsed();
            t.distinct += 1;
            t.calls += count;
            t.time += dt;
            t.weighted += dt * count.min(u64::from(u32::MAX)) as u32;
            match outcome {
                Outcome::Same => t.same += count,
                Outcome::Other(d) => {
                    t.other += count;
                    if shown.len() < show {
                        shown.push(format!(
                            "{}:{} {class} (x{count}): {d}",
                            calls.display(),
                            k + 1
                        ));
                    }
                }
                Outcome::Declined => t.declined += count,
                Outcome::Failed(m) => {
                    t.failed += count;
                    let key: String = m.chars().take(100).collect();
                    let at = format!(
                        "{}:{} {}",
                        calls.display(),
                        k + 1,
                        inputs
                            .iter()
                            .map(|&x| render(&chk.st, x, 200))
                            .collect::<Vec<_>>()
                            .join(" =?= ")
                    );
                    failures
                        .entry(format!("{class}: {key}"))
                        .or_insert((0, at))
                        .0 += count;
                }
            }
        }
    }
    if n == 0 {
        return Err(format!(
            "no terms-<n>.ndjson and calls-<n>.jsonl in {}",
            dir.display()
        ));
    }
    let mut failures: Vec<(String, (u64, String))> = failures.into_iter().collect();
    failures.sort_by(|a, b| b.1.0.cmp(&a.1.0));
    for (m, (c, at)) in failures.into_iter().take(8) {
        shown.push(format!("failed x{c}: {m}\n      first: {at}"));
    }
    Ok((tallies, shown))
}

/// The stack the replay runs on.
pub const STACK: usize = 512 << 20;

/// `slean-corpus DIR... --env EXPORT [--show N] [-j THREADS]`: the exit code.
pub fn main(args: &[String]) -> i32 {
    let mut dirs = Vec::new();
    let mut env_file = None;
    let mut show = 5usize;
    let mut threads = 8usize;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--env" => env_file = it.next().cloned(),
            "--show" => show = it.next().and_then(|v| v.parse().ok()).unwrap_or(show),
            "-j" => threads = it.next().and_then(|v| v.parse().ok()).unwrap_or(threads),
            s => dirs.push(std::path::PathBuf::from(s)),
        }
    }
    let Some(env_file) = env_file else {
        eprintln!("usage: slean-corpus DIR... --env EXPORT [--show N] [-j THREADS]");
        return 2;
    };
    let export = match slean_olean::ndjson::read_file_with(
        std::path::Path::new(&env_file),
        threads,
        slean_olean::ndjson::ReadOptions::default(),
    ) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("{env_file}: {e}");
            return 2;
        }
    };
    let env = match slean_kernel::build_env(&export.store, &export.decls) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("{env_file}: {e}");
            return 2;
        }
    };
    let mut code = 0;
    for dir in dirs {
        let (store, env) = (&export.store, &env);
        let r = std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(STACK + (64 << 20))
                .spawn_scoped(s, || replay(store, env, &dir, show))
                .expect("spawn")
                .join()
        });
        match r {
            Ok(Ok((tallies, shown))) => {
                println!("{}:", dir.display());
                println!(
                    "  {:9} {:>8} {:>12} {:>7} {:>7} {:>8} {:>7} {:>10} {:>12}",
                    "class",
                    "distinct",
                    "calls",
                    "same",
                    "other",
                    "declined",
                    "failed",
                    "replay",
                    "weighted"
                );
                for (c, t) in &tallies {
                    let pct = |x: u64| 100.0 * x as f64 / t.calls.max(1) as f64;
                    println!(
                        "  {:9} {:>8} {:>12} {:>6.1}% {:>6.1}% {:>7.1}% {:>6.1}% {:>9.1?} {:>11.1?}",
                        c,
                        t.distinct,
                        t.calls,
                        pct(t.same),
                        pct(t.other),
                        pct(t.declined),
                        pct(t.failed),
                        t.time,
                        t.weighted
                    );
                }
                for s in shown {
                    println!("  {s}");
                }
            }
            Ok(Err(e)) => {
                eprintln!("{}: {e}", dir.display());
                code = 2;
            }
            Err(_) => {
                eprintln!("{}: the replay panicked", dir.display());
                code = 2;
            }
        }
    }
    code
}

/// The rows of a `reducibility-<n>.jsonl` (none when the file is absent): Meta's reducibility
/// status and instance flag of each constant, and the projection functions.
#[allow(clippy::type_complexity)]
fn read_reducibility(
    ids: &Ids,
    path: &std::path::Path,
) -> Result<
    (
        FxHashMap<NameId, Reducibility>,
        FxHashMap<NameId, Projection>,
    ),
    String,
> {
    let mut r = FxHashMap::default();
    let mut p = FxHashMap::default();
    let Ok(text) = std::fs::read_to_string(path) else {
        return Ok((r, p));
    };
    for (k, line) in text.lines().enumerate() {
        let v: Value =
            serde_json::from_str(line).map_err(|e| format!("{}:{}: {e}", path.display(), k + 1))?;
        let name = ids.name(num(&v, "name")?)?;
        let status = v.get("reducibility").and_then(Value::as_str).unwrap_or("");
        r.insert(
            name,
            Reducibility {
                reducible: status == "reducible",
                irreducible: status == "irreducible",
                instance_reducible: status == "instanceReducible",
                implicit_reducible: status == "implicitReducible",
            },
        );
        if let Some(pr) = v.get("projection").filter(|x| !x.is_null()) {
            p.insert(
                name,
                Projection {
                    ctor: ids.name(num(pr, "ctor")?)?,
                    nparams: num(pr, "nparams")? as usize,
                    field: num(pr, "i")? as usize,
                },
            );
        }
    }
    Ok((r, p))
}
