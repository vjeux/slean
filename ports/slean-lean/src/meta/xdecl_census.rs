//! Local measurement only (never lands): how often a native question repeats an earlier one's key
//! in the same process (Area #3's cross-declaration ceiling). With `SLEAN_XDECL_CENSUS=<dir>`, each
//! process writes `<dir>/<pid>.txt` at exit: per class, the questions, their nanoseconds, and the
//! repeats (and their nanoseconds) under an exact key (Lean's structural hashes, free variables and
//! metavariables by identity) and under a shape key (free variables by their types' shapes,
//! metavariables and universe metavariables anonymous).

use lean_obj::Value as _;
use lean_types::expr_data::ExprDataApi as _;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::local_context::LocalContext;
#[allow(unused_imports)]
use lean_types::prelude::*;
use std::collections::HashMap;
use std::sync::Mutex;

#[derive(Default)]
struct ClassStats {
    questions: u64,
    ns: u64,
    exact: HashMap<u64, u32>,
    shape: HashMap<u64, u32>,
    rep_exact: u64,
    rep_exact_ns: u64,
    rep_shape: u64,
    rep_shape_ns: u64,
    same_env: HashMap<(u64, usize), u32>,
    rep_same_env: u64,
    rep_same_env_ns: u64,
    closed: u64,
    closed_rep: u64,
    closed_rep_ns: u64,
}

static STATS: Mutex<Option<HashMap<&'static str, ClassStats>>> = Mutex::new(None);
static MISSES: Mutex<Option<HashMap<&'static str, u64>>> = Mutex::new(None);

/// Measurement only: a synth query's reason for missing both cache tiers.
pub fn record_miss(reason: &'static str) {
    let mut g = MISSES.lock().unwrap_or_else(|e| e.into_inner());
    *g.get_or_insert_with(HashMap::new)
        .entry(reason)
        .or_insert(0) += 1;
}

pub fn on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("SLEAN_XDECL_CENSUS").is_some())
}

fn mix(a: u64, b: u64) -> u64 {
    lean_types::hash_eq::mix_hash(a, b)
}

pub fn expr_hash(e: &Expr) -> u64 {
    <lean_types::lean::expr::kinds::Expr as lean_obj::HashEq>::lean_hash(e.obj())
}

fn has_locals(e: &Expr) -> bool {
    e.has_fvar() || e.has_expr_mvar() || e.has_level_mvar()
}

/// `e`'s shape: Lean's hash where `e` has no free variable or metavariable; otherwise free
/// variables stand for their types' shapes (three levels deep) and metavariables for a tag.
pub fn shape_hash(
    e: &Expr,
    lctx: &LocalContext,
    memo: &mut HashMap<usize, u64>,
    depth: u32,
) -> u64 {
    if !has_locals(e) {
        return expr_hash(e);
    }
    let addr = e.as_obj().addr();
    if let Some(&h) = memo.get(&addr) {
        return h;
    }
    let h = match e.view() {
        ExprView::Fvar { fvar_id } => {
            use lean_types::lean::local_context::LocalDeclView as LDV;
            let d = crate::data::vocab::local_context::find_q(lctx.clone(), fvar_id.clone());
            let ty = d.get().and_then(|d| match d.view() {
                LDV::Cdecl { r#type, .. } | LDV::Ldecl { r#type, .. } => Some(r#type.clone()),
                _ => None,
            });
            match ty {
                Some(t) if depth < 3 => {
                    mix(0xf7a1, shape_hash(&t, lctx, &mut HashMap::new(), depth + 1))
                }
                _ => 0xf7a1,
            }
        }
        ExprView::Mvar { .. } => 0x3a7,
        ExprView::Sort { .. } => 0x5047,
        ExprView::Const { decl_name, .. } => mix(
            0xc057,
            <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_hash(
                decl_name.obj(),
            ),
        ),
        ExprView::App { r#fn, arg } => mix(
            mix(0xa99, shape_hash(r#fn, lctx, memo, depth)),
            shape_hash(arg, lctx, memo, depth),
        ),
        ExprView::Lam {
            binder_type, body, ..
        } => mix(
            mix(0x1a3, shape_hash(binder_type, lctx, memo, depth)),
            shape_hash(body, lctx, memo, depth),
        ),
        ExprView::ForallE {
            binder_type, body, ..
        } => mix(
            mix(0xf0a, shape_hash(binder_type, lctx, memo, depth)),
            shape_hash(body, lctx, memo, depth),
        ),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => mix(
            mix(
                mix(0x1e7, shape_hash(r#type, lctx, memo, depth)),
                shape_hash(value, lctx, memo, depth),
            ),
            shape_hash(body, lctx, memo, depth),
        ),
        ExprView::Mdata { expr, .. } => shape_hash(expr, lctx, memo, depth),
        ExprView::Proj { idx, r#struct, .. } => mix(
            mix(0x940, idx.to_small().unwrap_or(0) as u64),
            shape_hash(r#struct, lctx, memo, depth),
        ),
        _ => expr_hash(e),
    };
    memo.insert(addr, h);
    h
}

/// The keys of a question on `exprs` of class `class` under configuration key `cfg`.
pub fn keys(class: u64, exprs: &[&Expr], cfg: u64, lctx: &LocalContext) -> (u64, u64, bool) {
    let mut exact = mix(class, cfg);
    let mut shape = mix(class, cfg);
    let mut closed = true;
    let mut memo = HashMap::new();
    for e in exprs {
        exact = mix(exact, expr_hash(e));
        shape = mix(shape, shape_hash(e, lctx, &mut memo, 0));
        closed &= !has_locals(e);
    }
    (exact, shape, closed)
}

pub fn record(class: &'static str, exact: u64, shape: u64, closed: bool, ns: u64) {
    record_env(class, exact, shape, closed, ns, 0)
}

pub fn record_env(class: &'static str, exact: u64, shape: u64, closed: bool, ns: u64, env: usize) {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| slean_rt::io::at_exit(dump));
    let mut g = STATS.lock().unwrap_or_else(|e| e.into_inner());
    let s = g.get_or_insert_with(HashMap::new).entry(class).or_default();
    s.questions += 1;
    s.ns += ns;
    let e = s.exact.entry(exact).or_insert(0);
    *e += 1;
    let exact_rep = *e > 1;
    if exact_rep {
        s.rep_exact += 1;
        s.rep_exact_ns += ns;
    }
    let se = s.same_env.entry((exact, env)).or_insert(0);
    *se += 1;
    if *se > 1 {
        s.rep_same_env += 1;
        s.rep_same_env_ns += ns;
    }
    let h = s.shape.entry(shape).or_insert(0);
    *h += 1;
    if *h > 1 {
        s.rep_shape += 1;
        s.rep_shape_ns += ns;
    }
    if closed {
        s.closed += 1;
        if exact_rep {
            s.closed_rep += 1;
            s.closed_rep_ns += ns;
        }
    }
}

fn dump() {
    let Some(dir) = std::env::var_os("SLEAN_XDECL_CENSUS") else {
        return;
    };
    let g = STATS.lock().unwrap_or_else(|e| e.into_inner());
    let Some(all) = g.as_ref() else {
        return;
    };
    let mut out = String::new();
    for (class, s) in all {
        out.push_str(&format!(
            "{class} q={} ns={} distinct_exact={} rep_exact={} rep_exact_ns={} rep_same_env={} rep_same_env_ns={} distinct_shape={} rep_shape={} rep_shape_ns={} closed={} closed_rep={} closed_rep_ns={}\n",
            s.questions,
            s.ns,
            s.exact.len(),
            s.rep_exact,
            s.rep_exact_ns,
            s.rep_same_env,
            s.rep_same_env_ns,
            s.shape.len(),
            s.rep_shape,
            s.rep_shape_ns,
            s.closed,
            s.closed_rep,
            s.closed_rep_ns
        ));
    }
    if let Some(ms) = MISSES.lock().unwrap_or_else(|e| e.into_inner()).as_ref() {
        for (r, n) in ms {
            out.push_str(&format!("synth_miss reason={r} n={n}\n"));
        }
    }
    let p = std::path::Path::new(&dir).join(format!("{}.txt", std::process::id()));
    let _ = std::fs::write(p, out);
}
