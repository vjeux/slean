//! A census of type class searches that missed the cache (`SLEAN_LOG=synth-census`, a local
//! measurement for spec 027's SynthInstance work): one line per search, `kind head canonical
//! raw env micros found`, where `canonical` hashes the query with its metavariables numbered by
//! first occurrence (so that queries differing only in their metavariables' ids agree), `raw`
//! hashes it as is, and `env` names the environment object (one per declaration).

use lean_types::Value as _;
use lean_types::expr_data::ExprDataApi as _;
use lean_types::lean::expr::{Expr, ExprApi as _};
use slean_core::rt::views::{ExprExt as _, ExprView};

fn mix(h: u64, x: u64) -> u64 {
    (h ^ x).wrapping_mul(0x0100_0000_01b3).rotate_left(23)
}

fn canon(e: &Expr, mvars: &mut Vec<u64>) -> u64 {
    if !e.has_expr_mvar() && !e.has_level_mvar() {
        return mix(0x51, e.hash());
    }
    match e.view() {
        ExprView::Mvar { mvar_id } => {
            let n = lean_containers::name::hash_of(
                mvar_id
                    .as_obj()
                    .ctor()
                    .map_or(mvar_id.as_obj(), |c| c.field(0)),
            );
            let i = match mvars.iter().position(|&x| x == n) {
                Some(i) => i,
                None => {
                    mvars.push(n);
                    mvars.len() - 1
                }
            };
            mix(0x4d, i as u64)
        }
        ExprView::App { r#fn, arg } => mix(mix(0x41, canon(r#fn, mvars)), canon(arg, mvars)),
        ExprView::Lam {
            binder_type, body, ..
        } => mix(mix(0x4c, canon(binder_type, mvars)), canon(body, mvars)),
        ExprView::ForallE {
            binder_type, body, ..
        } => mix(mix(0x46, canon(binder_type, mvars)), canon(body, mvars)),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => mix(
            mix(mix(0x45, canon(r#type, mvars)), canon(value, mvars)),
            canon(body, mvars),
        ),
        ExprView::Mdata { expr, .. } => canon(expr, mvars),
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => mix(
            mix(
                mix(0x50, lean_containers::name::hash_of(type_name.as_obj())),
                idx.to_u64().unwrap_or(0),
            ),
            canon(r#struct, mvars),
        ),
        ExprView::Const { decl_name, .. } => {
            mix(0x43, lean_containers::name::hash_of(decl_name.as_obj()))
        }
        ExprView::Sort { .. } => 0x53,
        _ => mix(0x3f, e.hash()),
    }
}

/// The class a query is about: its head constant under its binders.
fn head(e: &Expr) -> String {
    let mut e = e.clone();
    loop {
        let next = match e.view() {
            ExprView::ForallE { body, .. } => body.clone(),
            ExprView::Mdata { expr, .. } => expr.clone(),
            _ => break,
        };
        e = next;
    }
    e.get_app_fn()
        .const_name()
        .map_or_else(|| "?".to_string(), slean_data::panic::name_str)
}

/// A search being counted.
pub struct Census {
    to: slean_config::LogTarget,
    prefix: String,
    t0: std::time::Instant,
}

/// Starts counting a search for `ty` (of preprocessing `kind`), when the census is on.
pub fn start(kind: u8, ty: &Expr, env: usize) -> Option<Census> {
    static TO: std::sync::OnceLock<Option<slean_config::LogTarget>> = std::sync::OnceLock::new();
    let to = TO
        .get_or_init(|| slean_config::log("synth-census"))
        .clone()?;
    let mut mvars = Vec::new();
    let c = canon(ty, &mut mvars);
    let prefix = format!(
        "{kind} {} {c:016x} {:08x} {env:x} {}",
        head(ty),
        ty.hash(),
        mvars.len()
    );
    Some(Census {
        to,
        prefix,
        t0: std::time::Instant::now(),
    })
}

/// Writes the search's line.
pub fn finish(c: Option<Census>, found: bool) {
    if let Some(c) = c {
        c.to.write(&format!(
            "{} {} {}\n",
            c.prefix,
            c.t0.elapsed().as_micros(),
            u8::from(found)
        ));
    }
}
