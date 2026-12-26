//! `src/Lean/Meta/Canonicalizer.lean` (Lean v4.36.0; Copyright (c) 2024 Lean FRO, LLC, Apache 2.0), written once for both of slean's
//! forms of a term (spec 027 FR66): a term is compared with those seen before that are the same but for their implicit arguments.

use crate::Transparency;
use crate::form::MetaForm;
use slean_base::hash::mix_hash;
use slean_term::BinderInfo;
use slean_term::form::View;

/// `Canonicalizer.State`, as its owner has it.
pub trait State<M: MetaForm> {
    /// `cache[e]?`
    fn key(&self, e: M::Expr) -> Option<u64>;
    /// `cache.insert e k`
    fn keep_key(&mut self, e: M::Expr, k: u64);
    /// `keyToExprs[k]?`: the last one first.
    fn seen(&self, m: &mut M, k: u64) -> Vec<M::Expr>;
    /// `e` in front of those.
    fn add(&mut self, k: u64, e: M::Expr);
    /// `hash e`, of a variable, a sort or a literal: Lean's number where a program can see it.
    fn hash(m: &M, e: M::Expr) -> u64;
    /// `c.hash`, likewise.
    fn hash_name(m: &M, c: M::Name) -> u64;
    /// `i.toUInt64`
    fn hash_index(i: M::Index) -> u64;
}

/// `mkKey e`. It's kept only where Lean's comes to that line: for metadata, and for a metavariable that has a value.
fn key<M: MetaForm, S: State<M>>(m: &mut M, s: &mut S, e: M::Expr) -> Result<u64, M::Error> {
    m.check_stack()?;
    if let Some(k) = s.key(e) {
        return Ok(k);
    }
    let k = match m.view(e) {
        View::Sort(_) | View::FVar(_) | View::BVar(_) | View::Nat(_) | View::Str(_) => {
            return Ok(S::hash(m, e));
        }
        View::Const(c, _) => return Ok(S::hash_name(m, c)),
        View::MVar(_) => {
            let v = m.instantiate_mvars(e);
            if m.eqv(v, e) {
                return Ok(S::hash(m, e));
            }
            key(m, s, v)?
        }
        View::MData(_, x) => key(m, s, x)?,
        View::App(..) => return app_key(m, s, e),
        View::Lam(_, x, y, _) | View::Pi(_, x, y, _) | View::Let(_, _, x, y, _) => {
            return Ok(mix_hash(key(m, s, x)?, key(m, s, y)?));
        }
        View::Proj(_, i, x) => return Ok(mix_hash(S::hash_index(i), key(m, s, x)?)),
    };
    s.keep_key(e, k);
    Ok(k)
}

fn app_key<M: MetaForm, S: State<M>>(m: &mut M, s: &mut S, e: M::Expr) -> Result<u64, M::Error> {
    let (f, args) = m.spine(e);
    if matches!(m.view(f), View::MVar(_)) {
        let v = m.instantiate_mvars(e);
        if !m.eqv(v, e) {
            return key(m, s, v);
        }
    }
    let params = match m.has_loose_bvars(f) {
        true => Vec::new(),
        false => m.params(f, None)?,
    };
    let mut k = key(m, s, f)?;
    for (i, &a) in args.iter().enumerate() {
        let p = params.get(i);
        if p.is_none_or(|p| p.info == BinderInfo::Default && !p.is_prop) {
            k = mix_hash(k, key(m, s, a)?);
        }
    }
    Ok(k)
}

/// `canon e`, terms being compared at the transparency `t`.
pub fn canon<M: MetaForm, S: State<M>>(
    m: &mut M,
    s: &mut S,
    e: M::Expr,
    t: Transparency,
) -> Result<M::Expr, M::Error> {
    let k = key(m, s, e)?;
    let seen = s.seen(m, k);
    let same = m.with_transparency(t, |m| {
        for b in seen {
            if m.is_def_eq(e, b)? {
                return Ok(Some(b));
            }
        }
        Ok(None)
    })?;
    if same.is_none() {
        s.add(k, e);
    }
    Ok(same.unwrap_or(e))
}
