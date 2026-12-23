//! spec 046 FR11: scalar constants. A read of a constant (a declaration without parameters, such as
//! a closed term `f._closed_<n>`) whose value is a small scalar built from literals is that
//! literal: `Int.ofNat n` for `n` up to `INT_MAX` is `lean_box(n)`, the bits of the `Nat` literal
//! `n`. The constant's once cell, its address and its initializer's address are then not needed
//! where it is read, which in a function matching on `Int` literals (`| 0 => … | 1 => …`) is every
//! call.

use crate::name::Name;
use crate::types::*;
use std::sync::Arc;

/// `Int`'s largest scalar value (`LEAN_MAX_SMALL_INT` on 64-bit platforms, C's `INT_MAX`).
const MAX_SMALL_INT: u64 = i32::MAX as u64;

/// `d` with its reads of scalar constants ([`scalar_of`]) replaced by their literals, if it reads
/// one; `constant` gives those whose body is their value, and what they call is what `called` says.
pub fn fold(
    d: &Decl,
    constant: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    called: &dyn Fn(&Name) -> Option<Signature>,
) -> Option<Decl> {
    let Decl::Fdecl {
        name,
        params,
        ty,
        body,
        info,
    } = d
    else {
        return None;
    };
    let mut changed = false;
    let scalar = |c: &Name| scalar_of(&*constant(c)?, called);
    let body = fold_body(body, &scalar, &mut changed);
    changed.then(|| Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body,
        info: info.clone(),
    })
}

fn fold_body(b: &FnBody, scalar: &dyn Fn(&Name) -> Option<u64>, changed: &mut bool) -> FnBody {
    let instrs = b
        .instrs
        .iter()
        .map(|i| match i {
            Instr::Vdecl(x, t, Expr::Fap(k, args))
                if args.is_empty()
                    && !t.is_scalar()
                    && let Some(n) = scalar(k) =>
            {
                *changed = true;
                Instr::Vdecl(
                    *x,
                    t.clone(),
                    Expr::Lit(LitVal::Num(Nat::Small(n)), LitObj(0)),
                )
            }
            Instr::Jdecl(j, ps, jb) => Instr::Jdecl(*j, ps.clone(), fold_body(jb, scalar, changed)),
            other => other.clone(),
        })
        .collect();
    let term = match &b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid: tid.clone(),
            x: *x,
            x_ty: x_ty.clone(),
            alts: alts
                .iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => Alt::Ctor(c.clone(), fold_body(ab, scalar, changed)),
                    Alt::Default(ab) => Alt::Default(fold_body(ab, scalar, changed)),
                })
                .collect(),
        },
        other => other.clone(),
    };
    FnBody { instrs, term }
}

/// The value of constant `d` when it is a small scalar built from literals: its body binds only
/// small `Nat` literals and `Int.ofNat` of them (up to `INT_MAX`), counts them, and returns one of
/// them, boxed; the literal `n` whose box it is.
fn scalar_of(d: &Decl, called: &dyn Fn(&Name) -> Option<Signature>) -> Option<u64> {
    let Decl::Fdecl {
        params, ty, body, ..
    } = d
    else {
        return None;
    };
    if !params.is_empty() || ty.is_scalar() {
        return None;
    }
    let mut vals: Vec<(VarId, u64)> = Vec::new();
    let val = |vals: &[(VarId, u64)], y: &VarId| vals.iter().find(|(v, _)| v == y).map(|p| p.1);
    for i in &body.instrs {
        match i {
            Instr::Vdecl(x, t, Expr::Lit(LitVal::Num(Nat::Small(n)), _))
                if !t.is_scalar() && *n <= crate::facts::MAX_SMALL as u64 =>
            {
                vals.push((*x, *n));
            }
            Instr::Vdecl(x, _, Expr::Fap(f, args))
                if let [Arg::Var(y)] = args.as_slice()
                    && let Some(n) = val(&vals, y)
                    && n <= MAX_SMALL_INT
                    && called(f).is_some_and(|f| f.c_function() == Some("lean_nat_to_int")) =>
            {
                vals.push((*x, n));
            }
            Instr::Inc { x, .. } if val(&vals, x).is_some() => {}
            _ => return None,
        }
    }
    let Terminal::Ret(Arg::Var(r)) = &body.term else {
        return None;
    };
    let n = val(&vals, r)?;
    // The returned variable is the constant's boxed value, not an unboxed scalar.
    body.instrs
        .iter()
        .any(|i| matches!(i, Instr::Vdecl(x, t, _) if x == r && !t.is_scalar()))
        .then_some(n)
}
