//! spec 046 FR11: scalar constants. A read of a constant (a declaration without parameters, such as
//! a closed term `f._closed_<n>`) whose value is a small scalar built from literals is that
//! literal: `Int.ofNat n` for `n` up to `INT_MAX` is `lean_box(n)`, the bits of the `Nat` literal
//! `n`. The constant's once cell, its address and its initializer's address are then not needed
//! where it is read, which in a function matching on `Int` literals (`| 0 => … | 1 => …`) is every
//! call.

use crate::c_fn::{CFn, NatOp};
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

/// Whether [`fold`] has a literal in the place of each read of the constant `c`.
pub fn is_a_number(
    c: &Name,
    constant: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    called: &dyn Fn(&Name) -> Option<Signature>,
) -> bool {
    constant(c).is_some_and(|d| scalar_of(&d, called).is_some())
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
                if !t.is_scalar() && *n <= crate::abi::LEAN_MAX_SMALL_NAT as u64 =>
            {
                vals.push((*x, *n));
            }
            Instr::Vdecl(x, _, Expr::Fap(f, args))
                if let [Arg::Var(y)] = args.as_slice()
                    && let Some(n) = val(&vals, y)
                    && n <= MAX_SMALL_INT
                    && called(f).and_then(|f| f.c_fn()) == Some(CFn::Nat(NatOp::ToInt)) =>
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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 046 FR11: of a constant built from a literal by a C function, only `Int.ofNat`'s is that literal's box; another
    /// function's, `Nat.pred`'s or `Nat.succ`'s, is read where it is, not taken for its literal. (With `Nat.pred` let
    /// through, no other test noticed.)
    #[test]
    fn only_int_of_nat_of_a_literal_is_the_literal() {
        let extern_of = |n: &str, symbol: &str| Decl::Extern {
            name: Name::from_dotted(n),
            params: vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::TObject,
            }],
            ty: IrType::TObject,
            ext: vec![ExternEntry::Standard(
                Name::from_dotted("all"),
                symbol.to_string(),
            )],
        };
        let functions = [
            ("Int.ofNat", "lean_nat_to_int", Some(5)),
            ("Nat.pred", "lean_nat_pred", None),
            ("Nat.succ", "lean_nat_succ", None),
        ];
        for (f, symbol, folds) in functions {
            let c = Decl::Fdecl {
                name: Name::from_dotted("T.c"),
                params: vec![],
                ty: IrType::TObject,
                body: FnBody {
                    instrs: vec![
                        Instr::Vdecl(
                            1,
                            IrType::TObject,
                            Expr::Lit(LitVal::Num(Nat::Small(5)), LitObj(0)),
                        ),
                        Instr::Vdecl(
                            2,
                            IrType::TObject,
                            Expr::Fap(Name::from_dotted(f), vec![Arg::Var(1)]),
                        ),
                    ],
                    term: Terminal::Ret(Arg::Var(2)),
                },
                info: DeclInfo::default(),
            };
            let reader = Decl::Fdecl {
                name: Name::from_dotted("T.read"),
                params: vec![Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::TObject,
                }],
                ty: IrType::TObject,
                body: FnBody {
                    instrs: vec![Instr::Vdecl(
                        2,
                        IrType::TObject,
                        Expr::Fap(Name::from_dotted("T.c"), vec![]),
                    )],
                    term: Terminal::Ret(Arg::Var(2)),
                },
                info: DeclInfo::default(),
            };
            let (c, called) = (Arc::new(c), Arc::new(extern_of(f, symbol)));
            let constant = |n: &Name| (*n == Name::from_dotted("T.c")).then(|| c.clone());
            let signature = |n: &Name| {
                (*n == Name::from_dotted(f)).then(|| Signature::new(called.clone(), |_| true))
            };
            let folded = fold(&reader, &constant, &signature).map(|d| match d {
                Decl::Fdecl { body, .. } => body.instrs[0].clone(),
                Decl::Extern { .. } => unreachable!(),
            });
            let literal = |n| {
                Instr::Vdecl(
                    2,
                    IrType::TObject,
                    Expr::Lit(LitVal::Num(Nat::Small(n)), LitObj(0)),
                )
            };
            assert_eq!(folded, folds.map(literal), "{f}");
        }
    }
}
