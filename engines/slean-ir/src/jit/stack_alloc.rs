//! spec 015 FR25: a heap constructor that a function passes only to parameters that never let it
//! escape (spec 015 FR24), and otherwise only reads and releases, lives in the function's stack
//! frame: its header says persistent (`m_rc` 0), so `inc`/`dec` skip it, no callee can take it as
//! exclusive, and nothing frees it; its release releases the fields it owned instead.

use crate::code::FxSet;

use super::escape::{Summary, arg_escapes};
use crate::name::Name;
use crate::types::{Alt, Arg, Decl, Expr, FnBody, Instr, Signature, Terminal, VarId};

/// The largest constructor kept on the stack, in object fields.
const MAX_FIELDS: u32 = 8;

/// `d` with the releases of its stack constructors rewritten, and those constructors' variables;
/// `None` when it has none.
pub(super) fn plan(
    d: &Decl,
    s: &Summary,
    callee: &dyn Fn(&Name) -> Option<Signature>,
) -> Option<(Decl, FxSet<VarId>)> {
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
    let mut found = FxSet::default();
    let body = visit(body.clone(), s, callee, &mut found);
    if found.is_empty() {
        return None;
    }
    Some((
        Decl::Fdecl {
            name: name.clone(),
            params: params.clone(),
            ty: ty.clone(),
            body,
            info: info.clone(),
        },
        found,
    ))
}

fn visit(
    b: FnBody,
    s: &Summary,
    callee: &dyn Fn(&Name) -> Option<Signature>,
    found: &mut FxSet<VarId>,
) -> FnBody {
    let mut instrs: Vec<Instr> = Vec::with_capacity(b.instrs.len());
    let mut it = b.instrs.into_iter();
    while let Some(i) = it.next() {
        if let Instr::Vdecl(p, _, Expr::Ctor(c, fields)) = &i
            && c.is_ref()
            && c.usize == 0
            && c.ssize == 0
            && c.size <= MAX_FIELDS
        {
            let rest = FnBody {
                instrs: it.as_slice().to_vec(),
                term: b.term.clone(),
            };
            let mut passed = false;
            if uses_ok(&rest, *p, s, callee, &mut passed) && passed {
                found.insert(*p);
                instrs.push(i.clone());
                let rest = release_fields(rest, *p, fields);
                let rest = visit(rest, s, callee, found);
                instrs.extend(rest.instrs);
                return FnBody {
                    instrs,
                    term: rest.term,
                };
            }
        }
        instrs.push(match i {
            Instr::Jdecl(j, ps, jb) => Instr::Jdecl(j, ps, visit(jb, s, callee, found)),
            i => i,
        });
    }
    let term = match b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => Alt::Ctor(c, visit(ab, s, callee, found)),
                    Alt::Default(ab) => Alt::Default(visit(ab, s, callee, found)),
                })
                .collect(),
        },
        t => t,
    };
    FnBody { instrs, term }
}

/// Whether every use of `p` in `b` reads it (a projection, a `case`), releases it once, or passes it
/// to a parameter that never lets it escape; `passed` records whether some call takes it.
fn uses_ok(
    b: &FnBody,
    p: VarId,
    s: &Summary,
    callee: &dyn Fn(&Name) -> Option<Signature>,
    passed: &mut bool,
) -> bool {
    let is_p = |a: &Arg| *a == Arg::Var(p);
    for i in &b.instrs {
        let ok = match i {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Fap(f, args) => args.iter().enumerate().all(|(j, a)| {
                    if !is_p(a) {
                        return true;
                    }
                    *passed = true;
                    !arg_escapes(f, j, s, callee)
                }),
                Expr::Ctor(_, args) | Expr::Pap(_, args) => !args.iter().any(is_p),
                Expr::Reuse(y, _, _, args) | Expr::Ap(y, args) => *y != p && !args.iter().any(is_p),
                Expr::Reset(_, y) | Expr::Box(_, y) | Expr::IsShared(y) => *y != p,
                Expr::Proj(..)
                | Expr::UProj(..)
                | Expr::SProj(..)
                | Expr::Unbox(_)
                | Expr::Lit(..) => true,
            },
            Instr::Jdecl(_, _, jb) => uses_ok(jb, p, s, callee, passed),
            Instr::Dec { x, n, .. } if *x == p => *n == 1,
            Instr::Set(x, _, a) => *x != p && !is_p(a),
            Instr::SetTag(x, _)
            | Instr::Del(x)
            | Instr::Inc { x, .. }
            | Instr::USet(x, ..)
            | Instr::SSet(x, ..) => *x != p,
            Instr::Dec { .. } => true,
        };
        if !ok {
            return false;
        }
    }
    match &b.term {
        Terminal::Case { alts, .. } => alts.iter().all(|a| uses_ok(a.body(), p, s, callee, passed)),
        Terminal::Ret(a) => !is_p(a),
        Terminal::Jmp(_, args) => !args.iter().any(is_p),
        Terminal::Unreachable => true,
    }
}

/// `b` with each `dec p` releasing `p`'s fields instead (the stack object is never freed).
fn release_fields(b: FnBody, p: VarId, fields: &[Arg]) -> FnBody {
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for i in b.instrs {
        match i {
            Instr::Dec { x, .. } if x == p => {
                for f in fields {
                    if let Arg::Var(v) = f {
                        instrs.push(Instr::Dec {
                            x: *v,
                            n: 1,
                            check: true,
                            persistent: false,
                        });
                    }
                }
            }
            Instr::Jdecl(j, ps, jb) => {
                instrs.push(Instr::Jdecl(j, ps, release_fields(jb, p, fields)))
            }
            i => instrs.push(i),
        }
    }
    let term = match b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => Alt::Ctor(c, release_fields(ab, p, fields)),
                    Alt::Default(ab) => Alt::Default(release_fields(ab, p, fields)),
                })
                .collect(),
        },
        t => t,
    };
    FnBody { instrs, term }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{CtorInfo, DeclInfo, IrType, Param};
    use std::sync::Arc;

    /// spec 015 FR25: a pair passed only to a parameter that does not escape, then released, is a
    /// stack object whose release releases its fields; passed to an unknown function it stays on
    /// the heap.
    #[test]
    fn a_constructor_passed_only_to_non_escaping_parameters_is_on_the_stack() {
        let pair = CtorInfo {
            name: Name::from_dotted("Prod.mk"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        let obj = |x, borrow| Param {
            x,
            borrow,
            ty: IrType::Object,
        };
        let dec = |x| Instr::Dec {
            x,
            n: 1,
            check: true,
            persistent: false,
        };
        // M.reader (q : @& Prod) := proj[0] q (borrowed, read only).
        let reader = Arc::new(Decl::Fdecl {
            name: Name::from_dotted("M.reader"),
            params: vec![obj(1, true)],
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![
                    Instr::Vdecl(2, IrType::Object, Expr::Proj(0, 1)),
                    Instr::Inc {
                        x: 2,
                        n: 1,
                        check: true,
                        persistent: false,
                    },
                ],
                term: Terminal::Ret(Arg::Var(2)),
            },
            info: DeclInfo::default(),
        });
        let s = super::super::escape::analyze(&[reader.clone()], &|_: &Name| None);
        // M.main a b := let p := (a, b); let r := g p; dec p; ret r
        let main = |g: &str| Decl::Fdecl {
            name: Name::from_dotted("M.main"),
            params: vec![obj(1, false), obj(2, false)],
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Ctor(pair.clone(), vec![Arg::Var(1), Arg::Var(2)]),
                    ),
                    Instr::Vdecl(
                        4,
                        IrType::Object,
                        Expr::Fap(Name::from_dotted(g), vec![Arg::Var(3)]),
                    ),
                    dec(3),
                ],
                term: Terminal::Ret(Arg::Var(4)),
            },
            info: DeclInfo::default(),
        };
        let (d, stack) = plan(&main("M.reader"), &s, &|_: &Name| None).expect("planned");
        assert_eq!(stack, FxSet::from_iter([3]));
        let Decl::Fdecl { body, .. } = d else {
            unreachable!()
        };
        assert_eq!(
            &body.instrs[2..],
            &[dec(1), dec(2)],
            "its release releases the fields"
        );
        assert!(plan(&main("Other.g"), &s, &|_: &Name| None).is_none());
    }
}
