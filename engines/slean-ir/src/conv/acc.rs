//! spec 046 FR11: recursion with an accumulator is a loop. A self-recursive function returning a
//! machine integer whose recursion ends a path with `let b := f ys; let r := op a b; ret r` (`op`
//! an associative, commutative operation of that integer type: wrapping `add` and `mul`, `land`,
//! `lor`, `xor`) runs its body in an internal entry taking one more parameter, the accumulator:
//! each `ret v` there returns `op acc v`, and each such end is a self tail call (a jump) with
//! `acc := op acc a` (a self tail call `let b := f ys; ret b` passes it on unchanged). The function
//! calls the entry with the operation's identity ([`split`],
//! before the unit's other passes). A tree fold
//! (`count l + count r`) then recurses on one child and loops on the other, as LLVM's tail
//! recursion elimination does for Lean's C.

use crate::name::Name;
use crate::types::*;

/// `d` split, if its recursion can carry an accumulator ([`plan`]): the function, whose body
/// calls the internal entry with the operation's identity, and the entry.
pub fn split(d: &Decl) -> Option<(Decl, Decl)> {
    let p = plan(d)?;
    let Decl::Fdecl {
        name,
        params,
        ty,
        info,
        ..
    } = d
    else {
        return None;
    };
    let k = info.max_var + 1;
    let r = k + 1;
    let mut args: Vec<Arg> = params.iter().map(|p| Arg::Var(p.x)).collect();
    args.push(Arg::Var(k));
    let body = FnBody {
        instrs: vec![
            Instr::Vdecl(
                k,
                ty.clone(),
                Expr::Lit(LitVal::Num(Nat::Small(p.identity)), LitObj(0)),
            ),
            Instr::Vdecl(r, ty.clone(), Expr::Fap(p.entry.name().clone(), args)),
        ],
        term: Terminal::Ret(Arg::Var(r)),
    };
    let mut wrapper_info = info.clone();
    wrapper_info.max_var = r;
    Some((
        Decl::Fdecl {
            name: name.clone(),
            params: params.clone(),
            ty: ty.clone(),
            body,
            info: wrapper_info,
        },
        p.entry,
    ))
}

/// The internal entry of a function whose recursion carries an accumulator.
pub struct Plan {
    /// The entry's declaration: the function's parameters and the accumulator, its body rewritten.
    pub entry: Decl,
    /// The operation's identity, the accumulator's first value.
    pub identity: u64,
}

/// The suffix of the internal entry's name.
const SUFFIX: &str = "_slean_acc";

/// The C type name (`UInt32`) of a machine integer type, whose `add`, `mul`, `land`, `lor` and
/// `xor` the IR calls by that prefix.
fn int_name(t: &IrType) -> Option<(&'static str, u32)> {
    Some(match t {
        IrType::UInt8 => ("UInt8", 8),
        IrType::UInt16 => ("UInt16", 16),
        IrType::UInt32 => ("UInt32", 32),
        IrType::UInt64 => ("UInt64", 64),
        IrType::USize => ("USize", 64),
        _ => return None,
    })
}

/// The plan of `d`, if its recursion can carry an accumulator: every path that ends in a self call
/// combined by one operation (the same everywhere), and at least one such path.
pub fn plan(d: &Decl) -> Option<Plan> {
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
    let (int, bits) = int_name(ty)?;
    if params.is_empty() || name.last_str().is_some_and(|s| s.ends_with(SUFFIX)) {
        return None;
    }
    let ops: Vec<(Name, u64)> = [
        ("add", 0u64),
        ("mul", 1),
        ("lor", 0),
        ("xor", 0),
        (
            "land",
            if bits == 64 {
                u64::MAX
            } else {
                (1u64 << bits) - 1
            },
        ),
    ]
    .into_iter()
    .map(|(o, id)| (Name::from_dotted(&format!("{int}.{o}")), id))
    .collect();
    let mut found: Option<usize> = None;
    if !sites(body, name, &ops, &mut found) {
        return None;
    }
    let op_index = found?;
    let (op, identity) = ops[op_index].clone();
    let entry_name = name.prefix().str(&format!("{}{SUFFIX}", name.last_str()?));
    let mut next = info.max_var + 1;
    let acc = next;
    next += 1;
    let new_body = rewrite(body, name, &entry_name, &op, ty, acc, &mut next);
    let mut entry_params = params.clone();
    entry_params.push(Param {
        x: acc,
        borrow: false,
        ty: ty.clone(),
    });
    let mut entry_info = info.clone();
    entry_info.max_var = next;
    Some(Plan {
        entry: Decl::Fdecl {
            name: entry_name,
            params: entry_params,
            ty: ty.clone(),
            body: new_body,
            info: entry_info,
        },
        identity,
    })
}

/// The operation of the self call `b`'s combination ending `body`, by its index in `ops`, if
/// `body` ends `let b := f ys; let r := op a b; ret r` (or `op b a`) with `a` not `b`.
fn site(body: &FnBody, f: &Name, ops: &[(Name, u64)]) -> Option<usize> {
    let n = body.instrs.len();
    if n < 2 {
        return None;
    }
    let (Instr::Vdecl(b, _, Expr::Fap(g, ys)), Instr::Vdecl(r, _, Expr::Fap(op, args))) =
        (&body.instrs[n - 2], &body.instrs[n - 1])
    else {
        return None;
    };
    if g != f || ys.is_empty() || !matches!(body.term, Terminal::Ret(Arg::Var(v)) if v == *r) {
        return None;
    }
    let k = ops.iter().position(|(o, _)| o == op)?;
    match args.as_slice() {
        [Arg::Var(x), Arg::Var(y)] if (x == b) != (y == b) => Some(k),
        _ => None,
    }
}

/// Whether `body` ends in a self tail call, `let b := f ys; ret b`: the entry passes the
/// accumulator on unchanged.
fn tail_site(body: &FnBody, f: &Name) -> bool {
    matches!(
        (body.instrs.last(), &body.term),
        (Some(Instr::Vdecl(b, _, Expr::Fap(g, ys))), Terminal::Ret(Arg::Var(v)))
            if g == f && !ys.is_empty() && b == v
    )
}

/// Whether every `ret` of `body` can take the accumulator, recording the operation of the ends
/// that combine a self call (`found`; all must agree).
fn sites(body: &FnBody, f: &Name, ops: &[(Name, u64)], found: &mut Option<usize>) -> bool {
    for i in &body.instrs {
        if let Instr::Jdecl(_, _, b) = i
            && !sites(b, f, ops, found)
        {
            return false;
        }
    }
    if tail_site(body, f) {
        return true;
    }
    if let Some(k) = site(body, f, ops) {
        if found.is_some_and(|j| j != k) {
            return false;
        }
        *found = Some(k);
        return true;
    }
    match &body.term {
        Terminal::Ret(Arg::Var(_)) | Terminal::Jmp(..) | Terminal::Unreachable => true,
        Terminal::Ret(Arg::Erased) => false,
        Terminal::Case { alts, .. } => alts.iter().all(|a| sites(a.body(), f, ops, found)),
    }
}

/// `body` in the internal entry: a combined self call's end a jump with the accumulator combined,
/// any other `ret v` returning `op acc v`.
fn rewrite(
    body: &FnBody,
    f: &Name,
    entry: &Name,
    op: &Name,
    ty: &IrType,
    acc: VarId,
    next: &mut VarId,
) -> FnBody {
    let ops = [(op.clone(), 0)];
    let mut instrs: Vec<Instr> = body
        .instrs
        .iter()
        .map(|i| match i {
            Instr::Jdecl(j, ps, b) => {
                Instr::Jdecl(*j, ps.clone(), rewrite(b, f, entry, op, ty, acc, next))
            }
            other => other.clone(),
        })
        .collect();
    if tail_site(body, f) {
        let n = instrs.len();
        let Instr::Vdecl(b, _, Expr::Fap(_, mut ys)) = instrs[n - 1].clone() else {
            unreachable!()
        };
        ys.push(Arg::Var(acc));
        instrs[n - 1] = Instr::Vdecl(b, ty.clone(), Expr::Fap(entry.clone(), ys));
        return FnBody {
            instrs,
            term: body.term.clone(),
        };
    }
    if site(body, f, &ops).is_some() {
        let n = instrs.len();
        let (Instr::Vdecl(b, _, Expr::Fap(_, ys)), Instr::Vdecl(r, _, Expr::Fap(_, args))) =
            (instrs[n - 2].clone(), instrs[n - 1].clone())
        else {
            unreachable!()
        };
        let a = match args.as_slice() {
            [Arg::Var(x), y] if *x == b => y.clone(),
            [x, _] => x.clone(),
            _ => unreachable!(),
        };
        let combined = *next;
        *next += 1;
        let mut call = ys;
        call.push(Arg::Var(combined));
        instrs.truncate(n - 2);
        instrs.push(Instr::Vdecl(
            combined,
            ty.clone(),
            Expr::Fap(op.clone(), vec![Arg::Var(acc), a]),
        ));
        instrs.push(Instr::Vdecl(r, ty.clone(), Expr::Fap(entry.clone(), call)));
        return FnBody {
            instrs,
            term: body.term.clone(),
        };
    }
    let term = match &body.term {
        Terminal::Ret(Arg::Var(v)) => {
            let w = *next;
            *next += 1;
            instrs.push(Instr::Vdecl(
                w,
                ty.clone(),
                Expr::Fap(op.clone(), vec![Arg::Var(acc), Arg::Var(*v)]),
            ));
            Terminal::Ret(Arg::Var(w))
        }
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid: tid.clone(),
            x: *x,
            x_ty: x_ty.clone(),
            alts: alts
                .iter()
                .map(|a| match a {
                    Alt::Ctor(c, b) => {
                        Alt::Ctor(c.clone(), rewrite(b, f, entry, op, ty, acc, next))
                    }
                    Alt::Default(b) => Alt::Default(rewrite(b, f, entry, op, ty, acc, next)),
                })
                .collect(),
        },
        other => other.clone(),
    };
    FnBody { instrs, term }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn param(x: VarId, ty: IrType) -> Param {
        Param {
            x,
            borrow: true,
            ty,
        }
    }

    /// `check : Tree → UInt32`, as Lean's IR has it: `nil → 0`, `node l r → 1 + check l + check r`.
    fn check() -> Decl {
        let f = Name::from_dotted("T.check");
        let add = Name::from_dotted("UInt32.add");
        let node = FnBody {
            instrs: vec![
                Instr::Vdecl(3, IrType::TObject, Expr::Proj(0, 1)),
                Instr::Vdecl(4, IrType::TObject, Expr::Proj(1, 1)),
                Instr::Vdecl(
                    5,
                    IrType::UInt32,
                    Expr::Lit(LitVal::Num(Nat::Small(1)), LitObj(0)),
                ),
                Instr::Vdecl(6, IrType::UInt32, Expr::Fap(f.clone(), vec![Arg::Var(3)])),
                Instr::Vdecl(
                    7,
                    IrType::UInt32,
                    Expr::Fap(add.clone(), vec![Arg::Var(5), Arg::Var(6)]),
                ),
                Instr::Vdecl(8, IrType::UInt32, Expr::Fap(f.clone(), vec![Arg::Var(4)])),
                Instr::Vdecl(
                    9,
                    IrType::UInt32,
                    Expr::Fap(add, vec![Arg::Var(7), Arg::Var(8)]),
                ),
            ],
            term: Terminal::Ret(Arg::Var(9)),
        };
        let nil = FnBody {
            instrs: vec![Instr::Vdecl(
                2,
                IrType::UInt32,
                Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj(0)),
            )],
            term: Terminal::Ret(Arg::Var(2)),
        };
        let ctor = |n: &str, cidx, size| CtorInfo {
            name: Name::from_dotted(n),
            cidx,
            size,
            usize: 0,
            ssize: 0,
        };
        Decl::Fdecl {
            name: f,
            params: vec![param(1, IrType::TObject)],
            ty: IrType::UInt32,
            body: FnBody {
                instrs: vec![],
                term: Terminal::Case {
                    tid: Name::from_dotted("Tree"),
                    x: 1,
                    x_ty: IrType::TObject,
                    alts: vec![
                        Alt::Ctor(ctor("Tree.nil", 0, 0), nil),
                        Alt::Ctor(ctor("Tree.node", 1, 2), node),
                    ],
                },
            },
            info: DeclInfo {
                max_var: 9,
                ..Default::default()
            },
        }
    }

    /// spec 046 FR11: a tree fold's entry carries the sum: its last self call combined by
    /// `UInt32.add` becomes a call of the entry itself (a self tail call, so a jump) with the
    /// accumulator added, its other self call stays, a self tail call passes the accumulator on,
    /// and its `ret 0` returns `acc + 0`; the identity of `add` is 0. A function whose recursion
    /// combines nothing, or ends otherwise, has no plan.
    #[test]
    fn a_tree_folds_last_call_carries_the_accumulator() {
        let p = plan(&check()).expect("a plan");
        assert_eq!(p.identity, 0);
        let Decl::Fdecl {
            name, params, body, ..
        } = &p.entry
        else {
            unreachable!()
        };
        assert_eq!(name, &Name::from_dotted("T.check_slean_acc"));
        assert_eq!(params.len(), 2);
        let acc = params[1].x;
        let Terminal::Case { alts, .. } = &body.term else {
            panic!("{body:?}")
        };
        let nil = alts[0].body();
        assert!(matches!(
            &nil.instrs[1],
            Instr::Vdecl(_, _, Expr::Fap(op, args))
                if op == &Name::from_dotted("UInt32.add") && args[0] == Arg::Var(acc)
        ));
        let node = alts[1].body();
        let n = node.instrs.len();
        assert!(matches!(
            &node.instrs[n - 1],
            Instr::Vdecl(9, _, Expr::Fap(g, args)) if g == name && args.len() == 2
        ));
        assert!(matches!(
            &node.instrs[n - 2],
            Instr::Vdecl(_, _, Expr::Fap(op, args))
                if op == &Name::from_dotted("UInt32.add") && args == &vec![Arg::Var(acc), Arg::Var(7)]
        ));
        // the first self call stays a call of the function
        assert!(node.instrs.iter().any(|i| matches!(
            i,
            Instr::Vdecl(6, _, Expr::Fap(g, _)) if g == &Name::from_dotted("T.check")
        )));
        // a self tail call (`ret (check l)`) passes the accumulator on unchanged
        let mut tail = check();
        if let Decl::Fdecl { body, .. } = &mut tail
            && let Terminal::Case { alts, .. } = &mut body.term
            && let Alt::Ctor(_, node) = &mut alts[1]
        {
            node.instrs.truncate(4);
            node.term = Terminal::Ret(Arg::Var(6));
        }
        // (a function whose every self call is a tail call combines none: no plan)
        assert!(plan(&tail).is_none());
        let mut both = check();
        if let Decl::Fdecl { body, .. } = &mut both
            && let Terminal::Case { alts, .. } = &mut body.term
        {
            let Alt::Ctor(c, node) = alts[1].clone() else {
                unreachable!()
            };
            let mut t = node.clone();
            t.instrs.truncate(4);
            t.term = Terminal::Ret(Arg::Var(6));
            alts.push(Alt::Ctor(CtorInfo { cidx: 2, ..c }, t));
        }
        let p = plan(&both).expect("a plan");
        let Decl::Fdecl {
            name, params, body, ..
        } = &p.entry
        else {
            unreachable!()
        };
        let Terminal::Case { alts, .. } = &body.term else {
            unreachable!()
        };
        assert!(matches!(
            alts[2].body().instrs.last(),
            Some(Instr::Vdecl(6, _, Expr::Fap(g, args)))
                if g == name && args.last() == Some(&Arg::Var(params[1].x))
        ));
        // `ret (check l) - 1`: no operation of the five, no plan
        let mut other = check();
        if let Decl::Fdecl { body, .. } = &mut other
            && let Terminal::Case { alts, .. } = &mut body.term
            && let Alt::Ctor(_, node) = &mut alts[1]
            && let Some(Instr::Vdecl(_, _, Expr::Fap(op, _))) = node.instrs.last_mut()
        {
            *op = Name::from_dotted("UInt32.sub");
        }
        assert!(plan(&other).is_none());
    }
}
