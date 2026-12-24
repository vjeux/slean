//! spec 046 FR13: counting constants. In an executable, every constant of the unit is
//! persistent (`m_rc` 0): a ground constant is laid out so, a computed one is marked by
//! `lean_obj_once_cold` when its once cell computes it, an `[init]` one by the module's
//! initializer. An `inc` or `dec` of a variable bound to a read of one does nothing at run time,
//! and Lean's C backend emits none (its RC insertion marks every global constant's variable
//! persistent, and `emitInc`/`emitDec` run `unless persistent`). They are dropped from the bodies
//! as compiled, whatever the passes before rewrote, by what binds each variable there. Executables
//! only: a library reads some constants through the session (spec 044 OQ1), whose values are held
//! until it ends, not persistent, and are counted.

use crate::code::FxSet;
use crate::name::Name;
use crate::types::*;

/// `d` without the `inc`s and `dec`s of variables bound to reads of constants `persistent` says
/// are persistent, if it has any.
pub fn drop_rc(d: &Decl, persistent: &dyn Fn(&Name) -> bool) -> Option<Decl> {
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
    let mut constants = FxSet::default();
    bound_to_constants(body, persistent, &mut constants);
    if constants.is_empty() {
        return None;
    }
    let mut changed = false;
    let body = without_rc(body, &constants, &mut changed);
    changed.then(|| Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body,
        info: info.clone(),
    })
}

fn bound_to_constants(b: &FnBody, persistent: &dyn Fn(&Name) -> bool, out: &mut FxSet<VarId>) {
    for i in &b.instrs {
        match i {
            Instr::Vdecl(x, _, Expr::Fap(c, args)) if args.is_empty() && persistent(c) => {
                out.insert(*x);
            }
            Instr::Jdecl(_, _, jb) => bound_to_constants(jb, persistent, out),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            bound_to_constants(a.body(), persistent, out);
        }
    }
}

fn without_rc(b: &FnBody, constants: &FxSet<VarId>, changed: &mut bool) -> FnBody {
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for i in &b.instrs {
        match i {
            Instr::Inc { x, .. } | Instr::Dec { x, .. } if constants.contains(x) => *changed = true,
            Instr::Jdecl(j, ps, jb) => instrs.push(Instr::Jdecl(
                *j,
                ps.clone(),
                without_rc(jb, constants, changed),
            )),
            other => instrs.push(other.clone()),
        }
    }
    let term = match &b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid: tid.clone(),
            x: *x,
            x_ty: x_ty.clone(),
            alts: alts
                .iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => Alt::Ctor(c.clone(), without_rc(ab, constants, changed)),
                    Alt::Default(ab) => Alt::Default(without_rc(ab, constants, changed)),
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

    /// spec 046 FR13: the counting of a variable bound to a persistent constant's read is
    /// dropped, the counting of other variables kept, in every branch.
    #[test]
    fn only_the_counting_of_constants_is_dropped() {
        let k = Name::from_dotted("leaf._closed_0");
        let inc = |x| Instr::Inc {
            x,
            n: 1,
            check: true,
            persistent: false,
        };
        let dec = |x| Instr::Dec {
            x,
            n: 1,
            check: true,
            persistent: false,
        };
        let node = CtorInfo {
            name: Name::from_dotted("Tree.node"),
            cidx: 1,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        let body = FnBody {
            instrs: vec![Instr::Vdecl(
                2,
                IrType::Object,
                Expr::Fap(k.clone(), vec![]),
            )],
            term: Terminal::Case {
                tid: Name::from_dotted("UInt8").into(),
                x: 1,
                x_ty: IrType::UInt8,
                alts: vec![
                    Alt::Default(FnBody {
                        instrs: vec![inc(2)],
                        term: Terminal::Ret(Arg::Var(2)),
                    }),
                    Alt::Default(FnBody {
                        instrs: vec![
                            inc(2),
                            Instr::Vdecl(
                                3,
                                IrType::Object,
                                Expr::Ctor(node, vec![Arg::Var(2), Arg::Var(2)]),
                            ),
                            inc(3),
                            dec(3),
                        ],
                        term: Terminal::Ret(Arg::Var(3)),
                    }),
                ],
            },
        };
        let d = Decl::Fdecl {
            name: Name::from_dotted("leaf"),
            params: vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::UInt8,
            }],
            ty: IrType::Object,
            body,
            info: Default::default(),
        };
        let Some(Decl::Fdecl { body, .. }) = drop_rc(&d, &|c| *c == k) else {
            panic!("the constant's counting dropped");
        };
        let Terminal::Case { alts, .. } = &body.term else {
            panic!("a case")
        };
        assert!(alts[0].body().instrs.is_empty());
        assert_eq!(
            alts[1].body().instrs.len(),
            3,
            "the node's own inc and dec kept"
        );
        assert!(drop_rc(&d, &|_| false).is_none());
    }
}
