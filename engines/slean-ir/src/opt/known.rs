//! spec 046 FR16: what a `case` has found out isn't made as a number.
//!
//! Lean's compiler writes `if a == b then … else false` as `case x of | false → ret x | true → …`: the variable is read where
//! the `case` has said what it is, so the comparison's answer has to be made as a number for that alone. Here the alternative
//! for the number `k` reads a variable of its own, bound to `k`, and a comparison that only the `case` asks is a jump.
//!
//! This only proposes: what it makes is compared with what it was made of, and is compiled only where a check proved in Lean
//! says that both do the same (spec 048).

#![forbid(unsafe_code)]

use crate::code::FxSet;
use crate::rename::{Numbers, Rename};
use crate::types::{
    Alt, Arg, Decl, Expr, FnBody, Instr, IrType, LitObj, LitVal, Nat, Terminal, VarId,
};

/// `d` where each alternative of a `case` that names a number reads that number, if one reads the variable. `is_bool`: whether a
/// function gives 0 or 1 and nothing else, by the instructions that this compiler has for it.
pub fn known(d: &Decl, is_bool: &dyn Fn(&crate::name::Name) -> bool) -> Option<Decl> {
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
    let mut cx = Cx {
        numbers: Numbers::after(params, body),
        is_bool,
        bools: FxSet::default(),
        shared: FxSet::default(),
        changed: false,
    };
    let body = cx.alternatives(body);
    cx.changed.then(|| Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body,
        info: cx.numbers.note(info),
    })
}

struct Cx<'a> {
    numbers: Numbers,
    is_bool: &'a dyn Fn(&crate::name::Name) -> bool,
    /// The variables that a comparison made.
    bools: FxSet<VarId>,
    /// Those that say whether somebody else holds an object: [`super::loops`] follows their answers itself, by the variable.
    shared: FxSet<VarId>,
    changed: bool,
}

/// The types of the numbers that this is about: those of an enumeration.
fn is_small(t: &IrType) -> bool {
    matches!(t, IrType::UInt8 | IrType::UInt16 | IrType::UInt32)
}

/// Whether `b` reads `x`.
fn reads(b: &FnBody, x: VarId) -> bool {
    let of = |a: &Arg| *a == Arg::Var(x);
    b.instrs.iter().any(|i| match i {
        Instr::Jdecl(_, _, jb) => reads(jb, x),
        i => {
            let mut is = false;
            i.clone().each_use(&mut |a| is |= of(a));
            is
        }
    }) || match &b.term {
        Terminal::Case { x: y, alts, .. } => *y == x || alts.iter().any(|a| reads(a.body(), x)),
        Terminal::Ret(a) => of(a),
        Terminal::Jmp(_, ys) => ys.iter().any(of),
        Terminal::Unreachable => false,
    }
}

impl Cx<'_> {
    /// `b` where each alternative that names a number reads a variable of its own for it.
    fn alternatives(&mut self, b: &FnBody) -> FnBody {
        let mut instrs = Vec::with_capacity(b.instrs.len());
        for i in &b.instrs {
            instrs.push(match i {
                Instr::Jdecl(j, ps, jb) => Instr::Jdecl(*j, ps.clone(), self.alternatives(jb)),
                i => {
                    match i {
                        Instr::Vdecl(x, _, Expr::Fap(f, _)) if (self.is_bool)(f) => {
                            _ = self.bools.insert(*x)
                        }
                        Instr::Vdecl(x, _, Expr::IsShared(_)) => _ = self.shared.insert(*x),
                        _ => {}
                    }
                    i.clone()
                }
            });
        }
        let term = match &b.term {
            Terminal::Case { tid, x, x_ty, alts } => {
                let last = alts.len() - 1;
                // (a `Bool` that C code gave may hold another byte, for which the last alternative runs where none is named)
                let is_named = |k: usize, c: u32| match tid.last && k == last {
                    false => true,
                    true => self.bools.contains(x) && c <= 1 && alts.len() == 2,
                };
                let named: Vec<bool> = alts
                    .iter()
                    .enumerate()
                    .map(|(k, a)| match a {
                        Alt::Ctor(c, _) => {
                            is_small(x_ty)
                                && !c.is_ref()
                                && !self.shared.contains(x)
                                && is_named(k, c.cidx)
                        }
                        Alt::Default(_) => false,
                    })
                    .collect();
                let alts = alts
                    .iter()
                    .zip(named)
                    .map(|(a, named)| match a {
                        Alt::Ctor(c, ab) => {
                            let ab = self.alternatives(ab);
                            Alt::Ctor(
                                c.clone(),
                                match named && reads(&ab, *x) {
                                    false => ab,
                                    true => {
                                        self.changed = true;
                                        let y = self.numbers.var();
                                        let mut ab = Rename::in_place([(*x, y)]).body(&ab);
                                        ab.instrs.insert(
                                            0,
                                            Instr::Vdecl(
                                                y,
                                                x_ty.clone(),
                                                Expr::Lit(
                                                    LitVal::Num(Nat::Small(c.cidx.into())),
                                                    LitObj(0),
                                                ),
                                            ),
                                        );
                                        ab
                                    }
                                },
                            )
                        }
                        Alt::Default(ab) => Alt::Default(self.alternatives(ab)),
                    })
                    .collect();
                Terminal::Case {
                    tid: tid.clone(),
                    x: *x,
                    x_ty: x_ty.clone(),
                    alts,
                }
            }
            t => t.clone(),
        };
        FnBody { instrs, term }
    }
}
