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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name::Name;
    use crate::types::{CtorInfo, DeclInfo, Param};

    /// `x : Bool` by `made`, then `case x of | false → … | true → …`, each alternative returning `x`.
    fn returned(made: Option<Expr>, last: bool) -> Decl {
        let ret = |x| FnBody {
            instrs: Vec::new(),
            term: Terminal::Ret(Arg::Var(x)),
        };
        let ctor = |name: &str, cidx| CtorInfo {
            name: Name::from_dotted(name),
            cidx,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let mut of: crate::types::CaseOf = Name::from_dotted("UInt8").into();
        of.last = last;
        let object = |x, ty| Param {
            x,
            borrow: true,
            ty,
        };
        let mut params = vec![object(1, IrType::Object), object(2, IrType::Object)];
        if made.is_none() {
            params.push(object(3, IrType::UInt8));
        }
        Decl::Fdecl {
            name: Name::from_dotted("M.f"),
            params,
            ty: IrType::UInt8,
            body: FnBody {
                instrs: made
                    .map(|e| Instr::Vdecl(3, IrType::UInt8, e))
                    .into_iter()
                    .collect(),
                term: Terminal::Case {
                    tid: of,
                    x: 3,
                    x_ty: IrType::UInt8,
                    alts: vec![
                        Alt::Ctor(ctor("Bool.false", 0), ret(3)),
                        Alt::Ctor(ctor("Bool.true", 1), ret(3)),
                    ],
                },
            },
            info: DeclInfo::default(),
        }
    }

    /// What each alternative of `d`'s `case` returns: the number that it reads, none where it reads the variable that the `case` is on.
    fn told(d: &Decl) -> Vec<Option<u64>> {
        let is_bool = |f: &Name| *f == Name::from_dotted("Nat.decEq");
        let new = known(d, &is_bool);
        let Decl::Fdecl { body, .. } = new.as_ref().unwrap_or(d) else {
            panic!("a function")
        };
        let Terminal::Case { alts, .. } = &body.term else {
            panic!("a case")
        };
        let told = alts
            .iter()
            .map(|a| match (&*a.body().instrs, &a.body().term) {
                ([], Terminal::Ret(Arg::Var(3))) => None,
                (
                    [Instr::Vdecl(y, IrType::UInt8, Expr::Lit(LitVal::Num(Nat::Small(k)), _))],
                    Terminal::Ret(Arg::Var(z)),
                ) if y == z && *y > 3 => Some(*k as u64),
                other => panic!("{other:?}"),
            });
        let told: Vec<_> = told.collect();
        assert_eq!(new.is_some(), told.iter().any(Option::is_some));
        told
    }

    fn call(f: &str) -> Option<Expr> {
        let args = vec![Arg::Var(1), Arg::Var(2)];
        Some(Expr::Fap(Name::from_dotted(f), args))
    }

    /// spec 046 FR16: an alternative reads the number that it's for, the last one too where a comparison has made the value.
    #[test]
    fn an_alternative_reads_the_number_that_it_is_for() {
        for last in [false, true] {
            assert_eq!(told(&returned(call("Nat.decEq"), last)), [Some(0), Some(1)]);
        }
    }

    /// spec 046 FR16, spec 015 FR40: a `Bool` that C code gives may be 4, and the last alternative takes it. So what a function
    /// that's no comparison gives, or a parameter, is known in the others alone; and in none where the `case` ends there.
    #[test]
    fn a_byte_that_c_code_gave_is_known_in_no_last_alternative() {
        for made in [call("M.flag"), None] {
            assert_eq!(told(&returned(made.clone(), true)), [Some(0), None]);
            // (a value that none names ends the function: each alternative has its number)
            assert_eq!(told(&returned(made, false)), [Some(0), Some(1)]);
        }
    }

    /// spec 046 FR16: whether somebody else holds an object, the loops' pass follows by the variable itself.
    #[test]
    fn an_answer_about_sharing_stays_as_it_is() {
        for last in [false, true] {
            assert_eq!(told(&returned(Some(Expr::IsShared(1)), last)), [None, None]);
        }
    }

    /// spec 046 FR16: an alternative inside of an alternative, and one in a join point, read their own numbers; an object and the
    /// default alternative none.
    #[test]
    fn each_case_is_known_in_its_own_alternatives() {
        let is_bool = |f: &Name| *f == Name::from_dotted("Nat.decEq");
        let Decl::Fdecl {
            name,
            params,
            ty,
            body,
            info,
        } = returned(call("Nat.decEq"), true)
        else {
            panic!("a function")
        };
        let f = |body| Decl::Fdecl {
            name: name.clone(),
            params: params.clone(),
            ty: ty.clone(),
            body,
            info: info.clone(),
        };
        let numbers = |b: &FnBody| format!("{b:?}").matches("Small(").count();
        let of = |b: FnBody| {
            let new = known(&f(b), &is_bool);
            new.map_or(0, |d| match d {
                Decl::Fdecl { body, .. } => numbers(&body),
                Decl::Extern { .. } => panic!("a function"),
            })
        };
        assert_eq!(of(body.clone()), 2);
        // the same `case` again within the first alternative, on the value that's known there already: nothing reads it twice
        let mut within = body.clone();
        if let Terminal::Case { alts, .. } = &mut within.term {
            alts[0] = match &alts[0] {
                Alt::Ctor(c, _) => Alt::Ctor(
                    c.clone(),
                    FnBody {
                        instrs: Vec::new(),
                        term: body.term.clone(),
                    },
                ),
                a => a.clone(),
            };
        }
        assert_eq!(of(within), 4);
        let mut joined = body.clone();
        joined.instrs.push(Instr::Jdecl(
            1,
            Vec::new(),
            FnBody {
                instrs: Vec::new(),
                term: body.term.clone(),
            },
        ));
        joined.term = Terminal::Jmp(1, Vec::new());
        assert_eq!(of(joined), 2);
        let mut default = body.clone();
        if let Terminal::Case { alts, .. } = &mut default.term {
            alts[1] = Alt::Default(alts[1].body().clone());
        }
        assert_eq!(of(default), 1);
        let mut object = body;
        if let Terminal::Case { x_ty, .. } = &mut object.term {
            *x_ty = IrType::Object;
        }
        assert_eq!(of(object), 0);
    }
}
