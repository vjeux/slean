//! spec 015 FR25: a constructor that a function only reads, releases, and gives to parameters that leave it
//! untouched (spec 015 FR24) lives in the function's stack frame: its header says persistent (`m_rc` 0), so
//! `inc`/`dec` skip it, no callee can take it as exclusive, and nothing frees it. Where the function released
//! it, it releases the fields instead, and says that the object is gone (`del`), which compiles to nothing:
//! from there on the check (spec 048 FR9) lets nobody use it. So another one can have its place ([`places`]).

use crate::code::{FxMap, FxSet};

use super::escape::Promises;
use crate::opt::own::InFrame;
use crate::types::{Alt, Arg, CtorInfo, Decl, Expr, FnBody, Instr, JoinPointId, Terminal, VarId};

/// The largest constructor kept on the stack, in object fields.
const MAX_FIELDS: u32 = 8;

/// Whether an object of constructor `c` may be in the frame: what is made there has room for its object fields alone.
pub(crate) fn fits_frame(c: &CtorInfo) -> bool {
    c.is_ref() && c.usize == 0 && c.ssize == 0 && c.size <= MAX_FIELDS
}

/// `d` with the releases of its stack constructors rewritten, and those constructors' variables with their places;
/// `None` when it has none.
pub(super) fn plan(d: &Decl, s: &Promises) -> Option<(Decl, InFrame)> {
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
    let body = visit(body.clone(), s, &mut found);
    if found.is_empty() {
        return None;
    }
    let mut frame = InFrame::default();
    let (there, mut jumps) = (FxSet::default(), FxMap::default());
    places(&body, &found, there, &mut jumps, &mut frame);
    Some((
        Decl::Fdecl {
            name: name.clone(),
            params: params.clone(),
            ty: ty.clone(),
            body,
            info: info.clone(),
        },
        frame,
    ))
}

/// A place in the frame for each of the constructors `found` that `b` makes: the first one that no object has which is `there` still. `jumps`: what's there where
/// a join point is jumped to. So its body comes behind all that jumps to it: what's declared with it or behind it.
fn places(
    b: &FnBody,
    found: &FxSet<VarId>,
    mut there: FxSet<VarId>,
    jumps: &mut FxMap<JoinPointId, FxSet<VarId>>,
    frame: &mut InFrame,
) {
    let mut joins = Vec::new();
    for i in &b.instrs {
        match i {
            Instr::Vdecl(p, _, Expr::Ctor(..)) if found.contains(p) => {
                let is_free = |place: &u32| there.iter().all(|x| frame[x] != *place);
                let place = (0..).find(is_free).expect("fewer are there");
                frame.insert(*p, place);
                there.insert(*p);
            }
            Instr::Del(p) => drop(there.remove(p)),
            Instr::Jdecl(j, _, jb) => joins.push((j, jb)),
            _ => {}
        }
    }
    match &b.term {
        Terminal::Case { alts, .. } => alts
            .iter()
            .for_each(|a| places(a.body(), found, there.clone(), jumps, frame)),
        Terminal::Jmp(j, _) => jumps.entry(*j).or_default().extend(there),
        Terminal::Ret(_) | Terminal::Unreachable => {}
    }
    for (j, jb) in joins.into_iter().rev() {
        let there = jumps.remove(j).unwrap_or_default();
        places(jb, found, there, jumps, frame);
    }
}

fn visit(b: FnBody, s: &Promises, found: &mut FxSet<VarId>) -> FnBody {
    let mut instrs: Vec<Instr> = Vec::with_capacity(b.instrs.len());
    let mut it = b.instrs.into_iter();
    while let Some(i) = it.next() {
        if let Instr::Vdecl(p, _, Expr::Ctor(c, fields)) = &i
            && fits_frame(c)
        {
            let rest = FnBody {
                instrs: it.as_slice().to_vec(),
                term: b.term.clone(),
            };
            let mut passed = false;
            if uses_ok(&rest, *p, s, &mut passed) && passed {
                found.insert(*p);
                instrs.push(i.clone());
                let rest = release_fields(rest, *p, fields);
                let rest = visit(rest, s, found);
                instrs.extend(rest.instrs);
                return FnBody {
                    instrs,
                    term: rest.term,
                };
            }
        }
        instrs.push(match i {
            Instr::Jdecl(j, ps, jb) => Instr::Jdecl(j, ps, visit(jb, s, found)),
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
                    Alt::Ctor(c, ab) => Alt::Ctor(c, visit(ab, s, found)),
                    Alt::Default(ab) => Alt::Default(visit(ab, s, found)),
                })
                .collect(),
        },
        t => t,
    };
    FnBody { instrs, term }
}

/// Whether every use of `p` in `b` reads it (a projection, a `case`), releases it once, or passes it
/// to a parameter that leaves it untouched; `passed` records whether some call takes it.
fn uses_ok(b: &FnBody, p: VarId, s: &Promises, passed: &mut bool) -> bool {
    let is_p = |a: &Arg| *a == Arg::Var(p);
    for i in &b.instrs {
        let ok = match i {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Fap(f, args) => args.iter().enumerate().all(|(j, a)| {
                    if !is_p(a) {
                        return true;
                    }
                    *passed = true;
                    s.holds(f, j)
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
            Instr::Jdecl(_, _, jb) => uses_ok(jb, p, s, passed),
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
        Terminal::Case { alts, .. } => alts.iter().all(|a| uses_ok(a.body(), p, s, passed)),
        Terminal::Ret(a) => !is_p(a),
        Terminal::Jmp(_, args) => !args.iter().any(is_p),
        Terminal::Unreachable => true,
    }
}

/// `b` with each `dec p` releasing `p`'s fields instead, and `p` gone from there on.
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
                instrs.push(Instr::Del(p));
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
    use crate::name::Name;
    use crate::opt::own;
    use crate::types::{CtorInfo, DeclInfo, IrType, Param};
    use std::sync::Arc;

    /// spec 015 FR25: a pair given only to a parameter that leaves it untouched, then released, is a
    /// stack object whose release releases its fields; given to an unknown function it stays on
    /// the heap. The check says yes to what it is with that, and no to it with the pair not gone.
    #[test]
    fn a_constructor_given_only_to_parameters_that_leave_it_untouched_is_on_the_stack() {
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
        let sig = |untouched| own::Sig {
            params: vec![obj(1, true)],
            untouched,
            c: false,
            ret: IrType::Object,
            held: Vec::new(),
            held_ret: false,
            element: None,
            on_array: None,
            c_fn: None,
            counted: false,
        };
        let is_reader = |f: &Name| *f == Name::from_dotted("M.reader");
        let fns = [reader, Arc::new(main("M.reader"))];
        let s = Promises::of(&fns, &|f| is_reader(f).then(|| sig(Vec::new()).into()));
        let (d, stack) = plan(&main("M.reader"), &s).expect("planned");
        assert_eq!(stack, InFrame::from_iter([(3, 0)]));
        let sigs = |f: &Name| is_reader(f).then(|| sig(vec![true]).into());
        let check = |d: &Decl| own::certify(d, &stack, &sigs).map(drop);
        assert_eq!(check(&d), Ok(()));
        let mut kept = d.clone();
        let (Decl::Fdecl { body, .. }, Decl::Fdecl { body: b, .. }) = (d, &mut kept) else {
            unreachable!()
        };
        assert_eq!(
            &body.instrs[2..],
            &[dec(1), dec(2), Instr::Del(3)],
            "its release releases the fields"
        );
        b.instrs.pop();
        let why = check(&kept).unwrap_err();
        assert_eq!(
            why,
            "an object of the frame is left when the function returns"
        );
        assert!(plan(&main("Other.g"), &s).is_none());
    }
}
