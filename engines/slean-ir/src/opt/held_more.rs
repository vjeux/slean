//! Code that holds some of its objects once more than it has to, by chance (`SLEAN_DEBUG=held-more`, spec 048 FR22).
//!
//! What a function gives doesn't go by whether something else holds what it's given: whoever changes an object makes a copy then. [`super::take`] relies on that of
//! C's functions, too, where nobody can prove it. Here a function counts one of its objects before an instruction and releases it some instructions later, so
//! what runs meanwhile finds it shared; a program that's compiled so has to print what it prints otherwise.

#![forbid(unsafe_code)]

use crate::code::FxSet;
use crate::types::{Arg, Decl, Expr, FnBody, Instr, Terminal, VarId};
use slean_base::random::Random;

/// One of how many instructions is one that something is held for.
const ONE_OF: u32 = 6;

/// The variables that the code asks about or changes in place, which have to be held once then.
fn changed(b: &FnBody, out: &mut FxSet<VarId>) {
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::IsShared(x) | Expr::Reset(_, x) | Expr::Reuse(x, ..))
            | Instr::Set(x, ..)
            | Instr::SetTag(x, _)
            | Instr::USet(x, ..)
            | Instr::SSet(x, ..)
            | Instr::Del(x) => _ = out.insert(*x),
            Instr::Jdecl(_, _, b) => changed(b, out),
            Instr::Vdecl(..) | Instr::Inc { .. } | Instr::Dec { .. } => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        alts.iter().for_each(|a| changed(a.body(), out));
    }
}

struct More {
    by: Random,
    /// The objects that may be counted at any place where they are.
    objects: FxSet<VarId>,
    not: FxSet<VarId>,
    held: usize,
}

impl More {
    fn body(&mut self, b: &mut FnBody) {
        for i in &mut b.instrs {
            match i {
                Instr::Vdecl(x, t, _) if t.is_obj() && !self.not.contains(x) => {
                    self.objects.insert(*x);
                }
                Instr::Jdecl(_, ps, b) => {
                    let of = ps
                        .iter()
                        .filter(|p| p.ty.is_obj() && !self.not.contains(&p.x));
                    self.objects.extend(of.map(|p| p.x));
                    self.body(b);
                }
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &mut b.term {
            alts.iter_mut().for_each(|a| self.body(a.body_mut()));
        }
        // (a call right before the return may be the next turn of a loop, which has to leave the frame)
        let returns = matches!(b.term, Terminal::Ret(_)) && !b.instrs.is_empty();
        let end = b.instrs.len() - usize::from(returns);
        for k in (0..end).rev() {
            let Instr::Vdecl(_, _, Expr::Fap(_, ys) | Expr::Ap(_, ys) | Expr::Ctor(_, ys)) =
                &b.instrs[k]
            else {
                continue;
            };
            let objects = |y: &Arg| match y {
                Arg::Var(y) if self.objects.contains(y) => Some(*y),
                _ => None,
            };
            let ys: Vec<VarId> = ys.iter().filter_map(objects).collect();
            if ys.is_empty() || self.by.below(ONE_OF) != 0 {
                continue;
            }
            let x = *self.by.pick(&ys);
            let (n, check, persistent) = (1, true, false);
            let until = k + 1 + self.by.below(end - k);
            let release = Instr::Dec {
                x,
                n,
                check,
                persistent,
            };
            b.instrs.insert(until, release);
            let count = Instr::Inc {
                x,
                n,
                check,
                persistent,
            };
            b.instrs.insert(k, count);
            self.held += 1;
        }
    }
}

/// `d` with that, and at how many places: which ones goes by its code alone, so the same function gets the same.
pub fn held_more(d: &Decl) -> Option<(Decl, usize)> {
    let code = slean_base::hash::fnv1a(slean_base::hash::FNV1A_OFFSET, d.to_string().as_bytes());
    let mut d = d.clone();
    let Decl::Fdecl { params, body, .. } = &mut d else {
        return None;
    };
    let mut not = FxSet::default();
    changed(body, &mut not);
    let objects = params
        .iter()
        .filter(|p| p.ty.is_obj() && !not.contains(&p.x));
    let mut more = More {
        by: Random::new(code),
        objects: objects.map(|p| p.x).collect(),
        not,
        held: 0,
    };
    more.body(body);
    (more.held > 0).then_some((d, more.held))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name::Name;
    use crate::opt::own::{self, Sig};
    use crate::types::{DeclInfo, IrType, Param};
    use std::rc::Rc;

    /// spec 048 FR22: whichever objects are held once more, they are released again on every way, never before they're counted or after they have been given away; nothing is
    /// done behind a call right before the return. Another function's code holds others, and the same code the same.
    #[test]
    fn what_is_held_once_more_is_let_go_of() {
        let param = |x| Param {
            x,
            borrow: x == 2,
            ty: IrType::Object,
        };
        let put = |z, f: &str, ys: &[VarId]| {
            let ys = ys.iter().map(|y| Arg::Var(*y)).collect();
            Instr::Vdecl(z, IrType::Object, Expr::Fap(Name::from_dotted(f), ys))
        };
        // T.f0 x_1 @&x_2 := x_3 := T.f x_1 x_2; x_4 := T.f x_3 x_2; x_5 := T.f x_4 x_2; … ret x_9
        let mut instrs: Vec<Instr> = (3..9)
            .map(|z| put(z, "T.f", &[z - 1 - VarId::from(z == 3), 2]))
            .collect();
        instrs.push(put(9, "T.f", &[8, 2]));
        let function = |n: u32| Decl::Fdecl {
            name: Name::from_dotted(&format!("T.f{n}")),
            params: vec![param(1), param(2)],
            ty: IrType::Object,
            body: FnBody {
                instrs: instrs.clone(),
                term: Terminal::Ret(Arg::Var(9)),
            },
            info: DeclInfo::default(),
        };
        let sigs = |_: &Name| {
            Some(Rc::new(Sig {
                params: vec![param(1), param(2)],
                untouched: Vec::new(),
                c: false,
                ret: IrType::Object,
                held: Vec::new(),
                held_ret: false,
                element: None,
                on_array: None,
                c_fn: None,
                counted: false,
            }))
        };
        let certified = |d: &Decl| own::certify(d, &Default::default(), &sigs).map(drop);
        let mut held = std::collections::BTreeSet::new();
        for d in (0..200).map(function) {
            assert_eq!(certified(&d), Ok(()));
            let Some((new, n)) = held_more(&d) else {
                continue;
            };
            assert_eq!(certified(&new), Ok(()), "{new}");
            let Decl::Fdecl { body, .. } = &new else {
                unreachable!()
            };
            let counts = body
                .instrs
                .iter()
                .filter(|i| matches!(i, Instr::Inc { .. }));
            assert_eq!((counts.count(), body.instrs.len()), (n, 7 + 2 * n));
            assert!(
                matches!(&body.instrs[..], [.., Instr::Vdecl(9, ..)]),
                "{new}"
            );
            let again = held_more(&d).map(|m| m.0.to_string());
            assert_eq!(again, Some(new.to_string()));
            held.insert(
                new.to_string()
                    .split_once(":=")
                    .map(|(_, code)| code.to_string()),
            );
        }
        assert!(held.len() > 20, "{}", held.len());
    }
}
