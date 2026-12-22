//! Copies of a function damaged on purpose, for the comparison of the checks in Rust with the proved
//! ones: a check that says yes to all of them checks nothing, and one that differs from Lean's on any
//! is not the one proved.

#![forbid(unsafe_code)]

use crate::types::{Alt, CtorInfo, Expr, FnBody, Instr, JoinPointId, Terminal};

/// `i` changed in a way that types: what stands for it instead.
fn changed(i: &Instr) -> Vec<Vec<Instr>> {
    let one = |e: Expr| match i {
        Instr::Vdecl(x, t, _) => vec![Instr::Vdecl(*x, t.clone(), e)],
        _ => vec![i.clone()],
    };
    match i {
        Instr::Jdecl(j, ps, b) => copies(b)
            .into_iter()
            .map(|b| vec![Instr::Jdecl(*j, ps.clone(), b)])
            .collect(),
        Instr::Vdecl(_, _, Expr::Ctor(c, ys)) if ys.len() > 1 && ys[0] != ys[1] => {
            let mut ys = ys.clone();
            ys.swap(0, 1);
            vec![one(Expr::Ctor(c.clone(), ys))]
        }
        Instr::Vdecl(_, _, Expr::Reuse(x, c, tag, ys)) => {
            // a new cell instead; other fields; another layout of the same size; another constructor
            let mut out = vec![one(Expr::Ctor(c.clone(), ys.clone()))];
            let mut with = |c: CtorInfo, ys| out.push(one(Expr::Reuse(*x, c, *tag, ys)));
            if ys.len() > 1 && ys[0] != ys[1] {
                let mut ys = ys.clone();
                ys.swap(0, 1);
                with(c.clone(), ys);
            }
            if c.size > 0 {
                let other = CtorInfo {
                    size: c.size - 1,
                    usize: c.usize + 1,
                    ..c.clone()
                };
                with(other, ys.clone());
            }
            let other = CtorInfo {
                cidx: c.cidx + 1,
                ..c.clone()
            };
            with(other, ys.clone());
            out
        }
        Instr::Vdecl(..) => Vec::new(),
        // left out, or done twice
        i => vec![Vec::new(), vec![i.clone(), i.clone()]],
    }
}

/// `b` with the join point `j` called `to`, one of its others.
fn renamed(b: &FnBody, j: JoinPointId, to: JoinPointId) -> FnBody {
    let mut b = b.clone();
    for i in &mut b.instrs {
        if let Instr::Jdecl(k, _, jb) = i {
            *jb = renamed(jb, j, to);
            if *k == j {
                *k = to;
            }
        }
    }
    match &mut b.term {
        Terminal::Case { alts, .. } => {
            for a in alts {
                let (Alt::Ctor(_, ab) | Alt::Default(ab)) = a;
                *ab = renamed(ab, j, to);
            }
        }
        Terminal::Jmp(k, _) if *k == j => *k = to,
        _ => {}
    }
    b
}

/// `b` with two join points of one number, for some pairs.
pub(super) fn ambiguous(b: &FnBody, joins: &[JoinPointId]) -> Vec<FnBody> {
    let pairs = joins.windows(2);
    pairs.map(|p| renamed(b, p[1], p[0])).collect()
}

/// Every copy of `b` with one instruction changed, left out, doubled, or in its neighbour's place.
pub(super) fn copies(b: &FnBody) -> Vec<FnBody> {
    let mut out = Vec::new();
    for (k, i) in b.instrs.iter().enumerate() {
        for new in changed(i) {
            let mut b = b.clone();
            b.instrs.splice(k..=k, new);
            out.push(b);
        }
        if k + 1 < b.instrs.len() && *i != b.instrs[k + 1] {
            let mut b = b.clone();
            b.instrs.swap(k, k + 1);
            out.push(b);
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for (k, a) in alts.iter().enumerate() {
            let (Alt::Ctor(_, ab) | Alt::Default(ab)) = a;
            for ab in copies(ab) {
                let mut b = b.clone();
                if let Terminal::Case { alts, .. } = &mut b.term {
                    let (Alt::Ctor(_, to) | Alt::Default(to)) = &mut alts[k];
                    *to = ab;
                }
                out.push(b);
            }
        }
    }
    out
}
