//! Alpha-equivalence of IR bodies: two bodies are the same code when they differ only in the names
//! of the variables and join points they bind. A `case` whose alternatives are the same code (the
//! arms of `count`'s `Add f g | Mul f g | Pow f g`, each with its own variables) then compiles them
//! once (spec 046 FR12).

use std::collections::HashMap;

use crate::types::*;

/// Whether `a` and `b` are the same code up to the names of what they bind; what they use without
/// binding it must be the same variables and join points.
pub fn alpha_eq(a: &FnBody, b: &FnBody) -> bool {
    Renaming::default().body(a, b)
}

/// The bindings matched so far, both ways: a variable or join point bound in `a` stands for one
/// bound in `b`.
#[derive(Default)]
struct Renaming {
    vars: HashMap<VarId, VarId>,
    vars_back: HashMap<VarId, VarId>,
    jps: HashMap<JoinPointId, JoinPointId>,
    jps_back: HashMap<JoinPointId, JoinPointId>,
}

impl Renaming {
    fn var(&self, x: VarId, y: VarId) -> bool {
        match (self.vars.get(&x), self.vars_back.get(&y)) {
            (Some(&m), _) => m == y,
            (None, Some(_)) => false,
            (None, None) => x == y,
        }
    }

    fn jp(&self, j: JoinPointId, k: JoinPointId) -> bool {
        match (self.jps.get(&j), self.jps_back.get(&k)) {
            (Some(&m), _) => m == k,
            (None, Some(_)) => false,
            (None, None) => j == k,
        }
    }

    fn bind(&mut self, x: VarId, y: VarId) -> bool {
        if self.vars.contains_key(&x) || self.vars_back.contains_key(&y) {
            return false;
        }
        self.vars.insert(x, y);
        self.vars_back.insert(y, x);
        true
    }

    fn arg(&self, a: &Arg, b: &Arg) -> bool {
        match (a, b) {
            (Arg::Var(x), Arg::Var(y)) => self.var(*x, *y),
            (Arg::Erased, Arg::Erased) => true,
            _ => false,
        }
    }

    fn args(&self, a: &[Arg], b: &[Arg]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(x, y)| self.arg(x, y))
    }

    fn expr(&self, a: &Expr, b: &Expr) -> bool {
        match (a, b) {
            (Expr::Ctor(c, xs), Expr::Ctor(d, ys)) => c == d && self.args(xs, ys),
            (Expr::Reset(n, x), Expr::Reset(m, y)) => n == m && self.var(*x, *y),
            (Expr::Reuse(x, c, u, xs), Expr::Reuse(y, d, v, ys)) => {
                self.var(*x, *y) && c == d && u == v && self.args(xs, ys)
            }
            (Expr::Proj(i, x), Expr::Proj(j, y)) | (Expr::UProj(i, x), Expr::UProj(j, y)) => {
                i == j && self.var(*x, *y)
            }
            (Expr::SProj(n, o, x), Expr::SProj(m, p, y)) => n == m && o == p && self.var(*x, *y),
            (Expr::Fap(f, xs), Expr::Fap(g, ys)) | (Expr::Pap(f, xs), Expr::Pap(g, ys)) => {
                f == g && self.args(xs, ys)
            }
            (Expr::Ap(x, xs), Expr::Ap(y, ys)) => self.var(*x, *y) && self.args(xs, ys),
            (Expr::Box(t, x), Expr::Box(u, y)) => t == u && self.var(*x, *y),
            (Expr::Unbox(x), Expr::Unbox(y)) | (Expr::IsShared(x), Expr::IsShared(y)) => {
                self.var(*x, *y)
            }
            (Expr::Lit(v, _), Expr::Lit(w, _)) => v == w,
            _ => false,
        }
    }

    fn body(&mut self, a: &FnBody, b: &FnBody) -> bool {
        if a.instrs.len() != b.instrs.len() {
            return false;
        }
        for (i, j) in a.instrs.iter().zip(&b.instrs) {
            let same = match (i, j) {
                (Instr::Vdecl(x, t, e), Instr::Vdecl(y, u, f)) => {
                    t == u && self.expr(e, f) && self.bind(*x, *y)
                }
                (Instr::Jdecl(jx, ps, jb), Instr::Jdecl(jy, qs, kb)) => {
                    if ps.len() != qs.len()
                        || self.jps.contains_key(jx)
                        || self.jps_back.contains_key(jy)
                    {
                        return false;
                    }
                    for (p, q) in ps.iter().zip(qs) {
                        if p.borrow != q.borrow || p.ty != q.ty || !self.bind(p.x, q.x) {
                            return false;
                        }
                    }
                    // The join point's body first, with only its parameters and what is bound
                    // before it in scope; then the join point names itself in what follows.
                    let same = self.body(jb, kb);
                    self.jps.insert(*jx, *jy);
                    self.jps_back.insert(*jy, *jx);
                    same
                }
                (Instr::Set(x, n, a), Instr::Set(y, m, b)) => {
                    self.var(*x, *y) && n == m && self.arg(a, b)
                }
                (Instr::SetTag(x, n), Instr::SetTag(y, m)) => self.var(*x, *y) && n == m,
                (Instr::USet(x, n, v), Instr::USet(y, m, w)) => {
                    self.var(*x, *y) && n == m && self.var(*v, *w)
                }
                (Instr::SSet(x, n, o, v, t), Instr::SSet(y, m, p, w, u)) => {
                    self.var(*x, *y) && n == m && o == p && self.var(*v, *w) && t == u
                }
                (
                    Instr::Inc {
                        x,
                        n,
                        check,
                        persistent,
                    },
                    Instr::Inc {
                        x: y,
                        n: m,
                        check: c,
                        persistent: p,
                    },
                )
                | (
                    Instr::Dec {
                        x,
                        n,
                        check,
                        persistent,
                    },
                    Instr::Dec {
                        x: y,
                        n: m,
                        check: c,
                        persistent: p,
                    },
                ) => self.var(*x, *y) && n == m && check == c && persistent == p,
                (Instr::Del(x), Instr::Del(y)) => self.var(*x, *y),
                _ => false,
            };
            if !same {
                return false;
            }
        }
        match (&a.term, &b.term) {
            (
                Terminal::Case { tid, x, x_ty, alts },
                Terminal::Case {
                    tid: tid2,
                    x: y,
                    x_ty: y_ty,
                    alts: alts2,
                },
            ) => {
                tid == tid2
                    && self.var(*x, *y)
                    && x_ty == y_ty
                    && alts.len() == alts2.len()
                    && alts.iter().zip(alts2).all(|(p, q)| match (p, q) {
                        (Alt::Ctor(c, pb), Alt::Ctor(d, qb)) => c == d && self.body(pb, qb),
                        (Alt::Default(pb), Alt::Default(qb)) => self.body(pb, qb),
                        _ => false,
                    })
            }
            (Terminal::Ret(a), Terminal::Ret(b)) => self.arg(a, b),
            (Terminal::Jmp(j, xs), Terminal::Jmp(k, ys)) => self.jp(*j, *k) && self.args(xs, ys),
            (Terminal::Unreachable, Terminal::Unreachable) => true,
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name::Name;

    fn add_body(base: VarId) -> FnBody {
        // let f := proj[0] x_1; let g := proj[1] x_1; let r := count f + count g; ret r
        let (f, g, cf, cg, r) = (base, base + 1, base + 2, base + 3, base + 4);
        let count = Name::from_dotted("count");
        FnBody {
            instrs: vec![
                Instr::Vdecl(f, IrType::Object, Expr::Proj(0, 1)),
                Instr::Vdecl(g, IrType::Object, Expr::Proj(1, 1)),
                Instr::Vdecl(
                    cf,
                    IrType::UInt32,
                    Expr::Fap(count.clone(), vec![Arg::Var(f)]),
                ),
                Instr::Vdecl(cg, IrType::UInt32, Expr::Fap(count, vec![Arg::Var(g)])),
                Instr::Vdecl(
                    r,
                    IrType::UInt32,
                    Expr::Fap(
                        Name::from_dotted("UInt32.add"),
                        vec![Arg::Var(cf), Arg::Var(cg)],
                    ),
                ),
            ],
            term: Terminal::Ret(Arg::Var(r)),
        }
    }

    /// spec 046 FR12: the arms of a match that differ only in the variables they bind are the same
    /// code; arms that use different free variables, or order their arguments differently, are not.
    #[test]
    fn bodies_differing_in_their_bound_names_only_are_the_same_code() {
        assert!(alpha_eq(&add_body(10), &add_body(20)));
        let mut swapped = add_body(20);
        if let Instr::Vdecl(_, _, Expr::Fap(_, args)) = &mut swapped.instrs[4] {
            args.swap(0, 1);
        }
        assert!(!alpha_eq(&add_body(10), &swapped));
        let mut other_scrutinee = add_body(20);
        other_scrutinee.instrs[1] = Instr::Vdecl(21, IrType::Object, Expr::Proj(1, 2));
        assert!(!alpha_eq(&add_body(10), &other_scrutinee));
        // A free variable of one is not a variable the other binds.
        let uses_free = FnBody {
            instrs: vec![Instr::Vdecl(11, IrType::Object, Expr::Proj(0, 1))],
            term: Terminal::Ret(Arg::Var(10)),
        };
        let binds = FnBody {
            instrs: vec![Instr::Vdecl(10, IrType::Object, Expr::Proj(0, 1))],
            term: Terminal::Ret(Arg::Var(10)),
        };
        assert!(!alpha_eq(&uses_free, &binds));
        assert!(alpha_eq(&uses_free, &uses_free));
    }
}
