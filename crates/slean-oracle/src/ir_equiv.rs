//! spec 001 FR3, DEC-9: a module's IR (its `.ir` file, decoded by slean-ir) compared with the
//! reference's up to what Lean's name generator decides. slean's elaborator may draw other
//! `_uniq.<N>` numbers than Lean's (DEC-9), and Lean's compiler orders some things by its free
//! variables' names, hash first: a join point's parameters (and so its jumps' arguments), and runs
//! of reference-count instructions. A declaration is therefore compared in a canonical form: each
//! join point's parameters in the order its body first reads them (unread ones last, in their
//! order), its jumps' arguments permuted to match, each run of consecutive `inc`s or `dec`s sorted,
//! and the variables and join points renumbered by first appearance. A declaration's own
//! parameters keep their order, as does everything else.

use slean_ir::load::ModuleIr;
use slean_ir::types::{Alt, Arg, Decl, Expr, FnBody, Instr, JoinPointId, Param, Terminal, VarId};
use std::collections::HashMap;

/// `Ok` when the two modules' IR are the same up to DEC-9's renumbering; `Err` names the first
/// difference.
pub fn equivalent(reference: &ModuleIr, slean: &ModuleIr) -> Result<(), String> {
    if reference.is_module != slean.is_module
        || reference.init_decls != slean.init_decls
        || reference.package != slean.package
    {
        return Err("their headers differ".into());
    }
    if reference.decls.len() != slean.decls.len() {
        return Err(format!(
            "{} declarations against {}",
            reference.decls.len(),
            slean.decls.len()
        ));
    }
    for (a, b) in reference.decls.iter().zip(&slean.decls) {
        if a.name() != b.name() {
            return Err(format!("declaration {} against {}", a.name(), b.name()));
        }
        if a != b && canonical(a) != canonical(b) {
            return Err(format!("declaration {}", a.name()));
        }
    }
    Ok(())
}

/// A declaration's canonical form (see the module doc).
pub fn canonical(d: &Decl) -> Decl {
    match d {
        Decl::Extern { .. } => d.clone(),
        Decl::Fdecl {
            name,
            params,
            ty,
            body,
            info,
        } => {
            let mut c = Canon::default();
            c.orders(body);
            let params = params.iter().map(|p| c.param(p)).collect();
            let body = c.body(body);
            Decl::Fdecl {
                name: name.clone(),
                params,
                ty: ty.clone(),
                body,
                info: info.clone(),
            }
        }
    }
}

#[derive(Default)]
struct Canon {
    /// Each join point's parameter order: indices into its declared parameters.
    order: HashMap<JoinPointId, Vec<usize>>,
    /// The renumbering: variables and join points by first appearance, from 1.
    vars: HashMap<VarId, VarId>,
    jps: HashMap<JoinPointId, JoinPointId>,
}

/// The variables an expression reads, in their order.
fn expr_reads(e: &Expr, read: &mut dyn FnMut(VarId)) {
    let args = |xs: &[Arg], read: &mut dyn FnMut(VarId)| {
        for a in xs {
            if let Arg::Var(v) = a {
                read(*v);
            }
        }
    };
    match e {
        Expr::Ctor(_, xs) | Expr::Fap(_, xs) | Expr::Pap(_, xs) => args(xs, read),
        Expr::Reuse(x, _, _, xs) | Expr::Ap(x, xs) => {
            read(*x);
            args(xs, read);
        }
        Expr::Reset(_, x)
        | Expr::Proj(_, x)
        | Expr::UProj(_, x)
        | Expr::SProj(_, _, x)
        | Expr::Box(_, x)
        | Expr::Unbox(x)
        | Expr::IsShared(x) => read(*x),
        Expr::Lit(..) => {}
    }
}

impl Canon {
    /// Every join point's parameter order in `b`, inner join points first: the order in which its
    /// body first reads its parameters, reference-count instructions aside (their runs are
    /// reordered too), unread parameters last in their order.
    fn orders(&mut self, b: &FnBody) {
        for i in &b.instrs {
            if let Instr::Jdecl(j, ps, jb) = i {
                self.orders(jb);
                let mut seen = Vec::new();
                self.reads(jb, &mut seen);
                let mut order: Vec<usize> = seen
                    .iter()
                    .filter_map(|v| ps.iter().position(|p| p.x == *v))
                    .collect();
                let unread: Vec<usize> = (0..ps.len()).filter(|k| !order.contains(k)).collect();
                order.extend(unread);
                self.order.insert(*j, order);
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                self.orders(a.body());
            }
        }
    }

    /// The variables `b` reads, first reads first (jumps' arguments in their join point's order).
    fn reads(&self, b: &FnBody, seen: &mut Vec<VarId>) {
        let read = |v: VarId, seen: &mut Vec<VarId>| {
            if !seen.contains(&v) {
                seen.push(v);
            }
        };
        for i in &b.instrs {
            match i {
                Instr::Vdecl(_, _, e) => expr_reads(e, &mut |v| read(v, seen)),
                Instr::Jdecl(_, _, jb) => self.reads(jb, seen),
                Instr::Set(x, _, a) => {
                    read(*x, seen);
                    if let Arg::Var(v) = a {
                        read(*v, seen);
                    }
                }
                Instr::SetTag(x, _) => read(*x, seen),
                Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                    read(*x, seen);
                    read(*y, seen);
                }
                Instr::Inc { .. } | Instr::Dec { .. } | Instr::Del(_) => {}
            }
        }
        match &b.term {
            Terminal::Case { x, alts, .. } => {
                read(*x, seen);
                for a in alts {
                    self.reads(a.body(), seen);
                }
            }
            Terminal::Ret(Arg::Var(v)) => read(*v, seen),
            Terminal::Jmp(j, args) => {
                for k in self.order_of(*j, args.len()) {
                    if let Some(Arg::Var(v)) = args.get(k) {
                        read(*v, seen);
                    }
                }
            }
            Terminal::Ret(Arg::Erased) | Terminal::Unreachable => {}
        }
    }

    fn order_of(&self, j: JoinPointId, n: usize) -> Vec<usize> {
        self.order
            .get(&j)
            .filter(|o| o.len() == n)
            .cloned()
            .unwrap_or_else(|| (0..n).collect())
    }

    fn bind(&mut self, v: VarId) -> VarId {
        let n = self.vars.len() as VarId + 1;
        *self.vars.entry(v).or_insert(n)
    }

    /// A read variable's number; one never bound (not valid IR) keeps a number no bound one has.
    fn var(&self, v: VarId) -> VarId {
        self.vars.get(&v).copied().unwrap_or(v | 1 << 31)
    }

    fn arg(&self, a: &Arg) -> Arg {
        match a {
            Arg::Var(v) => Arg::Var(self.var(*v)),
            Arg::Erased => Arg::Erased,
        }
    }

    fn args(&self, xs: &[Arg]) -> Vec<Arg> {
        xs.iter().map(|a| self.arg(a)).collect()
    }

    fn param(&mut self, p: &Param) -> Param {
        Param {
            x: self.bind(p.x),
            borrow: p.borrow,
            ty: p.ty.clone(),
        }
    }

    fn expr(&self, e: &Expr) -> Expr {
        match e {
            Expr::Ctor(c, xs) => Expr::Ctor(c.clone(), self.args(xs)),
            Expr::Reset(n, x) => Expr::Reset(*n, self.var(*x)),
            Expr::Reuse(x, c, u, xs) => Expr::Reuse(self.var(*x), c.clone(), *u, self.args(xs)),
            Expr::Proj(i, x) => Expr::Proj(*i, self.var(*x)),
            Expr::UProj(i, x) => Expr::UProj(*i, self.var(*x)),
            Expr::SProj(n, o, x) => Expr::SProj(*n, *o, self.var(*x)),
            Expr::Fap(f, xs) => Expr::Fap(f.clone(), self.args(xs)),
            Expr::Pap(f, xs) => Expr::Pap(f.clone(), self.args(xs)),
            Expr::Ap(x, xs) => Expr::Ap(self.var(*x), self.args(xs)),
            Expr::Box(t, x) => Expr::Box(t.clone(), self.var(*x)),
            Expr::Unbox(x) => Expr::Unbox(self.var(*x)),
            Expr::Lit(v, o) => Expr::Lit(v.clone(), *o),
            Expr::IsShared(x) => Expr::IsShared(self.var(*x)),
        }
    }

    fn body(&mut self, b: &FnBody) -> FnBody {
        let mut instrs = Vec::with_capacity(b.instrs.len());
        for i in &b.instrs {
            instrs.push(match i {
                Instr::Vdecl(x, ty, e) => {
                    let e = self.expr(e);
                    Instr::Vdecl(self.bind(*x), ty.clone(), e)
                }
                Instr::Jdecl(j, ps, jb) => {
                    let n = self.jps.len() as JoinPointId + 1;
                    self.jps.insert(*j, n);
                    let ps = self
                        .order_of(*j, ps.len())
                        .into_iter()
                        .map(|k| self.param(&ps[k]))
                        .collect();
                    Instr::Jdecl(n, ps, self.body(jb))
                }
                Instr::Set(x, k, a) => Instr::Set(self.var(*x), *k, self.arg(a)),
                Instr::SetTag(x, k) => Instr::SetTag(self.var(*x), *k),
                Instr::USet(x, k, y) => Instr::USet(self.var(*x), *k, self.var(*y)),
                Instr::SSet(x, k, o, y, t) => {
                    Instr::SSet(self.var(*x), *k, *o, self.var(*y), t.clone())
                }
                Instr::Inc {
                    x,
                    n,
                    check,
                    persistent,
                } => Instr::Inc {
                    x: self.var(*x),
                    n: *n,
                    check: *check,
                    persistent: *persistent,
                },
                Instr::Dec {
                    x,
                    n,
                    check,
                    persistent,
                } => Instr::Dec {
                    x: self.var(*x),
                    n: *n,
                    check: *check,
                    persistent: *persistent,
                },
                Instr::Del(x) => Instr::Del(self.var(*x)),
            });
        }
        sort_rc_runs(&mut instrs);
        let term = match &b.term {
            Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
                tid: tid.clone(),
                x: self.var(*x),
                x_ty: x_ty.clone(),
                alts: alts
                    .iter()
                    .map(|a| match a {
                        Alt::Ctor(c, b) => Alt::Ctor(c.clone(), self.body(b)),
                        Alt::Default(b) => Alt::Default(self.body(b)),
                    })
                    .collect(),
            },
            Terminal::Ret(a) => Terminal::Ret(self.arg(a)),
            Terminal::Jmp(j, args) => {
                let order = self.order_of(*j, args.len());
                let jp = self.jps.get(j).copied().unwrap_or(j | 1 << 31);
                Terminal::Jmp(jp, order.into_iter().map(|k| self.arg(&args[k])).collect())
            }
            Terminal::Unreachable => Terminal::Unreachable,
        };
        FnBody { instrs, term }
    }
}

/// Sorts each run of consecutive `inc`s, and each run of consecutive `dec`s, by their variables
/// (renumbered): instructions on distinct objects of one kind commute.
fn sort_rc_runs(instrs: &mut [Instr]) {
    let kind = |i: &Instr| match i {
        Instr::Inc { .. } => 1,
        Instr::Dec { .. } => 2,
        _ => 0,
    };
    let key = |i: &Instr| match i {
        Instr::Inc {
            x,
            n,
            check,
            persistent,
        }
        | Instr::Dec {
            x,
            n,
            check,
            persistent,
        } => (*x, *n, *check, *persistent),
        _ => (0, 0, false, false),
    };
    let mut start = 0;
    while start < instrs.len() {
        let k = kind(&instrs[start]);
        let mut end = start + 1;
        while end < instrs.len() && k != 0 && kind(&instrs[end]) == k {
            end += 1;
        }
        if k != 0 {
            instrs[start..end].sort_by_key(key);
        }
        start = end;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_ir::types::{DeclInfo, IrType};

    fn p(x: VarId) -> Param {
        Param {
            x,
            borrow: false,
            ty: IrType::Object,
        }
    }

    fn var(x: VarId) -> Arg {
        Arg::Var(x)
    }

    fn dec(x: VarId) -> Instr {
        Instr::Dec {
            x,
            n: 1,
            check: true,
            persistent: false,
        }
    }

    fn ret(x: VarId) -> FnBody {
        FnBody {
            instrs: vec![],
            term: Terminal::Ret(var(x)),
        }
    }

    fn f(name: &str, params: Vec<Param>, body: FnBody) -> Decl {
        Decl::Fdecl {
            name: slean_ir::name::Name::from_dotted(name),
            params,
            ty: IrType::Object,
            body,
            info: DeclInfo::default(),
        }
    }

    /// A join point taking two objects, its body reading them as `(first, second)`: `mk first
    /// second`; `swapped` declares them the other way round, as Lean does when the free
    /// variables' names hash in the other order (tests/pkg/float's `main` under DEC-9), with its
    /// jump's arguments to match, and its two `dec`s in the other order.
    fn with_join_point(swapped: bool, dec_order: [VarId; 2]) -> Decl {
        let (ps, args) = if swapped {
            (vec![p(4), p(3)], vec![var(2), var(1)])
        } else {
            (vec![p(3), p(4)], vec![var(1), var(2)])
        };
        let jb = FnBody {
            instrs: vec![
                Instr::Vdecl(
                    5,
                    IrType::Object,
                    Expr::Fap(
                        slean_ir::name::Name::from_dotted("mk"),
                        vec![var(3), var(4)],
                    ),
                ),
                dec(dec_order[0]),
                dec(dec_order[1]),
            ],
            term: Terminal::Ret(var(5)),
        };
        f(
            "g",
            vec![p(1), p(2)],
            FnBody {
                instrs: vec![Instr::Jdecl(1, ps, jb)],
                term: Terminal::Jmp(1, args),
            },
        )
    }

    /// spec 001 DEC-9: a join point whose parameters, jump arguments and `dec`s come in another
    /// order is the same declaration; one whose body reads its parameters the other way round is
    /// not (positive control), nor is a declaration whose own parameters are swapped.
    #[test]
    fn ir_join_points_compare_up_to_their_parameters_order() {
        let base = with_join_point(false, [3, 4]);
        assert_eq!(canonical(&base), canonical(&with_join_point(true, [4, 3])));
        assert_eq!(canonical(&base), canonical(&with_join_point(false, [4, 3])));
        // The body reads (second, first): another function.
        let mut other = with_join_point(false, [3, 4]);
        if let Decl::Fdecl { body, .. } = &mut other
            && let Instr::Jdecl(_, _, jb) = &mut body.instrs[0]
        {
            jb.instrs[0] = Instr::Vdecl(
                5,
                IrType::Object,
                Expr::Fap(
                    slean_ir::name::Name::from_dotted("mk"),
                    vec![var(4), var(3)],
                ),
            );
        }
        assert_ne!(canonical(&base), canonical(&other));
        // A declaration's own parameters keep their order.
        let a = f("h", vec![p(1), p(2)], ret(1));
        let b = f("h", vec![p(2), p(1)], ret(1));
        assert_ne!(canonical(&a), canonical(&b));
        // Renumbered variables alone are the same.
        let c = f("h", vec![p(7), p(9)], ret(7));
        assert_eq!(canonical(&a), canonical(&c));
    }
}
