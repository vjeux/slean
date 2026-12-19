//! spec 001 FR3, DEC-9: a module's IR (its `.ir` file, decoded by slean-ir) compared with the
//! reference's up to what Lean's name generator decides. slean's elaborator may draw other
//! `_uniq.<N>` numbers than Lean's (DEC-9), and Lean's compiler orders some things by its free
//! variables' names, hash first: a join point's parameters (and so its jumps' arguments), and runs
//! of reference-count instructions. A declaration is therefore compared in a canonical form: each
//! join point's parameters in the order its body first reads them (those it only counts or never
//! reads last, by how it counts them and their types; those it uses alike are interchangeable, their
//! jumps' arguments sorted), its jumps' arguments permuted to match, each run of consecutive `inc`s
//! or `dec`s sorted, and the variables and join points renumbered by first appearance. A declaration's own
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
    /// Each join point's interchangeable parameters: ranges of positions in its order holding
    /// parameters its body uses alike (counted by the same reference-count instructions of the same
    /// runs, and otherwise never read, of one type and borrow flag), whose jumps' arguments are
    /// sorted: which of them gets which argument cannot be observed.
    alike: HashMap<JoinPointId, Vec<std::ops::Range<usize>>>,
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
    /// reordered too); then the parameters it only counts, and those it never reads, by how it
    /// counts them (the runs of reference-count instructions and the instructions), their type and
    /// borrow flag (Mathlib.Tactic.IntervalCases under DEC-9: an object only `dec`ed and an unread
    /// `UInt8` declared in the other order, and three objects only `dec`ed in one run), the rest in
    /// their order. Parameters alike in all of that are interchangeable ([`Canon::alike`]).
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
                let mut counted = HashMap::new();
                counts(jb, &mut 0, &mut counted);
                let key = |k: usize| {
                    let uses = counted.get(&ps[k].x).cloned().unwrap_or_default();
                    (
                        uses.first().map_or(usize::MAX, |u: &(usize, String)| u.0),
                        format!("{:?}", ps[k].ty),
                        ps[k].borrow,
                        uses,
                    )
                };
                let mut rest: Vec<usize> = (0..ps.len()).filter(|k| !order.contains(k)).collect();
                rest.sort_by_cached_key(|&k| key(k));
                let mut alike = vec![];
                let mut s = 0;
                while s < rest.len() {
                    let mut e = s + 1;
                    while e < rest.len() && key(rest[e]) == key(rest[s]) {
                        e += 1;
                    }
                    if e - s > 1 {
                        alike.push(order.len() + s..order.len() + e);
                    }
                    s = e;
                }
                order.extend(rest);
                self.order.insert(*j, order);
                self.alike.insert(*j, alike);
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
        for i in self.instrs(b).iter() {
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

    /// `b`'s instructions, the casts that end a block before a jump in the order of the
    /// arguments they make (in the join point's order): Lean's boxing pass casts a jump's arguments
    /// in the order of the join point's parameters, which a renumbering reorders
    /// (Mathlib.Tactic.Linter.OverlappingInstances under DEC-9: two `unbox`es, each followed by the
    /// `dec` of what it read, the other way round). Each cast is a `Vdecl` of a `box` or `unbox`
    /// whose result only the jump reads, with the reference-count instructions on what it read
    /// that follow it; distinct casts read distinct variables, so they commute.
    fn instrs<'b>(&self, b: &'b FnBody) -> std::borrow::Cow<'b, [Instr]> {
        use std::borrow::Cow;
        let Terminal::Jmp(j, args) = &b.term else {
            return Cow::Borrowed(&b.instrs);
        };
        let rc_of = |i: &Instr| match i {
            Instr::Inc { x, .. } | Instr::Dec { x, .. } => Some(*x),
            _ => None,
        };
        // The trailing casts, last first: (start, end, result, source).
        let mut groups: Vec<(usize, usize, VarId, VarId)> = vec![];
        let mut end = b.instrs.len();
        loop {
            let mut start = end;
            while start > 0 && rc_of(&b.instrs[start - 1]).is_some() {
                start -= 1;
            }
            let Some(Instr::Vdecl(y, _, Expr::Box(_, x) | Expr::Unbox(x))) =
                start.checked_sub(1).map(|s| &b.instrs[s])
            else {
                break;
            };
            if !b.instrs[start..end].iter().all(|i| rc_of(i) == Some(*x)) {
                break;
            }
            groups.push((start - 1, end, *y, *x));
            end = start - 1;
        }
        if groups.len() < 2 {
            return Cow::Borrowed(&b.instrs);
        }
        groups.reverse();
        let order = self.order_of(*j, args.len());
        let position = |y: VarId| order.iter().position(|&k| args[k] == Arg::Var(y));
        let mut sources: Vec<VarId> = groups.iter().map(|g| g.3).collect();
        sources.sort_unstable();
        sources.dedup();
        let suffix_reads = |y: VarId| {
            b.instrs[groups[0].0..].iter().any(|i| match i {
                Instr::Vdecl(_, _, e) => {
                    let mut hit = false;
                    expr_reads(e, &mut |v| hit |= v == y);
                    hit
                }
                other => rc_of(other) == Some(y),
            })
        };
        if sources.len() != groups.len()
            || groups
                .iter()
                .any(|g| position(g.2).is_none() || suffix_reads(g.2))
        {
            return Cow::Borrowed(&b.instrs);
        }
        let mut sorted = groups.clone();
        sorted.sort_by_key(|g| position(g.2));
        let mut out = b.instrs[..groups[0].0].to_vec();
        for (s, e, _, _) in sorted {
            out.extend_from_slice(&b.instrs[s..e]);
        }
        Cow::Owned(out)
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
        for i in self.instrs(b).iter() {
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
                let mut xs: Vec<Arg> = order.iter().map(|&k| self.arg(&args[k])).collect();
                if self.order.get(j).is_some_and(|o| o.len() == args.len()) {
                    for r in self.alike.get(j).into_iter().flatten() {
                        xs[r.clone()].sort_by_key(|a| match a {
                            Arg::Var(v) => (0, *v),
                            Arg::Erased => (1, 0),
                        });
                    }
                }
                Terminal::Jmp(jp, xs)
            }
            Terminal::Unreachable => Terminal::Unreachable,
        };
        FnBody { instrs, term }
    }
}

/// How `b`'s reference-count instructions (`inc`, `dec`, `del`) count each variable: each use with
/// the number of its run of consecutive such instructions (runs numbered from 1 in the order `b` is
/// read, nested bodies included) and the instruction without its variable. Which run counts a
/// variable does not depend on the order within runs, which [`sort_rc_runs`] makes canonical.
fn counts(b: &FnBody, run: &mut usize, out: &mut HashMap<VarId, Vec<(usize, String)>>) {
    let mut in_run = false;
    for i in &b.instrs {
        let (x, what) = match i {
            Instr::Inc {
                x,
                n,
                check,
                persistent,
            } => (x, format!("inc {n} {check} {persistent}")),
            Instr::Dec {
                x,
                n,
                check,
                persistent,
            } => (x, format!("dec {n} {check} {persistent}")),
            Instr::Del(x) => (x, "del".to_string()),
            Instr::Jdecl(_, _, jb) => {
                in_run = false;
                counts(jb, run, out);
                continue;
            }
            _ => {
                in_run = false;
                continue;
            }
        };
        if !in_run {
            *run += 1;
            in_run = true;
        }
        out.entry(*x).or_default().push((*run, what));
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            counts(a.body(), run, out);
        }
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

    /// A join point whose body only `dec`s its two object parameters, in one run (or `dec`s the
    /// first and runs `second` on the other), and never reads its `UInt8` parameter, declared as
    /// `declared`, its jump passing `jump`; the declaration's own parameters are x1, x2 (objects) and
    /// x6 (a `UInt8`).
    fn counted(declared: Vec<Param>, jump: Vec<Arg>, second: Instr) -> Decl {
        let jb = FnBody {
            instrs: vec![dec(3), second],
            term: Terminal::Ret(Arg::Erased),
        };
        f(
            "k",
            vec![p(1), p(2), byte(6)],
            FnBody {
                instrs: vec![Instr::Jdecl(1, declared, jb)],
                term: Terminal::Jmp(1, jump),
            },
        )
    }

    fn byte(x: VarId) -> Param {
        Param {
            x,
            borrow: false,
            ty: IrType::UInt8,
        }
    }

    /// spec 001 DEC-9 (Mathlib.Tactic.IntervalCases under native SynthInstance): a join point's
    /// parameters its body only counts or never reads take a canonical order too, by how they are
    /// counted and their types, and those it uses alike (two objects each `dec`ed once in one run)
    /// are interchangeable, their jumps' arguments compared as a set; the `UInt8` given an object's
    /// argument differs, and so do two objects counted differently given each other's arguments
    /// (positive controls).
    #[test]
    fn ir_join_points_counted_parameters_compare_up_to_their_order() {
        let base = counted(
            vec![p(3), p(4), byte(5)],
            vec![var(1), var(2), var(6)],
            dec(4),
        );
        let same = |declared, jump| canonical(&base) == canonical(&counted(declared, jump, dec(4)));
        assert!(same(
            vec![byte(5), p(4), p(3)],
            vec![var(6), var(2), var(1)]
        ));
        assert!(same(
            vec![p(3), p(4), byte(5)],
            vec![var(2), var(1), var(6)]
        ));
        assert!(!same(
            vec![p(3), p(4), byte(5)],
            vec![var(1), var(6), var(2)]
        ));
        let inc4 = || Instr::Inc {
            x: 4,
            n: 1,
            check: true,
            persistent: false,
        };
        assert_ne!(
            canonical(&counted(
                vec![p(3), p(4), byte(5)],
                vec![var(1), var(2), var(6)],
                inc4()
            )),
            canonical(&counted(
                vec![p(3), p(4), byte(5)],
                vec![var(2), var(1), var(6)],
                inc4()
            ))
        );
    }

    /// A join point taking two `UInt8`s, its body reading them as `(first, second)`, declared as
    /// `declared`; the declaration casts its two objects x1, x2 in `casts` order (`unbox`, then the
    /// `dec` of what it read), the jump passing `jump`.
    fn casting(declared: [VarId; 2], casts: [(VarId, VarId); 2], jump: [VarId; 2]) -> Decl {
        let jb = FnBody {
            instrs: vec![Instr::Vdecl(
                9,
                IrType::Object,
                Expr::Fap(
                    slean_ir::name::Name::from_dotted("mk"),
                    vec![var(3), var(4)],
                ),
            )],
            term: Terminal::Ret(var(9)),
        };
        let mut instrs = vec![Instr::Jdecl(1, declared.map(byte).to_vec(), jb)];
        for (y, x) in casts {
            instrs.push(Instr::Vdecl(y, IrType::UInt8, Expr::Unbox(x)));
            instrs.push(dec(x));
        }
        f(
            "c",
            vec![p(1), p(2)],
            FnBody {
                instrs,
                term: Terminal::Jmp(1, jump.map(var).to_vec()),
            },
        )
    }

    /// spec 001 DEC-9 (Mathlib.Tactic.Linter.OverlappingInstances under native SynthInstance): the
    /// casts that end a block before a jump, made in the order of the join point's declared
    /// parameters, compare in the order of the arguments they make; a cast whose result goes to the
    /// other parameter differs (positive control).
    #[test]
    fn ir_jump_casts_compare_in_their_arguments_order() {
        // x1 unboxed for the first parameter read (3), x2 for the second (4).
        let base = casting([3, 4], [(5, 1), (6, 2)], [5, 6]);
        // The parameters declared the other way round, cast in that order.
        let swapped = casting([4, 3], [(5, 2), (6, 1)], [5, 6]);
        assert_eq!(canonical(&base), canonical(&swapped));
        // x1 now feeds the second parameter read.
        let other = casting([4, 3], [(5, 1), (6, 2)], [5, 6]);
        assert_ne!(canonical(&base), canonical(&other));
    }
}
