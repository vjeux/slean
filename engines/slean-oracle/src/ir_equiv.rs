//! spec 001 FR3, DEC-9: a module's IR (its `.ir` file, decoded by slean-ir) compared with the
//! reference's up to what Lean's name generator decides. slean's elaborator may draw other
//! `_uniq.<N>` numbers than Lean's (DEC-9), and Lean's compiler orders some things by its free
//! variables' names, hash first: a join point's parameters (and so its jumps' arguments), and runs
//! of reference-count instructions, some of whose `dec`s it then turns into `del`s where they stand
//! (Lean/Compiler/LCNF/ExpandResetReuse.lean, `processResetCont`). A declaration is therefore compared in a canonical form: each
//! join point's parameters in the order its body tells them apart (those it uses alike everywhere are
//! interchangeable, their jumps' arguments sorted), its jumps' arguments permuted to match, each run of consecutive `inc`s,
//! and of `dec`s and `del`s, sorted, and the variables and join points renumbered by first appearance. A declaration's own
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

/// The variables an expression reads, each with the operand it is, in their order.
fn operands(e: &Expr) -> Vec<(usize, VarId)> {
    let args = |first: usize, xs: &[Arg]| -> Vec<(usize, VarId)> {
        let read = |(k, a): (usize, &Arg)| match a {
            Arg::Var(v) => Some((first + k, *v)),
            Arg::Erased => None,
        };
        xs.iter().enumerate().filter_map(read).collect()
    };
    match e {
        Expr::Ctor(_, xs) | Expr::Fap(_, xs) | Expr::Pap(_, xs) => args(0, xs),
        Expr::Reuse(x, _, _, xs) | Expr::Ap(x, xs) => {
            let mut all = args(1, xs);
            all.insert(0, (0, *x));
            all
        }
        Expr::Reset(_, x)
        | Expr::Proj(_, x)
        | Expr::UProj(_, x)
        | Expr::SProj(_, _, x)
        | Expr::Box(_, x)
        | Expr::Unbox(x)
        | Expr::IsShared(x) => vec![(0, *x)],
        Expr::Lit(..) => vec![],
    }
}

/// One use of a variable: where it is (an instruction, or a run of reference-count instructions of
/// one kind, whose order does not matter: [`sort_rc_runs`]; numbered in the order the body is read)
/// and what the variable is there.
type Use = (usize, Part);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Part {
    /// An operand, by its number.
    Operand(usize),
    /// A jump's argument, by its place in the join point's order; one of several interchangeable
    /// ones by the first of their places.
    Argument(usize),
    /// Counted by an `inc` or a `dec` with these arguments.
    Counted(u32, bool, bool),
    Freed,
}

/// The uses a body makes of the variables asked for.
struct Uses {
    of: HashMap<VarId, Vec<Use>>,
    /// The last place numbered.
    place: usize,
}

impl Uses {
    fn add(&mut self, part: Part, v: VarId) {
        if let Some(u) = self.of.get_mut(&v) {
            u.push((self.place, part));
        }
    }

    fn arg(&mut self, part: Part, a: &Arg) {
        if let Arg::Var(v) = a {
            self.add(part, *v);
        }
    }
}

impl Canon {
    /// Every join point's parameter order in `b`, inner join points first: by all the uses its body
    /// makes of each, then its type and borrow flag. Parameters alike in all of that are
    /// interchangeable ([`Canon::alike`]): exchanged, they give the same body. The first use alone
    /// does not order them: Mathlib.Tactic.ClickSuggestions.Rewrite first passes two parameters on to
    /// interchangeable ones of another join point, and tells them apart in a later jump.
    fn orders(&mut self, b: &FnBody) {
        for i in &b.instrs {
            if let Instr::Jdecl(j, ps, jb) = i {
                self.orders(jb);
                let of = ps.iter().map(|p| (p.x, vec![])).collect();
                let mut uses = Uses { of, place: 0 };
                self.uses(jb, &mut uses);
                let key = |k: usize| (&uses.of[&ps[k].x], format!("{:?}", ps[k].ty), ps[k].borrow);
                let mut order: Vec<usize> = (0..ps.len()).collect();
                order.sort_by_cached_key(|&k| {
                    let (uses, ty, borrow) = key(k);
                    // The parameters the body never uses come last.
                    (uses.is_empty(), uses.clone(), ty, borrow)
                });
                let mut alike = vec![];
                let mut s = 0;
                while s < order.len() {
                    let same = order[s..].iter().take_while(|&&k| key(k) == key(order[s]));
                    let e = s + same.count();
                    if e - s > 1 {
                        alike.push(s..e);
                    }
                    s = e;
                }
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

    /// Adds to `uses` each use `b` makes of the variables asked for.
    fn uses(&self, b: &FnBody, uses: &mut Uses) {
        let mut run = 0;
        for i in self.instrs(b).iter() {
            if rc_kind(i) == 0 || rc_kind(i) != run {
                uses.place += 1;
            }
            run = rc_kind(i);
            match i {
                Instr::Vdecl(_, _, e) => {
                    for (k, v) in operands(e) {
                        uses.add(Part::Operand(k), v);
                    }
                }
                Instr::Jdecl(_, _, jb) => self.uses(jb, uses),
                Instr::Set(x, _, a) => {
                    uses.add(Part::Operand(0), *x);
                    uses.arg(Part::Operand(1), a);
                }
                Instr::SetTag(x, _) => uses.add(Part::Operand(0), *x),
                Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                    uses.add(Part::Operand(0), *x);
                    uses.add(Part::Operand(1), *y);
                }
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
                } => uses.add(Part::Counted(*n, *check, *persistent), *x),
                Instr::Del(x) => uses.add(Part::Freed, *x),
            }
        }
        uses.place += 1;
        match &b.term {
            Terminal::Case { x, alts, .. } => {
                uses.add(Part::Operand(0), *x);
                for a in alts {
                    self.uses(a.body(), uses);
                }
            }
            Terminal::Ret(a) => uses.arg(Part::Operand(0), a),
            Terminal::Jmp(j, args) => {
                let alike = self.alike.get(j).map_or(&[][..], |a| a);
                for (at, k) in self.order_of(*j, args.len()).into_iter().enumerate() {
                    let group = alike.iter().find(|r| r.contains(&at));
                    if let Some(a) = args.get(k) {
                        uses.arg(Part::Argument(group.map_or(at, |r| r.start)), a);
                    }
                }
            }
            Terminal::Unreachable => {}
        }
    }

    fn order_of(&self, j: JoinPointId, n: usize) -> Vec<usize> {
        self.order
            .get(&j)
            .filter(|o| o.len() == n)
            .cloned()
            .unwrap_or_else(|| (0..n).collect())
    }

    /// `b`'s instructions, the casts that end a block before a jump put before the reference-count
    /// instructions among them, in the order of the arguments they make (in the join point's order).
    /// Lean's boxing pass casts a jump's arguments in the order of the join point's parameters, which a
    /// renumbering reorders, and its RC pass gives up what an `unbox` read after the last that reads it
    /// and then counts the jump's other arguments (Mathlib.Tactic.Linter.OverlappingInstances,
    /// Lean.PrettyPrinter.Delaborator.TopDownAnalyze and Lean.Compiler.IR.EmitLLVM under DEC-9).
    ///
    /// A cast is a `Vdecl` of a `box` or `unbox` whose result only the jump reads. An `unbox` moves over
    /// the `dec` of another object only when a `dec` further on gives up what it reads: that reference
    /// is held at both places, whatever the other `dec` frees. One without may read what the `dec`
    /// before it freed; it stays where it is, with everything before it.
    fn instrs<'b>(&self, b: &'b FnBody) -> std::borrow::Cow<'b, [Instr]> {
        use std::borrow::Cow;
        let Terminal::Jmp(j, args) = &b.term else {
            return Cow::Borrowed(&b.instrs);
        };
        let order = self.order_of(*j, args.len());
        let position = |y: VarId| order.iter().position(|&k| args[k] == Arg::Var(y));
        let gives_up = |i: &Instr| matches!(i, Instr::Dec { .. });
        // The casts from the last up, each with the place of the argument it makes; what the
        // instructions below read or count, and what those give up.
        let mut casts: Vec<(usize, usize)> = vec![];
        let (mut used, mut given_up): (Vec<VarId>, Vec<VarId>) = (vec![], vec![]);
        for (at, i) in b.instrs.iter().enumerate().rev() {
            match i {
                Instr::Inc { x, .. } => used.push(*x),
                Instr::Dec { x, .. } => {
                    used.push(*x);
                    given_up.push(*x);
                }
                Instr::Vdecl(y, _, Expr::Box(_, x) | Expr::Unbox(x)) if !used.contains(y) => {
                    let Some(place) = position(*y) else { break };
                    let above = b.instrs[..at].iter().rev();
                    let mut above = above.take_while(|i| {
                        rc_kind(i) != 0
                            || matches!(i, Instr::Vdecl(_, _, Expr::Box(..) | Expr::Unbox(_)))
                    });
                    let unbox = matches!(i, Instr::Vdecl(_, _, Expr::Unbox(_)));
                    if unbox && !given_up.contains(x) && above.any(gives_up) {
                        break;
                    }
                    used.push(*x);
                    casts.push((place, at));
                }
                _ => break,
            }
        }
        let Some(&(_, first)) = casts.last().filter(|_| casts.len() > 1) else {
            return Cow::Borrowed(&b.instrs);
        };
        casts.sort_unstable();
        let counts = b.instrs[first..].iter().filter(|i| rc_kind(i) != 0);
        let casts = casts.iter().map(|&(_, at)| &b.instrs[at]);
        let all = b.instrs[..first].iter().chain(casts).chain(counts);
        Cow::Owned(all.cloned().collect())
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

/// The kind of run `i` belongs to: 1 the `inc`s, 2 the `dec`s and `del`s; 0 for any other instruction.
fn rc_kind(i: &Instr) -> u8 {
    match i {
        Instr::Inc { .. } => 1,
        Instr::Dec { .. } | Instr::Del(_) => 2,
        _ => 0,
    }
}

/// Sorts each run of consecutive `inc`s, and each run of consecutive `dec`s and `del`s, by their
/// variables (renumbered): taking references to distinct objects commutes, and so does giving them
/// up (a `del` frees the memory of an object that nothing else refers to, its fields taken before).
/// Instructions on one variable keep their order: `dec x; del x` gives up two references, and `del x;
/// dec x` counts down what is freed.
fn sort_rc_runs(instrs: &mut [Instr]) {
    let counted = |i: &Instr| match i {
        Instr::Inc { x, .. } | Instr::Dec { x, .. } | Instr::Del(x) => *x,
        _ => 0,
    };
    let mut start = 0;
    while start < instrs.len() {
        let k = rc_kind(&instrs[start]);
        let mut end = start + 1;
        while end < instrs.len() && k != 0 && rc_kind(&instrs[end]) == k {
            end += 1;
        }
        if k != 0 {
            instrs[start..end].sort_by_key(counted);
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

    /// Join point 2, declared with `declared`, tells its two parameters x5 and x6 apart only in its
    /// second case, by `mk x5 x6`: the first passes them on to join point 1, which only `dec`s its
    /// two. The declaration jumps to it with `jump`.
    fn passing_on(declared: [VarId; 2], jump: [VarId; 2]) -> Decl {
        let release = FnBody {
            instrs: vec![dec(3), dec(4)],
            ..ret(1)
        };
        let jmp = |j, args: [VarId; 2]| FnBody {
            instrs: vec![],
            term: Terminal::Jmp(j, args.map(var).to_vec()),
        };
        let mk = Expr::Fap(
            slean_ir::name::Name::from_dotted("mk"),
            vec![var(5), var(6)],
        );
        let made = FnBody {
            instrs: vec![Instr::Vdecl(7, IrType::Object, mk)],
            ..ret(7)
        };
        let choose = FnBody {
            instrs: vec![],
            term: Terminal::Case {
                tid: slean_ir::name::Name::from_dotted("Bool"),
                x: 1,
                x_ty: IrType::Object,
                alts: vec![Alt::Default(jmp(1, declared)), Alt::Default(made)],
            },
        };
        let instrs = vec![
            Instr::Jdecl(1, vec![p(3), p(4)], release),
            Instr::Jdecl(2, declared.map(p).to_vec(), choose),
        ];
        f(
            "g",
            vec![p(1), p(2)],
            FnBody {
                instrs,
                ..jmp(2, jump)
            },
        )
    }

    /// spec 001 DEC-9 (Mathlib.Tactic.ClickSuggestions.Rewrite): two parameters that a join point
    /// first passes on to interchangeable ones are ordered by the later use that tells them apart, so
    /// declared in the other order, with their jumps' arguments to match, they are the same; with
    /// the arguments alone in the other order they are not (positive control).
    #[test]
    fn ir_parameters_passed_on_are_ordered_by_what_tells_them_apart() {
        let base = canonical(&passing_on([5, 6], [1, 2]));
        assert_eq!(base, canonical(&passing_on([6, 5], [2, 1])));
        assert_ne!(base, canonical(&passing_on([5, 6], [2, 1])));
        assert_ne!(base, canonical(&passing_on([6, 5], [1, 2])));
    }

    /// spec 001 DEC-9 (Mathlib.Tactic.ApplyFun): a run of `dec`s and `del`s is the same in any order;
    /// one that gives up another object, frees the memory of one it should count down, or counts down
    /// one it has freed, differs, and so does one that another instruction cuts elsewhere (positive
    /// controls).
    #[test]
    fn ir_a_run_of_decs_and_dels_compares_in_any_order() {
        let body = |instrs: Vec<Instr>| {
            let ps = vec![p(1), p(2), p(3), p(4)];
            f("g", ps, FnBody { instrs, ..ret(4) })
        };
        let same =
            |a: &[Instr], b: &[Instr]| canonical(&body(a.to_vec())) == canonical(&body(b.to_vec()));
        let stock = [dec(1), dec(2), Instr::Del(3)];
        assert!(same(&stock, &[dec(2), Instr::Del(3), dec(1)]));
        assert!(!same(&stock, &[dec(1), dec(2), dec(3)]));
        assert!(!same(&stock, &[dec(1), dec(3), Instr::Del(2)]));
        assert!(!same(&stock, &[dec(1), Instr::Del(3)]));
        assert!(!same(&[dec(1), Instr::Del(1)], &[Instr::Del(1), dec(1)]));
        let cut = |a: Instr, b: Instr| [a, Instr::SetTag(4, 1), b];
        assert!(!same(
            &cut(dec(1), Instr::Del(3)),
            &cut(Instr::Del(3), dec(1))
        ));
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

    /// A function of three objects: its block ends with `tail`, then jumps to a join point that reads the bytes
    /// x3 and x4 and the object x7 (declared in the order `declared`) with `jump`.
    fn ending(declared: [VarId; 3], tail: Vec<Instr>, jump: [VarId; 3]) -> Decl {
        let mk = slean_ir::name::Name::from_dotted("mk");
        let read = Expr::Fap(mk, vec![var(3), var(4), var(7)]);
        let jb = FnBody {
            instrs: vec![Instr::Vdecl(9, IrType::Object, read)],
            term: Terminal::Ret(var(9)),
        };
        let param = |x| if x == 7 { p(7) } else { byte(x) };
        let mut instrs = vec![Instr::Jdecl(1, declared.map(param).to_vec(), jb)];
        instrs.extend(tail);
        let term = Terminal::Jmp(1, jump.map(var).to_vec());
        f("e", vec![p(1), p(2), p(10)], FnBody { instrs, term })
    }

    fn unbox(y: VarId, x: VarId) -> Instr {
        Instr::Vdecl(y, IrType::UInt8, Expr::Unbox(x))
    }

    /// spec 001 DEC-9 (Lean.PrettyPrinter.Delaborator.TopDownAnalyze, Lean.Compiler.IR.EmitLLVM): the casts
    /// before a jump compare in any order where each object unboxed is given up after its last cast, with the
    /// jump's other arguments counted after them, and an object unboxed twice given up once.
    #[test]
    fn ir_jump_casts_compare_whatever_is_counted_among_them() {
        let inc = |x| Instr::Inc {
            x,
            n: 1,
            check: true,
            persistent: false,
        };
        let one = vec![unbox(5, 1), dec(1), unbox(6, 2), dec(2), inc(10)];
        let two = vec![unbox(6, 2), dec(2), unbox(5, 1), dec(1), inc(10)];
        assert_eq!(
            canonical(&ending([3, 4, 7], one.clone(), [5, 6, 10])),
            canonical(&ending([4, 3, 7], two, [6, 5, 10]))
        );
        let twice = vec![unbox(5, 1), unbox(6, 1), dec(1), inc(10)];
        let other = vec![unbox(6, 1), unbox(5, 1), dec(1), inc(10)];
        assert_eq!(
            canonical(&ending([3, 4, 7], twice, [5, 6, 10])),
            canonical(&ending([4, 3, 7], other, [6, 5, 10]))
        );
        // Another object counted, or given up.
        let counted = vec![unbox(5, 1), dec(1), unbox(6, 2), dec(2), inc(1)];
        assert_ne!(
            canonical(&ending([3, 4, 7], one, [5, 6, 10])),
            canonical(&ending([3, 4, 7], counted, [5, 6, 10]))
        );
    }

    /// The order of a cast and a `dec` matters where the object unboxed is not given up after it: it may be
    /// borrowed from the one the `dec` frees. Such a pair the other way round is another function.
    #[test]
    fn ir_an_unbox_of_a_borrowed_object_keeps_its_place() {
        let before = vec![unbox(6, 2), unbox(5, 1), dec(1)];
        let after = vec![unbox(5, 1), dec(1), unbox(6, 2)];
        assert_ne!(
            canonical(&ending([3, 4, 7], before.clone(), [5, 6, 10])),
            canonical(&ending([3, 4, 7], after, [5, 6, 10]))
        );
        // Two casts with nothing given up between them.
        let swapped = vec![unbox(5, 1), unbox(6, 2), dec(1)];
        assert_eq!(
            canonical(&ending([3, 4, 7], before, [5, 6, 10])),
            canonical(&ending([3, 4, 7], swapped, [5, 6, 10]))
        );
    }
}
