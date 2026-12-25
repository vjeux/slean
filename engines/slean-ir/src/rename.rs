//! Renaming the variables of a function's body, one way for every pass (spec 046 FR8).
//!
//! [`Rename`] gives a body other variables in one walk. What stands for a variable is looked up by the number
//! it has in the body, never by one it was just given, so a new number that is also one of the body's own is
//! not taken for it. What a scope binds is forgotten where the scope ends.
//!
//! A copy ([`Rename::copy`]) binds each variable and join point under a new number: a body put in a second
//! place, or into another function. [`Rename::in_place`] keeps the numbers: a body that stays, or that moves
//! to the one place that jumps to it.

use crate::code::{FxMap, FxSet};
use crate::name::Name;
use crate::opt::verify_vars_defined;
use crate::types::{Alt, Arg, DeclInfo, Expr, FnBody, Instr, JoinPointId, Param, Terminal, VarId};

/// The next free numbers of a function's variables and join points.
pub(crate) struct Numbers {
    pub(crate) var: VarId,
    pub(crate) jp: JoinPointId,
}

impl Numbers {
    /// The numbers after those that `params` and `b` bind. What a file says is a function's largest number
    /// (`DeclInfo`) is not asked: one that is too small would give out a number of the function's own.
    pub(crate) fn after(params: &[Param], b: &FnBody) -> Numbers {
        fn walk(b: &FnBody, n: &mut Numbers) {
            for i in &b.instrs {
                match i {
                    Instr::Vdecl(x, _, _) => n.var = n.var.max(*x + 1),
                    Instr::Jdecl(j, ps, jb) => {
                        n.jp = n.jp.max(*j + 1);
                        n.skip(ps);
                        walk(jb, n);
                    }
                    _ => {}
                }
            }
            if let Terminal::Case { alts, .. } = &b.term {
                for a in alts {
                    walk(a.body(), n);
                }
            }
        }
        let mut n = Numbers { var: 1, jp: 1 };
        n.skip(params);
        walk(b, &mut n);
        n
    }

    fn skip(&mut self, params: &[Param]) {
        for p in params {
            self.var = self.var.max(p.x + 1);
        }
    }

    /// `info` for a function that has all the numbers given out.
    pub(crate) fn note(&self, info: &DeclInfo) -> DeclInfo {
        DeclInfo {
            max_var: self.var - 1,
            max_jp: self.jp - 1,
            ..info.clone()
        }
    }

    pub(crate) fn var(&mut self) -> VarId {
        self.var += 1;
        self.var - 1
    }

    pub(crate) fn jp(&mut self) -> JoinPointId {
        self.jp += 1;
        self.jp - 1
    }
}

/// What stands for each of a body's variables, by its number there: a variable or an argument that is
/// erased (`◾`), which stands only where the body passes the variable on ([`Given::args`] checks).
pub(crate) struct Given(FxMap<VarId, Arg>);

impl Given {
    /// The parameters `params` of a function given `args`, `b` being its whole body. `None` where one of them
    /// is erased and an instruction takes it as a variable (a projection's object, a `case`'s scrutinee, an
    /// `inc`), and where a number of `b` would stay as it is and be the caller's in another function: where
    /// there are fewer arguments than parameters, or `b` names a variable or a join point that nothing in the
    /// function binds.
    pub(crate) fn args(params: &[Param], args: &[Arg], b: &FnBody) -> Option<Given> {
        if params.len() != args.len() {
            return None;
        }
        verify_vars_defined(params, b).ok()?;
        for (p, a) in params.iter().zip(args) {
            if *a == Arg::Erased && taken_as_variable(b, p.x) {
                return None;
            }
        }
        Some(Given(
            params.iter().zip(args).map(|(p, a)| (p.x, *a)).collect(),
        ))
    }

    /// Variables for variables.
    pub(crate) fn vars(vars: impl IntoIterator<Item = (VarId, VarId)>) -> Given {
        Given(vars.into_iter().map(|(x, v)| (x, Arg::Var(v))).collect())
    }
}

/// Whether an instruction of `b` takes `x` as a variable, not only as an argument that it passes on.
fn taken_as_variable(b: &FnBody, x: VarId) -> bool {
    let e = |e: &Expr| match e {
        Expr::Reset(_, y)
        | Expr::Reuse(y, ..)
        | Expr::Proj(_, y)
        | Expr::UProj(_, y)
        | Expr::SProj(_, _, y)
        | Expr::Ap(y, _)
        | Expr::Box(_, y)
        | Expr::Unbox(y)
        | Expr::IsShared(y) => *y == x,
        Expr::Ctor(..) | Expr::Fap(..) | Expr::Pap(..) | Expr::Lit(..) => false,
    };
    b.instrs.iter().any(|i| match i {
        Instr::Vdecl(_, _, ex) => e(ex),
        Instr::Jdecl(_, _, jb) => taken_as_variable(jb, x),
        Instr::Set(y, ..)
        | Instr::SetTag(y, _)
        | Instr::Del(y)
        | Instr::Inc { x: y, .. }
        | Instr::Dec { x: y, .. } => *y == x,
        Instr::USet(y, _, z) | Instr::SSet(y, _, _, z, _) => *y == x || *z == x,
    }) || match &b.term {
        Terminal::Case { x: y, alts, .. } => {
            *y == x || alts.iter().any(|a| taken_as_variable(a.body(), x))
        }
        Terminal::Ret(_) | Terminal::Jmp(..) | Terminal::Unreachable => false,
    }
}

/// What an entry of a [`Rename`] was before a scope changed it.
enum Before {
    Var(VarId, Option<Arg>),
    Jp(JoinPointId, Option<JoinPointId>),
}

/// One walk over a body that renames its variables (the module's documentation).
pub(crate) struct Rename<'a> {
    vars: FxMap<VarId, Arg>,
    jps: FxMap<JoinPointId, JoinPointId>,
    /// Where a copy's numbers come from; none: the body keeps its own.
    numbers: Option<&'a mut Numbers>,
    /// The variables that stand for others in a body that keeps its numbers. It binds none of them: a use
    /// of such a variable would be taken for the one bound last.
    stand: FxSet<VarId>,
    /// What to put back at the end of each scope entered.
    before: Vec<Before>,
    /// A variable of a copy that gets this number where it is bound, not a new one.
    named: Option<(VarId, VarId)>,
    /// The join point that a `ret` jumps to; none: it stays a `ret`.
    ret: Option<JoinPointId>,
    /// spec 046 FR15: an inlined loop's function and join point: its self tail calls jump back.
    back: Option<(Name, JoinPointId)>,
}

impl<'a> Rename<'a> {
    fn new(given: Given, numbers: Option<&'a mut Numbers>) -> Self {
        Rename {
            vars: given.0,
            jps: FxMap::default(),
            numbers,
            stand: FxSet::default(),
            before: Vec::new(),
            named: None,
            ret: None,
            back: None,
        }
    }

    /// Copies a body, given what stands for its parameters: what it binds gets new numbers, and any other
    /// variable or join point it names is the one around it.
    pub(crate) fn copy(given: Given, numbers: &'a mut Numbers) -> Self {
        Rename::new(given, Some(numbers))
    }

    /// Replaces variables of a body that keeps its numbers, by variables bound around it.
    pub(crate) fn in_place(vars: impl IntoIterator<Item = (VarId, VarId)>) -> Rename<'static> {
        let mut r = Rename::new(Given(FxMap::default()), None);
        for (x, v) in vars {
            r.replace(x, v);
        }
        r
    }

    /// From here on, `v` stands for `x` (a body that keeps its numbers).
    pub(crate) fn replace(&mut self, x: VarId, v: VarId) {
        self.vars.insert(x, Arg::Var(v));
        self.stand.insert(v);
    }

    /// Whether anything is replaced yet.
    pub(crate) fn replaces(&self) -> bool {
        !self.vars.is_empty()
    }

    /// The variable `x` of the copy is called `v` where it is bound.
    pub(crate) fn naming(mut self, x: VarId, v: VarId) -> Self {
        self.named = Some((x, v));
        self
    }

    /// Each `ret v` becomes a jump to `k`.
    pub(crate) fn ret_to(mut self, k: JoinPointId) -> Self {
        self.ret = Some(k);
        self
    }

    /// Each tail call of `f` becomes a jump to `l`.
    pub(crate) fn back_to(mut self, f: Name, l: JoinPointId) -> Self {
        self.back = Some((f, l));
        self
    }

    /// The number of the variable `x`, bound here.
    fn bind(&mut self, x: VarId) -> VarId {
        let (new, old) = match &mut self.numbers {
            Some(numbers) => {
                let new = match self.named {
                    Some((r, v)) if r == x => v,
                    _ => numbers.var(),
                };
                (new, self.vars.insert(x, Arg::Var(new)))
            }
            None => {
                assert!(
                    !self.stand.contains(&x),
                    "x_{x} is bound where it stands for another variable"
                );
                match self.vars.remove(&x) {
                    None => return x,
                    old => (x, old),
                }
            }
        };
        self.before.push(Before::Var(x, old));
        new
    }

    /// The number of the join point `j`, declared here.
    fn declare(&mut self, j: JoinPointId) -> JoinPointId {
        let Some(numbers) = &mut self.numbers else {
            return j;
        };
        let new = numbers.jp();
        let old = self.jps.insert(j, new);
        self.before.push(Before::Jp(j, old));
        new
    }

    /// `f`'s result, what it bound forgotten.
    fn scope<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let start = self.before.len();
        let r = f(self);
        for b in self.before.drain(start..).rev() {
            match b {
                Before::Var(x, Some(a)) => {
                    self.vars.insert(x, a);
                }
                Before::Var(x, None) => {
                    self.vars.remove(&x);
                }
                Before::Jp(j, Some(k)) => {
                    self.jps.insert(j, k);
                }
                Before::Jp(j, None) => {
                    self.jps.remove(&j);
                }
            }
        }
        r
    }

    fn arg(&self, a: &Arg) -> Arg {
        match a {
            Arg::Var(x) => self.vars.get(x).copied().unwrap_or(*a),
            Arg::Erased => Arg::Erased,
        }
    }

    fn var(&self, x: VarId) -> VarId {
        match self.vars.get(&x) {
            None => x,
            Some(Arg::Var(v)) => *v,
            Some(Arg::Erased) => unreachable!("`Given::args` found x_{x} only passed on"),
        }
    }

    fn args(&self, args: &[Arg]) -> Vec<Arg> {
        args.iter().map(|a| self.arg(a)).collect()
    }

    fn expr(&self, e: &Expr) -> Expr {
        match e {
            Expr::Ctor(c, args) => Expr::Ctor(c.clone(), self.args(args)),
            Expr::Reset(n, x) => Expr::Reset(*n, self.var(*x)),
            Expr::Reuse(x, c, left, args) => {
                Expr::Reuse(self.var(*x), c.clone(), left.clone(), self.args(args))
            }
            Expr::Proj(i, x) => Expr::Proj(*i, self.var(*x)),
            Expr::UProj(i, x) => Expr::UProj(*i, self.var(*x)),
            Expr::SProj(n, o, x) => Expr::SProj(*n, *o, self.var(*x)),
            Expr::Fap(f, args) => Expr::Fap(f.clone(), self.args(args)),
            Expr::Pap(f, args) => Expr::Pap(f.clone(), self.args(args)),
            Expr::Ap(x, args) => Expr::Ap(self.var(*x), self.args(args)),
            Expr::Box(t, x) => Expr::Box(t.clone(), self.var(*x)),
            Expr::Unbox(x) => Expr::Unbox(self.var(*x)),
            Expr::Lit(v, o) => Expr::Lit(v.clone(), *o),
            Expr::IsShared(x) => Expr::IsShared(self.var(*x)),
        }
    }

    /// The instruction `i`; what it binds holds for what follows.
    pub(crate) fn instr(&mut self, i: &Instr) -> Instr {
        match i {
            Instr::Vdecl(x, t, e) => {
                let e = self.expr(e);
                Instr::Vdecl(self.bind(*x), t.clone(), e)
            }
            Instr::Jdecl(j, ps, jb) => {
                let j = self.declare(*j);
                let (ps, jb) = self.scope(|r| {
                    let ps = ps
                        .iter()
                        .map(|p| Param {
                            x: r.bind(p.x),
                            borrow: p.borrow,
                            ty: p.ty.clone(),
                        })
                        .collect();
                    (ps, r.body(jb))
                });
                Instr::Jdecl(j, ps, jb)
            }
            Instr::Set(x, n, a) => Instr::Set(self.var(*x), *n, self.arg(a)),
            Instr::SetTag(x, c) => Instr::SetTag(self.var(*x), *c),
            Instr::USet(x, n, y) => Instr::USet(self.var(*x), *n, self.var(*y)),
            Instr::SSet(x, n, o, y, t) => {
                Instr::SSet(self.var(*x), *n, *o, self.var(*y), t.clone())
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
        }
    }

    pub(crate) fn term(&mut self, t: &Terminal) -> Terminal {
        match t {
            Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
                tid: tid.clone(),
                x: self.var(*x),
                x_ty: x_ty.clone(),
                alts: alts
                    .iter()
                    .map(|a| match a {
                        Alt::Ctor(c, ab) => Alt::Ctor(c.clone(), self.scope(|r| r.body(ab))),
                        Alt::Default(ab) => Alt::Default(self.scope(|r| r.body(ab))),
                    })
                    .collect(),
            },
            Terminal::Ret(a) => match self.ret {
                Some(k) => Terminal::Jmp(k, vec![self.arg(a)]),
                None => Terminal::Ret(self.arg(a)),
            },
            Terminal::Jmp(j, args) => {
                Terminal::Jmp(self.jps.get(j).copied().unwrap_or(*j), self.args(args))
            }
            Terminal::Unreachable => Terminal::Unreachable,
        }
    }

    pub(crate) fn body(&mut self, b: &FnBody) -> FnBody {
        let mut instrs = Vec::with_capacity(b.instrs.len());
        for (k, i) in b.instrs.iter().enumerate() {
            if let (Some((f, l)), Instr::Vdecl(x, _, Expr::Fap(g, ys))) = (&self.back, i)
                && g == f
                && k + 1 == b.instrs.len()
                && matches!(&b.term, Terminal::Ret(Arg::Var(r)) if r == x)
            {
                let term = Terminal::Jmp(*l, self.args(ys));
                return FnBody { instrs, term };
            }
            instrs.push(self.instr(i));
        }
        let term = self.term(&b.term);
        FnBody { instrs, term }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{CtorInfo, IrType};

    fn obj(x: VarId) -> Param {
        Param {
            x,
            borrow: false,
            ty: IrType::Object,
        }
    }

    fn call(x: VarId, args: &[VarId]) -> Instr {
        let args = args.iter().map(|x| Arg::Var(*x)).collect();
        Instr::Vdecl(x, IrType::Object, Expr::Fap(Name::from_dotted("f"), args))
    }

    fn ret(x: VarId) -> Terminal {
        Terminal::Ret(Arg::Var(x))
    }

    fn body(instrs: Vec<Instr>, term: Terminal) -> FnBody {
        FnBody { instrs, term }
    }

    /// spec 046 FR8: a copy's new numbers are not looked up again: with the parameters 1 and 5 given 9 and 8, and
    /// numbers from 5 on, the variable that is numbered 5 is not the parameter 5.
    #[test]
    fn a_new_number_that_is_also_a_parameters_is_not_taken_for_it() {
        let b = body(vec![call(2, &[1, 5]), call(3, &[2, 5])], ret(3));
        let mut numbers = Numbers { var: 5, jp: 1 };
        let given = Given::args(&[obj(1), obj(5)], &[Arg::Var(9), Arg::Var(8)], &b).unwrap();
        let b = Rename::copy(given, &mut numbers).body(&b);
        let expected = body(vec![call(5, &[9, 8]), call(6, &[5, 8])], ret(6));
        assert_eq!(b, expected);
        assert_eq!(numbers.var, 7);
    }

    /// spec 046 FR8: what a join point or an alternative binds holds there only, also under a number that is
    /// bound around it.
    #[test]
    fn what_a_scope_binds_is_forgotten_at_its_end() {
        let ctor = CtorInfo {
            name: Name::from_dotted("Bool.true"),
            cidx: 1,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let case = |alt: FnBody, other: FnBody| Terminal::Case {
            tid: Name::from_dotted("Bool").into(),
            x: 1,
            x_ty: IrType::UInt8,
            alts: vec![Alt::Ctor(ctor.clone(), alt), Alt::Default(other)],
        };
        let jp = |j, x, b| Instr::Jdecl(j, vec![obj(x)], b);
        // `block_1 (x_2) := let x_1 := f x_2; ret x_1`, then `x_1` is the parameter again
        let b = body(
            vec![jp(1, 2, body(vec![call(1, &[2])], ret(1))), call(3, &[1])],
            case(
                body(vec![call(3, &[3])], Terminal::Jmp(1, vec![Arg::Var(3)])),
                body(vec![], ret(3)),
            ),
        );
        let mut numbers = Numbers { var: 20, jp: 7 };
        let copy = Rename::copy(Given::vars([(1, 1)]), &mut numbers).body(&b);
        let expected = body(
            vec![
                jp(7, 20, body(vec![call(21, &[20])], ret(21))),
                call(22, &[1]),
            ],
            case(
                body(vec![call(23, &[22])], Terminal::Jmp(7, vec![Arg::Var(23)])),
                body(vec![], ret(22)),
            ),
        );
        assert_eq!(copy, expected);
        // in place, `x_1` is another variable but where the body binds it itself
        let moved = Rename::in_place([(1, 9)]).body(&b);
        let Terminal::Case { x: 9, alts, .. } = &moved.term else {
            panic!("{moved:?}")
        };
        assert_eq!(alts[1].body().term, ret(3));
        assert_eq!(moved.instrs, [b.instrs[0].clone(), call(3, &[9])]);
    }

    /// spec 046 FR8: a body that keeps its numbers and binds one that stands for another variable is refused,
    /// since its uses of the two could not be told apart.
    #[test]
    #[should_panic(expected = "x_2 is bound where it stands for another variable")]
    fn a_variable_that_stands_for_another_is_not_bound_again() {
        let b = body(vec![call(2, &[1])], ret(1));
        Rename::in_place([(1, 2)]).body(&b);
    }

    /// spec 046 FR8: an erased argument is passed on as one, and refused where an instruction would take it as
    /// a variable.
    #[test]
    fn an_erased_argument_only_stands_where_it_is_passed_on() {
        let given = |b: &FnBody| Given::args(&[obj(1)], &[Arg::Erased], b);
        let passed = body(vec![call(2, &[1])], ret(2));
        let mut numbers = Numbers { var: 2, jp: 1 };
        let b = Rename::copy(given(&passed).unwrap(), &mut numbers).body(&passed);
        let Instr::Vdecl(2, _, Expr::Fap(_, args)) = &b.instrs[0] else {
            panic!("{b:?}")
        };
        assert_eq!(args, &[Arg::Erased]);
        assert!(given(&body(vec![Instr::Del(1)], Terminal::Unreachable)).is_none());
        let inner = body(vec![Instr::SetTag(1, 0)], Terminal::Unreachable);
        assert!(given(&body(vec![Instr::Jdecl(1, vec![], inner)], ret(1))).is_none());
    }

    /// spec 046 FR8: a function whose body names what nothing in it binds is put into no other, where the number
    /// may be a variable's or a join point's.
    #[test]
    fn a_body_that_names_what_it_does_not_bind_is_not_put_into_another_function() {
        let given = |b: &FnBody| Given::args(&[obj(1)], &[Arg::Var(4)], b);
        let own = body(vec![call(2, &[1])], ret(2));
        assert!(given(&own).is_some());
        assert!(given(&body(vec![call(2, &[3])], ret(2))).is_none());
        assert!(given(&body(vec![], Terminal::Jmp(1, vec![]))).is_none());
        // nor one whose parameters the arguments don't all stand for
        assert!(Given::args(&[obj(1), obj(3)], &[Arg::Var(4)], &own).is_none());
        assert!(Given::args(&[obj(1)], &[Arg::Var(4), Arg::Var(5)], &own).is_none());
    }
}
