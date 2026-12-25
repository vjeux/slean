//! spec 001 FR3, DEC-9: a module's IR (its `.ir` file, decoded by slean-ir) compared with the
//! reference's up to what Lean's name generator decides. slean's elaborator may draw other
//! `_uniq.<N>` numbers than Lean's (DEC-9), and Lean's compiler orders some things by its free
//! variables' names, hash first: a join point's parameters (and so its jumps' arguments, and the casts
//! made for them), and runs of reference-count instructions. Two declarations are therefore walked side
//! by side, each variable known by its value ([`Side`]): what one binds where the other binds something
//! has one value in both. A join point's parameters are told apart by what its jumps give them, not by
//! their places ([`Walk::parameters`]), and instructions that may change places are compared as such
//! ([`Walk::run`]). A declaration's own parameters keep their order, as does everything else.
//!
//! Two parameters that every jump gives the same count as one, so that `f p q` and `f p p` are the same where `p` and
//! `q` are two: they hold one object in every run, and both references are given back.
//!
//! One case is counted as different and isn't: one number boxed twice for one jump, where the sides give the two
//! equal boxes to the two parameters the other way round (random functions have it, Lean's library doesn't).

use slean_base::name;
use slean_base::names::NameLit;
use slean_ir::load::ModuleIr;
use slean_ir::name::Name;
use slean_ir::types::{
    Alt, Arg, Decl, Expr, FnBody, Instr, IrType, JoinPointId, Param, Terminal, VarId,
};
use std::collections::HashMap;

/// `Ok` when the two modules' IR are the same up to DEC-9's renumbering; `Err` says how they differ: the declarations that one
/// has alone, and the others whose code differs.
pub fn equivalent(reference: &ModuleIr, slean: &ModuleIr) -> Result<(), String> {
    if reference.is_module != slean.is_module
        || reference.init_decls != slean.init_decls
        || reference.package != slean.package
    {
        return Err("their headers differ".into());
    }
    let (xs, ys) = (&reference.decls, &slean.decls);
    let is = |(a, b): (&Decl, &Decl)| a.name() == b.name() && (a == b || same(a, b));
    if xs.len() == ys.len() && xs.iter().zip(ys).all(is) {
        return Ok(());
    }
    Err(apart(xs, ys))
}

/// How the declarations `ys` differ from the reference's, `xs`, by name: those that one has alone, and the others whose code
/// differs, eight of each at most.
fn apart(xs: &[Decl], ys: &[Decl]) -> String {
    let theirs: HashMap<_, &Decl> = xs.iter().map(|d| (d.name(), d)).collect();
    let ours: HashMap<_, &Decl> = ys.iter().map(|d| (d.name(), d)).collect();
    let names = |of: &[Decl], with: &dyn Fn(&&Decl) -> bool| {
        let of = of.iter().filter(with).map(|d| d.name().to_string());
        let mut names: Vec<String> = of.collect();
        if names.len() > 8 {
            let more = names.split_off(8).len();
            names.push(format!("{more} more"));
        }
        names.join(", ")
    };
    let other = |d: &&Decl| {
        theirs
            .get(d.name())
            .is_some_and(|x| *x != *d && !same(x, d))
    };
    let parts = [
        (
            "only in the reference",
            names(xs, &|d| !ours.contains_key(d.name())),
        ),
        ("only here", names(ys, &|d| !theirs.contains_key(d.name()))),
        ("other code", names(ys, &other)),
    ];
    let parts = parts.iter().filter(|(_, names)| !names.is_empty());
    let mut why: Vec<String> = parts
        .map(|(what, names)| format!("{what}: {names}"))
        .collect();
    if why.is_empty() {
        why.push("the same ones in another order".into());
    }
    format!(
        "{} declarations against {}; {}",
        xs.len(),
        ys.len(),
        why.join("; ")
    )
}

/// Whether two declarations are the same (see the module doc).
pub fn same(a: &Decl, b: &Decl) -> bool {
    let (
        Decl::Fdecl {
            name,
            params,
            ty,
            body,
            info,
        },
        Decl::Fdecl {
            name: name_b,
            params: params_b,
            ty: ty_b,
            body: body_b,
            info: info_b,
        },
    ) = (a, b)
    else {
        return a == b;
    };
    let mut w = Walk {
        lends: LENDS.map(Name::from).into(),
        ..Walk::default()
    };
    name == name_b
        && ty == ty_b
        && info == info_b
        && params.len() == params_b.len()
        && params.iter().zip(params_b).all(|(p, q)| {
            let v = w.new_value();
            w.a.values.insert(p.x, v);
            w.b.values.insert(q.x, v);
            (&p.ty, p.borrow) == (&q.ty, q.borrow)
        })
        && w.bodies(body, body_b)
}

/// What a variable holds: a number of the walk's, the same for two variables that always hold the same.
type Value = u32;

/// An argument's value; `None` for an erased one.
type Given = Option<Value>;

/// One of the two declarations: its variables' values, and what the jumps to each join point gave so far,
/// jump by jump.
#[derive(Default)]
struct Side {
    values: HashMap<VarId, Value>,
    jumps: HashMap<JoinPointId, Vec<Vec<Given>>>,
}

impl Side {
    /// The value of `x`; `None` when nothing bound it (not valid IR: it equals nothing).
    fn value(&self, x: VarId) -> Option<Value> {
        self.values.get(&x).copied()
    }

    fn given(&self, args: &[Arg]) -> Option<Vec<Given>> {
        let given = |a: &Arg| match a {
            Arg::Var(v) => self.value(*v).map(Some),
            Arg::Erased => Some(None),
        };
        args.iter().map(given).collect()
    }

    /// The expression with values for its variables.
    fn expr(&self, e: &Expr) -> Option<Expr> {
        let args = |xs: &[Arg]| -> Option<Vec<Arg>> {
            let given = self.given(xs)?.into_iter();
            Some(given.map(|v| v.map_or(Arg::Erased, Arg::Var)).collect())
        };
        Some(match e {
            Expr::Ctor(c, xs) => Expr::Ctor(c.clone(), args(xs)?),
            Expr::Reset(n, x) => Expr::Reset(*n, self.value(*x)?),
            Expr::Reuse(x, c, left, xs) => {
                Expr::Reuse(self.value(*x)?, c.clone(), left.clone(), args(xs)?)
            }
            Expr::Proj(i, x) => Expr::Proj(*i, self.value(*x)?),
            Expr::UProj(i, x) => Expr::UProj(*i, self.value(*x)?),
            Expr::SProj(n, o, x) => Expr::SProj(*n, *o, self.value(*x)?),
            Expr::Fap(f, xs) => Expr::Fap(f.clone(), args(xs)?),
            Expr::Pap(f, xs) => Expr::Pap(f.clone(), args(xs)?),
            Expr::Ap(x, xs) => Expr::Ap(self.value(*x)?, args(xs)?),
            Expr::Box(t, x) => Expr::Box(t.clone(), self.value(*x)?),
            Expr::Unbox(x) => Expr::Unbox(self.value(*x)?),
            Expr::Lit(v, o) => Expr::Lit(v.clone(), *o),
            Expr::IsShared(x) => Expr::IsShared(self.value(*x)?),
        })
    }
}

/// An instruction that may change places with another: a cast of a value to a type, and one that counts
/// references.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Letter {
    /// `box` or `unbox`, the type it makes, what it reads and what it makes.
    Cast(Expr, IrType, Value),
    Inc(Value, u32, bool, bool),
    Dec(Value, u32, bool, bool),
    Del(Value),
}

impl Letter {
    /// Whether the order of the two says something: a cast and what counts the value it reads or makes, or
    /// frees what holds that value (`holds`); an `inc` and what may free (the first's object may be the
    /// second's own).
    fn ordered(&self, other: &Letter, holds: impl Fn(Value, Value) -> bool) -> bool {
        match (self, other) {
            (Letter::Cast(e, _, made), l) | (l, Letter::Cast(e, _, made)) => {
                let (Expr::Box(_, read) | Expr::Unbox(read)) = e else {
                    return true;
                };
                match l {
                    Letter::Inc(v, ..) => v == read || v == made,
                    Letter::Dec(v, ..) | Letter::Del(v) => {
                        v == read || v == made || holds(*v, *read)
                    }
                    Letter::Cast(..) => false,
                }
            }
            (Letter::Inc(..), Letter::Inc(..)) => false,
            (Letter::Inc(..), _) | (_, Letter::Inc(..)) => true,
            _ => false,
        }
    }
}

#[derive(Default)]
struct Walk {
    a: Side,
    b: Side,
    /// How many values there are.
    values: u32,
    /// What a value may live in, and die with: the object a field was read from, the array that lends an element, and
    /// what the jumps gave a parameter that only borrows it.
    inside: HashMap<Value, Vec<Value>>,
    /// The other side's join point for each of the first's.
    partner: HashMap<JoinPointId, JoinPointId>,
    /// [`LENDS`]' names.
    lends: Vec<Name>,
}

/// The functions whose result lives in an argument (`Context.addDerivedLetDecl` of Lean's `ExplicitRC.lean`): an
/// element that the array keeps, or the default that `get!` gives in its place.
const LENDS: [NameLit; 3] = [
    name!("Array.getInternalBorrowed"),
    name!("Array.get!InternalBorrowed"),
    name!("Array.ugetBorrowed"),
];

/// The value each cast of a run makes, by the cast and how many like it came before: boxing one number twice
/// makes two objects, and unboxing one object twice the same number.
type Casts = HashMap<(Expr, IrType, usize), Value>;

/// Whether `i` may change places with its like ([`Letter`]).
fn moves(i: &Instr) -> bool {
    matches!(
        i,
        Instr::Vdecl(_, _, Expr::Box(..) | Expr::Unbox(_))
            | Instr::Inc { .. }
            | Instr::Dec { .. }
            | Instr::Del(_)
    )
}

impl Walk {
    fn new_value(&mut self) -> Value {
        self.values += 1;
        self.values
    }

    /// The instructions `run` of one side, each of which [`moves`], as letters.
    fn letters(&mut self, run: &[Instr], first: bool, casts: &mut Casts) -> Option<Vec<Letter>> {
        let mut out: Vec<Letter> = Vec::with_capacity(run.len());
        let mut made: HashMap<(Expr, IrType), usize> = HashMap::new();
        for i in run {
            let side = if first { &self.a } else { &self.b };
            out.push(match i {
                Instr::Vdecl(x, ty, e) => {
                    let e = side.expr(e)?;
                    let nth = made.entry((e.clone(), ty.clone())).or_default();
                    *nth += usize::from(matches!(e, Expr::Box(..)));
                    let cast = (e.clone(), ty.clone(), *nth);
                    let v = match casts.get(&cast) {
                        Some(v) => *v,
                        None => {
                            let v = self.new_value();
                            casts.insert(cast, v);
                            v
                        }
                    };
                    let side = if first { &mut self.a } else { &mut self.b };
                    side.values.insert(*x, v);
                    Letter::Cast(e, ty.clone(), v)
                }
                Instr::Inc {
                    x,
                    n,
                    check,
                    persistent,
                } => Letter::Inc(side.value(*x)?, *n, *check, *persistent),
                Instr::Dec {
                    x,
                    n,
                    check,
                    persistent,
                } => Letter::Dec(side.value(*x)?, *n, *check, *persistent),
                Instr::Del(x) => Letter::Del(side.value(*x)?),
                _ => return None,
            });
        }
        Some(out)
    }

    /// Whether freeing `whole` may free `part` ([`Walk::inside`]).
    fn holds(&self, whole: Value, part: Value) -> bool {
        let mut seen = vec![part];
        let mut at = 0;
        while let Some(v) = seen.get(at) {
            at += 1;
            for w in self.inside.get(v).into_iter().flatten() {
                if *w == whole {
                    return true;
                }
                if !seen.contains(w) {
                    seen.push(*w);
                }
            }
        }
        false
    }

    /// Whether two runs of instructions that [`moves`] are one but for places that say nothing: the same
    /// ones, and any two whose order says something in the same order.
    fn run(&mut self, a: &[Instr], b: &[Instr]) -> bool {
        let mut casts = Casts::new();
        let a = self.letters(a, true, &mut casts);
        let (Some(a), Some(b)) = (a, self.letters(b, false, &mut casts)) else {
            return false;
        };
        if a == b {
            return true;
        }
        let mut each: Vec<&Letter> = Vec::new();
        for l in &a {
            if !each.contains(&l) {
                each.push(l);
            }
        }
        let count = |side: &[Letter], l: &Letter| side.iter().filter(|m| *m == l).count();
        let of = |side: &[Letter], l: &Letter, m: &Letter| -> Vec<bool> {
            let both = side.iter().filter(|x| *x == l || *x == m);
            both.map(|x| x == l).collect()
        };
        a.len() == b.len()
            && each.iter().all(|l| count(&a, l) == count(&b, l))
            && each.iter().enumerate().all(|(k, l)| {
                let after = &each[k + 1..];
                after
                    .iter()
                    .all(|m| !l.ordered(m, |w, p| self.holds(w, p)) || of(&a, l, m) == of(&b, l, m))
            })
    }

    /// Gives the parameters `ps` and `qs` of a join point's two sides their values: two that every jump gives
    /// the same (their types and marks the same) hold the same. False when the two sides' don't match. A join
    /// point that nothing jumps to keeps its parameters' places.
    fn parameters(
        &mut self,
        (ps, given): (&[Param], Vec<Vec<Given>>),
        (qs, given_b): (&[Param], Vec<Vec<Given>>),
    ) -> bool {
        type Told<'t> = (Vec<Given>, &'t IrType, bool, usize);
        fn told<'t>(ps: &'t [Param], jumps: &[Vec<Given>]) -> Option<Vec<Told<'t>>> {
            let of = |(k, p): (usize, &'t Param)| {
                let given: Option<Vec<Given>> = jumps.iter().map(|j| j.get(k).copied()).collect();
                Some((
                    given?,
                    &p.ty,
                    p.borrow,
                    if jumps.is_empty() { k } else { 0 },
                ))
            };
            ps.iter().enumerate().map(of).collect()
        }
        let (Some(a), Some(b)) = (told(ps, &given), told(qs, &given_b)) else {
            return false;
        };
        let count = |side: &[Told], t: &Told| side.iter().filter(|u| *u == t).count();
        if a.len() != b.len() || !a.iter().all(|t| count(&a, t) == count(&b, t)) {
            return false;
        }
        let mut values: HashMap<Told, Value> = HashMap::new();
        for (side, told) in [(true, a), (false, b)] {
            for (k, t) in told.into_iter().enumerate() {
                let v = match values.get(&t) {
                    Some(v) => *v,
                    None => {
                        let v = self.new_value();
                        if t.2 {
                            self.inside
                                .insert(v, t.0.iter().flatten().copied().collect());
                        }
                        values.insert(t, v);
                        v
                    }
                };
                match side {
                    true => self.a.values.insert(ps[k].x, v),
                    false => self.b.values.insert(qs[k].x, v),
                };
            }
        }
        true
    }

    /// Whether the two bodies are the same.
    fn bodies(&mut self, a: &FnBody, b: &FnBody) -> bool {
        self.rest((&a.instrs, &a.term), (&b.instrs, &b.term))
    }

    /// Whether what is left of two bodies is the same: their instructions and what ends them.
    fn rest(
        &mut self,
        (mut a, end): (&[Instr], &Terminal),
        (mut b, end_b): (&[Instr], &Terminal),
    ) -> bool {
        loop {
            let first = |x: &[Instr]| x.iter().take_while(|i| moves(i)).count();
            let ((run, more), (run_b, more_b)) = (a.split_at(first(a)), b.split_at(first(b)));
            if !self.run(run, run_b) {
                return false;
            }
            let (Some((i, more)), Some((j, more_b))) = (more.split_first(), more_b.split_first())
            else {
                return more.is_empty() && more_b.is_empty() && self.ends(end, end_b);
            };
            if let (Instr::Jdecl(j, ps, body), Instr::Jdecl(k, qs, body_b)) = (i, j) {
                self.partner.insert(*j, *k);
                self.a.jumps.insert(*j, Vec::new());
                self.b.jumps.insert(*k, Vec::new());
                // (what follows a join point has its jumps, which tell its parameters apart)
                if !self.rest((more, end), (more_b, end_b)) {
                    return false;
                }
                let given = self.a.jumps.remove(j).unwrap_or_default();
                let given_b = self.b.jumps.remove(k).unwrap_or_default();
                return self.parameters((ps, given), (qs, given_b)) && self.bodies(body, body_b);
            }
            if !self.instr(i, j) {
                return false;
            }
            (a, b) = (more, more_b);
        }
    }

    /// Whether two instructions, neither a join point nor one that [`moves`], are the same.
    fn instr(&mut self, i: &Instr, j: &Instr) -> bool {
        match (i, j) {
            (Instr::Vdecl(x, ty, e), Instr::Vdecl(y, ty_b, e_b)) => {
                let e = self.a.expr(e);
                let same = e.is_some() && self.b.expr(e_b) == e;
                let v = self.new_value();
                match e {
                    Some(Expr::Proj(_, whole)) => drop(self.inside.insert(v, vec![whole])),
                    Some(Expr::Fap(f, xs)) if self.lends.contains(&f) => {
                        let given = xs.iter().filter_map(|x| match x {
                            Arg::Var(v) => Some(*v),
                            Arg::Erased => None,
                        });
                        self.inside.insert(v, given.collect());
                    }
                    _ => {}
                }
                self.a.values.insert(*x, v);
                self.b.values.insert(*y, v);
                ty == ty_b && same
            }
            (Instr::Set(x, k, v), Instr::Set(y, l, w)) => {
                let (v, w) = (self.a.given(&[*v]), self.b.given(&[*w]));
                k == l && self.one(*x, *y) && v.is_some() && v == w
            }
            (Instr::SetTag(x, k), Instr::SetTag(y, l)) => k == l && self.one(*x, *y),
            (Instr::USet(x, k, v), Instr::USet(y, l, w)) => {
                k == l && self.one(*x, *y) && self.one(*v, *w)
            }
            (Instr::SSet(x, k, o, v, t), Instr::SSet(y, l, p, w, u)) => {
                (k, o, t) == (l, p, u) && self.one(*x, *y) && self.one(*v, *w)
            }
            _ => false,
        }
    }

    /// Whether the first side's `x` and the second's `y` hold one value.
    fn one(&self, x: VarId, y: VarId) -> bool {
        let v = self.a.value(x);
        v.is_some() && v == self.b.value(y)
    }

    fn ends(&mut self, a: &Terminal, b: &Terminal) -> bool {
        match (a, b) {
            (
                Terminal::Case { tid, x, x_ty, alts },
                Terminal::Case {
                    tid: tid_b,
                    x: y,
                    x_ty: y_ty,
                    alts: alts_b,
                },
            ) => {
                (tid, x_ty, alts.len()) == (tid_b, y_ty, alts_b.len())
                    && self.one(*x, *y)
                    && alts.iter().zip(alts_b).all(|(p, q)| match (p, q) {
                        (Alt::Ctor(c, p), Alt::Ctor(d, q)) => c == d && self.bodies(p, q),
                        (Alt::Default(p), Alt::Default(q)) => self.bodies(p, q),
                        _ => false,
                    })
            }
            (Terminal::Ret(x), Terminal::Ret(y)) => {
                let x = self.a.given(&[*x]);
                x.is_some() && x == self.b.given(&[*y])
            }
            (Terminal::Jmp(j, xs), Terminal::Jmp(k, ys)) => {
                let (Some(xs), Some(ys)) = (self.a.given(xs), self.b.given(ys)) else {
                    return false;
                };
                if self.partner.get(j) != Some(k) {
                    return false;
                }
                // (a jump from inside the join point itself has nothing to be told by: no IR has one)
                match (self.a.jumps.get_mut(j), self.b.jumps.get_mut(k)) {
                    (Some(given), Some(given_b)) => {
                        given.push(xs);
                        given_b.push(ys);
                        true
                    }
                    _ => false,
                }
            }
            (Terminal::Unreachable, Terminal::Unreachable) => true,
            _ => false,
        }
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
        assert!(same(&base, &with_join_point(true, [4, 3])));
        assert!(same(&base, &with_join_point(false, [4, 3])));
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
        assert!(!same(&base, &other));
        // A declaration's own parameters keep their order.
        let a = f("h", vec![p(1), p(2)], ret(1));
        let b = f("h", vec![p(2), p(1)], ret(1));
        assert!(!same(&a, &b));
        // Renumbered variables alone are the same.
        let c = f("h", vec![p(7), p(9)], ret(7));
        assert!(same(&a, &c));
    }

    /// spec 040 FR88: how two modules' code differs is said whole: the functions that one has alone and those with other code.
    #[test]
    fn every_function_that_differs_is_named() {
        let module = |decls: Vec<Decl>| ModuleIr {
            decls,
            ..ModuleIr::default()
        };
        let [one, two] = [1, 2].map(|x| f("f", vec![p(1), p(2)], ret(x)));
        let [g, h] = ["g", "h"].map(|n| f(n, vec![p(1)], ret(1)));
        let theirs = module(vec![one.clone(), g.clone(), h.clone()]);
        assert_eq!(
            equivalent(&theirs, &module(vec![one.clone(), g.clone(), h.clone()])),
            Ok(())
        );
        for (ours, why) in [
            (
                vec![two, h.clone()],
                "3 declarations against 2; only in the reference: g; other code: f",
            ),
            (
                vec![one.clone(), g.clone(), h.clone(), f("i", vec![], ret(1))],
                "3 declarations against 4; only here: i",
            ),
            (
                vec![g, one, h],
                "3 declarations against 3; the same ones in another order",
            ),
        ] {
            assert_eq!(equivalent(&theirs, &module(ours)), Err(why.to_string()));
        }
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
    /// parameters its body only counts or never reads are told by their arguments too: two objects each
    /// `dec`ed once in one run may change places; the `UInt8` given an object's
    /// argument differs, and so do two objects counted differently given each other's arguments
    /// (positive controls).
    #[test]
    fn ir_join_points_counted_parameters_compare_up_to_their_order() {
        let base = counted(
            vec![p(3), p(4), byte(5)],
            vec![var(1), var(2), var(6)],
            dec(4),
        );
        let alike = |declared, jump| same(&base, &counted(declared, jump, dec(4)));
        assert!(alike(
            vec![byte(5), p(4), p(3)],
            vec![var(6), var(2), var(1)]
        ));
        assert!(alike(
            vec![p(3), p(4), byte(5)],
            vec![var(2), var(1), var(6)]
        ));
        assert!(!alike(
            vec![p(3), p(4), byte(5)],
            vec![var(1), var(6), var(2)]
        ));
        let inc4 = || Instr::Inc {
            x: 4,
            n: 1,
            check: true,
            persistent: false,
        };
        assert!(!same(
            &counted(
                vec![p(3), p(4), byte(5)],
                vec![var(1), var(2), var(6)],
                inc4()
            ),
            &counted(
                vec![p(3), p(4), byte(5)],
                vec![var(2), var(1), var(6)],
                inc4()
            )
        ));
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
        assert!(same(&base, &swapped));
        // x1 now feeds the second parameter read.
        let other = casting([4, 3], [(5, 1), (6, 2)], [5, 6]);
        assert!(!same(&base, &other));
    }

    /// spec 001 DEC-9 (Lean.Compiler.LCNF.EmitC, Lean.Elab.DeprecatedArg): two parameters of one type that
    /// an outer join point only hands to an inner one, declared the other way round there, and `del`s in
    /// one run in the other order, are the same; an inner one that reads them the other way round differs,
    /// and so does an `inc` after the `dec` it stood before (positive controls).
    #[test]
    fn ir_parameters_handed_on_and_dels_compare_by_what_they_hold() {
        let mk = |x, y, z| {
            let args = vec![var(y), var(z)];
            let f = slean_ir::name::Name::from_dotted("mk");
            Instr::Vdecl(x, IrType::Object, Expr::Fap(f, args))
        };
        // block_1 (3, 4) := mk; block_2 (5, 6) := jmp block_1; jmp block_2 x1 x2
        let nested =
            |inner: [VarId; 2], outer: [VarId; 2], on: [VarId; 2], first: [VarId; 2], rc| {
                let body = FnBody {
                    instrs: vec![mk(7, 3, 4)],
                    term: Terminal::Ret(var(7)),
                };
                let hands_on = FnBody {
                    instrs: rc,
                    term: Terminal::Jmp(1, on.map(var).to_vec()),
                };
                let instrs = vec![
                    Instr::Jdecl(1, inner.map(p).to_vec(), body),
                    Instr::Jdecl(2, outer.map(p).to_vec(), hands_on),
                ];
                let term = Terminal::Jmp(2, first.map(var).to_vec());
                f("n", vec![p(1), p(2)], FnBody { instrs, term })
            };
        let del = Instr::Del;
        let base = nested([3, 4], [5, 6], [5, 6], [1, 2], vec![del(5), del(6)]);
        assert!(same(
            &base,
            &nested([4, 3], [5, 6], [6, 5], [1, 2], vec![del(6), del(5)])
        ));
        assert!(same(
            &base,
            &nested([4, 3], [6, 5], [6, 5], [2, 1], vec![del(5), del(6)])
        ));
        assert!(!same(
            &base,
            &nested([3, 4], [5, 6], [6, 5], [1, 2], vec![del(5), del(6)])
        ));
        assert!(!same(
            &base,
            &nested([3, 4], [5, 6], [5, 6], [2, 1], vec![del(5), del(6)])
        ));
        let inc = |x| Instr::Inc {
            x,
            n: 1,
            check: true,
            persistent: false,
        };
        let counts = |rc| nested([3, 4], [5, 6], [5, 6], [1, 2], rc);
        assert!(same(
            &counts(vec![inc(5), inc(6), dec(5)]),
            &counts(vec![inc(6), inc(5), dec(5)])
        ));
        assert!(!same(
            &counts(vec![inc(5), dec(6)]),
            &counts(vec![dec(6), inc(5)])
        ));
        assert!(!same(&counts(vec![inc(5)]), &counts(vec![inc(5), inc(5)])));
    }

    /// spec 001 DEC-9: a number read out of a field's object and the `dec` of what holds that object keep
    /// their order, since the object may go with it, a join point's borrowed parameter in the field's place
    /// too; the `dec` of something else may stand on either side.
    #[test]
    fn ir_a_field_is_read_before_what_holds_it_goes() {
        let field = || Instr::Vdecl(3, IrType::Object, Expr::Proj(0, 1));
        let read = |x| Instr::Vdecl(5, IrType::UInt64, Expr::Unbox(x));
        let ends = || Terminal::Ret(var(5));
        let straight = |rest: [Instr; 2]| {
            let instrs = std::iter::once(field()).chain(rest).collect();
            f(
                "r",
                vec![p(1), p(2)],
                FnBody {
                    instrs,
                    term: ends(),
                },
            )
        };
        let first = straight([read(3), dec(1)]);
        assert!(!same(&first, &straight([dec(1), read(3)])));
        assert!(same(
            &straight([read(3), dec(2)]),
            &straight([dec(2), read(3)])
        ));
        let handed = |borrow, rest: [Instr; 2]| {
            let taken = Param { borrow, ..p(4) };
            let body = FnBody {
                instrs: rest.into(),
                term: ends(),
            };
            let instrs = vec![Instr::Jdecl(1, vec![taken], body), field()];
            let term = Terminal::Jmp(1, vec![var(3)]);
            f("j", vec![p(1), p(2)], FnBody { instrs, term })
        };
        let both = |borrow, x| {
            same(
                &handed(borrow, [read(4), dec(x)]),
                &handed(borrow, [dec(x), read(4)]),
            )
        };
        assert!(!both(true, 1));
        assert!(both(true, 2) && both(false, 1));
    }

    /// spec 001 FR3 (`IR`'s): a jump goes to the join point that the other side's goes to. That both give the same, or
    /// nothing, says nothing: one of these returns its parameter, the other its own object.
    #[test]
    fn ir_a_jump_goes_to_the_same_join_point() {
        let decl = |ps: &[VarId], [yes, no]: [JoinPointId; 2]| {
            let block = |j, x| Instr::Jdecl(j, ps.iter().map(|&x| p(x)).collect(), ret(x));
            let given = || ps.iter().map(|_| var(2)).collect();
            let alt = |cidx, j| {
                let info = slean_ir::types::CtorInfo {
                    name: Name::from_dotted("b"),
                    cidx,
                    size: 0,
                    usize: 0,
                    ssize: 0,
                };
                let term = Terminal::Jmp(j, given());
                Alt::Ctor(
                    info,
                    FnBody {
                        instrs: vec![],
                        term,
                    },
                )
            };
            let term = Terminal::Case {
                tid: Name::from_dotted("Bool").into(),
                x: 1,
                x_ty: IrType::UInt8,
                alts: vec![alt(0, yes), alt(1, no)],
            };
            let first = ps.first().copied().unwrap_or(2);
            let instrs = vec![block(1, first), block(2, 3)];
            f("j", vec![byte(1), p(2), p(3)], FnBody { instrs, term })
        };
        for ps in [&[][..], &[5]] {
            assert!(same(&decl(ps, [1, 2]), &decl(ps, [1, 2])));
            assert!(!same(&decl(ps, [1, 2]), &decl(ps, [2, 1])));
            assert!(!same(&decl(ps, [1, 2]), &decl(ps, [1, 1])));
        }
    }

    /// spec 001 DEC-9 (`IR`'s): an element that an array lends goes with the array, as a field with what holds it:
    /// what is read out of it is read before the array's `dec`.
    #[test]
    fn ir_a_lent_element_is_read_before_its_array_goes() {
        let decl = |lends: &str, rest: [Instr; 2]| {
            let args = vec![Arg::Erased, var(1), var(2), Arg::Erased];
            let element = Expr::Fap(Name::from_dotted(lends), args);
            let instrs = std::iter::once(Instr::Vdecl(3, IrType::Object, element));
            let instrs = instrs.chain(rest).collect();
            let term = Terminal::Ret(var(5));
            f("e", vec![p(1), p(2)], FnBody { instrs, term })
        };
        let read = || Instr::Vdecl(5, IrType::UInt64, Expr::Unbox(3));
        let either = |f| same(&decl(f, [read(), dec(1)]), &decl(f, [dec(1), read()]));
        for f in LENDS.map(NameLit::text) {
            assert!(!either(f), "{f}");
        }
        assert!(either("Array.getInternal"));
    }

    /// spec 001 DEC-9 (`mkSimpTheoremCore` of Lean v4.33's library): unboxing one object twice makes one number, so
    /// that either may go to either parameter. A number of another object doesn't.
    #[test]
    fn ir_unboxing_one_object_twice_makes_one_number() {
        // (join point 1 returns 5; `casts`: what is unboxed, in order)
        let decl = |declared: [VarId; 3], casts: [VarId; 3], jump: [VarId; 3]| {
            let mut instrs = vec![Instr::Jdecl(1, declared.map(byte).to_vec(), ret(5))];
            let cast = |(y, x)| Instr::Vdecl(y, IrType::UInt8, Expr::Unbox(x));
            instrs.extend((10..13).zip(casts).map(cast));
            let term = Terminal::Jmp(1, jump.map(var).to_vec());
            f("u", vec![p(1), p(2)], FnBody { instrs, term })
        };
        // (parameters 5 and 6 get object 1's number, 7 that of object 2)
        let base = decl([5, 6, 7], [1, 1, 2], [10, 11, 12]);
        assert!(same(&base, &decl([6, 5, 7], [1, 1, 2], [10, 11, 12])));
        assert!(same(&base, &decl([5, 7, 6], [1, 2, 1], [10, 11, 12])));
        assert!(same(&base, &decl([7, 6, 5], [2, 1, 1], [10, 12, 11])));
        assert!(!same(&base, &decl([5, 6, 7], [2, 1, 1], [10, 11, 12])));
    }

    /// Boxing one number twice makes two objects: which one a field gets says nothing, that both fields get
    /// one does.
    #[test]
    fn ir_casts_of_one_value_make_two_objects() {
        let pair = |y, z| {
            let cast = |x| Instr::Vdecl(x, IrType::Object, Expr::Box(IrType::UInt64, 1));
            let f = slean_ir::name::Name::from_dotted("mk");
            let made = Instr::Vdecl(4, IrType::Object, Expr::Fap(f, vec![var(y), var(z)]));
            FnBody {
                instrs: vec![cast(2), cast(3), made],
                term: Terminal::Ret(var(4)),
            }
        };
        let decl = |b| f("b", vec![p(1)], b);
        assert!(same(&decl(pair(2, 3)), &decl(pair(2, 3))));
        assert!(!same(&decl(pair(2, 3)), &decl(pair(2, 2))));
    }

    /// spec 001 DEC-9: a run is the consecutive `inc`s, or the consecutive `dec`s, no more. Two parameters
    /// `dec`ed on either side of an `inc` are not used alike, and may not get each other's arguments; in one
    /// run they may, and the counts of one parameter there come in any order.
    #[test]
    fn ir_join_points_count_their_parameters_run_by_run() {
        let inc = |x, check| Instr::Inc {
            x,
            n: 1,
            check,
            persistent: false,
        };
        let with = |instrs: Vec<Instr>, jump: [VarId; 3]| {
            let jb = FnBody {
                instrs,
                term: Terminal::Ret(Arg::Erased),
            };
            let body = FnBody {
                instrs: vec![Instr::Jdecl(1, vec![p(4), p(5), p(6)], jb)],
                term: Terminal::Jmp(1, jump.map(var).to_vec()),
            };
            f("r", vec![p(1), p(2), p(3)], body)
        };
        let apart = || vec![dec(4), inc(6, true), dec(5)];
        assert!(!same(&with(apart(), [1, 2, 3]), &with(apart(), [2, 1, 3])));
        let together = || vec![dec(4), dec(5), inc(6, true)];
        assert!(same(
            &with(together(), [1, 2, 3]),
            &with(together(), [2, 1, 3])
        ));
        assert!(same(
            &with(vec![inc(4, true), inc(4, false), inc(5, true)], [1, 2, 3]),
            &with(vec![inc(4, false), inc(5, true), inc(4, true)], [1, 2, 3])
        ));
    }

    /// Join point 1 returns the first of its parameters x4, x5 and x6 and never reads the others, declared
    /// as `inner`, and join point 2 (parameters x7, x8, x9, declared as `outer`) only jumps on to it,
    /// passing `on`; the declaration's own x1, x2, x3 go to join point 2 as `jump`.
    fn handed_on(inner: [VarId; 3], outer: [VarId; 3], on: [VarId; 3], jump: [VarId; 3]) -> Decl {
        let second = FnBody {
            instrs: vec![],
            term: Terminal::Jmp(1, on.map(var).to_vec()),
        };
        f(
            "n",
            vec![p(1), p(2), p(3)],
            FnBody {
                instrs: vec![
                    Instr::Jdecl(1, inner.map(p).to_vec(), ret(4)),
                    Instr::Jdecl(2, outer.map(p).to_vec(), second),
                ],
                term: Terminal::Jmp(2, jump.map(var).to_vec()),
            },
        )
    }

    /// spec 001 DEC-9 (`simplify` of tests/lean/compiler/join_point_parameters.lean, and
    /// `RwLemma.try` of Mathlib.Tactic.ClickSuggestions.Rewrite): what a join point only hands on to
    /// parameters another one never reads is not read either, so that either's parameters may come in
    /// another order. Which value is read shows: it differs where the first join point gets another
    /// one, and where the second hands it another one (positive controls).
    #[test]
    fn ir_join_points_compare_up_to_the_order_of_what_they_hand_on() {
        let base = handed_on([4, 5, 6], [7, 8, 9], [7, 8, 9], [1, 2, 3]);
        for (inner, outer, on, jump) in [
            // The first's parameters in another order.
            ([4, 6, 5], [7, 8, 9], [7, 9, 8], [1, 2, 3]),
            ([6, 5, 4], [7, 8, 9], [9, 8, 7], [1, 2, 3]),
            // The second's.
            ([4, 5, 6], [9, 7, 8], [7, 8, 9], [3, 1, 2]),
            // Both.
            ([5, 4, 6], [8, 9, 7], [8, 7, 9], [2, 3, 1]),
        ] {
            assert!(same(&base, &handed_on(inner, outer, on, jump)));
        }
        for (inner, outer, on, jump) in [
            ([4, 5, 6], [7, 8, 9], [7, 8, 9], [2, 1, 3]),
            ([4, 5, 6], [7, 8, 9], [8, 7, 9], [1, 2, 3]),
            ([5, 4, 6], [7, 8, 9], [7, 8, 9], [1, 2, 3]),
        ] {
            assert!(!same(&base, &handed_on(inner, outer, on, jump)));
        }
    }

    /// Join point 1 returns its first parameter x3 and never reads the others (x4, x5 and x7 bytes, x6 an
    /// object), declared as `declared`. The block casts for it, `casts` in their order (what is made, what
    /// is unboxed, how it is counted after), and jumps with x1 for x3 and `jump` for the others.
    fn casting_unread(
        declared: [VarId; 5],
        casts: &[(VarId, VarId, Vec<Instr>)],
        jump: &[(VarId, VarId)],
    ) -> Decl {
        let param = |x| if x == 3 || x == 6 { p(x) } else { byte(x) };
        let mut instrs = vec![Instr::Jdecl(1, declared.map(param).to_vec(), ret(3))];
        for (y, x, counts) in casts {
            instrs.push(Instr::Vdecl(*y, IrType::UInt8, Expr::Unbox(*x)));
            instrs.extend(counts.iter().cloned());
        }
        let arg = |x: VarId| jump.iter().find(|j| j.0 == x).map_or(var(1), |j| var(j.1));
        let term = Terminal::Jmp(1, declared.map(arg).to_vec());
        let own = vec![p(1), p(2), p(8), p(9)];
        f("u", own, FnBody { instrs, term })
    }

    /// spec 001 DEC-9: casts for parameters that are interchangeable come in the order of these
    /// parameters, which is any: they compare in one order, each variable's casts together with its counts.
    /// What is cast shows, how often, and how it is counted (positive controls).
    #[test]
    fn ir_jump_casts_for_interchangeable_parameters_come_in_any_order() {
        // x2, x8 and x9 unboxed, each once.
        let casts = |order: [usize; 3]| {
            let all = [(10, 2), (11, 8), (12, 9)].map(|(y, x)| (y, x, vec![dec(x)]));
            order.map(|k| all[k].clone())
        };
        let form = |declared, casts: &[(VarId, VarId, Vec<Instr>)], jump: [(VarId, VarId); 3]| {
            casting_unread(declared, casts, &jump)
        };
        let (in_order, jump) = ([3, 4, 5, 6, 7], [(4, 10), (5, 11), (7, 12)]);
        let base = form(in_order, &casts([0, 1, 2]), jump);
        let turned = [(4, 12), (5, 10), (7, 11)];
        assert!(same(&base, &form(in_order, &casts([2, 0, 1]), turned)));
        let turned = [(4, 11), (5, 12), (7, 10)];
        assert!(same(
            &base,
            &form([7, 6, 3, 5, 4], &casts([1, 2, 0]), turned)
        ));
        // x8 cast twice, x9 not; x9 not counted; x9 counted twice.
        let twice = [
            (10, 2, vec![dec(2)]),
            (11, 8, vec![]),
            (12, 8, vec![dec(8)]),
        ];
        assert!(!same(&base, &form(in_order, &twice, jump)));
        for counts in [vec![], vec![dec(9), dec(9)]] {
            let mut other = casts([0, 1, 2]);
            other[2].2 = counts;
            assert!(!same(&base, &form(in_order, &other, jump)));
        }
        // One variable cast for two of them, before another's cast or after it.
        let after = [
            (12, 8, vec![]),
            (11, 8, vec![dec(8)]),
            (10, 2, vec![dec(2)]),
        ];
        let turned = [(4, 12), (5, 10), (7, 11)];
        assert!(same(
            &form(in_order, &twice, jump),
            &form([5, 3, 7, 4, 6], &after, turned)
        ));
    }
}
