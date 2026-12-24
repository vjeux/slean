//! spec 046 FR3: multi-value returns. A function whose every `ret` returns a constructor of one
//! inductive type built just before it (and used by nothing else), or the result of a call in tail
//! position of such a function, returns the constructor's tag and fields in registers from an
//! internal entry: the caller that only takes the result apart (`case`, `proj`, `isShared`,
//! `dec`) allocates nothing; any other caller calls the function's standard entry, which builds
//! the object from the registers (spec 046 FR1, DEC-3).
//!
//! This first step returns constructors without scalar fields, in executables (whose objects
//! charge no heartbeats, spec 017 DEC-10: libraries and just-in-time code would have to charge the
//! heartbeat of each allocation it removes, spec 046 FR6).

use crate::code::{FxMap, FxSet};

use crate::name::Name;
use crate::types::*;

/// The most fields a constructor returned in registers has: with its tag, the eight registers
/// Cranelift's `tail` convention returns integers in on x86-64.
pub const MAX_LEAVES: usize = 7;

/// How a function returns a constructor in registers: its tag, then `leaves` objects (the fields
/// of the constructor whose tag it is, in order, then tagged scalars).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    /// The constructors it may return (each without scalar fields), by tag.
    pub ctors: Vec<CtorInfo>,
    /// The most object fields any of them has.
    pub leaves: usize,
}

impl Layout {
    /// The constructor of tag `cidx` among the ones this layout returns.
    pub fn ctor(&self, cidx: u32) -> Option<&CtorInfo> {
        self.ctors.iter().find(|c| c.cidx == cidx)
    }
}

/// What a `ret` of a function returns.
enum Ret {
    /// A constructor built just before it, used by nothing else.
    Fresh(CtorInfo),
    /// A constant (a declaration without parameters) whose value is this constructor: its object,
    /// taken apart where it is returned.
    Known(CtorInfo),
    /// The result of a call in tail position of this function.
    Call(Name),
    /// Anything else.
    Other,
}

/// The layouts of the functions among `decls` (a unit's) that return a constructor in registers,
/// among those `eligible` accepts (whose internal entry the target can compile). A function calling
/// another in tail position shares its layout (its result is passed on unchanged), so both return
/// the union of their constructors. In the order of `decls`, which an object file's symbols show.
pub fn plans(
    decls: &[&Decl],
    eligible: &dyn Fn(&Decl) -> bool,
    constant: &dyn Fn(&Name) -> Option<CtorInfo>,
) -> Vec<(Name, Layout)> {
    let mut own: FxMap<Name, (Vec<CtorInfo>, Vec<Name>)> = FxMap::default();
    for d in decls.iter().filter(|d| eligible(d)) {
        let Decl::Fdecl { name, ty, body, .. } = d else {
            continue;
        };
        if !matches!(ty, IrType::Object | IrType::TObject) || d.params().is_empty() {
            continue;
        }
        let uses = use_counts(body);
        let mut rets = Vec::new();
        collect_rets(body, &FxMap::default(), &uses, constant, &mut rets);
        let mut ctors: Vec<CtorInfo> = Vec::new();
        let mut calls = Vec::new();
        let mut ok = !rets.is_empty();
        for r in rets {
            match r {
                Ret::Fresh(c) | Ret::Known(c) if c.usize == 0 && c.ssize == 0 => {
                    if !ctors.contains(&c) {
                        ctors.push(c);
                    }
                }
                Ret::Call(g) if &g == name => {}
                Ret::Call(g) => calls.push(g),
                _ => ok = false,
            }
        }
        if ok {
            own.insert(name.clone(), (ctors, calls));
        }
    }
    // A function calling a non-candidate in tail position does not qualify; then each function
    // and the candidates it calls share the union of their constructors, to a fixed point.
    loop {
        let names: FxSet<Name> = own.keys().cloned().collect();
        let before = own.len();
        own.retain(|_, (_, calls)| calls.iter().all(|g| names.contains(g)));
        if own.len() == before {
            break;
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        let snapshot: Vec<(Name, Vec<CtorInfo>, Vec<Name>)> = own
            .iter()
            .map(|(n, (c, g))| (n.clone(), c.clone(), g.clone()))
            .collect();
        for (n, _, calls) in &snapshot {
            for g in calls {
                for (a, b) in [(n, g), (g, n)] {
                    let from = own[a].0.clone();
                    let to = &mut own.get_mut(b).unwrap().0;
                    for c in from {
                        if !to.contains(&c) {
                            to.push(c);
                            changed = true;
                        }
                    }
                }
            }
        }
    }
    let mut layouts: FxMap<Name, Layout> = own
        .into_iter()
        .filter_map(|(n, (mut ctors, _))| {
            ctors.sort_by_key(|c| c.cidx);
            // A tag has to say which constructor it is: a function whose result's type depends on its arguments may
            // return those of several types. (Their names don't say of which: `T.foo.a` may be `T`'s, `T.foo.b` `T.foo`'s.)
            let leaves = ctors.iter().map(|c| c.size as usize).max()?;
            (ctors.windows(2).all(|two| two[0].cidx != two[1].cidx)
                && ctors.iter().any(|c| c.is_ref())
                && leaves <= MAX_LEAVES)
                .then_some((n, Layout { ctors, leaves }))
        })
        .collect();
    // A function no call of the unit would bind in registers keeps its standard entry alone: its
    // callers elsewhere would pay its wrapper for nothing. Dropping one drops the functions that
    // pass its result on (their `ret` of its call), so to a fixed point.
    loop {
        let mut used: FxSet<Name> = FxSet::default();
        let mut broken: FxSet<Name> = FxSet::default();
        for d in decls {
            if let Decl::Fdecl { name, body, .. } = d {
                let mine = layouts.get(name).map(|l| l.leaves);
                calls_of(body, &layouts, mine, name, &mut used, &mut broken);
            }
        }
        let before = layouts.len();
        layouts.retain(|n, _| used.contains(n) && !broken.contains(n));
        if layouts.len() == before {
            let names = decls.iter().map(|d| d.name());
            return names.filter_map(|n| layouts.remove_entry(n)).collect();
        }
    }
}

/// For each call in `body` (of the function `me`, returning `mine` leaves in registers if
/// planned) of a function planned in `layouts`: whether it binds the result in registers
/// (`used`); and the planned functions `me` would no longer return in registers if it called
/// the standard entry (`broken`: `me` itself, when it returns such a call's result unchanged and
/// the layouts differ).
fn calls_of(
    body: &FnBody,
    layouts: &FxMap<Name, Layout>,
    mine: Option<usize>,
    me: &Name,
    used: &mut FxSet<Name>,
    broken: &mut FxSet<Name>,
) {
    for (k, i) in body.instrs.iter().enumerate() {
        match i {
            Instr::Vdecl(x, _, Expr::Fap(g, ys)) if !ys.is_empty() => {
                let Some(l) = layouts.get(g) else { continue };
                let same = mine == Some(l.leaves);
                let tail = k + 1 == body.instrs.len()
                    && matches!(body.term, Terminal::Ret(Arg::Var(r)) if r == *x);
                if g == me && tail {
                    // a loop's jump
                    continue;
                }
                if taken_apart(body, k, *x, same) {
                    used.insert(g.clone());
                } else if tail && mine.is_some() {
                    broken.insert(me.clone());
                }
            }
            Instr::Jdecl(_, _, b) => calls_of(b, layouts, mine, me, used, broken),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &body.term {
        for a in alts {
            calls_of(a.body(), layouts, mine, me, used, broken);
        }
    }
}

/// The `ret`s of `body` (with the declarations `defs` in scope), classified.
fn collect_rets(
    body: &FnBody,
    defs: &FxMap<VarId, Expr>,
    uses: &FxMap<VarId, usize>,
    constant: &dyn Fn(&Name) -> Option<CtorInfo>,
    out: &mut Vec<Ret>,
) {
    let mut defs = defs.clone();
    for i in &body.instrs {
        match i {
            Instr::Vdecl(x, _, e) => {
                defs.insert(*x, e.clone());
            }
            Instr::Jdecl(_, _, b) => collect_rets(b, &defs, uses, constant, out),
            _ => {}
        }
    }
    match &body.term {
        Terminal::Ret(Arg::Var(v)) => out.push(match defs.get(v) {
            Some(Expr::Ctor(c, _)) if uses.get(v) == Some(&1) => Ret::Fresh(c.clone()),
            Some(Expr::Fap(g, ys)) if !ys.is_empty() && is_last_def(body, *v) => {
                Ret::Call(g.clone())
            }
            Some(Expr::Fap(g, ys)) if ys.is_empty() => constant(g).map_or(Ret::Other, Ret::Known),
            _ => Ret::Other,
        }),
        Terminal::Ret(Arg::Erased) => out.push(Ret::Other),
        Terminal::Case { alts, .. } => {
            for a in alts {
                collect_rets(a.body(), &defs, uses, constant, out);
            }
        }
        Terminal::Jmp(..) | Terminal::Unreachable => {}
    }
}

/// The constructor a constant's declaration `d` (without parameters) builds as its value, if its
/// body returns one built just before (its other instructions read constants and literals): what
/// [`plans`] takes a returned constant for.
pub fn constant_ctor(d: &Decl) -> Option<CtorInfo> {
    let Decl::Fdecl { params, body, .. } = d else {
        return None;
    };
    if !params.is_empty() {
        return None;
    }
    let Terminal::Ret(Arg::Var(v)) = &body.term else {
        return None;
    };
    body.instrs.iter().find_map(|i| match i {
        Instr::Vdecl(x, _, Expr::Ctor(c, _)) if x == v && c.usize == 0 && c.ssize == 0 => {
            Some(c.clone())
        }
        _ => None,
    })
}

/// Whether `v` is declared by the last instruction of `body` (whose terminal returns it): a call
/// in tail position.
fn is_last_def(body: &FnBody, v: VarId) -> bool {
    matches!(body.instrs.last(), Some(Instr::Vdecl(x, _, _)) if *x == v)
}

/// How many times each variable of `body` is used (as an argument, an operand or a terminal's
/// discriminant or result).
pub fn use_counts(body: &FnBody) -> FxMap<VarId, usize> {
    let mut n = FxMap::default();
    count_uses(body, &mut n);
    n
}

fn count_uses(body: &FnBody, n: &mut FxMap<VarId, usize>) {
    let arg = |a: &Arg, n: &mut FxMap<VarId, usize>| {
        if let Arg::Var(v) = a {
            *n.entry(*v).or_insert(0) += 1;
        }
    };
    for i in &body.instrs {
        match i {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => {
                    ys.iter().for_each(|a| arg(a, n));
                }
                Expr::Reuse(x, _, _, ys) => {
                    *n.entry(*x).or_insert(0) += 1;
                    ys.iter().for_each(|a| arg(a, n));
                }
                Expr::Ap(x, ys) => {
                    *n.entry(*x).or_insert(0) += 1;
                    ys.iter().for_each(|a| arg(a, n));
                }
                Expr::Reset(_, x)
                | Expr::Proj(_, x)
                | Expr::UProj(_, x)
                | Expr::SProj(_, _, x)
                | Expr::Box(_, x)
                | Expr::Unbox(x)
                | Expr::IsShared(x) => *n.entry(*x).or_insert(0) += 1,
                Expr::Lit(..) => {}
            },
            Instr::Jdecl(_, _, b) => count_uses(b, n),
            Instr::Set(x, _, y) => {
                *n.entry(*x).or_insert(0) += 1;
                arg(y, n);
            }
            Instr::SetTag(x, _) | Instr::Del(x) => *n.entry(*x).or_insert(0) += 1,
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                *n.entry(*x).or_insert(0) += 1;
                *n.entry(*y).or_insert(0) += 1;
            }
            Instr::Inc { x, .. } | Instr::Dec { x, .. } => *n.entry(*x).or_insert(0) += 1,
        }
    }
    match &body.term {
        Terminal::Ret(a) => arg(a, n),
        Terminal::Jmp(_, ys) => ys.iter().for_each(|a| arg(a, n)),
        Terminal::Case { x, alts, .. } => {
            *n.entry(*x).or_insert(0) += 1;
            for a in alts {
                count_uses(a.body(), n);
            }
        }
        Terminal::Unreachable => {}
    }
}

/// Whether the result `x` of a call of a function returning in registers, declared by
/// instruction `k` of `body`, is only taken apart after it (`case`, `proj`, `isShared`, `dec`),
/// or returned when the function it is in returns in registers with the same layout
/// (`returns_same`): then the call binds the registers and builds no object.
pub fn taken_apart(body: &FnBody, k: usize, x: VarId, returns_same: bool) -> bool {
    body.instrs[k + 1..]
        .iter()
        .all(|i| instr_takes_apart(i, x, returns_same))
        && term_takes_apart(&body.term, x, returns_same)
}

fn instr_takes_apart(i: &Instr, x: VarId, returns_same: bool) -> bool {
    let uses = |a: &Arg| matches!(a, Arg::Var(v) if *v == x);
    match i {
        Instr::Vdecl(_, _, e) => match e {
            Expr::Proj(_, _) | Expr::IsShared(_) | Expr::Lit(..) => true,
            Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => !ys.iter().any(uses),
            Expr::Reuse(y, _, _, ys) | Expr::Ap(y, ys) => *y != x && !ys.iter().any(uses),
            Expr::Reset(_, y)
            | Expr::UProj(_, y)
            | Expr::SProj(_, _, y)
            | Expr::Box(_, y)
            | Expr::Unbox(y) => *y != x,
        },
        Instr::Jdecl(_, _, b) => body_takes_apart(b, x, returns_same),
        Instr::Set(y, _, a) => *y != x && !uses(a),
        Instr::SetTag(y, _) => *y != x,
        // (`del` of an object taken apart: nothing to free)
        Instr::Del(_) => true,
        Instr::USet(y, _, z) | Instr::SSet(y, _, _, z, _) => *y != x && *z != x,
        Instr::Inc { x: y, .. } => *y != x,
        Instr::Dec { .. } => true,
    }
}

fn term_takes_apart(t: &Terminal, x: VarId, returns_same: bool) -> bool {
    match t {
        Terminal::Ret(Arg::Var(v)) => *v != x || returns_same,
        Terminal::Ret(Arg::Erased) | Terminal::Unreachable => true,
        Terminal::Jmp(_, ys) => !ys.iter().any(|a| matches!(a, Arg::Var(v) if *v == x)),
        Terminal::Case { alts, .. } => alts
            .iter()
            .all(|a| body_takes_apart(a.body(), x, returns_same)),
    }
}

fn body_takes_apart(b: &FnBody, x: VarId, returns_same: bool) -> bool {
    b.instrs
        .iter()
        .all(|i| instr_takes_apart(i, x, returns_same))
        && term_takes_apart(&b.term, x, returns_same)
}

/// The constructors `body` returns (used by nothing else), which a function returning in registers
/// never allocates: the ones [`plans`] counts as fresh.
pub fn returned_ctors(body: &FnBody) -> FxSet<VarId> {
    let uses = use_counts(body);
    let mut out = FxSet::default();
    fresh_rets(body, &FxMap::default(), &uses, &mut out);
    out
}

fn fresh_rets(
    body: &FnBody,
    defs: &FxMap<VarId, Expr>,
    uses: &FxMap<VarId, usize>,
    out: &mut FxSet<VarId>,
) {
    let mut defs = defs.clone();
    for i in &body.instrs {
        match i {
            Instr::Vdecl(x, _, e) => {
                defs.insert(*x, e.clone());
            }
            Instr::Jdecl(_, _, b) => fresh_rets(b, &defs, uses, out),
            _ => {}
        }
    }
    match &body.term {
        Terminal::Ret(Arg::Var(v)) => {
            if let Some(Expr::Ctor(c, _)) = defs.get(v)
                && uses.get(v) == Some(&1)
                && c.usize == 0
                && c.ssize == 0
            {
                out.insert(*v);
            }
        }
        Terminal::Case { alts, .. } => {
            for a in alts {
                fresh_rets(a.body(), &defs, uses, out);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ctor(name: &str, cidx: u32, size: u32) -> CtorInfo {
        CtorInfo {
            name: Name::from_dotted(name),
            cidx,
            size,
            usize: 0,
            ssize: 0,
        }
    }

    fn param(x: VarId) -> Param {
        Param {
            x,
            borrow: false,
            ty: IrType::Object,
        }
    }

    fn fdecl(name: &str, body: FnBody) -> Decl {
        Decl::Fdecl {
            name: Name::from_dotted(name),
            params: vec![param(1)],
            ty: IrType::Object,
            body,
            info: Default::default(),
        }
    }

    fn ret_ctor(c: CtorInfo, x: VarId, ys: Vec<Arg>) -> FnBody {
        FnBody {
            instrs: vec![Instr::Vdecl(x, IrType::Object, Expr::Ctor(c, ys))],
            term: Terminal::Ret(Arg::Var(x)),
        }
    }

    /// spec 046 FR3: a function that returns constructors of several types, by its arguments, returns them in
    /// registers only where the tag says which: not two of number 0, though their names read as one type's
    /// (`T.foo.a` is `T`'s, `T.foo.b` is `T.foo`'s).
    #[test]
    fn a_tag_says_which_constructor_is_returned() {
        let of = |c: CtorInfo, x| ret_ctor(c, x, vec![Arg::Var(1)]);
        let made = |a: CtorInfo, b: CtorInfo| {
            let bool_ctor = |cidx| ctor(["Bool.false", "Bool.true"][cidx as usize], cidx, 0);
            let alts = vec![
                Alt::Ctor(bool_ctor(0), of(a, 2)),
                Alt::Ctor(bool_ctor(1), of(b, 3)),
            ];
            let term = Terminal::Case {
                tid: Name::from_dotted("Bool").into(),
                x: 1,
                x_ty: IrType::UInt8,
                alts,
            };
            let made = fdecl(
                "T.made",
                FnBody {
                    instrs: vec![],
                    term,
                },
            );
            let got = Instr::Vdecl(
                2,
                IrType::Object,
                Expr::Fap(Name::from_dotted("T.made"), vec![Arg::Var(1)]),
            );
            let field = Instr::Vdecl(3, IrType::Object, Expr::Proj(0, 2));
            let user = FnBody {
                instrs: vec![got, field],
                term: Terminal::Ret(Arg::Var(3)),
            };
            plans(&[&made, &fdecl("T.use", user)], &|_| true, &|_| None).len()
        };
        assert_eq!(made(ctor("T.foo.a", 0, 1), ctor("T.foo.b", 0, 1)), 0);
        assert_eq!(made(ctor("T.foo.a", 0, 1), ctor("T.foo.b", 1, 1)), 1);
        assert_eq!(made(ctor("Prod.mk", 0, 1), ctor("Option.some", 1, 1)), 1);
    }

    /// spec 046 FR3: a function returning constructors built just before its `ret`s returns them
    /// in registers when a call of the unit takes its result apart; one calling it in tail
    /// position shares its layout (the union of their constructors); one returning its parameter
    /// does not, nor does one calling it.
    #[test]
    fn plans_take_fresh_constructors_and_tail_calls() {
        let some = fdecl(
            "T.some",
            ret_ctor(ctor("Option.some", 1, 1), 2, vec![Arg::Var(1)]),
        );
        let either = fdecl(
            "T.either",
            FnBody {
                instrs: vec![],
                term: Terminal::Case {
                    tid: Name::from_dotted("Bool").into(),
                    x: 1,
                    x_ty: IrType::UInt8,
                    alts: vec![
                        Alt::Ctor(
                            ctor("Bool.false", 0, 0),
                            ret_ctor(ctor("Option.none", 0, 0), 3, vec![]),
                        ),
                        Alt::Default(FnBody {
                            instrs: vec![Instr::Vdecl(
                                4,
                                IrType::Object,
                                Expr::Fap(Name::from_dotted("T.some"), vec![Arg::Var(1)]),
                            )],
                            term: Terminal::Ret(Arg::Var(4)),
                        }),
                    ],
                },
            },
        );
        let pass = fdecl(
            "T.pass",
            FnBody {
                instrs: vec![],
                term: Terminal::Ret(Arg::Var(1)),
            },
        );
        let via = fdecl(
            "T.via",
            FnBody {
                instrs: vec![Instr::Vdecl(
                    2,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("T.pass"), vec![Arg::Var(1)]),
                )],
                term: Terminal::Ret(Arg::Var(2)),
            },
        );
        // takes `T.either`'s result apart
        let user = fdecl(
            "T.use",
            FnBody {
                instrs: vec![Instr::Vdecl(
                    5,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("T.either"), vec![Arg::Var(1)]),
                )],
                term: Terminal::Case {
                    tid: Name::from_dotted("Option").into(),
                    x: 5,
                    x_ty: IrType::Object,
                    alts: vec![
                        Alt::Ctor(
                            ctor("Option.none", 0, 0),
                            FnBody {
                                instrs: vec![],
                                term: Terminal::Ret(Arg::Var(1)),
                            },
                        ),
                        Alt::Default(FnBody {
                            instrs: vec![
                                Instr::Vdecl(6, IrType::Object, Expr::Proj(0, 5)),
                                Instr::Inc {
                                    x: 6,
                                    n: 1,
                                    check: true,
                                    persistent: false,
                                },
                                Instr::Dec {
                                    x: 5,
                                    n: 1,
                                    check: true,
                                    persistent: false,
                                },
                            ],
                            term: Terminal::Ret(Arg::Var(6)),
                        }),
                    ],
                },
            },
        );
        let decls = [&some, &either, &pass, &via, &user];
        let plans = plans(&decls, &|_| true, &|_| None);
        let layout = |n: &str| {
            let n = Name::from_dotted(n);
            plans.iter().find(|(p, _)| *p == n).map(|(_, l)| l.clone())
        };
        let both = Layout {
            ctors: vec![ctor("Option.none", 0, 0), ctor("Option.some", 1, 1)],
            leaves: 1,
        };
        assert_eq!(layout("T.some"), Some(both.clone()));
        assert_eq!(layout("T.either"), Some(both));
        assert_eq!(layout("T.pass"), None);
        assert_eq!(layout("T.via"), None);
        // what the target cannot compile is left out, with its tail callers; and what no call of
        // the unit takes apart
        assert!(super::plans(&[&some, &either], &|_| true, &|_| None).is_empty());
        let plans = super::plans(
            &decls,
            &|d| d.name() != &Name::from_dotted("T.some"),
            &|_| None,
        );
        assert!(plans.is_empty(), "{plans:?}");
    }

    /// spec 010 FR81: the functions that return in registers come in the unit's order, which is that of their symbols in
    /// an object file, not in a table's.
    #[test]
    fn plans_come_as_the_unit_has_them() {
        let made = |i: usize| {
            let c = ctor("Option.some", 1, 1);
            fdecl(&format!("T.f{i}"), ret_ctor(c, 2, vec![Arg::Var(1)]))
        };
        let user = |i: usize| {
            let call = Expr::Fap(Name::from_dotted(&format!("T.f{i}")), vec![Arg::Var(1)]);
            fdecl(
                &format!("T.use{i}"),
                FnBody {
                    instrs: vec![
                        Instr::Vdecl(5, IrType::Object, call),
                        Instr::Vdecl(6, IrType::Object, Expr::Proj(0, 5)),
                        Instr::Inc {
                            x: 6,
                            n: 1,
                            check: true,
                            persistent: false,
                        },
                        Instr::Dec {
                            x: 5,
                            n: 1,
                            check: true,
                            persistent: false,
                        },
                    ],
                    term: Terminal::Ret(Arg::Var(6)),
                },
            )
        };
        let all: Vec<Decl> = (0..40).flat_map(|i| [made(i), user(i)]).collect();
        for back in [false, true] {
            let mut decls: Vec<&Decl> = all.iter().collect();
            if back {
                decls.reverse();
            }
            let plans = plans(&decls, &|_| true, &|_| None);
            assert_eq!(plans.len(), 40);
            let planned = |d: &&&Decl| plans.iter().any(|(n, _)| n == d.name());
            let names: Vec<&Name> = decls.iter().filter(planned).map(|d| d.name()).collect();
            assert_eq!(plans.iter().map(|(n, _)| n).collect::<Vec<_>>(), names);
        }
    }

    /// spec 046 FR3: a call's result is held in registers when it is only taken apart (`proj`,
    /// `case`, `dec`, `isShared`), not when it escapes (passed to a call, stored, `inc`ed).
    #[test]
    fn a_result_is_taken_apart_or_escapes() {
        let call = Instr::Vdecl(
            2,
            IrType::Object,
            Expr::Fap(Name::from_dotted("T.f"), vec![Arg::Var(1)]),
        );
        let apart = FnBody {
            instrs: vec![
                call.clone(),
                Instr::Vdecl(3, IrType::Object, Expr::Proj(0, 2)),
                Instr::Inc {
                    x: 3,
                    n: 1,
                    check: true,
                    persistent: false,
                },
                Instr::Dec {
                    x: 2,
                    n: 1,
                    check: true,
                    persistent: false,
                },
            ],
            term: Terminal::Ret(Arg::Var(3)),
        };
        assert!(taken_apart(&apart, 0, 2, false));
        let escapes = FnBody {
            instrs: vec![
                call.clone(),
                Instr::Vdecl(
                    3,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("T.g"), vec![Arg::Var(2)]),
                ),
            ],
            term: Terminal::Ret(Arg::Var(3)),
        };
        assert!(!taken_apart(&escapes, 0, 2, false));
        let returned = FnBody {
            instrs: vec![call],
            term: Terminal::Ret(Arg::Var(2)),
        };
        assert!(!taken_apart(&returned, 0, 2, false));
        assert!(taken_apart(&returned, 0, 2, true));
    }
}
