//! Copies of a function damaged on purpose, for the comparison of the checks in Rust with the proved
//! ones: a check that says yes to all of them checks nothing, and one that differs from Lean's on any
//! is not the one proved.

#![forbid(unsafe_code)]

use crate::name::Name;
use crate::types::{
    Alt, Arg, CtorInfo, Expr, FnBody, Instr, IrType, JoinPointId, LitObj, LitVal, Nat, Terminal,
    VarId,
};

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

/// What `i` is called in what [`loop_copies`] tells.
fn called(i: &Instr) -> &'static str {
    match i {
        Instr::Vdecl(_, _, e) => match e {
            Expr::Ctor(..) => "a constructor",
            Expr::Proj(..) => "a read",
            Expr::UProj(..) | Expr::SProj(..) | Expr::Unbox(_) => "a read of a number",
            Expr::Fap(_, ys) if ys.is_empty() => "a constant",
            Expr::Fap(..) => "a call",
            Expr::Pap(..) | Expr::Ap(..) => "a closure",
            Expr::Lit(..) => "a literal",
            Expr::Box(..) => "a box",
            Expr::IsShared(_) => "a question whether it is shared",
            Expr::Reset(..) | Expr::Reuse(..) => "a reuse",
        },
        Instr::Jdecl(..) => "a join point",
        Instr::Set(..) => "a store",
        Instr::SetTag(..) => "a tag",
        Instr::USet(..) | Instr::SSet(..) => "a store of a number",
        Instr::Inc { .. } => "a count",
        Instr::Dec { .. } => "a release",
        Instr::Del(_) => "a free",
    }
}

/// The variable `i` reads or changes first, and its place in it.
fn first_use(i: &mut Instr) -> Option<&mut VarId> {
    fn of(ys: &mut [Arg]) -> Option<&mut VarId> {
        ys.iter_mut().find_map(|y| match y {
            Arg::Var(x) => Some(x),
            Arg::Erased => None,
        })
    }
    match i {
        Instr::Vdecl(_, _, e) => match e {
            Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => of(ys),
            Expr::Reset(_, x)
            | Expr::Reuse(x, ..)
            | Expr::Proj(_, x)
            | Expr::UProj(_, x)
            | Expr::SProj(_, _, x)
            | Expr::Ap(x, _)
            | Expr::Box(_, x)
            | Expr::Unbox(x)
            | Expr::IsShared(x) => Some(x),
            Expr::Lit(..) => None,
        },
        Instr::Jdecl(..) => None,
        Instr::Set(x, ..)
        | Instr::SetTag(x, _)
        | Instr::USet(x, ..)
        | Instr::SSet(x, ..)
        | Instr::Inc { x, .. }
        | Instr::Dec { x, .. }
        | Instr::Del(x) => Some(x),
    }
}

/// The last variable `i` reads: a store's value, a call's last argument.
fn last_use(i: &mut Instr) -> Option<&mut VarId> {
    match i {
        Instr::Vdecl(_, _, Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys)) => {
            ys.iter_mut().rev().find_map(|y| match y {
                Arg::Var(x) => Some(x),
                Arg::Erased => None,
            })
        }
        Instr::Set(_, _, Arg::Var(y)) | Instr::USet(_, _, y) | Instr::SSet(_, _, _, y, _) => {
            Some(y)
        }
        _ => None,
    }
}

/// What stands for a part of a function in its damaged copies.
struct Others<'a> {
    /// Its variables, in order.
    vars: Vec<(VarId, IrType)>,
    /// Its constants.
    constants: Vec<VarId>,
    /// The functions it calls, and with how many arguments.
    called: Vec<(Name, usize)>,
    /// Whether a function reads an element of an array without counting it.
    is_element: &'a dyn Fn(&Name) -> bool,
}

impl Others<'_> {
    fn body(&mut self, b: &FnBody) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, t, e) => {
                    self.vars.push((*x, t.clone()));
                    match e {
                        Expr::Fap(_, ys) if ys.is_empty() => self.constants.push(*x),
                        Expr::Fap(f, ys) => self.called.push((f.clone(), ys.len())),
                        _ => {}
                    }
                }
                Instr::Jdecl(_, ps, b) => {
                    self.vars.extend(ps.iter().map(|p| (p.x, p.ty.clone())));
                    self.body(b);
                }
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            alts.iter().for_each(|a| self.body(a.body()));
        }
    }

    /// Whether a count of `x` asks what it is. (Of a constant always: slean refuses one that doesn't, and the
    /// proof sees no difference.)
    fn asks(&self, x: VarId) -> bool {
        let number = |v: &(VarId, IrType)| v.0 == x && v.1 != IrType::Object;
        self.vars.iter().any(number) || self.constants.contains(&x)
    }

    fn is_obj(&self, x: VarId) -> bool {
        self.vars.iter().any(|v| v.0 == x && v.1.is_obj())
    }

    /// The next variable before or after `x` that is an object as it is, or a number.
    fn var(&self, x: VarId, before: bool) -> Option<VarId> {
        self.of_kind(x, before, true)
    }

    /// The next variable before or after `x` that is an object if `same` and it is one, or if neither.
    fn of_kind(&self, x: VarId, before: bool, same: bool) -> Option<VarId> {
        let k = self.vars.iter().position(|v| v.0 == x)?;
        let same = |v: &&(VarId, IrType)| (v.1.is_obj() == self.vars[k].1.is_obj()) == same;
        match before {
            true => self.vars[..k].iter().rev().find(same),
            false => self.vars[k + 1..].iter().find(same),
        }
        .map(|v| v.0)
    }

    /// Another function called with as many arguments, or one nothing is known of.
    fn function(&self, f: &Name, n: usize) -> Name {
        let other = self.called.iter().find(|(g, m)| g != f && *m == n);
        other.map_or_else(|| f.str("other"), |g| g.0.clone())
    }
}

fn another_type(t: &IrType) -> IrType {
    match t {
        IrType::Object | IrType::TObject | IrType::Tagged => IrType::UInt64,
        IrType::UInt8 => IrType::UInt32,
        _ => IrType::UInt8,
    }
}

/// `b` with one thing changed, everywhere there is one, and what it was; `is_element` as in [`Others`].
pub(super) fn loop_copies(b: &FnBody, is_element: &dyn Fn(&Name) -> bool) -> Vec<(String, FnBody)> {
    let mut others = Others {
        vars: Vec::new(),
        constants: Vec::new(),
        called: Vec::new(),
        is_element,
    };
    others.body(b);
    let mut out = Vec::new();
    in_loop(b, &others, &mut |what, b| out.push((what, b)));
    // (two variables of one number, of one type)
    for (k, (x, t)) in others.vars.iter().enumerate() {
        let same = |v: &&(VarId, IrType)| v.1 == *t;
        let (before, after) = (&others.vars[..k], &others.vars[k + 1..]);
        for y in [before.iter().rev().find(same), after.iter().find(same)] {
            if let Some((y, _)) = y {
                let what = "a variable given another's number".into();
                out.push((what, called_too(b, *x, *y)));
            }
        }
    }
    out
}

/// `b` with the variable `x` called `y`, one of its others.
fn called_too(b: &FnBody, x: VarId, y: VarId) -> FnBody {
    let mut b = b.clone();
    for i in &mut b.instrs {
        match i {
            Instr::Vdecl(z, ..) if *z == x => *z = y,
            Instr::Jdecl(_, ps, jb) => {
                ps.iter_mut().filter(|p| p.x == x).for_each(|p| p.x = y);
                *jb = called_too(jb, x, y);
            }
            _ => {}
        }
        uses(i, &mut |z| {
            if *z == Arg::Var(x) {
                *z = Arg::Var(y);
            }
        });
    }
    match &mut b.term {
        Terminal::Case { x: z, alts, .. } => {
            if *z == x {
                *z = y;
            }
            for a in alts {
                let (Alt::Ctor(_, ab) | Alt::Default(ab)) = a;
                *ab = called_too(ab, x, y);
            }
        }
        Terminal::Ret(z) if *z == Arg::Var(x) => *z = Arg::Var(y),
        Terminal::Jmp(_, zs) => {
            for z in zs.iter_mut().filter(|z| **z == Arg::Var(x)) {
                *z = Arg::Var(y);
            }
        }
        _ => {}
    }
    b
}

/// Each argument and variable `i` reads, changed by `f`; one that must be a variable stays as it is where `f`
/// erases it.
fn uses(i: &mut Instr, f: &mut dyn FnMut(&mut Arg)) {
    let var = |x: &mut VarId, f: &mut dyn FnMut(&mut Arg)| {
        let mut a = Arg::Var(*x);
        f(&mut a);
        if let Arg::Var(y) = a {
            *x = y;
        }
    };
    match i {
        Instr::Vdecl(_, _, e) => match e {
            Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => ys.iter_mut().for_each(f),
            Expr::Reuse(x, _, _, ys) | Expr::Ap(x, ys) => {
                var(x, f);
                ys.iter_mut().for_each(f);
            }
            Expr::Reset(_, x)
            | Expr::Proj(_, x)
            | Expr::UProj(_, x)
            | Expr::SProj(_, _, x)
            | Expr::Box(_, x)
            | Expr::Unbox(x)
            | Expr::IsShared(x) => var(x, f),
            Expr::Lit(..) => {}
        },
        Instr::Jdecl(..) => {}
        Instr::Set(x, _, y) => {
            var(x, f);
            f(y);
        }
        Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
            var(x, f);
            var(y, f);
        }
        Instr::SetTag(x, _) | Instr::Inc { x, .. } | Instr::Dec { x, .. } | Instr::Del(x) => {
            var(x, f);
        }
    }
}

fn in_loop(b: &FnBody, others: &Others, say: &mut dyn FnMut(String, FnBody)) {
    for (k, i) in b.instrs.iter().enumerate() {
        // (the proof does not see which element of an array is read)
        let element = matches!(i, Instr::Vdecl(_, _, Expr::Fap(f, _)) if (others.is_element)(f));
        let name = called(i);
        if let Instr::Jdecl(j, ps, jb) = i {
            in_loop(jb, others, &mut |what, jb| {
                let mut b = b.clone();
                b.instrs[k] = Instr::Jdecl(*j, ps.clone(), jb);
                say(what, b);
            });
        }
        let mut put = |what: &str, new: Vec<Instr>| {
            let mut b = b.clone();
            b.instrs.splice(k..=k, new);
            let beyond = if element { " (beyond the proof)" } else { "" };
            say(format!("{name} {what}{beyond}"), b);
        };
        if let Instr::Jdecl(j, ps, jb) = i {
            for n in 1..ps.len() {
                let mut ps = ps.clone();
                ps.swap(n - 1, n);
                put(
                    "with two parameters exchanged",
                    vec![Instr::Jdecl(*j, ps, jb.clone())],
                );
            }
            for n in 0..ps.len() {
                let mut ps = ps.clone();
                ps[n].ty = another_type(&ps[n].ty);
                put(
                    // (nor of what type a variable is that only stores use)
                    "with a parameter of another type (beyond the proof)",
                    vec![Instr::Jdecl(*j, ps, jb.clone())],
                );
            }
            continue;
        }
        if !matches!(i, Instr::Vdecl(..)) {
            put("left out", Vec::new());
        }
        put("done twice", vec![i.clone(), i.clone()]);
        if let Some(x) = first_use(&mut i.clone()).copied()
            && others.is_obj(x)
        {
            let (n, check, persistent) = (1, others.asks(x), false);
            let more = Instr::Inc {
                x,
                n,
                check,
                persistent,
            };
            let less = Instr::Dec {
                x,
                n,
                check,
                persistent,
            };
            put("of something counted before", vec![more.clone(), i.clone()]);
            put(
                "of something counted meanwhile",
                vec![more, i.clone(), less],
            );
        }
        let mut read = 0;
        uses(&mut i.clone(), &mut |_| read += 1);
        for k in 0..read {
            let with = |new: &dyn Fn(VarId) -> Option<Arg>| {
                let (mut j, mut at) = (i.clone(), 0);
                uses(&mut j, &mut |z| {
                    if at == k
                        && let Arg::Var(x) = z
                        && let Some(y) = new(*x)
                    {
                        *z = y;
                    }
                    at += 1;
                });
                (j != *i).then(|| vec![j])
            };
            if let Some(j) = with(&|_| Some(Arg::Erased)) {
                put("with an argument erased", j);
            }
            for before in [true, false] {
                if let Some(j) = with(&|x| others.of_kind(x, before, false).map(Arg::Var)) {
                    put("with a number for an object, or the other way round", j);
                }
            }
        }
        for before in [true, false] {
            for (place, at) in [
                ("first", first_use as fn(&mut Instr) -> Option<&mut VarId>),
                ("last", last_use),
            ] {
                let mut j = i.clone();
                if let Some(x) = at(&mut j)
                    && let Some(y) = others.var(*x, before)
                {
                    *x = y;
                    put(&format!("with its {place} variable another"), vec![j]);
                }
            }
        }
        match i {
            Instr::Vdecl(x, t, e) => {
                let with = |e| vec![Instr::Vdecl(*x, t.clone(), e)];
                // (nor of which numbers a function gives back)
                let what = match e {
                    Expr::Fap(..) if !t.is_obj() => "with another type (beyond the proof)",
                    _ => "with another type",
                };
                put(what, vec![Instr::Vdecl(*x, another_type(t), e.clone())]);
                let counted = Instr::Inc {
                    x: *x,
                    n: 1,
                    check: true,
                    persistent: false,
                };
                put("counted once more", vec![i.clone(), counted]);
                match e {
                    Expr::UProj(n, y) => {
                        put("at the next place", with(Expr::UProj(n + 1, *y)));
                    }
                    Expr::SProj(n, o, y) => {
                        put("at the next place", with(Expr::SProj(*n, o + 1, *y)));
                    }
                    Expr::Lit(LitVal::Str(s), _) => {
                        let s = Expr::Lit(LitVal::Str(format!("{s}.").into()), LitObj::default());
                        put("of another text", with(s));
                    }

                    Expr::Proj(n, y) => {
                        put("of the next field", with(Expr::Proj(n + 1, *y)));
                    }
                    Expr::Ctor(c, ys) => {
                        let c = CtorInfo {
                            cidx: c.cidx + 1,
                            ..c.clone()
                        };
                        put("of the next constructor", with(Expr::Ctor(c, ys.clone())));
                    }
                    Expr::Fap(f, ys) => {
                        let g = others.function(f, ys.len());
                        put("of another function", with(Expr::Fap(g, ys.clone())));
                        for n in 1..ys.len() {
                            if ys[n - 1] != ys[n] {
                                let mut ys = ys.clone();
                                ys.swap(n - 1, n);
                                put(
                                    "with two arguments exchanged",
                                    with(Expr::Fap(f.clone(), ys)),
                                );
                            }
                        }
                    }
                    Expr::IsShared(_) => {
                        let zero = Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj::default());
                        put("answered no", with(zero));
                    }
                    Expr::Lit(LitVal::Num(n), _) => {
                        let n = n.to_u64().unwrap_or(0) ^ 1;
                        let n = Expr::Lit(LitVal::Num(Nat::Small(n)), LitObj::default());
                        put("of another number", with(n));
                    }
                    _ => {}
                }
            }
            Instr::Set(x, n, y) => put("into the next field", vec![Instr::Set(*x, n + 1, *y)]),
            Instr::Inc {
                x, n, persistent, ..
            } => {
                let twice = Instr::Inc {
                    x: *x,
                    n: n + 1,
                    check: true,
                    persistent: *persistent,
                };
                put("one more", vec![twice]);
            }
            Instr::Dec {
                x,
                n,
                check,
                persistent,
            } => {
                let twice = Instr::Dec {
                    x: *x,
                    n: n + 1,
                    check: *check,
                    persistent: *persistent,
                };
                put("one more", vec![twice]);
            }
            Instr::SSet(x, n, o, y, t) => put(
                "at the next place",
                vec![Instr::SSet(*x, *n, o + 1, *y, t.clone())],
            ),
            Instr::USet(x, n, y) => put("at the next place", vec![Instr::USet(*x, n + 1, *y)]),
            Instr::SetTag(x, k) => put("of the next constructor", vec![Instr::SetTag(*x, k + 1)]),
            _ => {}
        }
        if k + 1 < b.instrs.len() && *i != b.instrs[k + 1] {
            let mut b = b.clone();
            b.instrs.swap(k, k + 1);
            say(format!("{name} after what follows it"), b);
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for (k, a) in alts.iter().enumerate() {
            in_loop(a.body(), others, &mut |what, ab| {
                let mut b = b.clone();
                if let Terminal::Case { alts, .. } = &mut b.term {
                    let (Alt::Ctor(_, to) | Alt::Default(to)) = &mut alts[k];
                    *to = ab;
                }
                say(what, b);
            });
        }
    }
    let mut end = |what: &str, term: Terminal| {
        let instrs = b.instrs.clone();
        say(what.to_string(), FnBody { instrs, term });
    };
    match &b.term {
        Terminal::Case { tid, x, x_ty, alts } => {
            let with = |x: VarId, alts: Vec<Alt>| Terminal::Case {
                tid: tid.clone(),
                x,
                x_ty: x_ty.clone(),
                alts,
            };
            for before in [true, false] {
                if let Some(y) = others.var(*x, before) {
                    end("a case of another variable", with(y, alts.clone()));
                }
            }
            for k in 0..alts.len() {
                let mut fewer = alts.clone();
                fewer.remove(k);
                end("a case with an alternative left out", with(*x, fewer));
                if let Alt::Ctor(c, b) = &alts[k] {
                    let mut alts = alts.clone();
                    let c = CtorInfo {
                        cidx: c.cidx + 1,
                        ..c.clone()
                    };
                    alts[k] = Alt::Ctor(c, b.clone());
                    end("a case with another constructor", with(*x, alts));
                }
            }
            for k in 1..alts.len() {
                let mut alts = alts.clone();
                let (l, r) = alts.split_at_mut(k);
                let (Alt::Ctor(_, a) | Alt::Default(a)) = &mut l[k - 1];
                let (Alt::Ctor(_, b2) | Alt::Default(b2)) = &mut r[0];
                std::mem::swap(a, b2);
                end("a case with two alternatives exchanged", with(*x, alts));
            }
        }
        Terminal::Ret(Arg::Var(x)) => {
            for before in [true, false] {
                if let Some(y) = others.var(*x, before) {
                    end("another result", Terminal::Ret(Arg::Var(y)));
                }
            }
        }
        Terminal::Jmp(j, ys) => {
            for (k, y) in ys.iter().enumerate() {
                let with = |y: Arg| {
                    let mut ys = ys.clone();
                    ys[k] = y;
                    Terminal::Jmp(*j, ys)
                };
                if let Arg::Var(x) = y {
                    for before in [true, false] {
                        if let Some(z) = others.var(*x, before) {
                            end("a jump with another argument", with(Arg::Var(z)));
                        }
                    }
                    end("a jump with an argument erased", with(Arg::Erased));
                }
            }
        }
        _ => {}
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
