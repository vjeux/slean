//! spec 048 FR1: the IR as the code generator gets it, for the ownership checker in Lean
//! (`proofs/ir-ownership/IrOwnership.lean`): with `SLEAN_LOG=ir-dump=<file>`, each function's final body, the
//! annotations its lowering follows, and the signatures of the functions it calls, written from
//! the same data at the last step before lowering, whatever path compiles it.
//!
//! One line per function, tokens separated by one space, every list with its length first. A
//! token's own spaces, line ends and `%` are written `%20`, `%0A`, `%25` (an empty one `%`).

use std::collections::BTreeMap;
use std::fmt::Write;

use crate::name::Name;
use crate::opt::loops::{Shapes, Unpacked};
use crate::opt::reuse::{Reused, Waiting, join_numbers, second_check};
use crate::types::{
    Alt, Arg, CtorInfo, Decl, Expr, ExternEntry, FnBody, Instr, IrType, LitVal, Param, Terminal,
};

/// The path a function is compiled on.
#[derive(Clone, Copy)]
pub(super) enum Path {
    Executable,
    Library,
    Jit,
}

/// What the lowering follows besides the body: variables, sorted.
#[derive(Default)]
pub(super) struct Notes {
    pub stack: Vec<u32>,
    /// The calls lowered to a jump that ends the frame: its own turns, and tail calls.
    pub jumps: Vec<u32>,
    /// The constructors it returns in registers, when it is such an entry.
    pub returned: Option<Vec<CtorInfo>>,
}

struct Out(String);

impl Out {
    fn t(&mut self, s: impl std::fmt::Display) {
        let _ = write!(self.0, " {s}");
    }

    fn word(&mut self, s: &str) {
        self.0.push(' ');
        if s.is_empty() {
            self.0.push('%');
        }
        for c in s.chars() {
            match c {
                ' ' => self.0.push_str("%20"),
                '\n' => self.0.push_str("%0A"),
                '%' => self.0.push_str("%25"),
                c => self.0.push(c),
            }
        }
    }

    fn ty(&mut self, t: &IrType) {
        self.word(&match t {
            IrType::Struct(..) => "struct".to_string(),
            IrType::Union(..) => "union".to_string(),
            t => t.to_string(),
        });
    }

    fn arg(&mut self, a: &Arg) {
        match a {
            Arg::Var(x) => self.t(x),
            Arg::Erased => self.t("_"),
        }
    }

    fn args(&mut self, ys: &[Arg]) {
        self.t(ys.len());
        ys.iter().for_each(|y| self.arg(y));
    }

    fn params(&mut self, ps: &[Param]) {
        self.t(ps.len());
        for p in ps {
            self.t(p.x);
            self.t(if p.borrow { "b" } else { "o" });
            self.ty(&p.ty);
        }
    }

    fn ctor(&mut self, c: &CtorInfo) {
        self.word(&c.name.to_string());
        for n in [c.cidx, c.size, c.usize, c.ssize] {
            self.t(n);
        }
    }

    fn vars(&mut self, xs: &[u32]) {
        self.t(xs.len());
        xs.iter().for_each(|x| self.t(x));
    }

    fn expr(&mut self, e: &Expr) {
        match e {
            Expr::Ctor(c, ys) => {
                self.t("ctor");
                self.ctor(c);
                self.args(ys);
            }
            Expr::Reset(n, x) => {
                self.t("reset");
                self.t(n);
                self.t(x);
            }
            Expr::Reuse(x, c, tag, ys) => {
                self.t("reuse");
                self.t(x);
                self.t(u8::from(*tag));
                self.ctor(c);
                self.args(ys);
            }
            Expr::Proj(i, x) => {
                self.t("proj");
                self.t(i);
                self.t(x);
            }
            Expr::UProj(i, x) => {
                self.t("uproj");
                self.t(i);
                self.t(x);
            }
            Expr::SProj(n, o, x) => {
                self.t("sproj");
                self.t(n);
                self.t(o);
                self.t(x);
            }
            Expr::Fap(f, ys) => {
                self.t("fap");
                self.word(&f.to_string());
                self.args(ys);
            }
            Expr::Pap(f, ys) => {
                self.t("pap");
                self.word(&f.to_string());
                self.args(ys);
            }
            Expr::Ap(f, ys) => {
                self.t("ap");
                self.t(f);
                self.args(ys);
            }
            Expr::Box(t, x) => {
                self.t("box");
                self.ty(t);
                self.t(x);
            }
            Expr::Unbox(x) => {
                self.t("unbox");
                self.t(x);
            }
            Expr::Lit(LitVal::Num(n), _) => {
                self.t("num");
                self.t(n);
            }
            Expr::Lit(LitVal::Str(s), _) => {
                self.t("str");
                self.word(s);
            }
            Expr::IsShared(x) => {
                self.t("isshared");
                self.t(x);
            }
        }
    }

    fn body(&mut self, b: &FnBody) {
        self.t(b.instrs.len());
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, t, e) => {
                    self.t("let");
                    self.t(x);
                    self.ty(t);
                    self.expr(e);
                }
                Instr::Jdecl(j, ps, jb) => {
                    self.t("block");
                    self.t(j);
                    self.params(ps);
                    self.body(jb);
                }
                Instr::Set(x, i, y) => {
                    self.t("set");
                    self.t(x);
                    self.t(i);
                    self.arg(y);
                }
                Instr::SetTag(x, c) => {
                    self.t("settag");
                    self.t(x);
                    self.t(c);
                }
                Instr::USet(x, i, y) => {
                    self.t("uset");
                    self.t(x);
                    self.t(i);
                    self.t(y);
                }
                Instr::SSet(x, n, o, y, t) => {
                    self.t("sset");
                    self.t(x);
                    self.t(n);
                    self.t(o);
                    self.t(y);
                    self.ty(t);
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
                } => {
                    self.t(if matches!(i, Instr::Inc { .. }) {
                        "inc"
                    } else {
                        "dec"
                    });
                    self.t(x);
                    self.t(n);
                    self.t(u8::from(*check));
                    self.t(u8::from(*persistent));
                }
                Instr::Del(x) => {
                    self.t("del");
                    self.t(x);
                }
            }
        }
        match &b.term {
            Terminal::Case { x, x_ty, alts, .. } => {
                self.t("case");
                self.t(x);
                self.ty(x_ty);
                self.t(alts.len());
                for a in alts {
                    match a {
                        Alt::Ctor(c, b) => {
                            self.t("alt");
                            self.ctor(c);
                            self.body(b);
                        }
                        Alt::Default(b) => {
                            self.t("default");
                            self.body(b);
                        }
                    }
                }
            }
            Terminal::Ret(a) => {
                self.t("ret");
                self.arg(a);
            }
            Terminal::Jmp(j, ys) => {
                self.t("jmp");
                self.t(j);
                self.args(ys);
            }
            Terminal::Unreachable => self.t("unreachable"),
        }
    }
}

/// What the ownership checker (`opt::own`) says of `d`: `yes` and the certificate, `no` and why, or
/// `skip` for a function outside its proof, with an object in its frame or a result in registers.
fn verdict(d: &Decl, notes: &Notes, sigs: &Sigs) -> String {
    if !notes.stack.is_empty() || notes.returned.is_some() {
        return "skip".into();
    }
    match crate::opt::own::certify(d, sigs) {
        Ok(c) => format!("yes {c}"),
        Err(e) if ["reset", "reuse that keeps a tag"].contains(&&*e) => "skip".into(),
        Err(e) => format!("no {e}"),
    }
}

/// What the ownership checker knows of the functions called.
type Sigs<'a> = dyn Fn(&Name) -> Option<crate::opt::own::Sig> + 'a;

/// The lines for `d`: the function, and what the ownership checker says of it, given `sigs`; `body_of`
/// as in [`line`].
pub(super) fn lines(
    d: &Decl,
    path: Path,
    notes: &Notes,
    body_of: &dyn Fn(&Name) -> Option<std::sync::Arc<Decl>>,
    sigs: &Sigs,
) -> String {
    if !matches!(d, Decl::Fdecl { .. }) {
        return String::new();
    }
    let own = verdict(d, notes, sigs).replace('\n', " ");
    format!("{}\nown {own}\n", line(d, path, notes, body_of))
}

/// `old`, and what both checks say of `new`, made of it, and of copies of that damaged on purpose
/// ([`super::damage`]), for the checks in Lean to say the same of each (spec 048 FR4).
pub(super) fn damaged(
    old: &Decl,
    new: &Reused,
    body_of: &dyn Fn(&Name) -> Option<std::sync::Arc<Decl>>,
    sigs: &Sigs,
) -> String {
    let (
        Decl::Fdecl { body: was, .. },
        Decl::Fdecl {
            name,
            params,
            ty,
            body,
            info,
        },
    ) = (old, new.decl())
    else {
        return String::new();
    };
    let (waiting, notes) = (new.waiting(), Notes::default());
    let of = |body: FnBody| Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body,
        info: info.clone(),
    };
    let mut out = format!("was {}\n", line(old, Path::Executable, &notes, body_of));
    let mut say = |waiting: &Waiting, body: FnBody| {
        let mut w = Out("waits".into());
        let sorted: BTreeMap<_, _> = waiting.iter().collect();
        w.t(sorted.len());
        for (j, xs) in sorted {
            w.t(j);
            w.vars(xs);
        }
        let same = if second_check(waiting, was, &body) {
            "yes"
        } else {
            "no"
        };
        out += &w.0;
        out += &format!(
            "\n{}same {same}\n",
            lines(&of(body), Path::Executable, &notes, body_of, sigs)
        );
    };
    say(waiting, body.clone());
    for b in super::damage::copies(body) {
        say(waiting, b);
    }
    for b in super::damage::ambiguous(body, &join_numbers(body)) {
        say(waiting, b);
    }
    for (j, xs) in waiting {
        // a cell more, one less, none, and one twice
        let more = xs
            .iter()
            .copied()
            .chain([params.first().map_or(0, |p| p.x)]);
        let twice = xs.iter().chain(xs).copied();
        let less = xs[1..].to_vec();
        for xs in [more.collect(), twice.collect(), less, Vec::new()] {
            let mut waiting = waiting.clone();
            waiting.insert(*j, xs);
            say(&waiting, body.clone());
        }
    }
    out
}

/// How many bytes [`damaged_loop`] writes of one function's damaged copies, about.
const DAMAGE: usize = 6 << 20;

/// `old`, the state the copy of its loop is for, and what the check says of `new`, made of it, and of copies damaged on
/// purpose: of the new code, of the old, and of the state, each with what was done to it (spec 048 FR8).
pub(super) fn damaged_loop(
    old: &Decl,
    new: &Unpacked,
    body_of: &dyn Fn(&Name) -> Option<std::sync::Arc<Decl>>,
    sigs: &Sigs,
    c_alone: &dyn Fn(&Name) -> bool,
) -> String {
    let (Decl::Fdecl { body: was, .. }, Decl::Fdecl { body: now, .. }) = (old, new.decl()) else {
        return String::new();
    };
    let with = |d: &Decl, body: &FnBody| {
        let mut d = d.clone();
        if let Decl::Fdecl { body: b, .. } = &mut d {
            *b = body.clone();
        }
        d
    };
    let notes = Notes::default();
    let written = |d: &Decl| line(d, Path::Executable, &notes, body_of);
    let mut alone = Out("alone".into());
    let mut called = Vec::new();
    was.callees(&mut called);
    for f in called.iter().filter(|f| c_alone(f)) {
        alone.word(&f.to_string());
    }
    let mut out = String::new();
    let from = |out: &mut String, old: &Decl, state: &Shapes| {
        *out += &format!("was {}\n{}\n{}\n", written(old), state.text(), alone.0);
    };
    let say = |out: &mut String, what: &str, old: &Decl, d: &Decl, state: &Shapes| {
        let verdict = match new.verdict(old, d, state, sigs, c_alone) {
            Ok(()) => "yes".to_string(),
            Err(e) => format!("no {e}"),
        };
        *out += &format!("loop {}\nsays {what}: {verdict}\n", written(d));
    };
    from(&mut out, old, new.state());
    say(&mut out, "nothing", old, new.decl(), new.state());
    let is_element = |f: &Name| sigs(f).is_some_and(|s| s.element);
    // (which of them, so that no more than `some` are left)
    let step = |copies: usize, some: usize| copies.div_ceil(some).max(1);
    // (of a long function some)
    let mut room = DAMAGE;
    let copies = super::damage::loop_copies(now, &is_element);
    let some = (room / written(new.decl()).len()).max(8);
    for (what, b) in copies.iter().step_by(step(copies.len(), some)) {
        say(&mut out, what, old, &with(new.decl(), b), new.state());
    }
    room /= 2;
    let some = (room / (written(new.decl()).len() + written(old).len())).max(4);
    let copies = super::damage::loop_copies(was, &is_element);
    for (what, b) in copies.iter().step_by(step(copies.len(), some)) {
        let old = with(old, b);
        from(&mut out, &old, new.state());
        let what = format!("in the old code, {what}");
        say(&mut out, &what, &old, new.decl(), new.state());
    }
    let states = new.state().damaged();
    for (what, state) in states.iter().step_by(step(states.len(), some)) {
        from(&mut out, old, state);
        say(&mut out, what, old, new.decl(), state);
    }
    out
}

/// The line for `d`, compiled on `path` with `notes`; `body_of` reads its callees (a constant's body says
/// what it holds).
fn line(
    d: &Decl,
    path: Path,
    notes: &Notes,
    body_of: &dyn Fn(&Name) -> Option<std::sync::Arc<Decl>>,
) -> String {
    let Decl::Fdecl {
        name,
        params,
        ty,
        body,
        ..
    } = d
    else {
        return String::new();
    };
    let mut o = Out("fn".into());
    o.t(match path {
        Path::Executable => "exe",
        Path::Library => "lib",
        Path::Jit => "jit",
    });
    o.word(&name.to_string());
    o.params(params);
    o.ty(ty);
    o.t("notes");
    // (whether counts are kept as if the program had one thread: never; the IR of a known bug has 1)
    o.t(0);
    o.vars(&notes.stack);
    o.vars(&notes.jumps);
    // (resets and reuses without their check, objects taken as not persistent, fields not stored
    // again: none, since no analysis claims it; the IR of known bugs has some)
    for _ in 0..4 {
        o.t(0);
    }
    match &notes.returned {
        None => o.t("whole"),
        Some(cs) => {
            o.t("registers");
            o.t(cs.len());
            cs.iter().for_each(|c| o.ctor(c));
        }
    }
    let mut called = Vec::new();
    body.callees(&mut called);
    let called: BTreeMap<String, Name> = called.into_iter().map(|f| (f.to_string(), f)).collect();
    o.t("calls");
    o.t(called.len());
    for (s, f) in &called {
        o.word(s);
        match body_of(f) {
            Some(g) => {
                o.t(match &*g {
                    Decl::Fdecl { .. } => "code",
                    Decl::Extern { .. } => "extern",
                });
                o.params(g.params());
                match &*g {
                    Decl::Fdecl { ty, .. } => {
                        o.ty(ty);
                        // what a constant is known to be, as register returns take it
                        let c = crate::conv::mv::constant_ctor(g.as_ref());
                        o.t(u8::from(c.is_some()));
                        if let Some(c) = &c {
                            o.ctor(c);
                        }
                    }
                    Decl::Extern { ty, ext, .. } => {
                        o.ty(ty);
                        o.word(match super::c_extern_entry(ext) {
                            Some(ExternEntry::Standard(_, sym)) => sym,
                            Some(_) => "?",
                            None => "",
                        });
                    }
                }
            }
            None => o.t("unknown"),
        }
    }
    o.t("body");
    o.body(body);
    o.0
}
