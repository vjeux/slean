//! spec 048 FR1: the IR as the code generator gets it, for the ownership checker in Lean
//! (`proofs/ir-ownership/IrOwnership.lean`): with `SLEAN_LOG=ir-dump=<file>`, each function's final body, the
//! annotations its lowering follows, and the signatures of the functions it calls, written from
//! the same data at the last step before lowering, whatever path compiles it.
//!
//! One line per function, tokens separated by one space, every list with its length first. A
//! token's own spaces, line ends and `%` are written `%20`, `%0A`, `%25` (an empty one `%`).

use std::collections::hash_map::HashMap;
use std::fmt::Write;
use std::rc::Rc;

use slean_base::hash::table::by_key;

use crate::name::Name;
use crate::opt::judged::Verdict;
use crate::opt::loops::{Shapes, Unpacked};
use crate::opt::own::{self, Certificate, Found, Granted, OnArray, Sig, Sigs};
use crate::opt::reuse::{Waiting, join_numbers, second_check};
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
#[derive(Clone, Default)]
pub(super) struct Notes {
    /// The constructors that are made in the function's frame, each with its place there.
    pub stack: Vec<(u32, u32)>,
    /// The calls lowered to a jump that ends the frame: its own turns, and tail calls.
    pub jumps: Vec<u32>,
    /// The constructors it returns in registers, when it is such an entry.
    pub returned: Option<Vec<CtorInfo>>,
    /// The calls, by the variables that they are bound to, that go to the second form of what they call (spec 048 FR18).
    pub once: Vec<u32>,
}

/// spec 046 FR8: a line for the code `f` of the function `name`, as the code generator gets it: its hash. Numbers of
/// eight and more hexadecimal digits are counted as they come, since most are addresses, which another process has
/// others of.
pub(super) fn code(name: &str, f: &cranelift_codegen::ir::Function) -> String {
    let text = f.display().to_string();
    let hash = slean_base::hash::hex(&slean_base::hash::digest(
        without_addresses(&text).as_bytes(),
    ));
    format!("code {} {}\n", name.replace([' ', '\n'], "_"), &hash[..32])
}

fn without_addresses(text: &str) -> String {
    let mut known: HashMap<&str, usize> = HashMap::new();
    let mut out = String::with_capacity(text.len());
    let mut parts = text.split("0x");
    out.push_str(parts.next().unwrap_or_default());
    for part in parts {
        let digit = |c: char| c.is_ascii_hexdigit() || c == '_';
        let (number, rest) = part.split_at(part.find(|c| !digit(c)).unwrap_or(part.len()));
        let digits = number.trim_start_matches(['0', '_']);
        if digits.chars().filter(|c| *c != '_').count() < 8 {
            let _ = write!(out, "0x{number}{rest}");
        } else {
            let next = known.len();
            let _ = write!(out, "@{}{rest}", known.entry(digits).or_insert(next));
        }
    }
    out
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

    /// Each parameter, as `sig` promises: taken (`o`), and held once (`h`), borrowed (`b`), and left untouched (`u`). Of the array of a
    /// C function that slean knows: that it returns it changed (`c`), or only reads it (`r`).
    fn params(&mut self, ps: &[Param], sig: Option<&Sig>) {
        let is =
            |of: fn(&Sig) -> &Vec<bool>, k: usize| sig.is_some_and(|s| of(s).get(k) == Some(&true));
        let array = sig.and_then(|s| s.on_array);
        self.t(ps.len());
        for (k, p) in ps.iter().enumerate() {
            self.t(p.x);
            self.t(match p.borrow {
                _ if array == Some(OnArray::Changes(k)) => "c",
                _ if array == Some(OnArray::Reads(k)) => "r",
                true if is(|s| &s.untouched, k) => "u",
                true => "b",
                false if is(|s| &s.held, k) => "h",
                false => "o",
            });
            self.ty(&p.ty);
        }
    }

    /// The type of a result, and whether `sig` promises it held once.
    fn ret(&mut self, t: &IrType, sig: Option<&Sig>) {
        self.ty(t);
        if sig.is_some_and(|s| s.held_ret) {
            self.t("held");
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
            Expr::Reuse(x, c, left, ys) => {
                self.t("reuse");
                self.t(x);
                self.t(u8::from(!left.tag));
                self.ctor(c);
                if left.cell || !left.fields.is_empty() {
                    self.t("left");
                    self.t(u8::from(left.cell));
                    self.vars(&left.fields);
                }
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
                    self.params(ps, None);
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

/// What the ownership checker (`opt::own`) says of `d`.
fn certified(d: &Decl, notes: &Notes, sigs: &Sigs) -> Result<Certificate, String> {
    let frame = notes.stack.iter().copied().collect();
    if notes.once.is_empty() {
        return own::certify(d, &frame, sigs);
    }
    let told = |f: &Name| sigs(f).map(|s| Rc::new(Sig::clone(&s).reading()));
    own::certify_once(d, &frame, &notes.once.iter().copied().collect(), &told)
}

/// The same as a word: `yes` and the certificate, `no` and why, or `skip` for a function outside its proof.
fn verdict(d: &Decl, notes: &Notes, sigs: &Sigs) -> String {
    match certified(d, notes, sigs) {
        Ok(c) => format!("yes {c}"),
        Err(e) if e == "reset" => "skip".into(),
        Err(e) => format!("no {e}"),
    }
}

/// The lines for `d`: the function, and what the ownership checker says of it, given `sigs`; `env` as in [`line`].
pub(super) fn lines(
    d: &Decl,
    path: Path,
    notes: &Notes,
    env: &dyn super::JitEnv,
    sigs: &Sigs,
) -> String {
    if !matches!(d, Decl::Fdecl { .. }) {
        return String::new();
    }
    let own = verdict(d, notes, sigs).replace('\n', " ");
    format!("{}\nown {own}\n", line(d, path, notes, env, sigs))
}

/// `d` with promises put in on purpose, and what the ownership checker says of each (spec 048 FR4): that `d` takes what it
/// takes held once, or returns its result so, and the same of the functions that it calls; and that an array which one more of its
/// calls changes is held once there (FR18). Some of them are right. A wrong one the check in Lean has to refuse too: for that the line
/// after it has the states that hold without the promise.
pub(super) fn promised(
    d: &Decl,
    path: Path,
    notes: &Notes,
    env: &dyn super::JitEnv,
    sigs: &Sigs,
) -> String {
    let Ok(without) = certified(d, notes, sigs) else {
        return String::new();
    };
    // (what C's code takes and returns is what the table says, and nobody can promise it)
    let own = |f: &Name| matches!(env.body(f).as_deref(), Some(Decl::Fdecl { .. }));
    let object = |t: &IrType| matches!(t, IrType::Object | IrType::TObject);
    let owned = |p: &Param| !p.borrow && object(&p.ty);
    let me = d.name();
    let mut called = Vec::new();
    if let Decl::Fdecl { body, .. } = d {
        body.callees(&mut called);
    }
    called.sort_by_cached_key(|f| f.to_string());
    called.dedup();
    called.retain(|f| own(f));
    let mut out = String::new();
    let mut say = |notes: &Notes, sigs: &Sigs| {
        let l = lines(d, path, notes, env, sigs);
        out += &l;
        if l.contains("\nown no ") {
            out += &format!("with {without}\n");
        }
    };
    let more = own::changes(d, sigs).into_iter();
    for x in more.filter(|x| !notes.once.contains(x)).take(PROMISES) {
        let mut notes = notes.clone();
        notes.once.push(x);
        say(&notes, sigs);
    }
    let mut with = |takes: &dyn Fn(&Name) -> bool, returns: &dyn Fn(&Name) -> bool| {
        let sigs = |f: &Name| {
            let mut s = Sig::clone(&*sigs(f)?);
            if takes(f) {
                s.held = s.params.iter().map(owned).collect();
            }
            s.held_ret |= returns(f) && object(&s.ret);
            Some(Rc::new(s))
        };
        say(notes, &sigs);
    };
    let none = |_: &Name| false;
    let takes = |f: &Name| sigs(f).is_some_and(|s| s.params.iter().any(owned));
    if takes(me) {
        with(&|f| f == me, &none);
    }
    if sigs(me).is_some_and(|s| object(&s.ret)) {
        with(&none, &|f| f == me);
        if !called.is_empty() {
            with(&none, &|f| f == me || own(f));
        }
    }
    for g in called.iter().filter(|g| takes(g)).take(PROMISES) {
        with(&|f| f == g, &none);
    }
    out
}

/// Of how many functions that one calls [`promised`] says that they take what they take held once.
const PROMISES: usize = 3;

/// `old`, and what both checks say of `new`, made of it with the cells `waiting` at its join points, and of copies of that
/// damaged on purpose ([`super::damage`]), for the checks in Lean to say the same of each (spec 048 FR4).
pub(super) fn damaged(
    old: &Decl,
    new: &Decl,
    waiting: &Waiting,
    env: &dyn super::JitEnv,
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
    ) = (old, new)
    else {
        return String::new();
    };
    let notes = Notes::default();
    let of = |body: FnBody| Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body,
        info: info.clone(),
    };
    let mut out = format!("was {}\n", line(old, Path::Executable, &notes, env, sigs));
    let mut say = |waiting: &Waiting, body: FnBody| {
        let mut w = Out("waits".into());
        let sorted = by_key(waiting);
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
            lines(&of(body), Path::Executable, &notes, env, sigs)
        );
    };
    say(waiting, body.clone());
    for b in super::damage::copies(body) {
        say(waiting, b);
    }
    for b in super::damage::ambiguous(body, &join_numbers(body)) {
        say(waiting, b);
    }
    for (j, xs) in by_key(waiting) {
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

/// How many bytes [`damaged_change`] writes of one function's damaged copies, about: of one whose loop is unpacked, and of another.
/// (Of the others there are thousands, and the short ones have every kind.)
const DAMAGE: [usize; 2] = [6 << 20, 8 << 10];

/// `old`, and what the comparison says of `new`, which a pass made of it, and of copies damaged on purpose: of the new code, of the
/// old, and of the state that the copy of its loop is for, if `new` has one (`copy`), each with what was done to it (spec 048 FR8).
pub(super) fn damaged_change(
    old: &Decl,
    new: &Decl,
    copy: Option<&Unpacked>,
    env: &dyn super::JitEnv,
    sigs: &Sigs,
    granted: &dyn Fn(&Name) -> Granted,
) -> String {
    let (Decl::Fdecl { body: was, .. }, Decl::Fdecl { body: now, .. }) = (old, new) else {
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
    let written = |d: &Decl| line(d, Path::Executable, &notes, env, sigs);
    let mut called = Vec::new();
    was.callees(&mut called);
    let that = |word: &str, is: fn(Granted) -> bool| {
        let mut out = Out(word.into());
        for f in called.iter().filter(|f| is(granted(f))) {
            out.word(&f.to_string());
        }
        out.0
    };
    let granted_ones = [that("alone", |g| g.alone), that("unseeing", |g| g.unseeing)].join("\n");
    let from = |out: &mut String, old: &Decl, state: Option<&Shapes>| {
        let state = state.map_or("change".into(), Shapes::text);
        *out += &format!("was {}\n{state}\n{granted_ones}\n", written(old));
    };
    let say = |out: &mut String, what: &str, old: &Decl, d: &Decl, state: Option<&Shapes>| {
        let v = match (copy, state) {
            (Some(new), Some(state)) => new.verdict(old, d, state, sigs, granted),
            _ => Verdict::changed(old, d, sigs, granted),
        };
        let (new, meets) = (written(d), v.meets());
        let said = v.said.map_or_else(|e| format!("no {e}"), |()| "yes".into());
        *out += &format!("new {new}\nmeets {meets}\nsays {what}: {said}\n");
    };
    let state = copy.map(Unpacked::state);
    let mut out = String::new();
    from(&mut out, old, state);
    say(
        &mut out,
        if copy.is_some() { "a loop" } else { "a change" },
        old,
        new,
        state,
    );
    // (which of them, so that no more than `some` are left)
    let step = |copies: usize, some: usize| copies.div_ceil(some).max(1);
    // (of a long function some; of one that takes the room by itself none, unless its loop is unpacked)
    let mut room = DAMAGE[usize::from(copy.is_none())];
    let one = written(new).len() + written(old).len();
    if copy.is_none() && one > room / 4 {
        return out;
    }
    let reads = |f: &Name| sigs(f).is_some_and(|s| s.element.is_some());
    let copies = super::damage::changed_copies(now, &reads);
    let some = (room / written(new).len()).max(8);
    for (what, b) in copies.iter().step_by(step(copies.len(), some)) {
        say(&mut out, what, old, &with(new, b), state);
    }
    room /= 2;
    let some = (room / one).max(4);
    let copies = super::damage::changed_copies(was, &reads);
    for (what, b) in copies.iter().step_by(step(copies.len(), some)) {
        let old = with(old, b);
        from(&mut out, &old, state);
        let what = format!("in the old code, {what}");
        say(&mut out, &what, &old, new, state);
    }
    let states = state.map_or(Vec::new(), Shapes::damaged);
    for (what, state) in states.iter().step_by(step(states.len(), some)) {
        from(&mut out, old, Some(state));
        say(&mut out, what, old, new, Some(state));
    }
    out
}

/// How many damaged copies [`damaged_inline`] writes of one function with others' code in it, at most: of the new code, of the old
/// one, and of a callee's; of one function in how many; and of none that has more instructions than this.
const INLINE_DAMAGE: [usize; 3] = [6, 2, 2];
const INLINE_DAMAGED: usize = 4;
const INLINE_DAMAGED_SIZE: usize = 400;

/// `old`, the functions whose code `new` has in the place of calls, and what the check says of `new` and of copies damaged on
/// purpose: of the new code, of the old one, and of the callees', each with what was done to it (spec 048 FR10). With each yes the
/// certificate that Lean's version has to accept, also where this one refuses only for what that doesn't read, and with each other no
/// that of the undamaged one. After each function that was there before comes what the first check says of it.
pub(super) fn damaged_inline(
    old: &Decl,
    new: &Decl,
    callee: &dyn Fn(&Name) -> Option<std::sync::Arc<Decl>>,
    path: Path,
    env: &dyn super::JitEnv,
    sigs: &Sigs,
) -> String {
    let with = |d: &Decl, body: &FnBody| {
        let mut d = d.clone();
        if let Decl::Fdecl { body: b, .. } = &mut d {
            *b = body.clone();
        }
        d
    };
    let body = |d: &Decl| match d {
        Decl::Fdecl { body, .. } => body.clone(),
        Decl::Extern { .. } => unreachable!(),
    };
    let notes = Notes::default();
    let written = |d: &Decl| line(d, path, &notes, env, sigs);
    let certified =
        |old: &Decl, new: &Decl, callee: &dyn Fn(&Name) -> Option<std::sync::Arc<Decl>>| {
            crate::opt::judged::inline_verdict(old, new, callee, sigs)
        };
    // (a refusal of the undamaged one has no certificate: Lean's version is not asked)
    let first = certified(old, new, callee);
    let name = |f: &Name| {
        let mut o = Out(String::new());
        o.word(&f.to_string());
        o.0[1..].to_string()
    };
    let mut callees: Vec<Name> = first.1.callees().cloned().collect();
    callees.sort_by_cached_key(|f| f.to_string());
    callees.dedup();
    let mut out = String::new();
    let from = |out: &mut String, old: &Decl, other: Option<&Decl>| {
        let own = |d: &Decl| verdict(d, &notes, sigs).replace('\n', " ");
        *out += &format!("before {}\nown {}\n", written(old), own(old));
        for f in &callees {
            let d = other.filter(|d| d.name() == f).cloned();
            let Some(d) = d.or_else(|| callee(f).map(|d| (*d).clone())) else {
                continue;
            };
            *out += &format!("callee {}\nown {}\n", written(&d), own(&d));
        }
    };
    let say = |out: &mut String, what: &str, new: &Decl, said: &(Result<(), String>, Found)| {
        let (told, cert) = match (said, &first) {
            ((Ok(()), c), _) => ("yes".to_string(), c.text(&name)),
            ((Err(e), c), _) if e.ends_with("(beyond the proof)") => {
                (format!("no {e}"), c.text(&name))
            }
            ((Err(e), _), (Ok(()), c)) => (format!("no {e}"), c.text(&name)),
            ((Err(e), _), _) => (format!("no {e}"), "none".to_string()),
        };
        *out += &format!(
            "after {}\ncert {cert}\ninline {what}: {told}\n",
            written(new)
        );
    };
    from(&mut out, old, None);
    say(&mut out, "nothing", new, &first);
    // (which of them: another part of the kinds for each function, the same one in every run)
    let of_name = old.name().to_string();
    let turn = (of_name.bytes()).fold(7usize, |h, b| h.wrapping_mul(31).wrapping_add(b.into()));
    let size = super::inline::size(&body(new));
    if first.0.is_err() || turn % INLINE_DAMAGED != 0 || size > INLINE_DAMAGED_SIZE {
        return out;
    }
    let turn = turn / INLINE_DAMAGED;
    let reads = |f: &Name| sigs(f).is_some_and(|s| s.element.is_some());
    let copies = |b: &FnBody| {
        let mut copies = super::damage::changed_copies(b, &reads);
        copies.extend(super::damage::other_ends(b));
        let two = super::damage::ambiguous(b, &join_numbers(b)).into_iter();
        copies.extend(two.map(|b| ("a join point given another's number".to_string(), b)));
        copies
    };
    let some = |copies: Vec<(String, FnBody)>, n: usize| {
        let step = copies.len().div_ceil(n).max(1);
        copies.into_iter().skip(turn % step).step_by(step)
    };
    let [of_new, of_old, of_callee] = INLINE_DAMAGE;
    for (what, b) in some(copies(&body(new)), of_new) {
        let new = with(new, &b);
        say(&mut out, &what, &new, &certified(old, &new, callee));
    }
    for (what, b) in some(copies(&body(old)), of_old) {
        let old = with(old, &b);
        from(&mut out, &old, None);
        say(
            &mut out,
            &format!("in the old code, {what}"),
            new,
            &certified(&old, new, callee),
        );
    }
    if let Some(d) = callees.get(turn % callees.len().max(1)).and_then(callee) {
        for (what, b) in some(copies(&body(&d)), of_callee) {
            let d = std::sync::Arc::new(with(&d, &b));
            from(&mut out, old, Some(&d));
            let other = |f: &Name| {
                if f == d.name() {
                    Some(d.clone())
                } else {
                    callee(f)
                }
            };
            say(
                &mut out,
                &format!("in the callee, {what}"),
                new,
                &certified(old, new, &other),
            );
        }
    }
    out
}

/// How many damaged copies [`damaged_unmade`] writes of one function, at most: of the new code, of the old one, and of both alike.
const UNMADE_DAMAGE: [usize; 3] = [60, 30, 30];

/// `old`, and `new`, which is that without some of its closures or the copy `copy` of it for one that it's given, with what the check says of the two (spec 048 FR25), and the same of copies
/// damaged on purpose: of the new code, of the old one, and of both alike. With each comes what the check goes by, and with one that's refused what it goes by undamaged. After each
/// old function comes what the first check says of it.
pub(super) fn damaged_unmade(
    (old, new): (&Decl, &Decl),
    copy: Option<&own::Copied>,
    copies: &[own::Copied],
    path: Path,
    env: &dyn super::JitEnv,
    sigs: &Sigs,
) -> String {
    let (Decl::Fdecl { body: was, .. }, Decl::Fdecl { body: now, .. }) = (old, new) else {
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
    let written = |d: &Decl| line(d, path, &notes, env, sigs);
    let word = |f: &Name| {
        let mut o = Out(String::new());
        o.word(&f.to_string());
        o.0[1..].to_string()
    };
    let verdict_of =
        |old: &Decl, new: &Decl| crate::opt::judged::unmade_verdict(old, new, copy, copies, sigs);
    let told = |found: &own::LeftOut| found.text(copy.map(|c| (c, new)), &word);
    let first = told(&verdict_of(old, new).1);
    let mut out = String::new();
    let from = |out: &mut String, old: &Decl| {
        let own = verdict(old, &notes, sigs).replace('\n', " ");
        *out += &format!("before {}\nown {own}\n", written(old));
    };
    let say = |out: &mut String, what: &str, old: &Decl, new: &Decl| {
        let (said, found) = verdict_of(old, new);
        let (said, found) = match said {
            Ok(()) => ("yes".to_string(), told(&found)),
            Err(e) => (format!("no {e}"), first.clone()),
        };
        *out += &format!(
            "after {}\nunmade {found}\nunmake {what}: {said}\n",
            written(new)
        );
    };
    from(&mut out, old);
    say(&mut out, "nothing", old, new);
    let reads = |f: &Name| sigs(f).is_some_and(|s| s.element.is_some());
    let damaged = |b: &FnBody| {
        let mut all = super::damage::changed_copies(b, &reads);
        all.extend(super::damage::other_ends(b));
        let two = super::damage::ambiguous(b, &join_numbers(b)).into_iter();
        all.extend(two.map(|b| ("a join point given another's number".to_string(), b)));
        all
    };
    let some = |all: Vec<(String, FnBody)>, n: usize| {
        let step = all.len().div_ceil(n).max(1);
        all.into_iter().step_by(step)
    };
    let [of_new, of_old, of_both] = UNMADE_DAMAGE;
    for (what, b) in some(damaged(now), of_new) {
        say(&mut out, &what, old, &with(new, &b));
    }
    for (what, b) in some(damaged(was), of_old) {
        let old = with(old, &b);
        from(&mut out, &old);
        say(&mut out, &format!("in the old code, {what}"), &old, new);
    }
    // (an instruction of which both have one, alike, changed alike)
    let (of_new, of_old) = (damaged(now), damaged(was));
    let alike = of_old.into_iter().zip(of_new);
    let alike = alike.filter(|((a, _), (b, _))| a == b);
    let alike: Vec<_> = alike.map(|((what, b), (_, c))| (what, b, c)).collect();
    let step = alike.len().div_ceil(of_both).max(1);
    for (what, b, c) in alike.into_iter().step_by(step) {
        let old = with(old, &b);
        from(&mut out, &old);
        say(&mut out, &format!("in both, {what}"), &old, &with(new, &c));
    }
    out
}

/// How many damaged copies [`damaged_take`] writes of one function, at most: of the new code, of the old one, and of both.
const TAKE_DAMAGE: [usize; 3] = [60, 20, 60];

/// `old`, and `new`, which takes fields out, empties slots and asks for lengths early at these places, with what the check says of the two (spec 048 FR22), and the same of copies damaged
/// on purpose: of the new code, of the old one, and of both alike, where nothing but a second read of a field may be wrong. With each that's refused before the check has a
/// certificate comes that of the undamaged one. After each old function comes what the first check says of it.
pub(super) fn damaged_take(
    old: &Decl,
    new: &Decl,
    places: &own::Placed,
    path: Path,
    env: &dyn super::JitEnv,
    sigs: &Sigs,
) -> String {
    let (Decl::Fdecl { body: was, .. }, Decl::Fdecl { body: now, .. }) = (old, new) else {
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
    let written = |d: &Decl| line(d, path, &notes, env, sigs);
    let from = |out: &mut String, old: &Decl| {
        let own = verdict(old, &notes, sigs).replace('\n', " ");
        *out += &format!("before {}\nown {own}\n", written(old));
    };
    let first = own::taken(old, new, places, sigs).1;
    let say = |out: &mut String, what: &str, old: &Decl, new: &Decl, places: &own::Placed| {
        let (said, found) = own::taken(old, new, places, sigs);
        let told = said.map_or_else(|e| format!("no {e}"), |()| "yes".into());
        let found = found.or(&first);
        *out += &format!(
            "after {}\ntook {found}\ntake {what}: {told}\n",
            written(new)
        );
    };
    let reads = |f: &Name| sigs(f).is_some_and(|s| s.element.is_some());
    let some = |copies: Vec<(String, FnBody)>, n: usize| {
        let step = copies.len().div_ceil(n).max(1);
        copies.into_iter().step_by(step)
    };
    let mut out = String::new();
    from(&mut out, old);
    say(&mut out, "nothing", old, new, places);
    // (what's said to be taken where)
    for (k, s) in places.fields.iter().enumerate() {
        let mut said = |what: &str, s: Option<own::Site>| {
            let mut places = places.clone();
            places.fields.splice(k..=k, s);
            say(&mut out, what, old, new, &places);
        };
        said("a place not told of", None);
        let more = |change: &dyn Fn(&mut own::Site)| {
            let mut s = s.clone();
            change(&mut s);
            Some(s)
        };
        said("a place with another field", more(&|s| s.takes[0].i += 1));
        said("a place with another object", more(&|s| s.x = s.takes[0].y));
        said("a place with another count", more(&|s| s.takes[0].y = s.x));
        said(
            "a place with a field twice",
            more(&|s| s.takes.push(s.takes[0])),
        );
        said("a place with a field less", more(&|s| _ = s.takes.pop()));
    }
    for (k, s) in places.slots.iter().enumerate() {
        let mut said = |what: &str, s: Option<own::Slot>| {
            let mut places = places.clone();
            places.slots.splice(k..=k, s);
            say(&mut out, what, old, new, &places);
        };
        said("a place not told of", None);
        said(
            "a place with another array",
            Some(own::Slot { g: s.k, ..*s }),
        );
        said(
            "a place with another name",
            Some(own::Slot { e: s.g, ..*s }),
        );
        said(
            "a place with another index",
            Some(own::Slot { k: s.g, ..*s }),
        );
    }
    for k in 0..places.early.len() {
        let mut places = places.clone();
        places.early.remove(k);
        say(&mut out, "a length not told of", old, new, &places);
    }
    let [of_new, of_old, of_both] = TAKE_DAMAGE;
    let copies = |b: &FnBody| {
        let mut copies = super::damage::changed_copies(b, &reads);
        copies.extend(super::damage::other_ends(b));
        let two = super::damage::ambiguous(b, &join_numbers(b)).into_iter();
        copies.extend(two.map(|b| ("a join point given another's number".to_string(), b)));
        copies
    };
    for (what, b) in some(copies(now), of_new) {
        say(&mut out, &what, old, &with(new, &b), places);
    }
    let mut both = |what: &str, b: &FnBody| {
        let old = with(old, &super::damage::untaken(b, places));
        from(&mut out, &old);
        say(
            &mut out,
            &format!("in both, {what}"),
            &old,
            &with(new, b),
            places,
        );
    };
    for s in &places.fields {
        let copies = super::damage::reads_again(now, s.x, s.takes[0].i);
        some(copies, of_both).for_each(|(what, b)| both(&what, &b));
    }
    for s in &places.slots {
        let copies = super::damage::slot_read_again(now, s, &reads);
        some(copies, of_both).for_each(|(what, b)| both(&what, &b));
    }
    for n in &places.early {
        let copies = super::damage::length_asked_again(now, *n);
        some(copies, of_both).for_each(|(what, b)| both(&what, &b));
    }
    some(copies(now), of_both).for_each(|(what, b)| both(&what, &b));
    for (what, b) in some(super::damage::changed_copies(was, &reads), of_old) {
        let old = with(old, &b);
        from(&mut out, &old);
        say(
            &mut out,
            &format!("in the old code, {what}"),
            &old,
            new,
            places,
        );
    }
    out
}

/// The line for `d`, compiled on `path` with `notes`; `env` has its callees (a constant's body says what it holds,
/// unless an initializer sets it), and `sigs` says what each promises.
fn line(d: &Decl, path: Path, notes: &Notes, env: &dyn super::JitEnv, sigs: &Sigs) -> String {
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
    let sig = sigs(name);
    o.params(params, sig.as_deref());
    o.ret(ty, sig.as_deref());
    o.t("notes");
    // (whether counts are kept as if the program had one thread: never; the IR of a known bug has 1)
    o.t(0);
    o.t(notes.stack.len());
    for (x, place) in &notes.stack {
        o.t(x);
        o.t(place);
    }
    o.vars(&notes.jumps);
    // (resets and reuses without their check, objects taken as not persistent, fields not stored
    // again: none, since no analysis claims it; the IR of known bugs has some)
    for _ in 0..4 {
        o.t(0);
    }
    if !notes.once.is_empty() {
        o.t("once");
        o.vars(&notes.once);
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
    // (in the order of their texts, one of two that read alike after the other)
    let mut called: Vec<(String, Name)> = called.into_iter().map(|f| (f.to_string(), f)).collect();
    called.sort();
    called.dedup();
    o.t("calls");
    o.t(called.len());
    for (s, f) in &called {
        o.word(s);
        match env.body(f) {
            Some(g) => {
                o.t(match &*g {
                    Decl::Fdecl { .. } => "code",
                    Decl::Extern { .. } if sigs(f).is_some_and(|s| s.held_ret) => "extern_held",
                    Decl::Extern { .. } => "extern",
                });
                let sig = sigs(f);
                o.params(g.params(), sig.as_deref());
                match &*g {
                    Decl::Fdecl { ty, .. } => {
                        o.ret(ty, sig.as_deref());
                        // what a constant is known to be, as register returns take it
                        let c = env
                            .constant(f)
                            .and_then(|c| crate::conv::mv::constant_ctor(&c));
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

#[cfg(test)]
mod tests {
    use super::without_addresses;

    /// spec 046 FR8: two processes' code of a function differs in the addresses alone; one address in two places is
    /// told from two of them, and a small number is itself.
    #[test]
    fn addresses_are_numbered_as_they_come() {
        let code = |a: &str, b: &str, n: &str| {
            without_addresses(&format!(
                "v1 = iconst.i64 {a}\nv2 = iconst.i64 {b}\nstore v1+{n}, {a}"
            ))
        };
        let one = code("0x7f12_3456_7890", "0x7f12_3456_7898", "0x18");
        assert_eq!(
            one,
            "v1 = iconst.i64 @0\nv2 = iconst.i64 @1\nstore v1+0x18, @0"
        );
        assert_eq!(
            one,
            code("0x7e00_0000_1000", "0x0000_7e00_0000_1008", "0x18")
        );
        assert_ne!(one, code("0x7f12_3456_7890", "0x7f12_3456_7890", "0x18"));
        assert_ne!(one, code("0x7f12_3456_7890", "0x7f12_3456_7898", "0x20"));
    }
}
