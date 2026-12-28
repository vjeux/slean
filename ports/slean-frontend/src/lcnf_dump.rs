//! `SLEAN_LOG=lcnf-dump=<file>`: each step of the compiler's passes on pure code, the function before and after, for the comparison of the
//! two (`proofs/lcnf`), and what a step can put in from outside: bodies, constructors, types. The simplifier is written round by round
//! (`simp`), with what comes between two rounds (`jp-cases`, its `simpJpCases?`, and `jp-arity`, its `reduceJpArity`), any other pass as
//! one step.
//!
//! A step is written at once, from its line `step` on, and all that belongs to it stands there. One line for each part, its tokens
//! separated by one space, every list with its length first. Names are numbers, those of the step's `name` lines, and variables are, too: a
//! variable has the same before and after.
//!
//! ```text
//! step
//! pass WORD
//! name N TEXT
//! same NAME PHASE           (the step left the function as it was, but for its variables' ids, and how they're held: nothing else follows)
//! skip NAME WHY             (a step that isn't here: `extern`, `dropped` for a function that the pass dropped, `unread`)
//! change NAME PHASE CODE CODE
//! body NAME CODE            (a function's code as the pass reads it. The simplifier puts one in for each set of universe levels, and
//!                            these are left out: then it has several, which are one code with other variables)
//! made NAME                 (the pass made this function, whose `body` is there)
//! spec COPY NAME            (`specialize` has made COPY of the function NAME, now or earlier; both have a `body`)
//! gives NAME RESULT         (what `elimDeadBranches` has found out about a function's result)
//! arity NAME n              (a function has n parameters)
//! arrow x n                 (the type of a variable of the old code, or of a body, says that it takes n arguments)
//! mk x CTOR                 (the same: that this is the only constructor that it can have)
//! inst x                    (the same: that it's an instance of a class)
//! former x                  (the same: that it's a type, or gives one)
//! held x FORM               (how a variable is held, `toImpureType`'s word, where that isn't `tobj`; while there are types, `T` and a
//! held-after x FORM          number, the same for the same type. `-after`: in the code after the step, where that's another one)
//! ctor NAME TYPE params fields
//! only CTOR i               (of its type nothing is left but the field i once types are gone)
//! computed CTOR IMPL k      (once types are gone IMPL stands for it, with k more fields in front, which are computed)
//! type TYPE n CTOR..
//! impl NAME NAME
//! copies n x1 y1..          (variables that stand for variables of a body, or of a local function, that was put in)
//! did WHAT n                (how often the step did what)
//! CODE   fn n p1..pn BODY
//! BODY   let x VALUE BODY | fun x n p1..pn BODY BODY | jp j n p1..pn BODY BODY | jmp j n ARG.. | cases TYPE x ALTS | ret x | unreach
//! ALTS   alt CTOR n y1..yn BODY ALTS | default BODY ALTS | end
//! VALUE  nat N | str TEXT | num TYPE N | erased | proj TYPE i x | const NAME n ARG.. | app x n ARG..
//! ARG    v x | e
//! RESULT bot | top | ctor CTOR n RESULT.. | choice n RESULT..
//! ```
//!
//! In a pass that isn't the simplifier there's a `body` for each function that the new code names and the old one doesn't, for the instances
//! that `pullInstances` computes elsewhere, and for all that the old code names where `specialize` or `elimDeadBranches` goes by it. A body
//! that's there names others: those that the compiler has made have theirs, too, and in these three passes all of them, 400 at most.
//!
//! A `let` whose type is erased is written as `erased`, whatever its value is. In a text a space, a line end, `%` and what can't be printed
//! are `%XX`, and an empty text is `%`.

use lean_obj::{LArray, LString};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::lcnf::basic::{Decl, DeclValueView, LitValue, LitValueView, Param};
use lean_types::lean::compiler::lcnf::compiler_m::Phase;
use lean_types::lean::compiler::lcnf::elim_dead_branches::{Value, ValueView};
use lean_types::lean::compiler::lcnf::irrelevant::TrivialStructureInfoApi;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use slean_base::session_cache::Fresh as _;
use slean_lean::compiler::lcnf::arena::steps::{self, WRITER, Writer};
use slean_lean::compiler::lcnf::arena::{AltN, Arena, ArgN, C, CodeN, Kind, Span, V, Val};
use slean_lean::compiler::lcnf::basic::FKey;
use slean_lean::compiler::lcnf::compiler_m::beside_leans;
use slean_lean::compiler::lcnf::impure::to_impure_type::to_impure_type;
use slean_lean::compiler::lcnf::mono_types::{has_trivial_structure_q, to_mono_type};
use slean_lean::compiler::lcnf::phase_ext::{get_decl_at, get_impure_signature};
use slean_lean::compiler::lcnf::types::{is_erased, is_type_former_type};
use slean_lean::compiler_ir::compiler::implemented_by_attr::get_implemented_by_q;
use slean_lean::core::rt::core_m::CoreOps as _;
use slean_lean::tactic_do::util::expr_to_string;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// The lines of one step, and the names that they need.
#[derive(Default)]
pub(crate) struct Lines {
    names: FxHashMap<Name, usize>,
    /// The names in the order of their numbers.
    named: Vec<Name>,
    name_lines: String,
    lines: String,
    /// The variables' numbers by their ids, where the code isn't in the simplifier's arena, whose numbers they'd have.
    ids: Option<FxHashMap<FKey, V>>,
    /// The variables of the code before, by those that stand for them after it.
    renamed: FxHashMap<FKey, FKey>,
    /// The next number of a variable that gets one by its id.
    next: V,
    /// What the variables' types say: the `arrow` and `mk` lines.
    types: String,
    /// The functions of the code before that give an instance.
    instances: Vec<Name>,
    /// Each variable's type, and whether it's one of the code after the step.
    held: Vec<(bool, V, Held)>,
    /// What's said of how the variables are held, and the types' numbers.
    said: FxHashMap<V, String>,
    texts: FxHashMap<String, usize>,
}

/// What a variable is held as.
enum Held {
    /// By its type, once types are gone or where it's a constant.
    Of(Expr),
    /// By a type that can have variables in it, written so that two that are one have one text.
    Text(String),
}

fn escaped(out: &mut String, s: &str) {
    if s.is_empty() {
        out.push('%');
    }
    for b in s.bytes() {
        match b {
            b'!'..=b'$' | b'&'..=b'~' => out.push(char::from(b)),
            _ => {
                let _ = write!(out, "%{b:02X}");
            }
        }
    }
}

impl Lines {
    fn name(&mut self, n: &Name) -> usize {
        let next = self.names.len();
        if let Some(i) = self.names.get(n) {
            return *i;
        }
        self.names.insert(n.clone(), next);
        self.named.push(n.clone());
        let _ = write!(self.name_lines, "name {next} ");
        let text =
            slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true);
        escaped(&mut self.name_lines, text.as_str());
        self.name_lines.push('\n');
        next
    }

    fn t(&mut self, t: impl std::fmt::Display) {
        let _ = write!(self.lines, " {t}");
    }

    fn word(&mut self, s: &str) {
        self.lines.push(' ');
        escaped(&mut self.lines, s);
    }

    fn n(&mut self, n: &Name) {
        let i = self.name(n);
        self.t(i);
    }

    /// The number of `a`'s variable `x`.
    fn var(&mut self, a: &Arena, x: V) -> V {
        let Some(ids) = &mut self.ids else {
            return x;
        };
        let key = FKey(a.var(x).fvar.clone());
        let key = match self.renamed.get(&key) {
            Some(old) => old.clone(),
            None => key,
        };
        *ids.entry(key).or_insert_with(|| {
            self.next += 1;
            self.next - 1
        })
    }
}

/// How many arguments something of the type `ty` takes.
fn arrows(ty: &Expr) -> usize {
    use slean_lean::data::vocab::expr::consume_mdata;
    use slean_lean::data::vocab::expr2::head_beta;
    let mut n = 0;
    let mut ty = head_beta(&consume_mdata(ty));
    while let ExprView::ForallE { body, .. } = ty.view() {
        n += 1;
        ty = head_beta(&consume_mdata(body));
    }
    n
}

fn is_instance(env: &LeanEnvironment, ty: &Expr) -> bool {
    let f = slean_lean::data::vocab::expr::get_app_fn(ty);
    matches!(f.view(), ExprView::Const { decl_name, .. } if slean_lean::env::class::is_class(&env, decl_name))
}

/// The constructor of the type `ty`, if it has exactly one.
fn only_ctor(env: &LeanEnvironment, ty: &Expr) -> Option<Name> {
    use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi as _};
    let ty = slean_lean::data::vocab::expr2::head_beta(
        &slean_lean::data::vocab::expr::consume_mdata(ty),
    );
    let f = slean_lean::data::vocab::expr::get_app_fn(&ty);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    let known = slean_lean::env::environment::find_q(env.clone(), decl_name.clone(), false);
    let Some(ConstantInfoView::InductInfo { val }) = known.get().map(|info| info.view()) else {
        return None;
    };
    let mut ctors = val.ctors().iter();
    let first = ctors.next().cloned();
    first.filter(|_| ctors.next().is_none())
}

/// An arena's code, as the lines have it.
struct Reader<'a> {
    a: &'a Arena,
    out: &'a mut Lines,
    /// Whether what the variables' types say is written, too: then the environment, for the types' constructors.
    types: Option<LeanEnvironment>,
    /// Whether the code still has types with variables in them.
    base: bool,
}

impl Reader<'_> {
    /// The type `ty` without its universes and its binders' names, its variables as the lines have them.
    fn type_text(&mut self, ty: &Expr, text: &mut String) {
        use slean_lean::data::vocab::expr2::head_beta;
        let ty = head_beta(&slean_lean::data::vocab::expr::consume_mdata(ty));
        let mut two = |r: &mut Self, open: &str, a: &Expr, b: &Expr| {
            text.push_str(open);
            r.type_text(a, text);
            text.push(' ');
            r.type_text(b, text);
            text.push(')');
        };
        match ty.view() {
            ExprView::App { r#fn, arg } => two(self, "(", r#fn, arg),
            ExprView::ForallE {
                binder_type, body, ..
            } => two(self, "(>", binder_type, body),
            ExprView::Lam {
                binder_type, body, ..
            } => two(self, "(!", binder_type, body),
            ExprView::Const { decl_name, .. } => {
                let _ = write!(text, "n{}", self.out.name(decl_name));
            }
            ExprView::Bvar { de_bruijn_index } => {
                let _ = write!(text, "b{de_bruijn_index}");
            }
            ExprView::Sort { .. } => text.push('*'),
            ExprView::Fvar { fvar_id } => match self.a.lookup(fvar_id) {
                Some(x) => {
                    let _ = write!(text, "x{}", self.out.var(self.a, x));
                }
                None => text.push_str(&expr_to_string(&ty)),
            },
            _ => text.push_str(&expr_to_string(&ty)),
        }
    }

    fn v(&mut self, x: V) {
        let x = self.out.var(self.a, x);
        self.out.t(x);
    }

    /// The variable `x` where it's declared.
    fn declared(&mut self, x: V) {
        self.v(x);
        let (n, ty) = (self.out.var(self.a, x), &self.a.var(x).ty);
        let held = if self.base && !matches!(ty.view(), ExprView::Const { .. }) {
            let mut text = String::new();
            self.type_text(ty, &mut text);
            Held::Text(text)
        } else {
            Held::Of(ty.clone())
        };
        self.out.held.push((self.types.is_none(), n, held));
        let Some(env) = self.types.clone() else {
            return;
        };
        let arrows = arrows(ty);
        if arrows != 0 {
            let _ = writeln!(self.out.types, "arrow {n} {arrows}");
        }
        if is_type_former_type(ty) {
            let _ = writeln!(self.out.types, "former {n}");
        }
        if is_instance(&env, ty) {
            let _ = writeln!(self.out.types, "inst {n}");
        }
        if let Some(ctor) = only_ctor(&env, ty) {
            let ctor = self.out.name(&ctor);
            let _ = writeln!(self.out.types, "mk {n} {ctor}");
        }
    }

    fn args(&mut self, args: Span) {
        self.out.t(args.len);
        for a in self.a.args_of(args) {
            match a {
                ArgN::Var(x) => {
                    self.out.t("v");
                    self.v(*x);
                }
                ArgN::Erased | ArgN::Type(_) => self.out.t("e"),
            }
        }
    }

    fn params(&mut self, ps: Span) {
        self.out.t(ps.len);
        for p in self.a.params_of(ps) {
            self.declared(*p);
        }
    }

    fn lit(&mut self, v: &LitValue) {
        let mut num = |ty: &str, n: u64| {
            self.out.t("num");
            self.out.word(ty);
            self.out.t(n);
        };
        match v.view() {
            LitValueView::Nat { val } => self.out.t(format_args!("nat {val}")),
            LitValueView::Str { val } => {
                self.out.t("str");
                self.out.word(val.as_str());
            }
            LitValueView::Uint8 { val } => num("UInt8", val.into()),
            LitValueView::Uint16 { val } => num("UInt16", val.into()),
            LitValueView::Uint32 { val } => num("UInt32", val.into()),
            LitValueView::Uint64 { val } => num("UInt64", val),
            LitValueView::Usize { val } => num("USize", val),
        }
    }

    fn value(&mut self, v: &Val) {
        match v {
            Val::Lit(v) => self.lit(v),
            Val::Erased => self.out.t("erased"),
            Val::Proj(ty, i, x) => {
                self.out.t("proj");
                self.out.n(ty);
                self.out.t(i);
                self.v(*x);
            }
            Val::Const(f, _, args) => {
                self.out.t("const");
                self.out.n(f);
                self.args(*args);
            }
            Val::Var(f, args) => {
                self.out.t("app");
                self.v(*f);
                self.args(*args);
            }
        }
    }

    fn function(&mut self, params: Span, body: C) {
        self.out.t("fn");
        self.params(params);
        self.code(body);
    }

    fn fun(&mut self, tag: &str, f: V) {
        let Kind::Fun { params, body } = self.a.var(f).kind else {
            unreachable!("a local function without a body")
        };
        self.out.t(tag);
        self.declared(f);
        self.params(params);
        self.code(body);
    }

    fn code(&mut self, c: C) {
        let mut c = c;
        loop {
            c = match self.a.code(c) {
                CodeN::Let(x, k) => {
                    self.out.t("let");
                    self.declared(*x);
                    let Kind::Let(value) = &self.a.var(*x).kind else {
                        unreachable!("a `let` without a value")
                    };
                    if let (Val::Const(f, ..), Some(env)) = (value, &self.types)
                        && is_instance(env, &self.a.var(*x).ty)
                    {
                        self.out.instances.push(f.clone());
                    }
                    match is_erased(&self.a.var(*x).ty) {
                        true => self.out.t("erased"),
                        false => self.value(value),
                    }
                    *k
                }
                CodeN::Fun(f, k) => {
                    self.fun("fun", *f);
                    *k
                }
                CodeN::Jp(f, k) => {
                    self.fun("jp", *f);
                    *k
                }
                CodeN::Jmp(j, args) => {
                    self.out.t("jmp");
                    self.v(*j);
                    return self.args(*args);
                }
                CodeN::Return(x) => {
                    self.out.t("ret");
                    return self.v(*x);
                }
                CodeN::Unreach(_) => return self.out.t("unreach"),
                CodeN::Cases(i) => {
                    let cases = &self.a.cases[*i as usize];
                    self.out.t("cases");
                    self.out.n(&cases.type_name);
                    self.v(cases.discr);
                    for alt in self.a.alts_of(cases.alts) {
                        match alt {
                            AltN::Alt(ctor, fields, k) => {
                                self.out.t("alt");
                                self.out.n(ctor);
                                self.params(*fields);
                                self.code(*k);
                            }
                            AltN::Default(k) => {
                                self.out.t("default");
                                self.code(*k);
                            }
                        }
                    }
                    return self.out.t("end");
                }
            }
        }
    }
}

/// A step that's being written down. The simplifier changes its arena's variables in place, so the code before a step is written before it.
struct Step {
    out: Lines,
    pass: String,
    phase: Phase,
    /// The function's line but for its first word.
    of: String,
    before: String,
    /// How many names the code before has.
    names_before: usize,
    /// The bodies that it put in, templates of the arena.
    bodies: Vec<(Name, Span, C)>,
    /// What it put for a function by `implemented_by`.
    impls: Vec<(Name, Name)>,
    /// Each variable that's a copy of another one, with that.
    copies: Vec<(V, V)>,
    /// How often it did what.
    did: BTreeMap<&'static str, usize>,
}

/// How many bodies a step has at most of those that others rest on.
const MANY: usize = 400;

slean_base::session_cache! {
    /// The functions that are compiled together, as the pass at hand reads them. (Nothing else has them before their code is saved.)
    static TOGETHER: RefCell<Vec<Decl>> = const { RefCell::new(Vec::new()) };
    /// Each copy that the pass at hand made for a call, with the function that was called and its code as the pass read it.
    static COPIES: RefCell<Vec<(Name, Decl)>> = const { RefCell::new(Vec::new()) };
}

fn word_of(phase: Phase) -> &'static str {
    match phase {
        Phase::Base => "base",
        _ => "mono",
    }
}

impl Step {
    fn new(
        env: LeanEnvironment,
        pass: &str,
        mut out: Lines,
        a: &Arena,
        name: &Name,
        phase: Phase,
        params: Span,
        c: C,
    ) -> Step {
        let of = format!(" {} {}", out.name(name), word_of(phase));
        let mut before = Reader {
            a,
            out: &mut out,
            types: Some(env),
            base: phase == Phase::Base,
        };
        before.function(params, c);
        let before = std::mem::take(&mut out.lines);
        Step {
            names_before: out.named.len(),
            out,
            pass: pass.to_owned(),
            phase,
            of,
            before,
            bodies: Vec::new(),
            impls: Vec::new(),
            copies: Vec::new(),
            did: BTreeMap::new(),
        }
    }

    /// Writes it, with the code after it. `made` are the functions that the step made.
    fn write(self, m: &mut CompilerM<'_>, a: &Arena, params: Span, c: C, made: &[&Decl]) {
        let Some(log) = slean_base::log("lcnf-dump") else {
            return;
        };
        let env = m.inner().env();
        let mut out = self.out;
        let mut after = Reader {
            a,
            out: &mut out,
            types: None,
            base: self.phase == Phase::Base,
        };
        after.function(params, c);
        let after = std::mem::take(&mut out.lines);
        let (pass, of) = (&self.pass, &self.of);
        // (what the code before and after says of how its variables are held; that of the bodies comes later)
        let is_held_otherwise = out.held(m, self.phase);
        if self.before == after && !is_held_otherwise {
            let name = out.name_lines.lines().next().unwrap_or_default();
            return log.write(&format!("step\npass {pass}\n{name}\nsame{of}\n"));
        }
        let _ = writeln!(out.lines, "change{of}{}{after}", self.before);
        // (what the code before names, and what's new after it; the simplifier has noted itself what it put in)
        let by_id = out.ids.is_some();
        let new = if by_id {
            self.names_before
        } else {
            out.named.len()
        };
        let mut wanted: Vec<Name> = out.named[new..].to_vec();
        let in_code = out.named.len();
        let mut there: Vec<Name> = Vec::new();
        for (name, params, c) in self.bodies {
            out.body(&env, self.phase, a, &name, params, c);
            there.push(name);
        }
        // (the others' variables have numbers by their ids, after the arena's)
        if out.ids.is_none() {
            out.ids = Some(FxHashMap::default());
            out.next = a.vars.len() as V;
        }
        for d in made {
            let name = d.to_signature().name().clone();
            if out.body_of(&env, self.phase, m, &name, d) {
                let name = out.name(&name);
                let _ = writeln!(out.lines, "made {name}");
            }
            there.push(name);
        }
        for (copy, d) in COPIES.with_fresh(|c| c.borrow().clone()) {
            if !out.names.contains_key(&copy) {
                continue;
            }
            let name = d.to_signature().name().clone();
            if !there.contains(&name) && out.body_of(&env, self.phase, m, &name, &d) {
                there.push(name.clone());
            }
            out.spec(&copy, &name);
        }
        // (an instance that's pulled is computed where it wasn't, a copy has the methods of the instances that it's made for, and what
        // `elimDeadBranches` leaves out goes by what the functions give)
        let mut most = MANY;
        let all = match pass.as_str() {
            "pullInstances" => {
                wanted.append(&mut out.instances);
                true
            }
            "specialize" => {
                wanted.extend_from_slice(&out.named[..self.names_before]);
                true
            }
            "elimDeadBranches" => {
                wanted.extend_from_slice(&out.named[..self.names_before]);
                true
            }
            // (its work ends by itself: they're all this function's own)
            "extractClosed" => {
                most = usize::MAX;
                false
            }
            _ => false,
        };
        if by_id {
            wanted.extend(out.followed(&env, in_code, all));
        }
        if pass == "specialize" {
            // (one that was made for an earlier call, or by another module, says by its name what it's a copy of)
            let earlier = out.named[self.names_before..in_code].iter();
            let earlier: Vec<Name> = earlier.filter(|n| !there.contains(n)).cloned().collect();
            for copy in earlier {
                if let Some(of) = copied_function(&copy) {
                    out.spec(&copy, &of);
                    wanted.push(of);
                }
            }
        }
        out.bodies_of(&env, m, self.phase, wanted, there, all, most);
        for (f, by) in self.impls {
            let (f, by) = (out.name(&f), out.name(&by));
            let _ = writeln!(out.lines, "impl {f} {by}");
        }
        if !self.copies.is_empty() {
            let _ = write!(out.lines, "copies {}", self.copies.len());
            for (x, of) in self.copies {
                out.t(format_args!("{x} {of}"));
            }
            out.lines.push('\n');
        }
        for (what, n) in self.did {
            let _ = writeln!(out.lines, "did {what} {n}");
        }
        if pass == "elimDeadBranches" {
            out.results(&env);
        }
        out.held(m, self.phase);
        out.functions(m, self.phase);
        out.declared(m);
        let Lines {
            name_lines,
            lines,
            types,
            ..
        } = out;
        log.write(&format!("step\npass {pass}\n{name_lines}{lines}{types}"));
    }
}

impl steps::Step for Step {
    fn put_in(&mut self, name: &Name, params: Span, c: C) {
        if !self.bodies.iter().any(|(.., b)| *b == c) {
            self.bodies.push((name.clone(), params, c));
        }
    }

    fn copied(&mut self, x: V, of: V) {
        self.copies.push((x, of));
    }

    fn did(&mut self, what: &'static str) {
        *self.did.entry(what).or_default() += 1;
    }

    fn implemented_by(&mut self, f: &Name, by: &Name) {
        self.impls.push((f.clone(), by.clone()));
    }

    fn end(self: Box<Self>, m: &mut CompilerM<'_>, a: &Arena, params: Span, c: C) {
        self.write(m, a, params, c, &[]);
    }
}

/// Writes them into the log, if somebody asks for it.
struct Dump;

/// slean's programs begin with this.
pub fn install() {
    let _ = WRITER.set(&Dump);
}

impl Writer for Dump {
    fn step(
        &self,
        m: &CompilerM<'_>,
        pass: &str,
        a: &Arena,
        name: &Name,
        phase: Phase,
        (params, c): (Span, C),
    ) -> Option<Box<dyn steps::Step>> {
        slean_base::log("lcnf-dump")?;
        let (env, out) = (m.inner().env(), Lines::default());
        let step = Step::new(env, pass, out, a, name, phase, params, c);
        Some(Box::new(step))
    }

    fn begin(&self, decls: &LArray<Decl>) -> bool {
        let on = slean_base::log("lcnf-dump").is_some();
        if on {
            TOGETHER.with_fresh(|t| *t.borrow_mut() = decls.iter().cloned().collect());
            COPIES.with_fresh(|c| c.borrow_mut().clear());
        }
        on
    }

    fn end(
        &self,
        m: &mut CompilerM<'_>,
        pass: &str,
        phase: Phase,
        before: &LArray<Decl>,
        after: &LArray<Decl>,
    ) {
        end_pass(m, pass, phase, before, after);
    }

    fn copy_of(&self, copy: &Name, of: &Decl) {
        if slean_base::log("lcnf-dump").is_some() {
            COPIES.with_fresh(|c| c.borrow_mut().push((copy.clone(), of.clone())));
        }
    }
}

fn params_of(d: &Decl) -> LArray<Param> {
    d.to_signature().params().clone()
}

/// The steps of a pass that's not the simplifier: each function that it was given, before and after, with those that it made.
fn end_pass(
    m: &mut CompilerM<'_>,
    pass: &str,
    phase: Phase,
    before: &LArray<Decl>,
    after: &LArray<Decl>,
) {
    let name = |d: &Decl| d.to_signature().name().clone();
    let made: Vec<&Decl> = after
        .iter()
        .filter(|d| !before.iter().any(|b| name(b) == name(d)))
        .collect();
    // (a step that can't be written is said to be missing)
    let skip = |d: &Decl, why: &str| {
        if let Some(log) = slean_base::log("lcnf-dump") {
            let mut out = Lines::default();
            let name = out.name(&name(d));
            log.write(&format!(
                "step\npass {pass}\n{}skip {name} {why}\n",
                out.name_lines
            ));
        }
    };
    for old in before.iter() {
        let Some(new) = after.iter().find(|d| name(d) == name(old)) else {
            skip(old, "dropped");
            continue;
        };
        let has_code = |d: &Decl| matches!(d.value().view(), DeclValueView::Code { .. });
        if !has_code(old) && !has_code(new) {
            skip(old, "extern");
            continue;
        }
        let (mut a, mut b) = (Arena::default(), Arena::default());
        let (Some((ps, c)), Some((ps_new, c_new))) =
            (code_of(m, &mut a, old), code_of(m, &mut b, new))
        else {
            skip(old, "unread");
            continue;
        };
        let numbered = || Lines {
            ids: Some(FxHashMap::default()),
            ..Lines::default()
        };
        // (the code may be the same with other ids)
        let alone = |a: &Arena, ps, c| {
            let mut out = numbered();
            let mut code = Reader {
                a,
                out: &mut out,
                types: None,
                base: phase == Phase::Base,
            };
            code.function(ps, c);
            (out.name_lines, out.lines)
        };
        let mut out = numbered();
        // (then its variables are the old ones: how they're held may be another thing)
        if alone(&a, ps, c) == alone(&b, ps_new, c_new) {
            let ids = |a: &Arena, ps, c| -> Vec<FKey> {
                let mut all = Vec::new();
                declared_in(a, ps, c, &mut all);
                let id = |x: &V| FKey(a.var(*x).fvar.clone());
                all.iter().map(id).collect()
            };
            let old = ids(&a, ps, c);
            out.renamed = ids(&b, ps_new, c_new).into_iter().zip(old).collect();
        }
        let env = m.inner().env();
        let step = Step::new(env, pass, out, &a, &name(old), phase, ps, c);
        step.write(m, &b, ps_new, c_new, &made);
    }
}

/// The variables that `fun params => c` declares, in the order in which the lines have them.
fn declared_in(a: &Arena, params: Span, c: C, all: &mut Vec<V>) {
    all.extend(a.params_of(params));
    let mut c = c;
    loop {
        c = match a.code(c) {
            CodeN::Let(x, k) => {
                all.push(*x);
                *k
            }
            CodeN::Fun(f, k) | CodeN::Jp(f, k) => {
                all.push(*f);
                if let Kind::Fun { params, body } = a.var(*f).kind {
                    declared_in(a, params, body, all);
                }
                *k
            }
            CodeN::Cases(i) => {
                for alt in a.alts_of(a.cases[*i as usize].alts) {
                    match alt {
                        AltN::Alt(_, fields, k) => declared_in(a, *fields, *k, all),
                        AltN::Default(k) => declared_in(a, Span::default(), *k, all),
                    }
                }
                return;
            }
            CodeN::Jmp(..) | CodeN::Return(_) | CodeN::Unreach(_) => return,
        };
    }
}

/// `d`'s parameters and code in `a`. None if it has none, or if it's no longer pure.
fn code_of(m: &CompilerM<'_>, a: &mut Arena, d: &Decl) -> Option<(Span, C)> {
    let DeclValueView::Code { code } = d.value().view() else {
        return None;
    };
    a.decode_template(m, &params_of(d), code).ok()
}

/// The function that `copy`, whose name ends as `specialize`'s do (`f._at_.g.spec_3`), is a copy of. A copy of a copy has more than one such
/// end: the last one is its own, and `g` can have some, too, so it's the first `f` before an `_at_` that ends as many as `g` does.
fn copied_function(copy: &Name) -> Option<Name> {
    let mut parts = Vec::new();
    let mut n = copy.clone();
    while let NameView::Str { pre, .. } | NameView::Num { pre, .. } = n.clone().view() {
        parts.push(n.clone());
        n = pre.clone();
    }
    // (from the end: each `spec_N` closes one `_at_`)
    let mut open = 0;
    for part in &parts {
        let NameView::Str { pre, str } = part.view() else {
            continue;
        };
        match str.as_str() {
            "_at_" => open -= 1,
            s if s.starts_with("spec_") => open += 1,
            _ => continue,
        }
        if open == 0 {
            return Some(pre.clone());
        }
    }
    None
}

/// The code of the function `n` as a pass of `phase` reads it.
fn known(m: &mut CompilerM<'_>, phase: Phase, n: &Name) -> Option<Decl> {
    let here = TOGETHER.with_fresh(|t| {
        let t = t.borrow();
        let mut here = t.iter().filter(|d| d.to_signature().name() == n);
        here.next().cloned()
    });
    if here.is_some() {
        return here;
    }
    let saved = beside_leans(m, |m| get_decl_at(m.inner_mut(), n.clone(), phase));
    saved.ok().and_then(|d| d.get().cloned())
}

impl Lines {
    /// The `body` line of the function `name`, `fun params => c` in `a`.
    fn body(
        &mut self,
        env: &LeanEnvironment,
        phase: Phase,
        a: &Arena,
        name: &Name,
        params: Span,
        c: C,
    ) {
        let name = self.name(name);
        self.lines.push_str("body");
        self.t(name);
        let mut body = Reader {
            a,
            out: self,
            types: Some(env.clone()),
            base: phase == Phase::Base,
        };
        body.function(params, c);
        self.lines.push('\n');
    }

    /// The same of a declaration, whether it has a body or not.
    fn body_of(
        &mut self,
        env: &LeanEnvironment,
        phase: Phase,
        m: &CompilerM<'_>,
        name: &Name,
        d: &Decl,
    ) -> bool {
        let mut a = Arena::default();
        let code = code_of(m, &mut a, d);
        if let Some((params, c)) = code {
            // (each saved function numbers its variables from the start, so two of them have the same ids)
            let step = self.ids.replace(FxHashMap::default());
            self.body(env, phase, &a, name, params, c);
            self.ids = step;
        }
        code.is_some()
    }

    /// The `spec` line of `copy`, a copy of the function `of`.
    fn spec(&mut self, copy: &Name, of: &Name) {
        let (copy, of) = (self.name(copy), self.name(of));
        let _ = writeln!(self.lines, "spec {copy} {of}");
    }

    /// Of the names from the number `from` on, those of functions that the compiler has made, or `all`.
    fn followed(&self, env: &LeanEnvironment, from: usize, all: bool) -> Vec<Name> {
        let declared =
            |n: &Name| slean_lean::env::environment::contains(env.clone(), n.clone(), false);
        let names = self.named[from..].iter();
        names.filter(|n| all || !declared(n)).cloned().collect()
    }

    /// The bodies of the functions `wanted` but for those that are `there`, and of those that these name and the compiler has made, or
    /// `all` that they name.
    fn bodies_of(
        &mut self,
        env: &LeanEnvironment,
        m: &mut CompilerM<'_>,
        phase: Phase,
        mut wanted: Vec<Name>,
        mut there: Vec<Name>,
        all: bool,
        most: usize,
    ) {
        let mut i = 0;
        while let Some(n) = wanted.get(i).cloned() {
            i += 1;
            if there.contains(&n) || there.len() >= most {
                continue;
            }
            let names = self.named.len();
            let body = known(m, phase, &n);
            if body.is_some_and(|d| self.body_of(env, phase, m, &n, &d)) {
                wanted.extend(self.followed(env, names, all));
            }
            there.push(n);
        }
        // (the simplifier looks through it)
        let is_inline = |n: &&Name| {
            matches!(n.view(), NameView::Str { pre, str }
                if str.as_str() == "inline" && matches!(pre.view(), NameView::Anonymous))
        };
        let inline = self.named.iter().find(is_inline);
        if let Some(n) = inline.filter(|n| !there.contains(n)).cloned()
            && let Some(d) = known(m, phase, &n)
        {
            self.body_of(env, phase, m, &n, &d);
        }
    }

    /// How each variable is held: `toImpureType`'s word for its type once types are gone, before that a number for the type itself. A variable
    /// that the code before and after both have is said once, but where they say otherwise. Whether they do of one.
    fn held(&mut self, m: &mut CompilerM<'_>, phase: Phase) -> bool {
        let mut otherwise = false;
        for (after, x, held) in std::mem::take(&mut self.held) {
            let of = match (held, phase) {
                (Held::Text(text), _) => text,
                (Held::Of(ty), Phase::Base) => {
                    let mono = beside_leans(m, |m| to_mono_type(m.inner_mut(), &ty));
                    // (two constants that are one once types are gone, as `Char` and `UInt32`, are held alike)
                    expr_to_string(mono.as_ref().unwrap_or(&ty))
                }
                (Held::Of(ty), _) => {
                    let form = beside_leans(m, |m| to_impure_type(m.inner_mut(), &ty));
                    form.map_or_else(|_| "?".to_owned(), |form| expr_to_string(&form))
                }
            };
            let of = if phase == Phase::Base {
                let next = self.texts.len();
                format!("T{}", self.texts.entry(of).or_insert(next))
            } else {
                of
            };
            let before = self.said.get(&x);
            if after && before == Some(&of) {
                continue;
            }
            // (a variable that only the code after has isn't held otherwise)
            otherwise |= after && before.is_some();
            // (`tobj` goes without saying)
            if of != "tobj" || before.is_some() {
                let after = if after { "-after" } else { "" };
                let _ = writeln!(self.types, "held{after} {x} {of}");
            }
            self.said.insert(x, of);
        }
        otherwise
    }

    /// The number of parameters of each function among the names.
    fn functions(&mut self, m: &mut CompilerM<'_>, phase: Phase) {
        for i in 0..self.named.len() {
            let n = self.named[i].clone();
            let arity = known(m, phase, &n).map(|d| params_of(&d).len());
            // (another module's code needn't be known here, but what a function takes is)
            let arity = arity.or_else(|| {
                let sig = beside_leans(m, |m| get_impure_signature(m.inner_mut(), n));
                sig.ok().and_then(|s| Some(s.get()?.params().len()))
            });
            if let Some(arity) = arity {
                let _ = writeln!(self.lines, "arity {i} {arity}");
            }
        }
    }

    /// What the compiler has found out about the result of each function among the names.
    fn results(&mut self, env: &LeanEnvironment) {
        use slean_lean::compiler::lcnf::elim_dead_branches::entries::get_function_summary_q;
        for i in 0..self.named.len() {
            let n = self.named[i].clone();
            if let Some(v) = get_function_summary_q(env.clone(), n).get() {
                let _ = write!(self.lines, "gives {i}");
                self.result(v);
                self.lines.push('\n');
            }
        }
    }

    fn result(&mut self, v: &Value) {
        match v.view() {
            ValueView::Bot => self.t("bot"),
            ValueView::Top => self.t("top"),
            ValueView::Ctor { i, vs } => {
                self.t("ctor");
                self.n(i);
                self.t(vs.len());
                vs.iter().for_each(|v| self.result(v));
            }
            ValueView::Choice { vs } => {
                self.t(format_args!("choice {}", vs.iter().count()));
                vs.iter().for_each(|v| self.result(v));
            }
        }
    }

    /// The constructors and types among the names.
    fn declared(&mut self, m: &mut CompilerM<'_>) {
        use lean_types::lean::declaration::{
            ConstantInfoView, ConstructorValApi as _, InductiveValApi as _,
        };
        let env = m.inner().env();
        // (a type's constructors, too, whether they occur or not)
        let mut done = 0;
        while let Some(n) = self.named.get(done).cloned() {
            let i = done;
            done += 1;
            let known = slean_lean::env::environment::find_q(env.clone(), n.clone(), false);
            match known.get().map(|info| info.view()) {
                Some(ConstantInfoView::CtorInfo { val }) => {
                    let ty = self.name(val.induct());
                    let (params, fields) = (val.num_params(), val.num_fields());
                    let _ = writeln!(self.lines, "ctor {i} {ty} {params} {fields}");
                    // (as `Cases.toMono` asks)
                    let of = Name::str(n.clone(), LString::new("_impl"));
                    let cases_on =
                        slean_lean::core::aux_recursor::mk_cases_on_name(val.induct().clone());
                    let by = get_implemented_by_q(env.clone(), cases_on);
                    let of_code =
                        slean_lean::env::environment::find_q(env.clone(), of.clone(), false);
                    if by.get().is_some()
                        && let Some(ConstantInfoView::CtorInfo { val: ours }) =
                            of_code.get().map(|i| i.view())
                    {
                        let (more, ours) = (ours.num_fields().sub(fields), self.name(&of));
                        let _ = writeln!(self.lines, "computed {i} {ours} {more}");
                    }
                    let only = beside_leans(m, |m| {
                        has_trivial_structure_q(m.inner_mut(), val.induct().clone())
                    });
                    if let Some(info) = only.ok().and_then(|only| only.get().cloned()) {
                        let _ = writeln!(self.lines, "only {i} {}", info.field_idx());
                    }
                }
                Some(ConstantInfoView::InductInfo { val }) => {
                    let ctors: Vec<usize> = val.ctors().iter().map(|c| self.name(c)).collect();
                    let _ = write!(self.lines, "type {i} {}", ctors.len());
                    for ctor in ctors {
                        self.t(ctor);
                    }
                    self.lines.push('\n');
                }
                _ => {}
            }
        }
    }
}
