//! spec 023 FR130: which copy of a function a call takes. `Specialize.lean` finds one by its key: the call, each variable from outside
//! replaced by its value. A key doesn't say the variables' types, nor which of the function's parameters are given, and it can read a
//! `match` in two ways. So calls that need two copies can have one key.
//!
//! A copy that's right for each call with its key stands in the table by it, as in Lean: the key can be read in one way, and what the
//! call has given says of its types only what its values say ([`own_types`](crate::compiler::lcnf::own_types)). Any other is [`Kept`]: a
//! call takes it if both calls say the same, or if this call's own copy, which is made for that, would be the same. Of a copy that
//! another module made there's the key and the copy itself. A call takes it if the copies that it would get for itself go beyond the
//! values wherever that one does.

use crate::compiler::lcnf::basic::FKey;
use crate::compiler::lcnf::specialize::asked;
use crate::compiler::lcnf::types::{erased_expr, is_any, is_erased};
use crate::data::vocab::expr2::{head_beta, is_head_beta_target};
use lean_obj::{LArray, LString, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Arg, ArgView, CasesApi as _, Code, CodeDecl, CodeDeclView, CodeView, Decl,
    DeclApi as _, DeclValueView, FunDecl, FunDeclApi as _, LetDecl, LetDeclApi as _, LetValue,
    LetValueView, Param, ParamApi as _, Purity, SignatureApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId, Literal, LiteralView};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;

type Res<T> = Result<T, Exception>;

/// What a call gets where Lean's takes a copy that isn't right for it.
#[derive(Clone, Copy, PartialEq)]
enum Own {
    /// One of its own. No run of the compiler goes on.
    Outside,
    /// One of its own; none has come to that in this run.
    Copy,
    /// One of its own, and one has.
    Copied,
    /// None: it stays a call of the function itself.
    None,
}

thread_local! {
    /// Of this thread's innermost run of the compiler.
    static OWN: std::cell::Cell<Own> = const { std::cell::Cell::new(Own::Outside) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { own: cell(OWN) }
}

/// Whether a call gets a copy of its own where Lean's takes one that isn't right for it. It's about to, if so.
pub(crate) fn gets_its_own() -> bool {
    let gets = OWN.get() != Own::None;
    if gets {
        OWN.set(Own::Copied);
    }
    gets
}

/// A run of the compiler, `run`. If it ends in an error and a call got a copy of its own where Lean's takes one that isn't right for it, it's
/// done once more from the start, and such calls stay as they are: a copy more can take more rounds, or heartbeats, than the file has, and
/// nothing is refused for a copy that Lean doesn't make. A run within this one, for a function that it needs, takes of the same heartbeats.
pub(crate) fn or_without<T>(
    m: &mut CompilerM<'_>,
    run: impl Fn(&mut CompilerM<'_>) -> Res<T>,
) -> Res<T> {
    use lean_obj::except::LeanException as _;
    let around = OWN.get();
    if around == Own::None {
        return run(m);
    }
    let own = slean_base::scoped::set(&OWN, Own::Copy);
    let of_run = crate::compiler::lcnf::lctx_store::Before::of(m);
    let before = m.inner().get_state();
    let heartbeats = slean_leanobj::abi::heartbeats();
    let done = match run(m) {
        Err(e) if OWN.get() == Own::Copied && !e.is_interrupt() => {
            OWN.set(Own::None);
            slean_leanobj::abi::set_heartbeats(heartbeats);
            m.inner_mut().state().set(before);
            of_run.put_back(m);
            run(m)
        }
        done => done,
    };
    let copied = OWN.get() == Own::Copied;
    drop(own);
    if copied && around != Own::Outside {
        OWN.set(Own::Copied);
    }
    done
}

/// What the table has for a copy that isn't right for each call with its key, in the place of that key: a projection, which none of
/// Lean's keys is.
pub(crate) struct Kept {
    /// Lean's key.
    pub key: Expr,
    /// Whether it's the first with this key. That's the one that Lean makes, and the module's file has it by the key.
    pub first: bool,
    /// All that its call says ([`of_call`]).
    pub call: Expr,
    /// All that it is ([`whole`]). None if an error came before it was finished.
    pub copy: Option<Expr>,
}

/// What a projection says by its number: that it's a [`Kept`], the first one or another, or what one is found by.
const OTHER: usize = 0;
const FIRST: usize = 1;
const SOME: usize = 2;
const BY_CALL: usize = 3;
const BY_COPY: usize = 4;

fn mark(idx: usize, e: Expr) -> Expr {
    Expr::proj(Name::anonymous(), Nat::small(idx), e)
}

/// The table has something by this if there's a [`Kept`] with the key.
pub(crate) fn some_with(key: &Expr) -> Expr {
    mark(SOME, key.clone())
}

/// A [`Kept`] is found by this for a call with the same key that says the same.
pub(crate) fn by_call(key: &Expr, call: &Expr) -> Expr {
    mark(BY_CALL, Expr::app(call.clone(), key.clone()))
}

/// A [`Kept`] is found by this for a call with the same key whose copy would be the same.
pub(crate) fn by_copy(key: &Expr, copy: &Expr) -> Expr {
    mark(BY_COPY, Expr::app(copy.clone(), key.clone()))
}

impl Kept {
    pub fn to_expr(&self) -> Expr {
        let copy = self.copy.clone().unwrap_or_else(erased_expr);
        let both = Expr::app(self.call.clone(), copy);
        let idx = if self.first { FIRST } else { OTHER };
        mark(idx, Expr::app(both, self.key.clone()))
    }

    /// `e` as one of these. None if it's a key of Lean's.
    pub fn of(e: &Expr) -> Option<Self> {
        let ExprView::Proj { idx, r#struct, .. } = e.view() else {
            return None;
        };
        let two = |e: &Expr| match e.view() {
            ExprView::App { r#fn, arg } => (r#fn.clone(), arg.clone()),
            _ => unreachable!("a projection that `Kept` didn't make"),
        };
        let (both, key) = two(r#struct);
        let (call, copy) = two(&both);
        Some(Kept {
            key,
            first: idx.to_small() == Some(FIRST),
            call,
            copy: (!is_erased(&copy)).then_some(copy),
        })
    }

    /// All that the table has it by.
    pub fn found_by(&self) -> impl Iterator<Item = Expr> {
        let copy = self.copy.as_ref().map(|copy| by_copy(&self.key, copy));
        [some_with(&self.key), by_call(&self.key, &self.call)]
            .into_iter()
            .chain(copy)
    }
}

/// A copy, and the types that a call gives it: as an [`Writer`] writes them, none where it gives something else.
pub(crate) type Called = (Name, Vec<Option<Expr>>);

/// The copies that the specializer made and that `d` calls, which `w` has written, those that `known` doesn't have, after them.
pub(crate) fn called_by(d: &Decl, w: &Writer, known: &mut Vec<Called>) {
    fn code(c: &Code, w: &Writer, known: &mut Vec<Called>) {
        let mut c = c;
        loop {
            c = match c.view() {
                CodeView::Let { decl, k } => {
                    if let LetValueView::Const {
                        decl_name, args, ..
                    } = decl.value().view()
                        && copied(decl_name).is_some()
                    {
                        let ty = |a: &Arg| match a.view() {
                            ArgView::Type { expr } => Some(w.ty(expr)),
                            _ => None,
                        };
                        let called = (decl_name.clone(), args.iter().map(ty).collect());
                        if !known.contains(&called) {
                            known.push(called);
                        }
                    }
                    k
                }
                CodeView::Fun { decl, k, .. } | CodeView::Jp { decl, k } => {
                    code(decl.value(), w, known);
                    k
                }
                CodeView::Cases { cases } => {
                    for alt in cases.alts().iter() {
                        code(crate::compiler::lcnf::basic::alt_code(alt), w, known);
                    }
                    return;
                }
                _ => return,
            };
        }
    }
    if let DeclValueView::Code { code: c } = d.value().view() {
        code(c, w, known);
    }
}

/// The function that the specializer made `n` a copy of, itself perhaps a copy: what stands before the first `_at_`. None if it didn't.
fn copied(n: &Name) -> Option<Name> {
    use lean_types::init::prelude::NameView;
    let mut found = None;
    let mut n = n;
    loop {
        n = match n.view() {
            NameView::Str { pre, str } => {
                if str.as_str() == "_at_" {
                    found = Some(pre.clone());
                }
                pre
            }
            NameView::Num { pre, .. } => pre,
            NameView::Anonymous => return found,
        };
    }
}

/// Whether Lean's key can be read in two ways. `cases x (C body) … rest` is a `match`: `C a` is `C`'s alternative, or the default one
/// with the value `C a`. That's one if `C` takes nothing else and `a` can be a value of its first parameter's type. And `cases` can be a
/// function's name.
pub(crate) fn has_two_readings(m: &mut CompilerM<'_>, key: &Expr) -> Res<bool> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::data::vocab::expr::{get_app_args, get_app_fn};
    let is_match =
        |e: &Expr| matches!(e.view(), ExprView::Const { decl_name, .. } if *decl_name == cases());
    if slean_leanobj::for_each::find(key, is_match).is_none() {
        return Ok(false);
    }
    let env = m.inner().env();
    if crate::env::environment::find_q(env, cases(), false)
        .get()
        .is_some()
    {
        return Ok(true);
    }
    let mut alternatives = Vec::new();
    slean_leanobj::for_each::find(key, |e| {
        if is_match(&get_app_fn(e)) {
            alternatives.extend(get_app_args(e.clone()).iter().skip(1).cloned());
        }
        false
    });
    for alt in alternatives {
        if can_be_a_value(m, &alt)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn cases() -> Name {
    crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("cases")))
}

/// Whether the alternative `C a` of a `match` can be the value `C a`, too.
fn can_be_a_value(m: &mut CompilerM<'_>, alt: &Expr) -> Res<bool> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
    let ExprView::App { r#fn, arg } = alt.view() else {
        return Ok(false);
    };
    let ExprView::Const { decl_name, .. } = r#fn.view() else {
        return Ok(false);
    };
    let info = crate::env::environment::find_q(m.inner().env(), decl_name.clone(), false);
    let Some(ConstantInfoView::CtorInfo { val }) = info.get().map(|i| i.view()) else {
        return Ok(false);
    };
    // What `C`'s first parameter or field is, as compiled code has it.
    let ty = asked(m, |m| {
        crate::compiler::lcnf::infer_type::infer_const_type(m, decl_name, &List::nil())
    })?;
    let Some(ty) = ty else {
        return Ok(true);
    };
    let ExprView::ForallE { binder_type, .. } = ty.view() else {
        return Ok(false);
    };
    let takes = head_beta(binder_type.clone());
    Ok(match (arg.view(), takes.view()) {
        // (an alternative with fields)
        (ExprView::Lam { .. }, ExprView::ForallE { .. }) => true,
        (ExprView::Lam { .. }, _) => is_any(&takes),
        _ if !val.num_fields().is_zero() => false,
        (_, ExprView::Sort { .. }) => is_erased(arg),
        // (A local function's code can stand in the place of the value that it gives. If that's one of another type, only a hypothesis that's
        // never true makes it a value here: such a call never runs, and its copy isn't under the key.)
        _ => match inductive(m, &takes) {
            Some(takes) => can_give(m, arg, &takes, &mut Vec::new())?,
            None => true,
        },
    })
}

/// The inductive type that `ty` is, applied, if it says so; `UInt32` for a character's. Only a hypothesis makes one type of two of them.
fn inductive(m: &CompilerM<'_>, ty: &Expr) -> Option<Name> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::declaration::ConstantInfoView;
    let f = crate::data::vocab::expr::get_app_fn(ty);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    let info = crate::env::environment::find_q(m.inner().env(), decl_name.clone(), false);
    match info.get().map(|i| i.view()) {
        Some(ConstantInfoView::InductInfo { .. }) => Some(compiled(decl_name)),
        _ => None,
    }
}

/// The inductive type that the constructor `e` is of.
fn constructor_of(m: &CompilerM<'_>, e: &Expr) -> Option<Name> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
    let ExprView::Const { decl_name, .. } = e.view() else {
        return None;
    };
    let info = crate::env::environment::find_q(m.inner().env(), decl_name.clone(), false);
    match info.get().map(|i| i.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => Some(compiled(val.induct())),
        _ => None,
    }
}

/// `UInt32` for a character's types, `ty` for any other.
fn compiled(ty: &Name) -> Name {
    match crate::compiler::lcnf::own_types::is_character(ty) {
        true => Name::str(Name::anonymous(), lean_obj::LString::new("UInt32")),
        false => ty.clone(),
    }
}

/// Whether the code `e` of a key can give a value of the inductive type `takes`: not if each of its ends gives one of another type. `lets`
/// are the types of the variables around it.
fn can_give(
    m: &mut CompilerM<'_>,
    e: &Expr,
    takes: &Name,
    lets: &mut Vec<Option<Expr>>,
) -> Res<bool> {
    let around = lets.len();
    let mut e = e.clone();
    while let ExprView::LetE { r#type, body, .. } = e.view() {
        lets.push(Some(r#type.clone()));
        let body = body.clone();
        e = body;
    }
    let (f, args) = (
        crate::data::vocab::expr::get_app_fn(&e),
        crate::data::vocab::expr::get_app_args(e.clone()),
    );
    let is_match = matches!(f.view(), ExprView::Const { decl_name, .. } if *decl_name == cases());
    let can = if is_match {
        let mut can = false;
        for alt in args.iter().skip(1) {
            // (`C (fun … => code)`, `C code`, or the code of the default one)
            let mut code = match alt.view() {
                ExprView::App { r#fn, arg } if constructor_of(m, r#fn).is_some() => arg.clone(),
                _ => alt.clone(),
            };
            let outside = lets.len();
            while let ExprView::Lam {
                binder_type, body, ..
            } = code.view()
            {
                lets.push(Some(binder_type.clone()));
                let body = body.clone();
                code = body;
            }
            can = can || can_give(m, &code, takes, lets)?;
            lets.truncate(outside);
        }
        can
    } else if let Some(gives) = constructor_of(m, &f) {
        gives == *takes
    } else {
        let ty = match f.view() {
            ExprView::Bvar { de_bruijn_index } => {
                let i = de_bruijn_index.to_u64();
                let at = i.and_then(|i| lets.len().checked_sub(i as usize + 1));
                at.and_then(|at| lets[at].clone())
            }
            ExprView::Const { decl_name, .. } => asked(m, |m| {
                crate::compiler::lcnf::infer_type::infer_const_type(m, decl_name, &List::nil())
            })?,
            _ => None,
        };
        let gives = ty.and_then(|ty| result(ty, args.len()));
        gives
            .and_then(|ty| inductive(m, &ty))
            .is_none_or(|gives| gives == *takes)
    };
    lets.truncate(around);
    Ok(can)
}

/// What a function of the type `ty` gives for `args` arguments, whose places in it stay open.
fn result(mut ty: Expr, args: usize) -> Option<Expr> {
    for _ in 0..args {
        let ExprView::ForallE { body, .. } = ty.view() else {
            return None;
        };
        let body = body.clone();
        ty = body;
    }
    Some(ty)
}

fn app_n(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// A literal as the head of an application says what the arguments are. (A literal is no function, so no code has that.)
pub(crate) fn tagged(tag: &str, args: impl IntoIterator<Item = Expr>) -> Expr {
    app_n(Expr::lit(Literal::str_val(LString::new(tag))), args)
}

/// Whether `e` begins with the tag `tag`.
fn has_tag(e: &Expr, tag: &str) -> bool {
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Lit { a0 } = f.view() else {
        return false;
    };
    matches!(a0.view(), LiteralView::StrVal { val } if val.as_str() == tag)
}

/// Writes code as an expression that says all of it but the variables' names, how they share values, in which order they stand, and the
/// universes: each variable is its value, with its type. A parameter is how many are around it, so that a value is written the same
/// wherever it stands.
#[derive(Default)]
pub(crate) struct Writer {
    vars: FxHashMap<FKey, Expr>,
    /// How many parameters are around.
    params: usize,
    /// The types that a call gives to the first of them.
    given: Vec<Option<Expr>>,
}

impl Writer {
    pub(crate) fn var(&self, x: &FVarId) -> Expr {
        let known = self.vars.get(&FKey(x.clone()));
        known.cloned().unwrap_or_else(|| Expr::fvar(x.clone()))
    }

    /// What gives the variable `x` its value, without what that is of: a function, `_at_` which call it's a copy left out, a field, a
    /// parameter, a local function or a join point (which one the compiler makes of the other).
    pub(crate) fn made_by(&self, x: &FVarId) -> Expr {
        let e = self.var(x);
        let e = match e.view() {
            ExprView::App { arg, .. } if has_tag(&e, "let") => arg.clone(),
            _ => e,
        };
        let f = crate::data::vocab::expr::get_app_fn(&e);
        match f.view() {
            ExprView::Const { decl_name, .. } => {
                let of = copied(decl_name).unwrap_or_else(|| decl_name.clone());
                Expr::r#const(of, List::nil())
            }
            ExprView::Proj { type_name, idx, .. } => {
                Expr::proj(type_name.clone(), idx.clone(), erased_expr())
            }
            _ if has_tag(&f, "join") => tagged("local", []),
            _ => f.clone(),
        }
    }

    /// A type, or an argument that's one: beta reduced, since a type can stand there both ways.
    pub(crate) fn ty(&self, e: &Expr) -> Expr {
        slean_leanobj::replace::replace(e, |e, _| match e.view() {
            ExprView::Fvar { fvar_id } => Some(self.var(fvar_id)),
            ExprView::Const { decl_name, us } if !us.is_nil() => {
                Some(Expr::r#const(decl_name.clone(), List::nil()))
            }
            ExprView::Sort { .. } => Some(crate::compiler::closed!(
                Expr,
                Expr::sort(lean_types::lean::level::Level::zero())
            )),
            _ if is_head_beta_target(e, false) => Some(self.ty(&head_beta(e.clone()))),
            _ => None,
        })
    }

    fn args(&self, f: Expr, args: &LArray<Arg>) -> Expr {
        app_n(
            f,
            args.iter().map(|a| match a.view() {
                ArgView::Erased => erased_expr(),
                ArgView::Fvar { fvar_id } => self.var(fvar_id),
                ArgView::Type { expr } => tagged("type", [self.ty(expr)]),
            }),
        )
    }

    fn value(&self, v: &LetValue) -> Expr {
        match v.view() {
            LetValueView::Const {
                decl_name, args, ..
            } => self.args(Expr::r#const(decl_name.clone(), List::nil()), args),
            LetValueView::Fvar { fvar_id, args } => self.args(self.var(fvar_id), args),
            LetValueView::Proj {
                type_name,
                idx,
                r#struct,
            } => Expr::proj(type_name.clone(), idx.clone(), self.var(r#struct)),
            _ => {
                use crate::compiler::lcnf::basic_ports::entries::let_value_to_expr;
                let_value_to_expr(Purity::Pure, v.clone())
            }
        }
    }
}

impl Writer {
    /// One that has written the function `d`, and so knows its variables. It writes the types `given` for those of its parameters.
    pub(crate) fn of(d: &Decl, given: Vec<Option<Expr>>) -> Writer {
        let mut w = Writer {
            given,
            ..Writer::default()
        };
        w.decl(d);
        w
    }

    /// How many variables it knows.
    pub(crate) fn variables(&self) -> usize {
        self.vars.len()
    }

    /// The code of `d` with its parameters.
    fn decl(&mut self, d: &Decl) -> Expr {
        match d.value().view() {
            DeclValueView::Code { code } => self.below(d.to_signature().params(), |w| w.code(code)),
            DeclValueView::Extern { .. } => tagged("extern", []),
        }
    }

    /// `f` below `params`, with what they're.
    fn below(&mut self, params: &LArray<Param>, f: impl FnOnce(&mut Self) -> Expr) -> Expr {
        let around = self.params;
        let mut types = Vec::with_capacity(params.len() + 1);
        for p in params.iter() {
            let ty = self.ty(p.r#type());
            types.push(if p.borrow() { tagged("lent", [ty]) } else { ty });
            let given = self.given.get(self.params).cloned().flatten();
            let is = given.unwrap_or_else(|| {
                let nth = crate::data::vocab::expr::mk_nat_lit(Nat::small(self.params));
                tagged("param", [nth])
            });
            self.vars.insert(FKey(p.fvar_id().clone()), is);
            self.params += 1;
        }
        types.push(f(self));
        self.params = around;
        tagged("fun", types)
    }

    fn fun(&mut self, decl: &FunDecl, tag: &str) {
        let ty = self.ty(decl.r#type());
        let f = self.below(decl.params(), |w| w.code(decl.value()));
        self.vars
            .insert(FKey(decl.fvar_id().clone()), tagged(tag, [ty, f]));
    }

    fn r#let(&mut self, decl: &LetDecl) {
        let value = tagged("let", [self.ty(decl.r#type()), self.value(decl.value())]);
        self.vars.insert(FKey(decl.fvar_id().clone()), value);
    }

    fn code(&mut self, code: &Code) -> Expr {
        let mut code = code;
        loop {
            code = match code.view() {
                CodeView::Let { decl, k } => {
                    self.r#let(decl);
                    k
                }
                CodeView::Fun { decl, k, .. } => {
                    self.fun(decl, "local");
                    k
                }
                CodeView::Jp { decl, k } => {
                    self.fun(decl, "join");
                    k
                }
                CodeView::Jmp { fvar_id, args } => {
                    return tagged("jump", [self.args(self.var(fvar_id), args)]);
                }
                CodeView::Return { fvar_id } => return self.var(fvar_id),
                CodeView::Unreach { r#type } => return tagged("unreachable", [self.ty(r#type)]),
                CodeView::Cases { cases } => {
                    let on = Expr::r#const(cases.type_name().clone(), List::nil());
                    let mut parts = vec![on, self.ty(cases.result_type()), self.var(cases.discr())];
                    for alt in cases.alts().iter() {
                        parts.push(match alt.view() {
                            AltView::Alt {
                                ctor_name,
                                params,
                                code,
                                ..
                            } => {
                                let ctor = Expr::r#const(ctor_name.clone(), List::nil());
                                tagged("case", [ctor, self.below(params, |w| w.code(code))])
                            }
                            AltView::Default { code } => tagged("default", [self.code(code)]),
                            AltView::CtorAlt { .. } => unreachable!("impure code"),
                        });
                    }
                    return tagged("cases", parts);
                }
                _ => unreachable!("impure code"),
            };
        }
    }
}

/// All that the function `d` is but for its name and its universes: its code, its parameters, its type, and whether it's safe and
/// recursive.
pub(crate) fn whole(d: &Decl) -> Expr {
    let sig = d.to_signature();
    let mut w = Writer::default();
    let ty = w.ty(sig.r#type());
    let code = w.decl(d);
    let is = format!("{} {}", sig.safe(), d.recursive());
    tagged(&is, [ty, code])
}

/// All that the copy for a call is made of: which of the function's parameters are given, by what, and each variable from outside with
/// its type. The universes are left out, as in [`whole`].
pub(crate) fn of_call(
    given: &[Option<Arg>],
    params: &LArray<Param>,
    decls: &[CodeDecl],
    body: &LetValue,
) -> Expr {
    // (parameters after the last argument are as those that the call doesn't give)
    let last = given.iter().rposition(Option::is_some);
    let given = given[..last.map_or(0, |last| last + 1)].iter();
    let given = given.map(|a| if a.is_some() { '1' } else { '0' });
    let e = Writer::default().below(params, |w| {
        for d in decls {
            match d.view() {
                CodeDeclView::Let { decl } => w.r#let(decl),
                CodeDeclView::Fun { decl } => w.fun(decl, "local"),
                CodeDeclView::Jp { decl } => w.fun(decl, "join"),
                _ => unreachable!("impure code"),
            }
        }
        w.value(body)
    });
    tagged(&given.collect::<String>(), [e])
}
