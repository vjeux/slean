//! Port of `Lean.Compiler.LCNF.FVarUtil` (`src/Lean/Compiler/LCNF/FVarUtil.lean`): the free
//! variable traversals (`TraverseFVar.forFVarM`), as visitors with a Rust closure. Compiled
//! callers specialize Lean's generic versions, so these are the ports' own helpers.

use lean_obj::LArray;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Code, CodeDecl, CodeDeclView, CodeView, FunDecl, LetDecl, LetValue,
    LetValueView, Param,
};
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::prelude::*;

/// `Expr.forFVarM`: the last call of each case is a tail call. `mvar`, `letE` and `proj` do not
/// occur in LCNF types (`unreachable!`, whose default visits nothing).
pub(crate) fn expr_for_fvar<E>(
    mut e: &Expr,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    loop {
        if !e.has_fvar() {
            return Ok(());
        }
        match e.view() {
            ExprView::App { r#fn, arg } => {
                expr_for_fvar(r#fn, f)?;
                e = arg;
            }
            ExprView::Fvar { fvar_id } => return f(fvar_id),
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                expr_for_fvar(binder_type, f)?;
                e = body;
            }
            _ => return Ok(()),
        }
    }
}

/// `Arg.forFVarM`.
pub(crate) fn arg_for_fvar<E>(
    arg: &Arg,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    match arg.view() {
        ArgView::Erased => Ok(()),
        ArgView::Type { expr } => expr_for_fvar(expr, f),
        ArgView::Fvar { fvar_id } => f(fvar_id),
    }
}

fn args_for_fvar<E>(
    args: &LArray<Arg>,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    for a in args.iter() {
        arg_for_fvar(a, f)?;
    }
    Ok(())
}

/// `LetValue.forFVarM`.
pub(crate) fn let_value_for_fvar<E>(
    e: &LetValue,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    match e.view() {
        LetValueView::Lit { .. } | LetValueView::Erased => Ok(()),
        LetValueView::Proj {
            r#struct: fvar_id, ..
        }
        | LetValueView::Oproj { var: fvar_id, .. }
        | LetValueView::Sproj { var: fvar_id, .. }
        | LetValueView::Uproj { var: fvar_id, .. }
        | LetValueView::Reset { var: fvar_id, .. }
        | LetValueView::Box { fvar_id, .. }
        | LetValueView::Unbox { fvar_id }
        | LetValueView::IsShared { fvar_id } => f(fvar_id),
        LetValueView::Const { args, .. }
        | LetValueView::Pap { args, .. }
        | LetValueView::Fap { args, .. }
        | LetValueView::Ctor { args, .. } => args_for_fvar(args, f),
        LetValueView::Fvar { fvar_id, args }
        | LetValueView::Reuse {
            var: fvar_id, args, ..
        } => {
            f(fvar_id)?;
            args_for_fvar(args, f)
        }
    }
}

/// `LetDecl.forFVarM`.
pub(crate) fn let_decl_for_fvar<E>(
    decl: &LetDecl,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    expr_for_fvar(decl.r#type(), f)?;
    let_value_for_fvar(decl.value(), f)
}

/// `Param.forFVarM`.
pub(crate) fn param_for_fvar<E>(
    p: &Param,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    expr_for_fvar(p.r#type(), f)
}

fn params_for_fvar<E>(
    ps: &LArray<Param>,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    for p in ps.iter() {
        param_for_fvar(p, f)?;
    }
    Ok(())
}

/// `FunDecl.forFVarM`.
pub(crate) fn fun_decl_for_fvar<E>(
    decl: &FunDecl,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    params_for_fvar(decl.params(), f)?;
    expr_for_fvar(decl.r#type(), f)?;
    code_for_fvar(decl.value(), f)
}

/// `Code.forFVarM`: the continuation is the last call of each case, a loop here.
pub(crate) fn code_for_fvar<E>(
    mut c: &Code,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    loop {
        match c.view() {
            CodeView::Let { decl, k } => {
                let_decl_for_fvar(decl, f)?;
                c = k;
            }
            CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                fun_decl_for_fvar(decl, f)?;
                c = k;
            }
            CodeView::Cases { cases } => {
                expr_for_fvar(cases.result_type(), f)?;
                f(cases.discr())?;
                for alt in cases.alts().iter() {
                    alt_for_fvar(alt, f)?;
                }
                return Ok(());
            }
            CodeView::Jmp { fvar_id, args } => {
                f(fvar_id)?;
                return args_for_fvar(args, f);
            }
            CodeView::Return { fvar_id } => return f(fvar_id),
            CodeView::Unreach { r#type } => return expr_for_fvar(r#type, f),
            CodeView::Sset {
                fvar_id, y, ty, k, ..
            } => {
                f(fvar_id)?;
                f(y)?;
                expr_for_fvar(ty, f)?;
                c = k;
            }
            CodeView::Uset { fvar_id, y, k, .. } => {
                f(fvar_id)?;
                f(y)?;
                c = k;
            }
            CodeView::Oset { fvar_id, y, k, .. } => {
                f(fvar_id)?;
                arg_for_fvar(y, f)?;
                c = k;
            }
            CodeView::Inc { fvar_id, k, .. }
            | CodeView::Dec { fvar_id, k, .. }
            | CodeView::Del { fvar_id, k }
            | CodeView::SetTag { fvar_id, k, .. } => {
                f(fvar_id)?;
                c = k;
            }
        }
    }
}

/// `TraverseFVar (CodeDecl pu)`'s `forFVarM`.
pub(crate) fn code_decl_for_fvar<E>(
    decl: &CodeDecl,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    match decl.view() {
        CodeDeclView::Fun { decl } | CodeDeclView::Jp { decl } => fun_decl_for_fvar(decl, f),
        CodeDeclView::Let { decl } => let_decl_for_fvar(decl, f),
        CodeDeclView::Uset { fvar_id, y, .. } => {
            f(fvar_id)?;
            f(y)
        }
        CodeDeclView::Oset { fvar_id, y, .. } => {
            f(fvar_id)?;
            arg_for_fvar(y, f)
        }
        CodeDeclView::Sset { fvar_id, y, ty, .. } => {
            f(fvar_id)?;
            f(y)?;
            expr_for_fvar(ty, f)
        }
        CodeDeclView::Inc { fvar_id, .. }
        | CodeDeclView::Dec { fvar_id, .. }
        | CodeDeclView::Del { fvar_id }
        | CodeDeclView::SetTag { fvar_id, .. } => f(fvar_id),
    }
}

/// `TraverseFVar (Alt pu)`'s `forFVarM`.
pub(crate) fn alt_for_fvar<E>(
    alt: &Alt,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    match alt.view() {
        AltView::Alt { params, code, .. } => {
            params_for_fvar(params, f)?;
            code_for_fvar(code, f)
        }
        AltView::Default { code } | AltView::CtorAlt { code, .. } => code_for_fvar(code, f),
    }
}

// ---- The generic entries (`[Monad m]`): Lean's `do` blocks as they stand. A monad of the caller's own may count or show its steps, so each
// `bind` and `pure` of Lean's is made here, in its place. The compiler itself calls none of this: compiled callers specialize the functions.

use crate::compiler::lcnf::basic_ports::entries as lcnf;
use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::lean::compiler::lcnf::basic::Purity;

/// `Monad m`, `MonadLiftT CompilerM m` (`mapFVarM`'s), the function that the traversal applies, and the code's purity (`mapFVarM`'s).
struct Gen {
    d: Dict,
    lift: Obj,
    f: Obj,
    pu: Purity,
}

/// What a step does with a value it is given: a computation in `m`.
type Visit = fn(&Gen, &Obj) -> Obj;

impl Gen {
    fn new(d: Dict, lift: Obj, f: Obj, pu: Purity) -> Gen {
        Gen { d, lift, f, pu }
    }

    /// `pure a`.
    fn give(&self, a: impl Value) -> Obj {
        self.d.pure(a.into_obj())
    }

    /// `x >>= k`: `k` gets the traversal again, the values `held` for it, and `x`'s.
    fn bind(
        &self,
        x: Obj,
        held: Vec<Obj>,
        k: impl Fn(&Gen, &mut [Obj], Obj) -> Obj + Send + Sync + 'static,
    ) -> Obj {
        let mut all = vec![self.d.inst(), self.lift.clone(), self.f.clone()];
        all.extend(held);
        let pu = self.pu;
        self.d.bind_with(x, all, move |c, v| {
            let (own, held) = c.split_at_mut(3);
            let g = Gen::new(Dict::of(&own[0]), own[1].clone(), own[2].clone(), pu);
            k(&g, held, v)
        })
    }

    /// `f fvarId`.
    fn var(&self, fvar_id: &Obj) -> Obj {
        Closure::cast_ref(&self.f).apply1(fvar_id.clone())
    }

    /// `liftM x` (`MonadLiftT` is a one-field class: its function).
    fn lift(&self, x: Closure) -> Obj {
        Closure::cast_ref(&self.lift).apply2(Obj::boxed(0), x.into_obj())
    }

    /// `xs.mapM elem`: a step for each element, then `pure`. The result is another array wherever `xs` is held elsewhere, also with the same
    /// elements, and a declaration with another array gets a place in the local context (`updateLetDeclImp`).
    fn map_m(&self, xs: &Obj, elem: Visit) -> Obj {
        self.map(xs, elem, false)
    }

    /// `xs.mapMonoM elem`, by its `implemented_by`: `mapM`, but `xs` itself where each element stays.
    fn map_mono_m(&self, xs: &Obj, elem: Visit) -> Obj {
        self.map(xs, elem, true)
    }

    fn map(&self, xs: &Obj, elem: Visit, mono: bool) -> Obj {
        fn go(g: &Gen, xs: Obj, i: usize, elem: Visit, mono: bool) -> Obj {
            let Some(x) = LArray::<Obj>::cast_ref(&xs).get(i) else {
                return g.give(xs);
            };
            let x = elem(g, x);
            g.bind(x, vec![xs], move |g, c, y| {
                let xs = LArray::<Obj>::from_obj(c[0].take());
                let same = mono && xs.get(i).is_some_and(|x| x.ptr_eq(&y));
                let xs = if same { xs } else { xs.set(i, y) };
                go(g, xs.into_obj(), i + 1, elem, mono)
            })
        }
        go(self, xs.clone(), 0, elem, mono)
    }

    /// `xs.forM elem`, a `foldlM`: a step for each element, then `pure` of the last one's value.
    fn for_m(&self, xs: &Obj, elem: Visit) -> Obj {
        fn go(g: &Gen, xs: Obj, i: usize, last: Obj, elem: Visit) -> Obj {
            let Some(x) = LArray::<Obj>::cast_ref(&xs).get(i) else {
                return g.give(last);
            };
            let x = elem(g, x);
            g.bind(x, vec![xs], move |g, c, v| {
                go(g, c[0].take(), i + 1, v, elem)
            })
        }
        go(self, xs.clone(), 0, Obj::boxed(0), elem)
    }
}

/// A value to hold for a later step.
trait Hold {
    fn hold(&self) -> Obj;
}
impl<T: Value + Clone> Hold for T {
    fn hold(&self) -> Obj {
        self.clone().into_obj()
    }
}

/// A value held, at its type.
fn get<T: Value>(x: &Obj) -> T {
    T::from_obj(x.clone())
}

/// A `do` block: `steps!(g [held, …] x <- a; b; …; e)` is `do let x ← a; b; …; e`. Each step is in the `bind` of the one before, and the last
/// stands by itself. A later step sees the values named in the brackets and what the earlier ones gave, all as `Obj`; nothing else can be
/// captured, so a monad may run or free the rest of the block on any thread.
macro_rules! steps {
    ($g:ident [$($h:ident),*] $($rest:tt)*) => {{
        $(let $h = $h.hold();)*
        steps!(@ $g [$($h),*] $($rest)*)
    }};
    (@ $g:ident [$($h:ident),*] $x:ident <- $a:expr; $($rest:tt)*) => {{
        let x = $a;
        $g.bind(x, vec![$($h.hold()),*], |$g, held, $x| {
            #[allow(unused_variables)] // (not each step looks at all of them)
            let [$($h),*] = held else { unreachable!() };
            steps!(@ $g [$($h,)* $x] $($rest)*)
        })
    }};
    (@ $g:ident [$($h:ident),*] $a:expr; $($rest:tt)*) => {{
        let x = $a;
        $g.bind(x, vec![$($h.hold()),*], |$g, held, _| {
            #[allow(unused_variables)]
            let [$($h),*] = held else { unreachable!() };
            steps!(@ $g [$($h),*] $($rest)*)
        })
    }};
    (@ $g:ident [$($h:ident),*] $e:expr) => { $e };
}

lean_obj::import! {
    pub pap fn update_param_imp_pap(pu: Obj, p: Obj, ty: Obj) -> Closure =
        "l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___boxed" / 8;
    pub pap fn update_let_decl_imp_pap(pu: Obj, decl: Obj, ty: Obj, value: Obj) -> Closure =
        "l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___boxed" / 9;
    pub pap fn update_fun_decl_imp_pap(pu: Obj, decl: Obj, ty: Obj, params: Obj, value: Obj) -> Closure =
        "l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___boxed" / 10;
}

lean_obj::global! {
    /// `instInhabitedExpr` (a one-field class: the default expression).
    pub static INST_INHABITED_EXPR: Obj = "l_Lean_instInhabitedExpr";
}

fn box_pu(pu: Purity) -> Obj {
    Obj::boxed(pu as usize)
}

/// `unreachable!` in a function for any monad: the panic message, then `pure default`.
fn unreachable_m(g: &Gen, decl: &str, line: u64, col: u64, dflt: Obj) -> Obj {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &lean_obj::LString::new("Lean.Compiler.LCNF.FVarUtil"),
        &lean_obj::LString::new(decl),
        lean_obj::Nat::from_u64(line),
        lean_obj::Nat::from_u64(col),
        &lean_obj::LString::new("unreachable code has been reached"),
    );
    let inst = lean_types::init::prelude::Inhabited::<Obj>::from_obj(g.give(dflt));
    lean_types::externs::init::prelude::panic_core(&inst, msg)
}

/// `Expr.mapFVarM f e`.
fn expr_map(g: &Gen, e: &Obj) -> Obj {
    use crate::core::rt::views::ExprUpdate;
    let t = Expr::cast_ref(e);
    if !t.has_fvar() {
        return g.give(e.clone());
    }
    match t.view() {
        ExprView::App { r#fn: a, arg: b } => steps!(g [e, a, b]
            a2 <- expr_map(g, &a);
            b2 <- expr_map(g, &b);
            g.give(get::<Expr>(&e).update_app(get(&a2), get(&b2)))),
        ExprView::Fvar { fvar_id: x } => steps!(g [e, x]
            y <- g.var(&x);
            g.give(crate::data::vocab::expr3::update_fvar_bang(&get(&e), get(&y)))),
        ExprView::Lam {
            binder_type: a,
            body: b,
            ..
        } => steps!(g [e, a, b]
            a2 <- expr_map(g, &a);
            b2 <- expr_map(g, &b);
            g.give(get::<Expr>(&e).update_lambda(get(&a2), get(&b2)))),
        ExprView::ForallE {
            binder_type: a,
            body: b,
            ..
        } => steps!(g [e, a, b]
            a2 <- expr_map(g, &a);
            b2 <- expr_map(g, &b);
            g.give(get::<Expr>(&e).update_forall(get(&a2), get(&b2)))),
        ExprView::Bvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Mdata { .. }
        | ExprView::Const { .. }
        | ExprView::Lit { .. } => g.give(e.clone()),
        _ => unreachable_m(
            g,
            "Lean.Compiler.LCNF.Expr.mapFVarM",
            30,
            41,
            INST_INHABITED_EXPR.get().clone(),
        ),
    }
}

/// `Expr.forFVarM f e`.
fn expr_for(g: &Gen, e: &Obj) -> Obj {
    let t = Expr::cast_ref(e);
    if !t.has_fvar() {
        return g.give(Obj::boxed(0));
    }
    match t.view() {
        ExprView::App { r#fn: a, arg: b }
        | ExprView::Lam {
            binder_type: a,
            body: b,
            ..
        }
        | ExprView::ForallE {
            binder_type: a,
            body: b,
            ..
        } => steps!(g [a, b]
            expr_for(g, &a);
            expr_for(g, &b)),
        ExprView::Fvar { fvar_id } => g.var(fvar_id.as_obj()),
        ExprView::Bvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Mdata { .. }
        | ExprView::Const { .. }
        | ExprView::Lit { .. } => g.give(Obj::boxed(0)),
        _ => unreachable_m(g, "Lean.Compiler.LCNF.Expr.forFVarM", 49, 40, Obj::boxed(0)),
    }
}

/// `Arg.mapFVarM f arg`.
fn arg_map(g: &Gen, a: &Obj) -> Obj {
    match Arg::cast_ref(a).view() {
        ArgView::Erased => g.give(Arg::erased()),
        ArgView::Type { expr: e } => steps!(g [a, e]
            e2 <- expr_map(g, &e);
            g.give(lcnf::arg_update_type_imp(g.pu, get(&a), get(&e2)))),
        ArgView::Fvar { fvar_id: x } => steps!(g [a, x]
            y <- g.var(&x);
            g.give(lcnf::arg_update_fvar_imp(g.pu, get(&a), get(&y)))),
    }
}

/// `Arg.forFVarM f arg`.
fn arg_for(g: &Gen, a: &Obj) -> Obj {
    match Arg::cast_ref(a).view() {
        ArgView::Erased => g.give(Obj::boxed(0)),
        ArgView::Type { expr } => expr_for(g, expr.as_obj()),
        ArgView::Fvar { fvar_id } => g.var(fvar_id.as_obj()),
    }
}

/// `LetValue.mapFVarM f e`.
fn let_value_map(g: &Gen, e: &Obj) -> Obj {
    use LetValueView as V;
    match LetValue::cast_ref(e).view() {
        V::Lit { .. } | V::Erased => g.give(e.clone()),
        V::Proj { r#struct: x, .. }
        | V::Oproj { var: x, .. }
        | V::Sproj { var: x, .. }
        | V::Uproj { var: x, .. } => steps!(g [e, x]
            y <- g.var(&x);
            g.give(lcnf::let_value_update_proj_imp(g.pu, get(&e), get(&y)))),
        V::Const { args, .. }
        | V::Pap { args, .. }
        | V::Fap { args, .. }
        | V::Ctor { args, .. } => steps!(g [e, args]
            args2 <- g.map_m(&args, arg_map);
            g.give(lcnf::let_value_update_args_imp(g.pu, get(&e), get(&args2)))),
        V::Fvar { fvar_id: x, args } => steps!(g [e, x, args]
            y <- g.var(&x);
            args2 <- g.map_m(&args, arg_map);
            g.give(lcnf::let_value_update_fvar_imp(g.pu, &get(&e), get(&y), get(&args2)))),
        V::Reset { n, var: x } => steps!(g [e, n, x]
            y <- g.var(&x);
            g.give(lcnf::let_value_update_reset_imp(g.pu, &get(&e), get(&n), get(&y)))),
        V::Reuse {
            var: x, i, args, ..
        } => steps!(g [e, x, i, args]
        y <- g.var(&x);
        args2 <- g.map_m(&args, arg_map);
        {
            let e = get::<LetValue>(&e);
            let V::Reuse { update_header, .. } = e.view() else { unreachable!() };
            g.give(lcnf::let_value_update_reuse_imp(g.pu, e.clone(), get(&y), get(&i), update_header, get(&args2)))
        }),
        V::Box { ty, fvar_id: x } => steps!(g [e, ty, x]
            y <- g.var(&x);
            g.give(lcnf::let_value_update_box_imp(g.pu, &get(&e), get(&ty), get(&y)))),
        V::Unbox { fvar_id: x } => steps!(g [e, x]
            y <- g.var(&x);
            g.give(lcnf::let_value_update_unbox_imp(g.pu, get(&e), get(&y)))),
        V::IsShared { fvar_id: x } => steps!(g [e, x]
            y <- g.var(&x);
            g.give(lcnf::let_value_update_is_shared_imp(g.pu, get(&e), get(&y)))),
    }
}

/// `LetValue.forFVarM f e`.
fn let_value_for(g: &Gen, e: &Obj) -> Obj {
    use LetValueView as V;
    match LetValue::cast_ref(e).view() {
        V::Lit { .. } | V::Erased => g.give(Obj::boxed(0)),
        V::Proj {
            r#struct: fvar_id, ..
        }
        | V::Oproj { var: fvar_id, .. }
        | V::Sproj { var: fvar_id, .. }
        | V::Uproj { var: fvar_id, .. }
        | V::Reset { var: fvar_id, .. }
        | V::Box { fvar_id, .. }
        | V::Unbox { fvar_id }
        | V::IsShared { fvar_id } => g.var(fvar_id.as_obj()),
        V::Const { args, .. }
        | V::Pap { args, .. }
        | V::Fap { args, .. }
        | V::Ctor { args, .. } => g.for_m(args.as_obj(), arg_for),
        V::Fvar { fvar_id: x, args } | V::Reuse { var: x, args, .. } => steps!(g [x, args]
            g.var(&x);
            g.for_m(&args, arg_for)),
    }
}

/// `LetDecl.mapFVarM f decl`.
fn let_decl_map(g: &Gen, decl: &Obj) -> Obj {
    let d = LetDecl::cast_ref(decl);
    let (ty, value) = (d.r#type(), d.value());
    steps!(g [decl, ty, value]
        ty2 <- expr_map(g, &ty);
        value2 <- let_value_map(g, &value);
        g.lift(update_let_decl_imp_pap(box_pu(g.pu), decl.hold(), ty2.hold(), value2.hold())))
}

/// `LetDecl.forFVarM f decl`.
fn let_decl_for(g: &Gen, decl: &Obj) -> Obj {
    let d = LetDecl::cast_ref(decl);
    let (ty, value) = (d.r#type(), d.value());
    steps!(g [ty, value]
        expr_for(g, &ty);
        let_value_for(g, &value))
}

/// `Param.mapFVarM f param`.
fn param_map(g: &Gen, param: &Obj) -> Obj {
    let ty = Param::cast_ref(param).r#type();
    steps!(g [param, ty]
        ty2 <- expr_map(g, &ty);
        g.lift(update_param_imp_pap(box_pu(g.pu), param.hold(), ty2.hold())))
}

/// `Param.forFVarM f param`.
fn param_for(g: &Gen, param: &Obj) -> Obj {
    expr_for(g, Param::cast_ref(param).r#type().as_obj())
}

/// `FunDecl.mapFVarM f decl`.
fn fun_decl_map(g: &Gen, decl: &Obj) -> Obj {
    let d = FunDecl::cast_ref(decl);
    let (params, ty, value) = (d.params(), d.r#type(), d.value());
    steps!(g [decl, params, ty, value]
        params2 <- g.map_m(&params, param_map);
        ty2 <- expr_map(g, &ty);
        value2 <- code_map(g, &value);
        g.lift(update_fun_decl_imp_pap(box_pu(g.pu), decl.hold(), ty2.hold(), params2.hold(), value2.hold())))
}

/// `FunDecl.forFVarM f decl`.
fn fun_decl_for(g: &Gen, decl: &Obj) -> Obj {
    let d = FunDecl::cast_ref(decl);
    let (params, ty, value) = (d.params(), d.r#type(), d.value());
    steps!(g [params, ty, value]
        g.for_m(&params, param_for);
        expr_for(g, &ty);
        code_for(g, &value))
}

/// `Code.mapFVarM f c`.
fn code_map(g: &Gen, c: &Obj) -> Obj {
    use CodeView as V;
    match Code::cast_ref(c).view() {
        V::Let { decl, k } => steps!(g [c, decl, k]
            decl2 <- let_decl_map(g, &decl);
            k2 <- code_map(g, &k);
            g.give(lcnf::update_let_imp(g.pu, &get(&c), get(&decl2), get(&k2)))),
        V::Fun { decl, k } | V::Jp { decl, k } => {
            let (params, ty, value) = (decl.params(), decl.r#type(), decl.value());
            steps!(g [c, decl, params, ty, value, k]
                params2 <- g.map_m(&params, param_map);
                ty2 <- expr_map(g, &ty);
                value2 <- code_map(g, &value);
                decl2 <- g.lift(update_fun_decl_imp_pap(box_pu(g.pu), decl.hold(), ty2.hold(), params2.hold(), value2.hold()));
                k2 <- code_map(g, &k);
                g.give(lcnf::update_fun_imp(g.pu, &get(&c), get(&decl2), get(&k2))))
        }
        V::Cases { cases } => {
            let (ty, x, alts) = (cases.result_type(), cases.discr(), cases.alts());
            steps!(g [c, ty, x, alts]
                ty2 <- expr_map(g, &ty);
                y <- g.var(&x);
                alts2 <- g.map_mono_m(&alts, alt_map_code);
                g.give(lcnf::update_cases_imp(g.pu, get(&c), get(&ty2), get(&y), get(&alts2))))
        }
        V::Jmp { fvar_id: x, args } => steps!(g [c, x, args]
            y <- g.var(&x);
            args2 <- g.map_m(&args, arg_map);
            g.give(lcnf::update_jmp_imp(g.pu, &get(&c), get(&y), get(&args2)))),
        V::Return { fvar_id: x } => steps!(g [c, x]
            y <- g.var(&x);
            g.give(lcnf::update_return_imp(g.pu, get(&c), get(&y)))),
        V::Unreach { r#type: ty } => steps!(g [c, ty]
            ty2 <- expr_map(g, &ty);
            g.give(lcnf::update_unreach_imp(g.pu, get(&c), get(&ty2)))),
        V::Oset {
            fvar_id: x,
            i,
            y: a,
            k,
        } => steps!(g [c, x, i, a, k]
            y <- g.var(&x);
            a2 <- arg_map(g, &a);
            k2 <- code_map(g, &k);
            g.give(lcnf::update_oset_imp(g.pu, get(&c), get(&y), get(&i), get(&a2), get(&k2)))),
        V::Sset {
            fvar_id: x,
            i,
            offset,
            y: a,
            ty,
            k,
        } => steps!(g [c, x, i, offset, a, ty, k]
            y <- g.var(&x);
            a2 <- g.var(&a);
            ty2 <- expr_map(g, &ty);
            k2 <- code_map(g, &k);
            g.give(lcnf::update_sset_imp(g.pu, get(&c), get(&y), get(&i), get(&offset), get(&a2), get(&ty2), get(&k2)))),
        V::Uset {
            fvar_id: x,
            i,
            y: a,
            k,
        } => steps!(g [c, x, i, a, k]
            y <- g.var(&x);
            a2 <- g.var(&a);
            k2 <- code_map(g, &k);
            g.give(lcnf::update_uset_imp(g.pu, get(&c), get(&y), get(&i), get(&a2), get(&k2)))),
        V::SetTag {
            fvar_id: x,
            cidx,
            k,
        } => steps!(g [c, x, cidx, k]
            y <- g.var(&x);
            k2 <- code_map(g, &k);
            g.give(lcnf::update_set_tag_imp(g.pu, get(&c), get(&y), get(&cidx), get(&k2)))),
        V::Inc {
            fvar_id: x, n, k, ..
        } => steps!(g [c, x, n, k]
        y <- g.var(&x);
        k2 <- code_map(g, &k);
        {
            let c = get::<Code>(&c);
            let V::Inc { check, persistent, .. } = c.view() else { unreachable!() };
            g.give(lcnf::update_inc_imp(g.pu, c.clone(), get(&y), get(&n), check, persistent, get(&k2)))
        }),
        V::Dec {
            fvar_id: x,
            n,
            objs_q,
            k,
            ..
        } => steps!(g [c, x, n, objs_q, k]
        y <- g.var(&x);
        k2 <- code_map(g, &k);
        {
            let c = get::<Code>(&c);
            let V::Dec { check, persistent, .. } = c.view() else { unreachable!() };
            g.give(lcnf::update_dec_imp(g.pu, c.clone(), get(&y), get(&n), check, persistent, get(&objs_q), get(&k2)))
        }),
        V::Del { fvar_id: x, k } => steps!(g [c, x, k]
            y <- g.var(&x);
            k2 <- code_map(g, &k);
            g.give(lcnf::update_del_imp(g.pu, &get(&c), get(&y), get(&k2)))),
    }
}

/// `Code.forFVarM f c`.
fn code_for(g: &Gen, c: &Obj) -> Obj {
    use CodeView as V;
    match Code::cast_ref(c).view() {
        V::Let { decl, k } => steps!(g [decl, k]
            let_decl_for(g, &decl);
            code_for(g, &k)),
        V::Fun { decl, k } | V::Jp { decl, k } => {
            let (params, ty, value) = (decl.params(), decl.r#type(), decl.value());
            steps!(g [params, ty, value, k]
                g.for_m(&params, param_for);
                expr_for(g, &ty);
                code_for(g, &value);
                code_for(g, &k))
        }
        V::Cases { cases } => {
            let (ty, x, alts) = (cases.result_type(), cases.discr(), cases.alts());
            steps!(g [ty, x, alts]
                expr_for(g, &ty);
                g.var(&x);
                g.for_m(&alts, |g, alt| code_for(g, crate::compiler::lcnf::basic::alt_code(Alt::cast_ref(alt)).as_obj())))
        }
        V::Jmp { fvar_id: x, args } => steps!(g [x, args]
            g.var(&x);
            g.for_m(&args, arg_for)),
        V::Return { fvar_id } => g.var(fvar_id.as_obj()),
        V::Unreach { r#type } => expr_for(g, r#type.as_obj()),
        V::Sset {
            fvar_id: x,
            y,
            ty,
            k,
            ..
        } => steps!(g [x, y, ty, k]
            g.var(&x);
            g.var(&y);
            expr_for(g, &ty);
            code_for(g, &k)),
        V::Uset {
            fvar_id: x, y, k, ..
        } => steps!(g [x, y, k]
            g.var(&x);
            g.var(&y);
            code_for(g, &k)),
        V::Oset {
            fvar_id: x, y, k, ..
        } => steps!(g [x, y, k]
            g.var(&x);
            arg_for(g, &y);
            code_for(g, &k)),
        V::Inc { fvar_id: x, k, .. }
        | V::Dec { fvar_id: x, k, .. }
        | V::Del { fvar_id: x, k }
        | V::SetTag { fvar_id: x, k, .. } => steps!(g [x, k]
            g.var(&x);
            code_for(g, &k)),
    }
}

/// `alt.mapCodeM (Code.mapFVarM f)`.
fn alt_map_code(g: &Gen, alt: &Obj) -> Obj {
    let code = crate::compiler::lcnf::basic::alt_code(Alt::cast_ref(alt));
    steps!(g [alt, code]
        code2 <- code_map(g, &code);
        g.give(lcnf::update_alt_code_imp(g.pu, get(&alt), get(&code2))))
}

/// `TraverseFVar (Alt pu)`'s `mapFVarM`.
fn alt_map(g: &Gen, alt: &Obj) -> Obj {
    match Alt::cast_ref(alt).view() {
        AltView::Alt {
            ctor_name,
            params,
            code,
            ..
        } => steps!(g [ctor_name, params, code]
            params2 <- g.map_m(&params, param_map);
            code2 <- code_map(g, &code);
            g.give(Alt::alt(get(&ctor_name), get(&params2), get(&code2)))),
        AltView::Default { code } => steps!(g [code]
            code2 <- code_map(g, &code);
            g.give(Alt::default(get(&code2)))),
        AltView::CtorAlt { info, code } => steps!(g [info, code]
            code2 <- code_map(g, &code);
            g.give(Alt::ctor_alt(get(&info), get(&code2)))),
    }
}

/// `TraverseFVar (Alt pu)`'s `forFVarM`.
fn alt_for(g: &Gen, alt: &Obj) -> Obj {
    match Alt::cast_ref(alt).view() {
        AltView::Alt { params, code, .. } => steps!(g [params, code]
            g.for_m(&params, param_for);
            code_for(g, &code)),
        AltView::Default { code } | AltView::CtorAlt { code, .. } => code_for(g, code.as_obj()),
    }
}

/// `TraverseFVar (CodeDecl pu)`'s `mapFVarM`.
fn code_decl_map(g: &Gen, decl: &Obj) -> Obj {
    use CodeDeclView as V;
    match CodeDecl::cast_ref(decl).view() {
        V::Fun { decl } => steps!(g [decl]
            decl2 <- fun_decl_map(g, &decl);
            g.give(CodeDecl::fun(get(&decl2)))),
        V::Jp { decl } => steps!(g [decl]
            decl2 <- fun_decl_map(g, &decl);
            g.give(CodeDecl::jp(get(&decl2)))),
        V::Let { decl } => steps!(g [decl]
            decl2 <- let_decl_map(g, &decl);
            g.give(CodeDecl::r#let(get(&decl2)))),
        V::Uset {
            fvar_id: x,
            i,
            y: a,
        } => steps!(g [x, i, a]
            y <- g.var(&x);
            a2 <- g.var(&a);
            g.give(CodeDecl::uset(get(&y), get(&i), get(&a2)))),
        V::Oset {
            fvar_id: x,
            i,
            y: a,
        } => steps!(g [x, i, a]
            y <- g.var(&x);
            a2 <- arg_map(g, &a);
            g.give(CodeDecl::oset(get(&y), get(&i), get(&a2)))),
        V::Sset {
            fvar_id: x,
            i,
            offset,
            y: a,
            ty,
        } => steps!(g [x, i, offset, a, ty]
            y <- g.var(&x);
            a2 <- g.var(&a);
            ty2 <- expr_map(g, &ty);
            g.give(CodeDecl::sset(get(&y), get(&i), get(&offset), get(&a2), get(&ty2)))),
        V::SetTag { fvar_id: x, cidx } => steps!(g [x, cidx]
            y <- g.var(&x);
            g.give(CodeDecl::set_tag(get(&y), get(&cidx)))),
        V::Inc { fvar_id: x, n, .. } => steps!(g [decl, x, n]
        y <- g.var(&x);
        {
            let decl = get::<CodeDecl>(&decl);
            let V::Inc { check, persistent, .. } = decl.view() else { unreachable!() };
            g.give(CodeDecl::inc(get(&y), get(&n), check, persistent))
        }),
        V::Dec {
            fvar_id: x,
            n,
            objs_q,
            ..
        } => steps!(g [decl, x, n, objs_q]
        y <- g.var(&x);
        {
            let decl = get::<CodeDecl>(&decl);
            let V::Dec { check, persistent, .. } = decl.view() else { unreachable!() };
            g.give(CodeDecl::dec(get(&y), get(&n), check, persistent, get(&objs_q)))
        }),
        V::Del { fvar_id: x } => steps!(g [x]
            y <- g.var(&x);
            g.give(CodeDecl::del(get(&y)))),
    }
}

/// `TraverseFVar (CodeDecl pu)`'s `forFVarM`.
fn code_decl_for(g: &Gen, decl: &Obj) -> Obj {
    use CodeDeclView as V;
    match CodeDecl::cast_ref(decl).view() {
        V::Fun { decl } | V::Jp { decl } => fun_decl_for(g, decl.as_obj()),
        V::Let { decl } => let_decl_for(g, decl.as_obj()),
        V::Uset { fvar_id: x, y, .. } => steps!(g [x, y]
            g.var(&x);
            g.var(&y)),
        V::Oset { fvar_id: x, y, .. } => steps!(g [x, y]
            g.var(&x);
            arg_for(g, &y)),
        V::Sset {
            fvar_id: x, y, ty, ..
        } => steps!(g [x, y, ty]
            g.var(&x);
            g.var(&y);
            expr_for(g, &ty)),
        V::Inc { fvar_id, .. }
        | V::Dec { fvar_id, .. }
        | V::Del { fvar_id }
        | V::SetTag { fvar_id, .. } => g.var(fvar_id.as_obj()),
    }
}

lean_obj::import! {
    pub pap fn alt_map_lam_pap(pu: Obj) -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__4___boxed" / 6;
    pub pap fn alt_for_lam_pap() -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__7" / 4;
    pub pap fn arg_map_lam_pap(pu: Obj) -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarArg___lam__0___boxed" / 6;
    pub pap fn expr_map_lam_pap() -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarExpr___lam__0___boxed" / 5;
    pub pap fn expr_for_lam_pap() -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarExpr___lam__1" / 4;
    pub pap fn arg_for_lam_pap() -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarArg___lam__1" / 4;
    pub pap fn code_map_lam_pap(pu: Obj) -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarCode___lam__0___boxed" / 6;
    pub pap fn code_for_lam_pap() -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarCode___lam__1" / 4;
    pub pap fn code_decl_map_lam_pap(pu: Obj) -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__14___boxed" / 6;
    pub pap fn code_decl_for_lam_pap() -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__19" / 4;
    pub pap fn fun_decl_map_lam_pap(pu: Obj) -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___lam__0___boxed" / 6;
    pub pap fn fun_decl_for_lam_pap() -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___lam__1" / 4;
    pub pap fn let_decl_map_lam_pap(pu: Obj) -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___lam__0___boxed" / 6;
    pub pap fn let_decl_for_lam_pap() -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___lam__1" / 4;
    pub pap fn let_value_map_lam_pap(pu: Obj) -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarLetValue___lam__0___boxed" / 6;
    pub pap fn let_value_for_lam_pap() -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarLetValue___lam__1" / 4;
    pub pap fn param_map_lam_pap(pu: Obj) -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarParam___lam__0___boxed" / 6;
    pub pap fn param_for_lam_pap() -> Closure = "l_Lean_Compiler_LCNF_instTraverseFVarParam___lam__1" / 4;
}

/// Entries for the generated exports (`ports.txt`, tactic-do's section): the generic
/// traversals, `anyFVar(M)`/`allFVar(M)` and the `TraverseFVar` instances (each field an
/// `import!` pap of its exported lambda).
pub mod entries {
    use super::*;
    use lean_types::init::prelude::{Monad, MonadLiftT};
    use lean_types::lean::compiler::lcnf::basic::Purity;
    use lean_types::lean::compiler::lcnf::f_var_util::{TraverseFVar, TraverseFVarApi};

    /// `mapFVarM` of a type, by its `visit`.
    fn map(pu: u8, lift: &Obj, mon: Obj, f: Obj, val: Obj, visit: Visit) -> Obj {
        let g = Gen::new(Dict::of(&mon), lift.clone(), f, Purity::from_repr(pu));
        visit(&g, &val)
    }

    /// `forFVarM` of a type, by its `visit` (which has nothing to lift and no purity to ask for).
    fn each(mon: Obj, f: Obj, val: Obj, visit: Visit) -> Obj {
        let g = Gen::new(Dict::of(&mon), Obj::boxed(0), f, Purity::from_repr(0));
        visit(&g, &val)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Expr.mapFVarM", erased = [0], boxed, red_arg(x2, x3, x4))]
    pub fn expr_map_fvar_m(_lift: &MonadLiftT<Obj, Obj>, mon: Monad<Obj>, f: Obj, e: Expr) -> Obj {
        each(mon.into_obj(), f, e.into_obj(), expr_map)
    }

    /// `instTraverseFVarAlt`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarAlt", boxed, repr(x0 = u8))]
    pub fn inst_traverse_fvar_alt(pu: Purity) -> TraverseFVar<Alt> {
        TraverseFVar::mk(
            alt_map_lam_pap(Obj::boxed(pu as usize)).into_obj(),
            alt_for_lam_pap().into_obj(),
        )
    }

    /// `instTraverseFVarExpr`: `Expr.mapFVarM` and `Expr.forFVarM` (a closed term).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.instTraverseFVarExpr",
        module = "Lean.Compiler.LCNF.FVarUtil"
    )]
    pub fn inst_traverse_fvar_expr() -> TraverseFVar<Expr> {
        TraverseFVar::mk(expr_map_lam_pap().into_obj(), expr_for_lam_pap().into_obj())
    }

    /// `instTraverseFVarExpr._lam_0`: the instance's `mapFVarM`, `Expr.mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarExpr._lam_0", erased = [0], boxed)]
    pub fn expr_map_lam(lift: &Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        expr_map_fvar_m(
            MonadLiftT::cast_ref(lift),
            Monad::from_obj(mon),
            f,
            Expr::from_obj(val),
        )
    }

    /// `instTraverseFVarExpr._lam_1`: the instance's `forFVarM`, `Expr.forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarExpr._lam_1", erased = [0])]
    pub fn expr_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        each(mon, f, val, expr_for)
    }

    /// `instTraverseFVarArg`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarArg", boxed, repr(x0 = u8))]
    pub fn inst_traverse_fvar_arg(pu: Purity) -> TraverseFVar<Arg> {
        TraverseFVar::mk(
            arg_map_lam_pap(Obj::boxed(pu as usize)).into_obj(),
            arg_for_lam_pap().into_obj(),
        )
    }

    /// `instTraverseFVarCode`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarCode", boxed, repr(x0 = u8))]
    pub fn inst_traverse_fvar_code(pu: Purity) -> TraverseFVar<Code> {
        TraverseFVar::mk(
            code_map_lam_pap(Obj::boxed(pu as usize)).into_obj(),
            code_for_lam_pap().into_obj(),
        )
    }

    /// `instTraverseFVarCodeDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarCodeDecl", boxed, repr(x0 = u8))]
    pub fn inst_traverse_fvar_code_decl(pu: Purity) -> TraverseFVar<CodeDecl> {
        TraverseFVar::mk(
            code_decl_map_lam_pap(Obj::boxed(pu as usize)).into_obj(),
            code_decl_for_lam_pap().into_obj(),
        )
    }

    /// `instTraverseFVarFunDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarFunDecl", boxed, repr(x0 = u8))]
    pub fn inst_traverse_fvar_fun_decl(pu: Purity) -> TraverseFVar<FunDecl> {
        TraverseFVar::mk(
            fun_decl_map_lam_pap(Obj::boxed(pu as usize)).into_obj(),
            fun_decl_for_lam_pap().into_obj(),
        )
    }

    /// `instTraverseFVarLetDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarLetDecl", boxed, repr(x0 = u8))]
    pub fn inst_traverse_fvar_let_decl(pu: Purity) -> TraverseFVar<LetDecl> {
        TraverseFVar::mk(
            let_decl_map_lam_pap(Obj::boxed(pu as usize)).into_obj(),
            let_decl_for_lam_pap().into_obj(),
        )
    }

    /// `instTraverseFVarLetValue`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarLetValue", boxed, repr(x0 = u8))]
    pub fn inst_traverse_fvar_let_value(pu: Purity) -> TraverseFVar<LetValue> {
        TraverseFVar::mk(
            let_value_map_lam_pap(Obj::boxed(pu as usize)).into_obj(),
            let_value_for_lam_pap().into_obj(),
        )
    }

    /// `instTraverseFVarParam`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarParam", boxed, repr(x0 = u8))]
    pub fn inst_traverse_fvar_param(pu: Purity) -> TraverseFVar<Param> {
        TraverseFVar::mk(
            param_map_lam_pap(Obj::boxed(pu as usize)).into_obj(),
            param_for_lam_pap().into_obj(),
        )
    }

    /// `instTraverseFVarAlt._lam_4`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarAlt._lam_4", erased = [1], boxed)]
    pub fn alt_map_lam(pu: u8, lift: Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        map(pu, &lift, mon, f, val, alt_map)
    }

    /// `instTraverseFVarAlt._lam_7`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarAlt._lam_7", erased = [0])]
    pub fn alt_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        each(mon, f, val, alt_for)
    }

    /// `instTraverseFVarArg._lam_0`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarArg._lam_0", erased = [1], boxed)]
    pub fn arg_map_lam(pu: u8, lift: &Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        map(pu, lift, mon, f, val, arg_map)
    }

    /// `instTraverseFVarArg._lam_1`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarArg._lam_1", erased = [0])]
    pub fn arg_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        each(mon, f, val, arg_for)
    }

    /// `instTraverseFVarCode._lam_0`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarCode._lam_0", erased = [1], boxed)]
    pub fn code_map_lam(pu: u8, lift: Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        map(pu, &lift, mon, f, val, code_map)
    }

    /// `instTraverseFVarCode._lam_1`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarCode._lam_1", erased = [0])]
    pub fn code_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        each(mon, f, val, code_for)
    }

    /// `instTraverseFVarCodeDecl._lam_14`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarCodeDecl._lam_14", erased = [1], boxed)]
    pub fn code_decl_map_lam(pu: u8, lift: Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        map(pu, &lift, mon, f, val, code_decl_map)
    }

    /// `instTraverseFVarCodeDecl._lam_19`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarCodeDecl._lam_19", erased = [0])]
    pub fn code_decl_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        each(mon, f, val, code_decl_for)
    }

    /// `instTraverseFVarFunDecl._lam_0`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarFunDecl._lam_0", erased = [1], boxed)]
    pub fn fun_decl_map_lam(pu: u8, lift: Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        map(pu, &lift, mon, f, val, fun_decl_map)
    }

    /// `instTraverseFVarFunDecl._lam_1`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarFunDecl._lam_1", erased = [0])]
    pub fn fun_decl_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        each(mon, f, val, fun_decl_for)
    }

    /// `instTraverseFVarLetDecl._lam_0`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarLetDecl._lam_0", erased = [1], boxed)]
    pub fn let_decl_map_lam(pu: u8, lift: Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        map(pu, &lift, mon, f, val, let_decl_map)
    }

    /// `instTraverseFVarLetDecl._lam_1`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarLetDecl._lam_1", erased = [0])]
    pub fn let_decl_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        each(mon, f, val, let_decl_for)
    }

    /// `instTraverseFVarLetValue._lam_0`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarLetValue._lam_0", erased = [1], boxed)]
    pub fn let_value_map_lam(pu: u8, lift: &Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        map(pu, lift, mon, f, val, let_value_map)
    }

    /// `instTraverseFVarLetValue._lam_1`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarLetValue._lam_1", erased = [0])]
    pub fn let_value_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        each(mon, f, val, let_value_for)
    }

    /// `instTraverseFVarParam._lam_0`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarParam._lam_0", erased = [1], boxed)]
    pub fn param_map_lam(pu: u8, lift: Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        map(pu, &lift, mon, f, val, param_map)
    }

    /// `instTraverseFVarParam._lam_1`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarParam._lam_1", erased = [0])]
    pub fn param_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        each(mon, f, val, param_for)
    }
}
