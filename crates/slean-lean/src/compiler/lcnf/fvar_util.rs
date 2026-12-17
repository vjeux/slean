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

// ---- The generic entries (`[Monad m]`): monadic values of the caller's monad, built through its
// dictionaries. `forFVarM` sequences `f` over the variables the visitors above meet, in their
// order; `mapFVarM` rebuilds with the `update!`s (CompilerM's `update`s lifted by `MonadLiftT`).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use std::rc::Rc;

/// `Monad m`, the function the traversal applies, and `MonadLiftT CompilerM m` (`mapFVarM`).
#[derive(Clone)]
struct Gen {
    mon: lean_types::init::prelude::Monad<Obj>,
    lift: Obj,
    f: Obj,
}

fn erased() -> Obj {
    Obj::boxed(0)
}

fn dict_fn(f: &Obj) -> Closure {
    Closure::from_obj(f.clone())
}

type Elem<T> = Rc<dyn Fn(&Gen, T) -> Obj>;

impl Gen {
    fn pure(&self, a: Obj) -> Obj {
        dict_fn(self.mon.to_applicative().to_pure().pure()).apply(vec![erased(), a])
    }

    fn bind(&self, x: Obj, k: impl Fn(Obj) -> Obj + 'static) -> Obj {
        // The continuation of a traversal's `bind`: it runs while the traversal runs, on its thread.
        let k = Closure::from_fn_local(1, move |mut args: Vec<Obj>| {
            k(args.pop().expect("one argument"))
        });
        dict_fn(self.mon.to_bind().bind()).apply(vec![erased(), erased(), x, k.into_obj()])
    }

    fn apply_f(&self, fvar_id: &FVarId) -> Obj {
        Closure::from_obj(self.f.clone()).apply(vec![fvar_id.clone().into_obj()])
    }

    /// `liftM x` (`MonadLiftT` is a one-field class: its function).
    fn lift(&self, x: Obj) -> Obj {
        Closure::from_obj(self.lift.clone()).apply(vec![erased(), x])
    }

    /// `f v₁; …; f vₙ` (`pure ()` when there are none).
    fn seq_f(&self, fvars: Vec<FVarId>) -> Obj {
        fn go(g: Gen, fvars: Rc<Vec<FVarId>>, i: usize) -> Obj {
            if i == fvars.len() {
                return g.pure(Obj::boxed(0));
            }
            let x = g.apply_f(&fvars[i]);
            if i + 1 == fvars.len() {
                return x;
            }
            let g2 = g.clone();
            g.bind(x, move |_| go(g2.clone(), fvars.clone(), i + 1))
        }
        go(self.clone(), Rc::new(fvars), 0)
    }

    /// `xs.mapM elem >>= k`.
    fn map_array<T: Value + Clone + 'static>(
        &self,
        xs: Vec<T>,
        elem: Elem<T>,
        k: impl Fn(Vec<T>) -> Obj + 'static,
    ) -> Obj {
        fn go<T: Value + Clone + 'static>(
            g: Gen,
            xs: Rc<Vec<T>>,
            i: usize,
            acc: Vec<T>,
            elem: Elem<T>,
            k: Rc<dyn Fn(Vec<T>) -> Obj>,
        ) -> Obj {
            if i == xs.len() {
                return k(acc);
            }
            let x = elem(&g, xs[i].clone());
            let g2 = g.clone();
            g.bind(x, move |y| {
                let mut acc = acc.clone();
                acc.push(T::from_obj(y));
                go(g2.clone(), xs.clone(), i + 1, acc, elem.clone(), k.clone())
            })
        }
        go(self.clone(), Rc::new(xs), 0, Vec::new(), elem, Rc::new(k))
    }
}

lean_obj::import! {
    pub pap fn update_param_imp_pap(pu: Obj, p: Obj, ty: Obj) -> Closure =
        "l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___boxed" / 8;
    pub pap fn update_let_decl_imp_pap(pu: Obj, decl: Obj, ty: Obj, value: Obj) -> Closure =
        "l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___boxed" / 9;
    pub pap fn update_fun_decl_imp_pap(pu: Obj, decl: Obj, ty: Obj, params: Obj, value: Obj) -> Closure =
        "l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___boxed" / 10;
    fn option_t_inst_monad(inst: Obj) -> Obj = "l_OptionT_instMonad___redArg";
}

lean_obj::global! {
    /// `instInhabitedExpr` (a one-field class: the default expression).
    pub static INST_INHABITED_EXPR: Obj = "l_Lean_instInhabitedExpr";
}

fn box_pu(pu: u8) -> Obj {
    Obj::boxed(pu as usize)
}

/// `unreachable!` in a generic `mapFVarM`: the panic message, then `pure default`.
fn unreachable_m(g: &Gen, decl: &str, line: u64, col: u64, dflt: Obj) -> Obj {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &lean_obj::LString::new("Lean.Compiler.LCNF.FVarUtil"),
        &lean_obj::LString::new(decl),
        lean_obj::Nat::from_u64(line),
        lean_obj::Nat::from_u64(col),
        &lean_obj::LString::new("unreachable code has been reached"),
    );
    let inst = lean_types::init::prelude::Inhabited::<Obj>::from_obj(g.pure(dflt));
    lean_types::externs::init::prelude::panic_core(&inst, msg)
}

/// `Expr.mapFVarM f e`.
fn expr_map_fvar_m(g: &Gen, e: Expr) -> Obj {
    use crate::core::rt::views::ExprUpdate;
    if !e.has_fvar() {
        return g.pure(e.into_obj());
    }
    match e.view() {
        ExprView::App { r#fn, arg } => {
            let (g2, e2, arg) = (g.clone(), e.clone(), arg.clone());
            g.bind(expr_map_fvar_m(g, r#fn.clone()), move |fn2| {
                let (g3, e3) = (g2.clone(), e2.clone());
                g2.bind(expr_map_fvar_m(&g2, arg.clone()), move |arg2| {
                    let r = e3.update_app(Expr::from_obj(fn2.clone()), Expr::from_obj(arg2));
                    g3.pure(r.into_obj())
                })
            })
        }
        ExprView::Fvar { fvar_id } => {
            let (g2, e2) = (g.clone(), e.clone());
            g.bind(g.apply_f(fvar_id), move |id| {
                let r = crate::data::vocab::expr3::update_fvar_bang(&e2, FVarId::from_obj(id));
                g2.pure(r.into_obj())
            })
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => {
            let lam = matches!(e.view(), ExprView::Lam { .. });
            let (g2, e2, body) = (g.clone(), e.clone(), body.clone());
            g.bind(expr_map_fvar_m(g, binder_type.clone()), move |ty| {
                let (g3, e3) = (g2.clone(), e2.clone());
                g2.bind(expr_map_fvar_m(&g2, body.clone()), move |b| {
                    let (ty, b) = (Expr::from_obj(ty.clone()), Expr::from_obj(b));
                    let r = if lam {
                        e3.update_lambda(ty, b)
                    } else {
                        e3.update_forall(ty, b)
                    };
                    g3.pure(r.into_obj())
                })
            })
        }
        ExprView::Bvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Mdata { .. }
        | ExprView::Const { .. }
        | ExprView::Lit { .. } => g.pure(e.into_obj()),
        _ => unreachable_m(
            g,
            "Lean.Compiler.LCNF.Expr.mapFVarM",
            30,
            41,
            INST_INHABITED_EXPR.get().clone(),
        ),
    }
}

/// `Arg.mapFVarM f arg`.
fn arg_map_fvar_m(g: &Gen, pu: u8, arg: Arg) -> Obj {
    match arg.view() {
        ArgView::Erased => g.pure(Arg::erased().into_obj()),
        ArgView::Type { expr } => {
            let (g2, a2) = (g.clone(), arg.clone());
            g.bind(expr_map_fvar_m(g, expr.clone()), move |e| {
                g2.pure(
                    crate::compiler::lcnf::basic_ports::entries::arg_update_type_imp(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                        a2.clone(),
                        Expr::from_obj(e),
                    )
                    .into_obj(),
                )
            })
        }
        ArgView::Fvar { fvar_id } => {
            let (g2, a2) = (g.clone(), arg.clone());
            g.bind(g.apply_f(fvar_id), move |id| {
                g2.pure(
                    crate::compiler::lcnf::basic_ports::entries::arg_update_fvar_imp(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                        a2.clone(),
                        FVarId::from_obj(id),
                    )
                    .into_obj(),
                )
            })
        }
    }
}

/// `args.mapM (Arg.mapFVarM f) >>= k`.
fn args_map(g: &Gen, pu: u8, args: &LArray<Arg>, k: impl Fn(LArray<Arg>) -> Obj + 'static) -> Obj {
    g.map_array(
        args.iter().cloned().collect(),
        Rc::new(move |g: &Gen, a: Arg| arg_map_fvar_m(g, pu, a)),
        move |v| k(LArray::from_vec(v)),
    )
}

/// `f fvarId >>= k`.
fn with_f(g: &Gen, fvar_id: &FVarId, k: impl Fn(FVarId) -> Obj + 'static) -> Obj {
    g.bind(g.apply_f(fvar_id), move |id| k(FVarId::from_obj(id)))
}

/// `LetValue.mapFVarM f e`.
fn let_value_map_fvar_m(g: &Gen, pu: u8, e: LetValue) -> Obj {
    use LetValueView as V;
    let g2 = g.clone();
    let e2 = e.clone();
    match e.view() {
        V::Lit { .. } | V::Erased => g.pure(e.into_obj()),
        V::Proj { r#struct: f, .. }
        | V::Oproj { var: f, .. }
        | V::Sproj { var: f, .. }
        | V::Uproj { var: f, .. } => with_f(g, f, move |id| {
            g2.pure(
                crate::compiler::lcnf::basic_ports::entries::let_value_update_proj_imp(
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                    e2.clone(),
                    id,
                )
                .into_obj(),
            )
        }),
        V::Const { args, .. }
        | V::Pap { args, .. }
        | V::Fap { args, .. }
        | V::Ctor { args, .. } => args_map(g, pu, args, move |args| {
            g2.pure(
                crate::compiler::lcnf::basic_ports::entries::let_value_update_args_imp(
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                    e2.clone(),
                    args,
                )
                .into_obj(),
            )
        }),
        V::Fvar { fvar_id, args } => {
            let args = args.clone();
            with_f(g, fvar_id, move |id| {
                let (g3, e3) = (g2.clone(), e2.clone());
                args_map(&g2, pu, &args, move |args| {
                    g3.pure(
                        crate::compiler::lcnf::basic_ports::entries::let_value_update_fvar_imp(
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                            e3.clone(),
                            id.clone(),
                            args,
                        )
                        .into_obj(),
                    )
                })
            })
        }
        V::Reset { n, var } => {
            let n = n.clone();
            with_f(g, var, move |id| {
                g2.pure(
                    crate::compiler::lcnf::basic_ports::entries::let_value_update_reset_imp(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                        e2.clone(),
                        n.clone(),
                        id,
                    )
                    .into_obj(),
                )
            })
        }
        V::Reuse {
            var,
            i,
            update_header,
            args,
        } => {
            let (i, update_header, args) = (i.clone(), update_header, args.clone());
            with_f(g, var, move |id| {
                let (g3, e3, i) = (g2.clone(), e2.clone(), i.clone());
                args_map(&g2, pu, &args, move |args| {
                    let r = crate::compiler::lcnf::basic_ports::entries::let_value_update_reuse_imp(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                        e3.clone(),
                        id.clone(),
                        i.clone(),
                        update_header,
                        args,
                    );
                    g3.pure(r.into_obj())
                })
            })
        }
        V::Box { ty, fvar_id } => {
            let ty = ty.clone();
            with_f(g, fvar_id, move |id| {
                g2.pure(
                    crate::compiler::lcnf::basic_ports::entries::let_value_update_box_imp(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                        e2.clone(),
                        ty.clone(),
                        id,
                    )
                    .into_obj(),
                )
            })
        }
        V::Unbox { fvar_id } => with_f(g, fvar_id, move |id| {
            g2.pure(
                crate::compiler::lcnf::basic_ports::entries::let_value_update_unbox_imp(
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                    e2.clone(),
                    id,
                )
                .into_obj(),
            )
        }),
        V::IsShared { fvar_id } => with_f(g, fvar_id, move |id| {
            g2.pure(
                crate::compiler::lcnf::basic_ports::entries::let_value_update_is_shared_imp(
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                    e2.clone(),
                    id,
                )
                .into_obj(),
            )
        }),
    }
}

/// `LetDecl.mapFVarM f decl`: `decl.update (← Expr.mapFVarM f decl.type) (← LetValue.mapFVarM f decl.value)`.
fn let_decl_map_fvar_m(g: &Gen, pu: u8, decl: LetDecl) -> Obj {
    let (g2, d2, value) = (g.clone(), decl.clone(), decl.value().clone());
    g.bind(expr_map_fvar_m(g, decl.r#type().clone()), move |ty| {
        let (g3, d3) = (g2.clone(), d2.clone());
        g2.bind(let_value_map_fvar_m(&g2, pu, value.clone()), move |v| {
            let act = update_let_decl_imp_pap(box_pu(pu), d3.clone().into_obj(), ty.clone(), v);
            g3.lift(act.into_obj())
        })
    })
}

/// `Param.mapFVarM f param`: `param.update (← Expr.mapFVarM f param.type)`.
fn param_map_fvar_m(g: &Gen, pu: u8, p: Param) -> Obj {
    let (g2, p2) = (g.clone(), p.clone());
    g.bind(expr_map_fvar_m(g, p.r#type().clone()), move |ty| {
        g2.lift(update_param_imp_pap(box_pu(pu), p2.clone().into_obj(), ty).into_obj())
    })
}

/// `decl.params.mapM (Param.mapFVarM f) >>= k`.
fn params_map(
    g: &Gen,
    pu: u8,
    ps: &LArray<Param>,
    k: impl Fn(LArray<Param>) -> Obj + 'static,
) -> Obj {
    g.map_array(
        ps.iter().cloned().collect(),
        Rc::new(move |g: &Gen, p: Param| param_map_fvar_m(g, pu, p)),
        move |v| k(LArray::from_vec(v)),
    )
}

/// The `fun`/`jp` declaration step of `Code.mapFVarM` and `FunDecl.mapFVarM`: the parameters,
/// then `decl.update (← Expr.mapFVarM f decl.type) params (← mapFVarM f decl.value)`, then `k`.
fn fun_decl_map(g: &Gen, pu: u8, decl: FunDecl, k: impl Fn(Obj) -> Obj + 'static) -> Obj {
    let (g2, d2) = (g.clone(), decl.clone());
    let k = Rc::new(k);
    params_map(g, pu, decl.params(), move |params| {
        let (g3, d3, k) = (g2.clone(), d2.clone(), k.clone());
        g2.bind(expr_map_fvar_m(&g2, d2.r#type().clone()), move |ty| {
            let (g4, d4, params, k) = (g3.clone(), d3.clone(), params.clone(), k.clone());
            g3.bind(code_map_fvar_m(&g3, pu, d3.value().clone()), move |value| {
                let act = update_fun_decl_imp_pap(
                    box_pu(pu),
                    d4.clone().into_obj(),
                    ty.clone(),
                    params.clone().into_obj(),
                    value,
                );
                let k = k.clone();
                g4.bind(g4.lift(act.into_obj()), move |d| k(d))
            })
        })
    })
}

/// `Code.mapFVarM f c`.
fn code_map_fvar_m(g: &Gen, pu: u8, c: Code) -> Obj {
    let g2 = g.clone();
    let c2 = c.clone();
    match c.view() {
        CodeView::Let { decl, k } => {
            let k = k.clone();
            g.bind(let_decl_map_fvar_m(g, pu, decl.clone()), move |d| {
                let (g3, c3, d) = (g2.clone(), c2.clone(), LetDecl::from_obj(d));
                g2.bind(code_map_fvar_m(&g2, pu, k.clone()), move |k2| {
                    g3.pure(
                        crate::compiler::lcnf::basic_ports::entries::update_let_imp(
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                            c3.clone(),
                            d.clone(),
                            Code::from_obj(k2),
                        )
                        .into_obj(),
                    )
                })
            })
        }
        CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
            let k = k.clone();
            fun_decl_map(g, pu, decl.clone(), move |d| {
                let (g3, c3, d) = (g2.clone(), c2.clone(), FunDecl::from_obj(d));
                g2.bind(code_map_fvar_m(&g2, pu, k.clone()), move |k2| {
                    g3.pure(
                        crate::compiler::lcnf::basic_ports::entries::update_fun_imp(
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                            c3.clone(),
                            d.clone(),
                            Code::from_obj(k2),
                        )
                        .into_obj(),
                    )
                })
            })
        }
        CodeView::Cases { cases } => {
            let cases = cases.clone();
            g.bind(expr_map_fvar_m(g, cases.result_type().clone()), move |rt| {
                let (g3, c3, cases) = (g2.clone(), c2.clone(), cases.clone());
                let discr0 = cases.discr().clone();
                with_f(&g2, &discr0, move |discr| {
                    let (g4, c4, rt) = (g3.clone(), c3.clone(), rt.clone());
                    let old: LArray<Alt> = cases.alts().clone();
                    let old2 = old.clone();
                    g3.map_array(
                        old.iter().cloned().collect(),
                        Rc::new(move |g: &Gen, alt: Alt| alt_map_code(g, pu, alt)),
                        move |alts| {
                            // `mapMonoM`: the same array when every alternative is unchanged.
                            let same = alts.iter().zip(old2.iter()).all(|(a, b)| a.ptr_eq(b));
                            let alts = if same {
                                old2.clone()
                            } else {
                                LArray::from_vec(alts)
                            };
                            let r = crate::compiler::lcnf::basic_ports::entries::update_cases_imp(
                                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                                c4.clone(),
                                Expr::from_obj(rt.clone()),
                                discr.clone(),
                                alts,
                            );
                            g4.pure(r.into_obj())
                        },
                    )
                })
            })
        }
        CodeView::Jmp { fvar_id, args } => {
            let args = args.clone();
            with_f(g, fvar_id, move |id| {
                let (g3, c3) = (g2.clone(), c2.clone());
                args_map(&g2, pu, &args, move |args| {
                    g3.pure(
                        crate::compiler::lcnf::basic_ports::entries::update_jmp_imp(
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                            c3.clone(),
                            id.clone(),
                            args,
                        )
                        .into_obj(),
                    )
                })
            })
        }
        CodeView::Return { fvar_id } => with_f(g, fvar_id, move |id| {
            g2.pure(
                crate::compiler::lcnf::basic_ports::entries::update_return_imp(
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                    c2.clone(),
                    id,
                )
                .into_obj(),
            )
        }),
        CodeView::Unreach { r#type } => g.bind(expr_map_fvar_m(g, r#type.clone()), move |ty| {
            g2.pure(
                crate::compiler::lcnf::basic_ports::entries::update_unreach_imp(
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                    c2.clone(),
                    Expr::from_obj(ty),
                )
                .into_obj(),
            )
        }),
        CodeView::Oset { fvar_id, i, y, k } => {
            let (i, y, k) = (i.clone(), y.clone(), k.clone());
            with_f(g, fvar_id, move |id| {
                let (g3, c3, i, k) = (g2.clone(), c2.clone(), i.clone(), k.clone());
                g2.bind(arg_map_fvar_m(&g2, pu, y.clone()), move |y2| {
                    let (g4, c4, id, i) = (g3.clone(), c3.clone(), id.clone(), i.clone());
                    let y2 = Arg::from_obj(y2);
                    g3.bind(code_map_fvar_m(&g3, pu, k.clone()), move |k2| {
                        let r = crate::compiler::lcnf::basic_ports::entries::update_oset_imp(
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                            c4.clone(),
                            id.clone(),
                            i.clone(),
                            y2.clone(),
                            Code::from_obj(k2),
                        );
                        g4.pure(r.into_obj())
                    })
                })
            })
        }
        CodeView::Sset {
            fvar_id,
            i,
            offset,
            y,
            ty,
            k,
        } => {
            let (i, offset, y, ty, k) =
                (i.clone(), offset.clone(), y.clone(), ty.clone(), k.clone());
            with_f(g, fvar_id, move |id| {
                let (g3, c3, i, offset, ty, k) = (
                    g2.clone(),
                    c2.clone(),
                    i.clone(),
                    offset.clone(),
                    ty.clone(),
                    k.clone(),
                );
                with_f(&g2, &y, move |y2| {
                    let (g4, c4, id, i, offset, k) = (
                        g3.clone(),
                        c3.clone(),
                        id.clone(),
                        i.clone(),
                        offset.clone(),
                        k.clone(),
                    );
                    g3.bind(expr_map_fvar_m(&g3, ty.clone()), move |ty2| {
                        let (g5, c5, id, i, offset, y2) = (
                            g4.clone(),
                            c4.clone(),
                            id.clone(),
                            i.clone(),
                            offset.clone(),
                            y2.clone(),
                        );
                        let ty2 = Expr::from_obj(ty2);
                        g4.bind(code_map_fvar_m(&g4, pu, k.clone()), move |k2| {
                            let r = crate::compiler::lcnf::basic_ports::entries::update_sset_imp(
                                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                                c5.clone(),
                                id.clone(),
                                i.clone(),
                                offset.clone(),
                                y2.clone(),
                                ty2.clone(),
                                Code::from_obj(k2),
                            );
                            g5.pure(r.into_obj())
                        })
                    })
                })
            })
        }
        CodeView::Uset { fvar_id, i, y, k } => {
            let (i, y, k) = (i.clone(), y.clone(), k.clone());
            with_f(g, fvar_id, move |id| {
                let (g3, c3, i, k) = (g2.clone(), c2.clone(), i.clone(), k.clone());
                with_f(&g2, &y, move |y2| {
                    let (g4, c4, id, i) = (g3.clone(), c3.clone(), id.clone(), i.clone());
                    g3.bind(code_map_fvar_m(&g3, pu, k.clone()), move |k2| {
                        let r = crate::compiler::lcnf::basic_ports::entries::update_uset_imp(
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                            c4.clone(),
                            id.clone(),
                            i.clone(),
                            y2.clone(),
                            Code::from_obj(k2),
                        );
                        g4.pure(r.into_obj())
                    })
                })
            })
        }
        CodeView::SetTag { fvar_id, cidx, k } => {
            let (cidx, k) = (cidx.clone(), k.clone());
            with_f(g, fvar_id, move |id| {
                let (g3, c3, cidx) = (g2.clone(), c2.clone(), cidx.clone());
                g2.bind(code_map_fvar_m(&g2, pu, k.clone()), move |k2| {
                    let r = crate::compiler::lcnf::basic_ports::entries::update_set_tag_imp(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                        c3.clone(),
                        id.clone(),
                        cidx.clone(),
                        Code::from_obj(k2),
                    );
                    g3.pure(r.into_obj())
                })
            })
        }
        CodeView::Inc {
            fvar_id,
            n,
            check,
            persistent,
            k,
        } => {
            let (n, check, persistent, k) = (n.clone(), check, persistent, k.clone());
            with_f(g, fvar_id, move |id| {
                let (g3, c3, n) = (g2.clone(), c2.clone(), n.clone());
                g2.bind(code_map_fvar_m(&g2, pu, k.clone()), move |k2| {
                    let r = crate::compiler::lcnf::basic_ports::entries::update_inc_imp(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                        c3.clone(),
                        id.clone(),
                        n.clone(),
                        check,
                        persistent,
                        Code::from_obj(k2),
                    );
                    g3.pure(r.into_obj())
                })
            })
        }
        CodeView::Dec {
            fvar_id,
            n,
            check,
            persistent,
            objs_q,
            k,
        } => {
            let (n, check, persistent, objs_q, k) =
                (n.clone(), check, persistent, objs_q.clone(), k.clone());
            with_f(g, fvar_id, move |id| {
                let (g3, c3, n, objs_q) = (g2.clone(), c2.clone(), n.clone(), objs_q.clone());
                g2.bind(code_map_fvar_m(&g2, pu, k.clone()), move |k2| {
                    let r = crate::compiler::lcnf::basic_ports::entries::update_dec_imp(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                        c3.clone(),
                        id.clone(),
                        n.clone(),
                        check,
                        persistent,
                        objs_q.clone(),
                        Code::from_obj(k2),
                    );
                    g3.pure(r.into_obj())
                })
            })
        }
        CodeView::Del { fvar_id, k } => {
            let k = k.clone();
            with_f(g, fvar_id, move |id| {
                let (g3, c3) = (g2.clone(), c2.clone());
                g2.bind(code_map_fvar_m(&g2, pu, k.clone()), move |k2| {
                    g3.pure(
                        crate::compiler::lcnf::basic_ports::entries::update_del_imp(
                            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                            c3.clone(),
                            id.clone(),
                            Code::from_obj(k2),
                        )
                        .into_obj(),
                    )
                })
            })
        }
    }
}

/// `alt.mapCodeM (Code.mapFVarM f)` (`Code.mapFVarM`'s `cases` step).
fn alt_map_code(g: &Gen, pu: u8, alt: Alt) -> Obj {
    let (g2, a2) = (g.clone(), alt.clone());
    g.bind(
        code_map_fvar_m(g, pu, crate::compiler::lcnf::basic::alt_code(&alt).clone()),
        move |k| {
            let r = crate::compiler::lcnf::basic_ports::entries::update_alt_code_imp(
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu),
                a2.clone(),
                Code::from_obj(k),
            );
            g2.pure(r.into_obj())
        },
    )
}

/// `TraverseFVar (Alt pu)`'s `mapFVarM`.
fn alt_map_fvar_m(g: &Gen, pu: u8, alt: Alt) -> Obj {
    let g2 = g.clone();
    match alt.view() {
        AltView::Alt {
            ctor_name,
            params,
            code,
            ..
        } => {
            let (ctor_name, code) = (ctor_name.clone(), code.clone());
            params_map(g, pu, params, move |params| {
                let (g3, ctor_name) = (g2.clone(), ctor_name.clone());
                g2.bind(code_map_fvar_m(&g2, pu, code.clone()), move |k| {
                    g3.pure(
                        Alt::alt(ctor_name.clone(), params.clone(), Code::from_obj(k)).into_obj(),
                    )
                })
            })
        }
        AltView::Default { code } => g.bind(code_map_fvar_m(g, pu, code.clone()), move |k| {
            g2.pure(Alt::default(Code::from_obj(k)).into_obj())
        }),
        AltView::CtorAlt { info, code } => {
            let info = info.clone();
            g.bind(code_map_fvar_m(g, pu, code.clone()), move |k| {
                g2.pure(Alt::ctor_alt(info.clone(), Code::from_obj(k)).into_obj())
            })
        }
    }
}

/// `TraverseFVar (CodeDecl pu)`'s `mapFVarM`.
fn code_decl_map_fvar_m(g: &Gen, pu: u8, decl: CodeDecl) -> Obj {
    let g2 = g.clone();
    match decl.view() {
        CodeDeclView::Fun { decl } => fun_decl_map(g, pu, decl.clone(), move |d| {
            g2.pure(CodeDecl::fun(FunDecl::from_obj(d)).into_obj())
        }),
        CodeDeclView::Jp { decl } => fun_decl_map(g, pu, decl.clone(), move |d| {
            g2.pure(CodeDecl::jp(FunDecl::from_obj(d)).into_obj())
        }),
        CodeDeclView::Let { decl } => g.bind(let_decl_map_fvar_m(g, pu, decl.clone()), move |d| {
            g2.pure(CodeDecl::r#let(LetDecl::from_obj(d)).into_obj())
        }),
        CodeDeclView::Uset { fvar_id, i, y } => {
            let (i, y) = (i.clone(), y.clone());
            with_f(g, fvar_id, move |id| {
                let (g3, i) = (g2.clone(), i.clone());
                with_f(&g2, &y, move |y2| {
                    g3.pure(CodeDecl::uset(id.clone(), i.clone(), y2).into_obj())
                })
            })
        }
        CodeDeclView::Oset { fvar_id, i, y } => {
            let (i, y) = (i.clone(), y.clone());
            with_f(g, fvar_id, move |id| {
                let (g3, i) = (g2.clone(), i.clone());
                g2.bind(arg_map_fvar_m(&g2, pu, y.clone()), move |y2| {
                    g3.pure(CodeDecl::oset(id.clone(), i.clone(), Arg::from_obj(y2)).into_obj())
                })
            })
        }
        CodeDeclView::Sset {
            fvar_id,
            i,
            offset,
            y,
            ty,
        } => {
            let (i, offset, y, ty) = (i.clone(), offset.clone(), y.clone(), ty.clone());
            with_f(g, fvar_id, move |id| {
                let (g3, i, offset, ty) = (g2.clone(), i.clone(), offset.clone(), ty.clone());
                with_f(&g2, &y, move |y2| {
                    let (g4, id, i, offset) = (g3.clone(), id.clone(), i.clone(), offset.clone());
                    g3.bind(expr_map_fvar_m(&g3, ty.clone()), move |ty2| {
                        g4.pure(
                            CodeDecl::sset(
                                id.clone(),
                                i.clone(),
                                offset.clone(),
                                y2.clone(),
                                Expr::from_obj(ty2),
                            )
                            .into_obj(),
                        )
                    })
                })
            })
        }
        CodeDeclView::SetTag { fvar_id, cidx } => {
            let cidx = cidx.clone();
            with_f(g, fvar_id, move |id| {
                g2.pure(CodeDecl::set_tag(id, cidx.clone()).into_obj())
            })
        }
        CodeDeclView::Inc {
            fvar_id,
            n,
            check,
            persistent,
        } => {
            let n = n.clone();
            with_f(g, fvar_id, move |id| {
                g2.pure(CodeDecl::inc(id, n.clone(), check, persistent).into_obj())
            })
        }
        CodeDeclView::Dec {
            fvar_id,
            n,
            check,
            persistent,
            objs_q,
        } => {
            let (n, objs_q) = (n.clone(), objs_q.clone());
            with_f(g, fvar_id, move |id| {
                g2.pure(CodeDecl::dec(id, n.clone(), check, persistent, objs_q.clone()).into_obj())
            })
        }
        CodeDeclView::Del { fvar_id } => {
            with_f(g, fvar_id, move |id| g2.pure(CodeDecl::del(id).into_obj()))
        }
    }
}

/// The variables a visitor meets, in order.
fn collect(
    visit: impl FnOnce(
        &mut dyn FnMut(&FVarId) -> Result<(), std::convert::Infallible>,
    ) -> Result<(), std::convert::Infallible>,
) -> Vec<FVarId> {
    let mut out = Vec::new();
    let _ = visit(&mut |f: &FVarId| {
        out.push(f.clone());
        Ok(())
    });
    out
}

/// `anyFVarM.go f fvar` / `allFVarM.go f fvar` in `OptionT m`: `failure` when `f fvar` is `stop`.
fn opt_go(g: &Gen, fvar_id: &FVarId, stop: bool) -> Obj {
    // `OptionT.lift (f fvar)`, then `if b == stop then failure else pure ()`.
    let g2 = g.clone();
    let lifted = g.bind(g.apply_f(fvar_id), move |a| {
        g2.pure(lean_types::Option::<Obj>::some(a).into_obj())
    });
    let g3 = g.clone();
    g.bind(lifted, move |o| {
        let o = lean_types::Option::<Obj>::from_obj(o);
        match o.get() {
            None => g3.pure(lean_types::Option::<Obj>::none().into_obj()),
            Some(b) => {
                if (b.unbox().unwrap_or(0) != 0) == stop {
                    g3.pure(lean_types::Option::<Obj>::none().into_obj())
                } else {
                    g3.pure(lean_types::Option::<Obj>::some(Obj::boxed(0)).into_obj())
                }
            }
        }
    })
}

/// `anyFVarM f x` (`stop = true`) / `allFVarM f x` (`stop = false`): the instance's `forFVarM`
/// at `OptionT m` with `go`, then whether it stopped (`any`) or ran through (`all`).
fn any_all_fvar_m(
    mon: lean_types::init::prelude::Monad<Obj>,
    inst: Obj,
    f: Obj,
    x: Obj,
    stop: bool,
) -> Obj {
    use lean_types::lean::compiler::lcnf::f_var_util::{TraverseFVar, TraverseFVarApi};
    let g = Gen {
        mon: mon.clone(),
        lift: erased(),
        f,
    };
    let opt_mon = option_t_inst_monad(mon.into_obj());
    let g_go = g.clone();
    // The traversal's function: called while `forFVarM` runs, on its thread.
    let go = Closure::from_fn_local(1, move |mut args: Vec<Obj>| {
        let fvar_id = FVarId::from_obj(args.pop().expect("one argument"));
        opt_go(&g_go, &fvar_id, stop)
    });
    let inst = TraverseFVar::<Obj>::from_obj(inst);
    let run = Closure::from_obj(inst.for_f_var_m().clone()).apply(vec![
        erased(),
        opt_mon,
        go.into_obj(),
        x,
    ]);
    let g2 = g.clone();
    g.bind(run, move |o| {
        let o = lean_types::Option::<Obj>::from_obj(o);
        let r = if stop {
            o.get().is_none()
        } else {
            o.get().is_some()
        };
        g2.pure(Obj::boxed(r as usize))
    })
}

/// `anyFVar f x` / `allFVar f x`: `Id.run <| anyFVarM (pure <| f ·) x`.
fn any_all_fvar(inst: Obj, f: Obj, x: Obj, stop: bool) -> bool {
    let id_mon = slean_init::lean_globals::init::control::id::INST_MONAD
        .get()
        .clone();
    // `pure <| f ·` in `Id` is `f` itself.
    let r = any_all_fvar_m(id_mon, inst, f, x, stop);
    r.unbox().unwrap_or(0) != 0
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

    fn mk_gen(lift: Obj, mon: Monad<Obj>, f: Obj) -> Gen {
        Gen { mon, lift, f }
    }

    fn for_all(mon: Monad<Obj>, f: Obj, fvars: Vec<FVarId>) -> Obj {
        mk_gen(erased(), mon, f).seq_f(fvars)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Expr.mapFVarM", erased = [0], boxed, red_arg(x2, x3, x4))]
    pub fn expr_map_fvar_m(_lift: &MonadLiftT<Obj, Obj>, mon: Monad<Obj>, f: Obj, e: Expr) -> Obj {
        super::expr_map_fvar_m(&mk_gen(erased(), mon, f), e)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Expr.forFVarM", erased = [0], red_arg(x1, x2, x3))]
    pub fn expr_for_fvar_m(mon: Monad<Obj>, f: Obj, e: Expr) -> Obj {
        for_all(mon, f, collect(|v| super::expr_for_fvar(&e, &mut |x| v(x))))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Arg.mapFVarM", erased = [0], boxed, red_arg(x1, x3, x4, x5), red_arg_boxed, repr(x1 = u8))]
    pub fn arg_map_fvar_m(
        pu: Purity,
        _lift: &MonadLiftT<Obj, Obj>,
        mon: Monad<Obj>,
        f: Obj,
        a: Arg,
    ) -> Obj {
        super::arg_map_fvar_m(&mk_gen(erased(), mon, f), pu as u8, a)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Arg.forFVarM", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
    pub fn arg_for_fvar_m(_pu: Purity, mon: Monad<Obj>, f: Obj, a: Arg) -> Obj {
        for_all(mon, f, collect(|v| super::arg_for_fvar(&a, &mut |x| v(x))))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.LetValue.mapFVarM", erased = [0], boxed, red_arg(x1, x3, x4, x5), red_arg_boxed, repr(x1 = u8))]
    pub fn let_value_map_fvar_m(
        pu: Purity,
        _lift: &MonadLiftT<Obj, Obj>,
        mon: Monad<Obj>,
        f: Obj,
        e: LetValue,
    ) -> Obj {
        super::let_value_map_fvar_m(&mk_gen(erased(), mon, f), pu as u8, e)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.LetValue.forFVarM", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
    pub fn let_value_for_fvar_m(_pu: Purity, mon: Monad<Obj>, f: Obj, e: LetValue) -> Obj {
        for_all(
            mon,
            f,
            collect(|v| super::let_value_for_fvar(&e, &mut |x| v(x))),
        )
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.LetDecl.mapFVarM", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed, repr(x1 = u8))]
    pub fn let_decl_map_fvar_m(
        pu: Purity,
        lift: MonadLiftT<Obj, Obj>,
        mon: Monad<Obj>,
        f: Obj,
        d: LetDecl,
    ) -> Obj {
        super::let_decl_map_fvar_m(&mk_gen(lift.into_obj(), mon, f), pu as u8, d)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.LetDecl.forFVarM", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
    pub fn let_decl_for_fvar_m(_pu: Purity, mon: Monad<Obj>, f: Obj, d: LetDecl) -> Obj {
        for_all(
            mon,
            f,
            collect(|v| super::let_decl_for_fvar(&d, &mut |x| v(x))),
        )
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Param.mapFVarM", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed, repr(x1 = u8))]
    pub fn param_map_fvar_m(
        pu: Purity,
        lift: MonadLiftT<Obj, Obj>,
        mon: Monad<Obj>,
        f: Obj,
        p: Param,
    ) -> Obj {
        super::param_map_fvar_m(&mk_gen(lift.into_obj(), mon, f), pu as u8, p)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Param.forFVarM", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
    pub fn param_for_fvar_m(_pu: Purity, mon: Monad<Obj>, f: Obj, p: Param) -> Obj {
        for_all(
            mon,
            f,
            collect(|v| super::param_for_fvar(&p, &mut |x| v(x))),
        )
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.mapFVarM", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed, repr(x1 = u8))]
    pub fn code_map_fvar_m(
        pu: Purity,
        lift: MonadLiftT<Obj, Obj>,
        mon: Monad<Obj>,
        f: Obj,
        c: Code,
    ) -> Obj {
        super::code_map_fvar_m(&mk_gen(lift.into_obj(), mon, f), pu as u8, c)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.forFVarM", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
    pub fn code_for_fvar_m(_pu: Purity, mon: Monad<Obj>, f: Obj, c: Code) -> Obj {
        for_all(mon, f, collect(|v| super::code_for_fvar(&c, &mut |x| v(x))))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.mapFVarM", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed, repr(x1 = u8))]
    pub fn fun_decl_map_fvar_m(
        pu: Purity,
        lift: MonadLiftT<Obj, Obj>,
        mon: Monad<Obj>,
        f: Obj,
        d: FunDecl,
    ) -> Obj {
        let g = mk_gen(lift.into_obj(), mon, f);
        let g2 = g.clone();
        fun_decl_map(&g, pu as u8, d, move |d| g2.pure(d))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.forFVarM", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
    pub fn fun_decl_for_fvar_m(_pu: Purity, mon: Monad<Obj>, f: Obj, d: FunDecl) -> Obj {
        for_all(
            mon,
            f,
            collect(|v| super::fun_decl_for_fvar(&d, &mut |x| v(x))),
        )
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.anyFVarM", erased = [0, 1], red_arg(x2, x3, x4, x5))]
    pub fn any_fvar_m(mon: Monad<Obj>, inst: TraverseFVar<Obj>, f: Obj, x: Obj) -> Obj {
        any_all_fvar_m(mon, inst.into_obj(), f, x, true)
    }

    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.FVarUtil.0.Lean.Compiler.LCNF.anyFVarM.go", erased = [0], red_arg(x1, x2, x3))]
    pub fn any_fvar_m_go(mon: Monad<Obj>, f: Obj, fvar_id: FVarId) -> Obj {
        opt_go(&mk_gen(erased(), mon, f), &fvar_id, true)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.allFVarM", erased = [0, 1], red_arg(x2, x3, x4, x5))]
    pub fn all_fvar_m(mon: Monad<Obj>, inst: TraverseFVar<Obj>, f: Obj, x: Obj) -> Obj {
        any_all_fvar_m(mon, inst.into_obj(), f, x, false)
    }

    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.FVarUtil.0.Lean.Compiler.LCNF.allFVarM.go", erased = [0], red_arg(x1, x2, x3))]
    pub fn all_fvar_m_go(mon: Monad<Obj>, f: Obj, fvar_id: FVarId) -> Obj {
        opt_go(&mk_gen(erased(), mon, f), &fvar_id, false)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.anyFVar", erased = [0], boxed, red_arg(x1, x2, x3))]
    pub fn any_fvar(inst: TraverseFVar<Obj>, f: Obj, x: Obj) -> bool {
        any_all_fvar(inst.into_obj(), f, x, true)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.allFVar", erased = [0], boxed, red_arg(x1, x2, x3))]
    pub fn all_fvar(inst: TraverseFVar<Obj>, f: Obj, x: Obj) -> bool {
        any_all_fvar(inst.into_obj(), f, x, false)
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
        expr_for_fvar_m(Monad::from_obj(mon), f, Expr::from_obj(val))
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
        let g = mk_gen(lift, Monad::from_obj(mon), f);
        super::alt_map_fvar_m(&g, pu, Alt::from_obj(val))
    }

    /// `instTraverseFVarAlt._lam_7`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarAlt._lam_7", erased = [0])]
    pub fn alt_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        for_all(
            Monad::from_obj(mon),
            f,
            collect(|v| super::alt_for_fvar(&Alt::from_obj(val.clone()), &mut |x| v(x))),
        )
    }

    /// `instTraverseFVarArg._lam_0`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarArg._lam_0", erased = [1], boxed)]
    pub fn arg_map_lam(pu: u8, lift: &Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        let g = mk_gen(lift.clone(), Monad::from_obj(mon), f);
        super::arg_map_fvar_m(&g, pu, Arg::from_obj(val))
    }

    /// `instTraverseFVarArg._lam_1`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarArg._lam_1", erased = [0])]
    pub fn arg_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        for_all(
            Monad::from_obj(mon),
            f,
            collect(|v| super::arg_for_fvar(&Arg::from_obj(val.clone()), &mut |x| v(x))),
        )
    }

    /// `instTraverseFVarCode._lam_0`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarCode._lam_0", erased = [1], boxed)]
    pub fn code_map_lam(pu: u8, lift: Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        let g = mk_gen(lift, Monad::from_obj(mon), f);
        super::code_map_fvar_m(&g, pu, Code::from_obj(val))
    }

    /// `instTraverseFVarCode._lam_1`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarCode._lam_1", erased = [0])]
    pub fn code_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        for_all(
            Monad::from_obj(mon),
            f,
            collect(|v| super::code_for_fvar(&Code::from_obj(val.clone()), &mut |x| v(x))),
        )
    }

    /// `instTraverseFVarCodeDecl._lam_14`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarCodeDecl._lam_14", erased = [1], boxed)]
    pub fn code_decl_map_lam(pu: u8, lift: Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        let g = mk_gen(lift, Monad::from_obj(mon), f);
        super::code_decl_map_fvar_m(&g, pu, CodeDecl::from_obj(val))
    }

    /// `instTraverseFVarCodeDecl._lam_19`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarCodeDecl._lam_19", erased = [0])]
    pub fn code_decl_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        for_all(
            Monad::from_obj(mon),
            f,
            collect(|v| super::code_decl_for_fvar(&CodeDecl::from_obj(val.clone()), &mut |x| v(x))),
        )
    }

    /// `instTraverseFVarFunDecl._lam_0`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarFunDecl._lam_0", erased = [1], boxed)]
    pub fn fun_decl_map_lam(pu: u8, lift: Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        let g = mk_gen(lift, Monad::from_obj(mon), f);
        {
            let g2 = g.clone();
            fun_decl_map(&g, pu, FunDecl::from_obj(val), move |d| g2.pure(d))
        }
    }

    /// `instTraverseFVarFunDecl._lam_1`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarFunDecl._lam_1", erased = [0])]
    pub fn fun_decl_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        for_all(
            Monad::from_obj(mon),
            f,
            collect(|v| super::fun_decl_for_fvar(&FunDecl::from_obj(val.clone()), &mut |x| v(x))),
        )
    }

    /// `instTraverseFVarLetDecl._lam_0`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarLetDecl._lam_0", erased = [1], boxed)]
    pub fn let_decl_map_lam(pu: u8, lift: Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        let g = mk_gen(lift, Monad::from_obj(mon), f);
        super::let_decl_map_fvar_m(&g, pu, LetDecl::from_obj(val))
    }

    /// `instTraverseFVarLetDecl._lam_1`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarLetDecl._lam_1", erased = [0])]
    pub fn let_decl_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        for_all(
            Monad::from_obj(mon),
            f,
            collect(|v| super::let_decl_for_fvar(&LetDecl::from_obj(val.clone()), &mut |x| v(x))),
        )
    }

    /// `instTraverseFVarLetValue._lam_0`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarLetValue._lam_0", erased = [1], boxed)]
    pub fn let_value_map_lam(pu: u8, lift: &Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        let g = mk_gen(lift.clone(), Monad::from_obj(mon), f);
        super::let_value_map_fvar_m(&g, pu, LetValue::from_obj(val))
    }

    /// `instTraverseFVarLetValue._lam_1`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarLetValue._lam_1", erased = [0])]
    pub fn let_value_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        for_all(
            Monad::from_obj(mon),
            f,
            collect(|v| super::let_value_for_fvar(&LetValue::from_obj(val.clone()), &mut |x| v(x))),
        )
    }

    /// `instTraverseFVarParam._lam_0`: the instance's `mapFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarParam._lam_0", erased = [1], boxed)]
    pub fn param_map_lam(pu: u8, lift: Obj, mon: Obj, f: Obj, val: Obj) -> Obj {
        let g = mk_gen(lift, Monad::from_obj(mon), f);
        super::param_map_fvar_m(&g, pu, Param::from_obj(val))
    }

    /// `instTraverseFVarParam._lam_1`: the instance's `forFVarM`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instTraverseFVarParam._lam_1", erased = [0])]
    pub fn param_for_lam(mon: Obj, f: Obj, val: Obj) -> Obj {
        for_all(
            Monad::from_obj(mon),
            f,
            collect(|v| super::param_for_fvar(&Param::from_obj(val.clone()), &mut |x| v(x))),
        )
    }
}
