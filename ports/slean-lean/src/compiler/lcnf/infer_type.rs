//! Port of `Lean.Compiler.LCNF.InferType` (`src/Lean/Compiler/LCNF/InferType.lean`, Copyright
//! Microsoft Corporation, Apache 2.0) on lean-obj's safe API: type inference for pure LCNF
//! (`InferTypeM` is `ReaderT LocalContext CompilerM`: the local context is an explicit argument),
//! the auxiliary declaration builders over it, `isErasedCompatible` and `eqvTypes`.

use crate::compiler::lcnf::types::{
    any_expr, erased_expr, is_any, is_erased, is_predicate_type, join_types,
};
use crate::core::rt::names::name;
use lean_obj::{LArray, LString, Nat, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, Arg, ArgView, Code, CodeView, FunDecl, LetDecl, LetValue, LetValueView, LitValue,
    LitValueView, Param, ParamApi as _, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId};
use lean_types::lean::level::Level;
use lean_types::lean::local_context::LocalContext;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

fn konst(parts: &[&str]) -> Expr {
    Expr::r#const(name(parts), lean_types::List::nil())
}

lean_obj::import! {
    /// `getOtherDeclType declName us` (CompilerM).
    fn get_other_decl_type(m: &mut CompilerM<'_>, decl_name: Name, us: lean_types::List<Level>) -> Result<Expr, Exception> =
        "l_Lean_Compiler_LCNF_getOtherDeclType"(decl_name, us, m..4);
}

lean_obj::global! {
    /// `instInhabitedExpr`.
    pub static INST_INHABITED_EXPR: Obj = "l_Lean_instInhabitedExpr";
}

/// `panic! msg` at `decl` (line, column) of InferType.lean: the panic message, then the default
/// expression.
fn panic_msg(decl: &str, line: u64, col: u64, text: &str) -> Expr {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Compiler.LCNF.InferType"),
        &LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new(text),
    );
    let inst =
        lean_types::init::prelude::Inhabited::<Expr>::from_obj(INST_INHABITED_EXPR.get().clone());
    lean_types::externs::init::prelude::panic_core(&inst, msg)
}

/// `unreachable!` at `decl` (line, column).
fn unreachable_expr(decl: &str, line: u64, col: u64) -> Expr {
    panic_msg(decl, line, col, "unreachable code has been reached")
}

/// `panic! "Infer type for impure unimplemented"` at `decl` (line, column 15).
fn impure_unimplemented(decl: &str, line: u64) -> Expr {
    panic_msg(decl, line, 15, "Infer type for impure unimplemented")
}

fn head_beta(e: Expr) -> Expr {
    crate::data::vocab::expr2::head_beta(e)
}

fn fvar_id_of(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => panic!("InferType: expected a free variable"),
    }
}

fn lctx_find(
    lctx: &LocalContext,
    fvar_id: &FVarId,
) -> Option<lean_types::lean::local_context::LocalDecl> {
    crate::data::vocab::local_context::find_q(lctx.clone(), fvar_id.clone())
        .get()
        .cloned()
}

/// `getBinderName fvarId` (InferTypeM).
fn get_binder_name(m: &mut CompilerM<'_>, lctx: &LocalContext, fvar_id: &FVarId) -> Res<Name> {
    match lctx_find(lctx, fvar_id) {
        Some(d) => Ok(crate::data::vocab::local_context::user_name(&d)),
        None => {
            crate::compiler::lcnf::compiler_m_ports::entries::get_binder_name(m, fvar_id.clone())
        }
    }
}

/// `getType fvarId` (InferTypeM).
fn get_type(m: &mut CompilerM<'_>, lctx: &LocalContext, fvar_id: &FVarId) -> Res<Expr> {
    match lctx_find(lctx, fvar_id) {
        Some(d) => Ok(crate::data::vocab::local_context::ty(&d)),
        None => crate::compiler::lcnf::compiler_m_ports::entries::get_type(m, fvar_id.clone()),
    }
}

/// `mkForallFVars xs type` (InferTypeM).
pub fn mk_forall_fvars(
    m: &mut CompilerM<'_>,
    lctx: &LocalContext,
    xs: &[Expr],
    ty: Expr,
) -> Res<Expr> {
    let xs_arr = LArray::from_vec(xs.to_vec());
    let mut b = slean_leanobj::abstract_::abstract_(&ty, &xs_arr);
    for i in (0..xs.len()).rev() {
        let fv = fvar_id_of(&xs[i]);
        let n = get_binder_name(m, lctx, &fv)?;
        let t = get_type(m, lctx, &fv)?;
        let t = slean_leanobj::abstract_::abstract_range(&t, &Nat::from_u64(i as u64), &xs_arr);
        b = Expr::forall_e(n, t, b, BinderInfo::Default);
    }
    Ok(b)
}

pub(crate) fn empty_lctx() -> LocalContext {
    crate::lean_globals::lean::local_context::EMPTY
        .get()
        .clone()
}

/// `withLocalDecl binderName type binderInfo k` (InferTypeM): a fresh free variable in the local
/// context.
pub(crate) fn with_local_decl<T>(
    m: &mut CompilerM<'_>,
    lctx: &LocalContext,
    n: Name,
    ty: Expr,
    bi: BinderInfo,
    k: impl FnOnce(&mut CompilerM<'_>, &LocalContext, Expr) -> Res<T>,
) -> Res<T> {
    let fvar_id = crate::compiler::lcnf::compiler_m::mk_fresh_fvar_id(m);
    let lctx2 = crate::data::vocab::local_context::mk_local_decl(
        lctx.clone(),
        fvar_id.clone(),
        n,
        ty,
        bi,
        lean_types::lean::local_context::LocalDeclKind::Default,
    );
    k(m, &lctx2, Expr::fvar(fvar_id))
}

/// `inferConstType declName us`.
pub fn infer_const_type(
    m: &mut CompilerM<'_>,
    decl_name: &Name,
    us: &lean_types::List<Level>,
) -> Res<Expr> {
    if *decl_name == name(&["lcErased"]) {
        return Ok(erased_expr());
    }
    let found = crate::compiler::lcnf::phase_ext::get_decl_q(m, decl_name.clone())?;
    if let Some(sigma) = found.get() {
        use lean_types::init::core::SigmaApi as _;
        let pu = sigma.fst().get();
        let decl = lean_types::lean::compiler::lcnf::basic::Decl::from_obj(sigma.snd().clone());
        return Ok(
            crate::compiler::lcnf::basic_ports::entries::decl_instantiate_type_level_params(
                pu,
                decl,
                us.clone(),
            ),
        );
    }
    get_other_decl_type(m, decl_name.clone(), us.clone())
}

/// `inferLitValueType value`.
pub fn infer_lit_value_type(v: &LitValue) -> Expr {
    match v.view() {
        LitValueView::Nat { .. } => konst(&["Nat"]),
        LitValueView::Str { .. } => konst(&["String"]),
        LitValueView::Uint8 { .. } => konst(&["UInt8"]),
        LitValueView::Uint16 { .. } => konst(&["UInt16"]),
        LitValueView::Uint32 { .. } => konst(&["UInt32"]),
        LitValueView::Uint64 { .. } => konst(&["UInt64"]),
        LitValueView::Usize { .. } => konst(&["USize"]),
        _ => unreachable!(),
    }
}

/// `inferArgType arg`.
pub fn infer_arg_type(m: &mut CompilerM<'_>, lctx: &LocalContext, arg: &Arg) -> Res<Expr> {
    match arg.view() {
        ArgView::Erased => Ok(erased_expr()),
        ArgView::Type { expr } => infer_type_in(m, lctx, expr),
        // `LCNF.getType`: the local context is not consulted.
        ArgView::Fvar { fvar_id } => {
            crate::compiler::lcnf::compiler_m_ports::entries::get_type(m, fvar_id.clone())
        }
        _ => unreachable!(),
    }
}

/// `InferType.Pure.inferType e`.
pub fn infer_type_in(m: &mut CompilerM<'_>, lctx: &LocalContext, e: &Expr) -> Res<Expr> {
    match e.view() {
        ExprView::Const { decl_name, us } => infer_const_type(m, decl_name, us),
        ExprView::App { .. } => infer_app_type(m, lctx, e),
        ExprView::Fvar { fvar_id } => get_type(m, lctx, fvar_id),
        ExprView::Sort { u } => Ok(Expr::sort(crate::data::vocab::level::mk_level_succ(
            u.clone(),
        ))),
        ExprView::ForallE { .. } => infer_forall_type(m, lctx, e),
        ExprView::Lam { .. } => infer_lambda_type(m, lctx, e),
        _ => Ok(unreachable_expr(
            "Lean.Compiler.LCNF.InferType.Pure.inferType",
            135,
            73,
        )),
    }
}

/// `inferLetValueType e`.
pub fn infer_let_value_type(m: &mut CompilerM<'_>, lctx: &LocalContext, v: &LetValue) -> Res<Expr> {
    match v.view() {
        LetValueView::Erased => Ok(erased_expr()),
        LetValueView::Lit { value } => Ok(infer_lit_value_type(value)),
        LetValueView::Proj {
            type_name,
            idx,
            r#struct,
        } => infer_proj_type(m, lctx, type_name, idx, r#struct),
        LetValueView::Const {
            decl_name,
            us,
            args,
        } => {
            let t = infer_const_type(m, decl_name, us)?;
            infer_app_type_core(m, lctx, t, args)
        }
        LetValueView::Fvar { fvar_id, args } => {
            let t = get_type(m, lctx, fvar_id)?;
            infer_app_type_core(m, lctx, t, args)
        }
        _ => unreachable!("an impure let-value in pure type inference"),
    }
}

/// `inferAppTypeCore fType args`.
pub fn infer_app_type_core(
    _m: &mut CompilerM<'_>,
    _lctx: &LocalContext,
    f_type: Expr,
    args: &LArray<Arg>,
) -> Res<Expr> {
    let mut j = 0usize;
    let mut f_type = f_type;
    let n = args.len();
    for i in 0..n {
        f_type = head_beta(f_type);
        let next = match f_type.view() {
            ExprView::ForallE { body, .. } => Some(body.clone()),
            _ => None,
        };
        match next {
            Some(b) => f_type = b,
            None => {
                f_type = head_beta(crate::compiler::lcnf::basic::instantiate_rev_range_args(
                    Purity::Pure,
                    &f_type,
                    &Nat::from_u64(j as u64),
                    &Nat::from_u64(i as u64),
                    args.clone(),
                ));
                let next = match f_type.view() {
                    ExprView::ForallE { body, .. } => Some(body.clone()),
                    _ => None,
                };
                match next {
                    Some(b) => {
                        j = i;
                        f_type = b;
                    }
                    None => return Ok(any_expr()),
                }
            }
        }
    }
    Ok(head_beta(
        crate::compiler::lcnf::basic::instantiate_rev_range_args(
            Purity::Pure,
            &f_type,
            &Nat::from_u64(j as u64),
            &Nat::from_u64(n as u64),
            args.clone(),
        ),
    ))
}

/// `inferAppType e`.
pub fn infer_app_type(m: &mut CompilerM<'_>, lctx: &LocalContext, e: &Expr) -> Res<Expr> {
    let mut j = 0usize;
    let mut f_type = infer_type_in(m, lctx, &crate::data::vocab::expr::get_app_fn(e))?;
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    let n = args.len();
    let range = |t: &Expr, b: usize, en: usize| {
        slean_leanobj::instantiate::instantiate_rev_range(
            t,
            &Nat::from_u64(b as u64),
            &Nat::from_u64(en as u64),
            &args,
        )
    };
    for i in 0..n {
        f_type = head_beta(f_type);
        let next = match f_type.view() {
            ExprView::ForallE { body, .. } => Some(body.clone()),
            _ => None,
        };
        match next {
            Some(b) => f_type = b,
            None => {
                f_type = head_beta(range(&f_type, j, i));
                let next = match f_type.view() {
                    ExprView::ForallE { body, .. } => Some(body.clone()),
                    _ => None,
                };
                match next {
                    Some(b) => {
                        j = i;
                        f_type = b;
                    }
                    None => return Ok(any_expr()),
                }
            }
        }
    }
    Ok(head_beta(range(&f_type, j, n)))
}

/// `inferProjType structName idx s`.
pub fn infer_proj_type(
    m: &mut CompilerM<'_>,
    lctx: &LocalContext,
    struct_name: &Name,
    idx: &Nat,
    s: &FVarId,
) -> Res<Expr> {
    let struct_type = get_type(m, lctx, s)?;
    infer_proj_type_of(m, lctx, struct_name, idx, s, &struct_type)
}

/// [`infer_proj_type`] given the type of `s` (the arena's passes know it).
pub(crate) fn infer_proj_type_of(
    m: &mut CompilerM<'_>,
    lctx: &LocalContext,
    struct_name: &Name,
    idx: &Nat,
    s: &FVarId,
    s_type: &Expr,
) -> Res<Expr> {
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, ConstructorValApi as _, InductiveValApi as _,
    };
    let failed = |m: &mut CompilerM<'_>| -> Exception {
        let p = Expr::proj(struct_name.clone(), idx.clone(), Expr::fvar(s.clone()));
        let msg = lean_types::lean::message::MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "invalid projection",
            )),
            crate::data::vocab::message_format::indent_expr_port(p),
        );
        match crate::compiler::lcnf::compiler_m::throw_error::<()>(m, msg) {
            Err(e) => e,
            Ok(()) => unreachable!(),
        }
    };
    let struct_type = head_beta(s_type.clone());
    if is_erased(&struct_type) {
        return Ok(erased_expr());
    }
    if is_any(&struct_type) {
        return Ok(any_expr());
    }
    // `matchConstStructure structType.getAppFn failed fun structVal structLvls ctorVal => …`.
    let f = crate::data::vocab::expr::get_app_fn(&struct_type);
    let ExprView::Const { decl_name, us } = f.view() else {
        return Err(failed(m));
    };
    let env = crate::core::rt::core_m::CoreOps::env(m.inner());
    let found = crate::env::environment::find_q(env.clone(), decl_name.clone(), false);
    let Some(ConstantInfoView::InductInfo { val: struct_val }) = found.get().map(|c| c.view())
    else {
        return Err(failed(m));
    };
    let ctors: Vec<Name> = struct_val.ctors().iter().cloned().collect();
    let [ctor] = ctors.as_slice() else {
        return Err(failed(m));
    };
    let found_ctor = crate::env::environment::find_q(env, ctor.clone(), false);
    let Some(ConstantInfoView::CtorInfo { val: ctor_val }) = found_ctor.get().map(|c| c.view())
    else {
        return Err(failed(m));
    };
    let struct_type_args: Vec<Expr> = crate::data::vocab::expr::get_app_args(struct_type.clone())
        .iter()
        .cloned()
        .collect();
    let num_params = struct_val.num_params().to_u64().unwrap_or(u64::MAX) as usize;
    let num_indices = struct_val.num_indices().to_u64().unwrap_or(u64::MAX) as usize;
    if num_params + num_indices != struct_type_args.len() {
        return Err(failed(m));
    }
    let ctor_const = Expr::r#const(ctor_val.to_constant_val().name().clone(), us.clone());
    let head = struct_type_args[..num_params]
        .iter()
        .fold(ctor_const, |f, a| Expr::app(f, a.clone()));
    let mut ctor_type = infer_app_type(m, lctx, &head)?;
    let idx_n = idx.to_u64().unwrap_or(u64::MAX);
    for _ in 0..idx_n {
        let next = match ctor_type.view() {
            ExprView::ForallE { body, .. } => Some(body.clone()),
            _ => None,
        };
        match next {
            Some(body) => {
                ctor_type = if crate::data::vocab::expr::has_loose_bvars(&body) {
                    slean_leanobj::instantiate::instantiate1(&body, &any_expr())
                } else {
                    body
                };
            }
            None => {
                if is_erased(&ctor_type) {
                    return Ok(erased_expr());
                }
                return Err(failed(m));
            }
        }
    }
    match ctor_type.view() {
        ExprView::ForallE { binder_type, .. } => Ok(binder_type.clone()),
        _ => {
            if is_erased(&ctor_type) {
                return Ok(erased_expr());
            }
            Err(failed(m))
        }
    }
}

/// `getLevel? type`.
fn get_level_q(m: &mut CompilerM<'_>, lctx: &LocalContext, ty: &Expr) -> Res<Option<Level>> {
    let t = infer_type_in(m, lctx, ty)?;
    Ok(match t.view() {
        ExprView::Sort { u } => Some(u.clone()),
        _ => None,
    })
}

/// `inferForallType e`.
fn infer_forall_type(m: &mut CompilerM<'_>, lctx: &LocalContext, e: &Expr) -> Res<Expr> {
    infer_forall_go(m, lctx, e.clone(), Vec::new())
}

fn infer_forall_go(
    m: &mut CompilerM<'_>,
    lctx: &LocalContext,
    e: Expr,
    fvars: Vec<Expr>,
) -> Res<Expr> {
    if let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    {
        let d = slean_leanobj::instantiate::instantiate_rev(
            binder_type,
            &LArray::from_vec(fvars.clone()),
        );
        let body = body.clone();
        return with_local_decl(
            m,
            lctx,
            binder_name.clone(),
            d,
            binder_info,
            move |m, lctx, fvar| {
                let mut fvars = fvars;
                fvars.push(fvar);
                infer_forall_go(m, lctx, body, fvars)
            },
        );
    }
    let e = slean_leanobj::instantiate::instantiate_rev(&e, &LArray::from_vec(fvars.clone()));
    let Some(mut u) = get_level_q(m, lctx, &e)? else {
        return Ok(erased_expr());
    };
    for x in fvars.iter().rev() {
        let x_type = infer_type_in(m, lctx, x)?;
        let Some(v) = get_level_q(m, lctx, &x_type)? else {
            return Ok(erased_expr());
        };
        u = crate::data::vocab::level::mk_level_imax_prime(v, u);
    }
    Ok(Expr::sort(crate::data::vocab::level::normalize(&u)))
}

/// `inferLambdaType e`.
fn infer_lambda_type(m: &mut CompilerM<'_>, lctx: &LocalContext, e: &Expr) -> Res<Expr> {
    infer_lambda_go(m, lctx, e.clone(), Vec::new(), Vec::new())
}

fn infer_lambda_go(
    m: &mut CompilerM<'_>,
    lctx: &LocalContext,
    e: Expr,
    fvars: Vec<Expr>,
    all: Vec<Expr>,
) -> Res<Expr> {
    match e.view() {
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let d = slean_leanobj::instantiate::instantiate_rev(
                binder_type,
                &LArray::from_vec(all.clone()),
            );
            let body = body.clone();
            with_local_decl(
                m,
                lctx,
                binder_name.clone(),
                d,
                binder_info,
                move |m, lctx, fvar| {
                    let (mut fvars, mut all) = (fvars, all);
                    fvars.push(fvar.clone());
                    all.push(fvar);
                    infer_lambda_go(m, lctx, body, fvars, all)
                },
            )
        }
        ExprView::LetE {
            decl_name,
            r#type,
            body,
            ..
        } => {
            let t =
                slean_leanobj::instantiate::instantiate_rev(r#type, &LArray::from_vec(all.clone()));
            let body = body.clone();
            with_local_decl(
                m,
                lctx,
                decl_name.clone(),
                t,
                BinderInfo::Default,
                move |m, lctx, fvar| {
                    let mut all = all;
                    all.push(fvar);
                    infer_lambda_go(m, lctx, body, fvars, all)
                },
            )
        }
        _ => {
            let e2 = slean_leanobj::instantiate::instantiate_rev(&e, &LArray::from_vec(all));
            let ty = infer_type_in(m, lctx, &e2)?;
            mk_forall_fvars(m, lctx, &fvars, ty)
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The `CompilerM` interface

/// `inferType e`.
pub fn infer_type(m: &mut CompilerM<'_>, e: &Expr) -> Res<Expr> {
    infer_type_in(m, &empty_lctx(), e)
}

/// `inferAppType fnType args` (pure).
pub fn infer_app_type_pu(m: &mut CompilerM<'_>, fn_type: Expr, args: &LArray<Arg>) -> Res<Expr> {
    infer_app_type_core(m, &empty_lctx(), fn_type, args)
}

/// `Arg.inferType arg` (pure).
pub fn arg_infer_type(m: &mut CompilerM<'_>, arg: &Arg) -> Res<Expr> {
    infer_arg_type(m, &empty_lctx(), arg)
}

/// `LetValue.inferType e` (pure).
pub fn let_value_infer_type(m: &mut CompilerM<'_>, v: &LetValue) -> Res<Expr> {
    infer_let_value_type(m, &empty_lctx(), v)
}

/// `Code.inferType code` (pure).
pub fn code_infer_type(m: &mut CompilerM<'_>, code: &Code) -> Res<Expr> {
    use lean_types::lean::compiler::lcnf::basic::CasesApi as _;
    let mut code = code.clone();
    loop {
        let next = match code.view() {
            CodeView::Let { k, .. } | CodeView::Fun { k, .. } | CodeView::Jp { k, .. } => k.clone(),
            CodeView::Return { fvar_id } => {
                return crate::compiler::lcnf::compiler_m_ports::entries::get_type(
                    m,
                    fvar_id.clone(),
                );
            }
            CodeView::Jmp { fvar_id, args } => {
                let t =
                    crate::compiler::lcnf::compiler_m_ports::entries::get_type(m, fvar_id.clone())?;
                return infer_app_type_core(m, &empty_lctx(), t, args);
            }
            CodeView::Unreach { r#type } => return Ok(r#type.clone()),
            CodeView::Cases { cases } => return Ok(cases.result_type().clone()),
            _ => unreachable!("impure code in pure type inference"),
        };
        code = next;
    }
}

/// `Code.inferParamType params code`.
pub fn code_infer_param_type(
    m: &mut CompilerM<'_>,
    params: &LArray<Param>,
    code: &Code,
) -> Res<Expr> {
    let ty = code_infer_type(m, code)?;
    let xs: Vec<Expr> = params
        .iter()
        .map(|p| Expr::fvar(p.fvar_id().clone()))
        .collect();
    mk_forall_fvars(m, &empty_lctx(), &xs, ty)
}

/// `Alt.inferType alt`.
pub fn alt_infer_type(m: &mut CompilerM<'_>, alt: &Alt) -> Res<Expr> {
    code_infer_type(m, crate::compiler::lcnf::basic::alt_code(alt))
}

/// `mkAuxLetDecl e prefixName`.
pub fn mk_aux_let_decl(
    m: &mut CompilerM<'_>,
    pu: Purity,
    e: LetValue,
    prefix_name: Name,
) -> Res<LetDecl> {
    let n = crate::compiler::lcnf::compiler_m_ports::entries::mk_fresh_binder_name(m, prefix_name)?;
    let ty = let_value_infer_type(m, &e)?;
    crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(m, pu, n, ty, e)
}

/// `mkForallParams params type` (pure).
pub fn mk_forall_params(m: &mut CompilerM<'_>, params: &LArray<Param>, ty: Expr) -> Res<Expr> {
    let xs: Vec<Expr> = params
        .iter()
        .map(|p| Expr::fvar(p.fvar_id().clone()))
        .collect();
    mk_forall_fvars(m, &empty_lctx(), &xs, ty)
}

/// `mkAuxFunDeclAux params code prefixName` (private).
pub fn mk_aux_fun_decl_aux(
    m: &mut CompilerM<'_>,
    pu: Purity,
    params: LArray<Param>,
    code: Code,
    prefix_name: Name,
) -> Res<FunDecl> {
    let code_ty = code_infer_type(m, &code)?;
    let ty = mk_forall_params(m, &params, code_ty)?;
    let n = crate::compiler::lcnf::compiler_m_ports::entries::mk_fresh_binder_name(m, prefix_name)?;
    crate::compiler::lcnf::compiler_m_ports::entries::mk_fun_decl(m, pu, n, ty, params, code)
}

/// `mkCasesResultType alts`.
pub fn mk_cases_result_type(m: &mut CompilerM<'_>, alts: &LArray<Alt>) -> Res<Expr> {
    let Some(first) = alts.iter().next() else {
        let msg = crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "`Code.bind` failed, empty `cases` found",
        ));
        return crate::compiler::lcnf::compiler_m::throw_error(m, msg);
    };
    let mut result_type = alt_infer_type(m, first)?;
    for alt in alts.iter().skip(1) {
        let t = alt_infer_type(m, alt)?;
        result_type = join_types(&result_type, &t);
    }
    Ok(result_type)
}

/// `isErasedCompatible type predVars`.
pub fn is_erased_compatible(m: &mut CompilerM<'_>, ty: &Expr, pred_vars: Vec<bool>) -> Res<bool> {
    let ty = head_beta(ty.clone());
    match ty.view() {
        ExprView::Const { .. } => Ok(is_erased(&ty)),
        ExprView::Sort { .. } => Ok(false),
        ExprView::Mdata { expr, .. } => is_erased_compatible(m, expr, pred_vars),
        ExprView::ForallE {
            binder_type: t,
            body: b,
            ..
        }
        | ExprView::Lam {
            binder_type: t,
            body: b,
            ..
        } => {
            let mut pv = pred_vars;
            pv.push(is_predicate_type(t));
            is_erased_compatible(m, b, pv)
        }
        ExprView::App { r#fn, .. } => is_erased_compatible(m, r#fn, pred_vars),
        ExprView::Bvar { de_bruijn_index } => {
            // `predVars[predVars.size - idx - 1]!`.
            let idx = de_bruijn_index.to_u64().unwrap_or(u64::MAX) as usize;
            Ok(pred_vars
                .len()
                .checked_sub(idx + 1)
                .and_then(|i| pred_vars.get(i))
                .copied()
                .unwrap_or(false))
        }
        ExprView::Fvar { fvar_id } => {
            let t = crate::compiler::lcnf::compiler_m_ports::entries::get_type(m, fvar_id.clone())?;
            Ok(is_predicate_type(&t))
        }
        _ => {
            // `unreachable!` at `CompilerM Bool`: the panic message, then `default`.
            panic_msg(
                "_private.Lean.Compiler.LCNF.InferType.0.Lean.Compiler.LCNF.isErasedCompatible.go",
                345,
                50,
                "unreachable code has been reached",
            );
            Ok(false)
        }
    }
}

/// `eqvTypes a b`: LCNF type equivalence up to head beta, metadata and level equivalence.
pub fn eqv_types(a: &Expr, b: &Expr) -> bool {
    use lean_types::lean::expr::ExprView as V;
    let beq = |x: &Expr, y: &Expr| slean_leanobj::expr_eq::expr_eqv(x, y);
    if beq(a, b) {
        return true;
    }
    if is_erased(a) && is_erased(b) {
        return true;
    }
    let a2 = head_beta(a.clone());
    let b2 = head_beta(b.clone());
    if !beq(a, &a2) || !beq(b, &b2) {
        return eqv_types(&a2, &b2);
    }
    match (a.view(), b.view()) {
        (V::Mdata { expr: a, .. }, _) => eqv_types(a, b),
        (_, V::Mdata { expr: b, .. }) => eqv_types(a, b),
        (V::App { r#fn: f, arg: x }, V::App { r#fn: g, arg: y }) => {
            eqv_types(f, g) && eqv_types(x, y)
        }
        (
            V::ForallE {
                binder_type: d1,
                body: b1,
                ..
            },
            V::ForallE {
                binder_type: d2,
                body: b2,
                ..
            },
        ) => eqv_types(d1, d2) && eqv_types(b1, b2),
        (
            V::Lam {
                binder_type: d1,
                body: b1,
                ..
            },
            V::Lam {
                binder_type: d2,
                body: b2,
                ..
            },
        ) => eqv_types(d1, d2) && eqv_types(b1, b2),
        (V::Sort { u }, V::Sort { u: v }) => crate::data::vocab::level::is_equiv(u, v),
        (
            V::Const { decl_name: n, us },
            V::Const {
                decl_name: n2,
                us: vs,
            },
        ) => {
            *n == *n2 && {
                let us: Vec<Level> = us.iter().cloned().collect();
                let vs: Vec<Level> = vs.iter().cloned().collect();
                us.len() == vs.len()
                    && us
                        .iter()
                        .zip(vs.iter())
                        .all(|(u, v)| crate::data::vocab::level::is_equiv(u, v))
            }
        }
        _ => false,
    }
}

/// Port entries of `Lean.Compiler.LCNF.InferType`.
pub mod entries {
    use super::*;

    fn pure(pu: Purity) -> bool {
        pu == Purity::Pure
    }

    /// `inferType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.inferType", boxed)]
    pub fn infer_type(m: &mut CompilerM<'_>, e: Expr) -> Res<Expr> {
        super::infer_type(m, &e)
    }
    /// `inferAppType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.inferAppType", boxed, repr(x0 = u8))]
    pub fn infer_app_type(
        m: &mut CompilerM<'_>,
        pu: Purity,
        fn_type: Expr,
        args: LArray<Arg>,
    ) -> Res<Expr> {
        if !pure(pu) {
            return Ok(impure_unimplemented("Lean.Compiler.LCNF.inferAppType", 258));
        }
        super::infer_app_type_pu(m, fn_type, &args)
    }
    /// `Arg.inferType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Arg.inferType", boxed, repr(x0 = u8))]
    pub fn arg_infer_type(m: &mut CompilerM<'_>, pu: Purity, arg: Arg) -> Res<Expr> {
        if !pure(pu) {
            return Ok(impure_unimplemented(
                "Lean.Compiler.LCNF.Arg.inferType",
                263,
            ));
        }
        super::arg_infer_type(m, &arg)
    }
    /// `LetValue.inferType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LetValue.inferType", boxed, repr(x0 = u8))]
    pub fn let_value_infer_type(m: &mut CompilerM<'_>, pu: Purity, e: LetValue) -> Res<Expr> {
        if !pure(pu) {
            return Ok(impure_unimplemented(
                "Lean.Compiler.LCNF.LetValue.inferType",
                268,
            ));
        }
        super::let_value_infer_type(m, &e)
    }
    /// `Code.inferType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.inferType", boxed, repr(x0 = u8))]
    pub fn code_infer_type(m: &mut CompilerM<'_>, pu: Purity, code: Code) -> Res<Expr> {
        if !pure(pu) {
            return Ok(impure_unimplemented(
                "Lean.Compiler.LCNF.Code.inferType",
                279,
            ));
        }
        super::code_infer_type(m, &code)
    }
    /// `Code.inferParamType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.inferParamType", boxed, repr(x0 = u8))]
    pub fn code_infer_param_type(
        m: &mut CompilerM<'_>,
        pu: Purity,
        params: LArray<Param>,
        code: Code,
    ) -> Res<Expr> {
        let ty = code_infer_type(m, pu, code)?;
        let xs: Vec<Expr> = params
            .iter()
            .map(|p| Expr::fvar(p.fvar_id().clone()))
            .collect();
        super::mk_forall_fvars(m, &empty_lctx(), &xs, ty)
    }
    /// `Alt.inferType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Alt.inferType", boxed, repr(x0 = u8))]
    pub fn alt_infer_type(m: &mut CompilerM<'_>, pu: Purity, alt: Alt) -> Res<Expr> {
        code_infer_type(m, pu, crate::compiler::lcnf::basic::alt_code(&alt).clone())
    }
    /// `mkAuxLetDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkAuxLetDecl", boxed, repr(x0 = u8))]
    pub fn mk_aux_let_decl(
        m: &mut CompilerM<'_>,
        pu: Purity,
        e: LetValue,
        prefix_name: Name,
    ) -> Res<LetDecl> {
        let n =
            crate::compiler::lcnf::compiler_m_ports::entries::mk_fresh_binder_name(m, prefix_name)?;
        let ty = let_value_infer_type(m, pu, e.clone())?;
        crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(m, pu, n, ty, e)
    }
    /// `mkForallParams`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkForallParams", boxed, repr(x0 = u8))]
    pub fn mk_forall_params(
        m: &mut CompilerM<'_>,
        pu: Purity,
        params: LArray<Param>,
        ty: &Expr,
    ) -> Res<Expr> {
        if !pure(pu) {
            return Ok(impure_unimplemented(
                "Lean.Compiler.LCNF.mkForallParams",
                295,
            ));
        }
        super::mk_forall_params(m, &params, ty.clone())
    }
    /// `mkAuxFunDeclAux` (private).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.InferType.0.Lean.Compiler.LCNF.mkAuxFunDeclAux", boxed, repr(x0 = u8))]
    pub fn mk_aux_fun_decl_aux(
        m: &mut CompilerM<'_>,
        pu: Purity,
        params: LArray<Param>,
        code: Code,
        prefix_name: Name,
    ) -> Res<FunDecl> {
        let code_ty = code_infer_type(m, pu, code.clone())?;
        let ty = mk_forall_params(m, pu, params.clone(), &code_ty)?;
        let n =
            crate::compiler::lcnf::compiler_m_ports::entries::mk_fresh_binder_name(m, prefix_name)?;
        crate::compiler::lcnf::compiler_m_ports::entries::mk_fun_decl(m, pu, n, ty, params, code)
    }
    /// `mkAuxFunDecl` (pure).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkAuxFunDecl", boxed)]
    pub fn mk_aux_fun_decl(
        m: &mut CompilerM<'_>,
        params: LArray<Param>,
        code: Code,
        prefix_name: Name,
    ) -> Res<FunDecl> {
        mk_aux_fun_decl_aux(m, Purity::Pure, params, code, prefix_name)
    }
    /// `mkAuxJpDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkAuxJpDecl", boxed, repr(x0 = u8))]
    pub fn mk_aux_jp_decl(
        m: &mut CompilerM<'_>,
        pu: Purity,
        params: LArray<Param>,
        code: Code,
        prefix_name: Name,
    ) -> Res<FunDecl> {
        mk_aux_fun_decl_aux(m, pu, params, code, prefix_name)
    }
    /// `mkAuxJpDecl'`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkAuxJpDecl'", boxed, repr(x0 = u8))]
    pub fn mk_aux_jp_decl_prime(
        m: &mut CompilerM<'_>,
        pu: Purity,
        param: Param,
        code: Code,
        prefix_name: Name,
    ) -> Res<FunDecl> {
        mk_aux_fun_decl_aux(m, pu, LArray::from_vec(vec![param]), code, prefix_name)
    }
    /// `mkCasesResultType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkCasesResultType", boxed, repr(x0 = u8))]
    pub fn mk_cases_result_type(m: &mut CompilerM<'_>, pu: Purity, alts: LArray<Alt>) -> Res<Expr> {
        if alts.is_empty() {
            let msg = crate::data::vocab::message_format::string_to_message_data_port(
                LString::new("`Code.bind` failed, empty `cases` found"),
            );
            return crate::compiler::lcnf::compiler_m::throw_error(m, msg);
        }
        let mut result_type = alt_infer_type(m, pu, alts.iter().next().unwrap().clone())?;
        for alt in alts.iter().skip(1) {
            let t = alt_infer_type(m, pu, alt.clone())?;
            result_type = join_types(&result_type, &t);
        }
        Ok(result_type)
    }
    /// `isErasedCompatible`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isErasedCompatible", boxed)]
    pub fn is_erased_compatible(
        m: &mut CompilerM<'_>,
        ty: Expr,
        pred_vars: LArray<lean_types::Boxed<bool>>,
    ) -> Res<bool> {
        use lean_types::BoxedApi as _;
        super::is_erased_compatible(m, &ty, pred_vars.iter().map(|b| b.get()).collect())
    }
    /// `isErasedCompatible.go type predVars` (the same walk).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.InferType.0.Lean.Compiler.LCNF.isErasedCompatible.go",
        boxed
    )]
    pub fn is_erased_compatible_go(
        m: &mut CompilerM<'_>,
        ty: Expr,
        pred_vars: LArray<lean_types::Boxed<bool>>,
    ) -> Res<bool> {
        is_erased_compatible(m, ty, pred_vars)
    }
    /// `eqvTypes`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.eqvTypes", boxed)]
    pub fn eqv_types(a: Expr, b: Expr) -> bool {
        super::eqv_types(&a, &b)
    }
    /// `InferType.Pure.inferConstType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.inferConstType", boxed)]
    pub fn infer_const_type(
        m: &mut CompilerM<'_>,
        decl_name: Name,
        us: lean_types::List<Level>,
    ) -> Res<Expr> {
        super::infer_const_type(m, &decl_name, &us)
    }
    /// `InferType.Pure.inferLitValueType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.inferLitValueType", boxed)]
    pub fn infer_lit_value_type(v: &LitValue) -> Expr {
        super::infer_lit_value_type(v)
    }
}

/// `InferType.Pure`'s `InferTypeM` functions at Lean's ABI: the handle's reader is the local
/// context this module's functions take.
pub mod infer_m_entries {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value as _};
    use lean_types::monad::LcnfInferTypeM;

    fn lctx(r: &LcnfInferTypeM<'_>) -> LocalContext {
        r.ctx().clone()
    }

    /// `getBinderName fvarId`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.getBinderName", boxed)]
    pub fn get_binder_name(r: &mut LcnfInferTypeM<'_>, fvar_id: FVarId) -> Res<Name> {
        let l = lctx(r);
        super::get_binder_name(r.inner_mut(), &l, &fvar_id)
    }

    /// `getType fvarId`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.getType", boxed)]
    pub fn get_type(r: &mut LcnfInferTypeM<'_>, fvar_id: FVarId) -> Res<Expr> {
        let l = lctx(r);
        super::get_type(r.inner_mut(), &l, &fvar_id)
    }

    /// `mkForallFVars xs type`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.mkForallFVars", boxed)]
    pub fn mk_forall_fvars(r: &mut LcnfInferTypeM<'_>, xs: &LArray<Expr>, ty: &Expr) -> Res<Expr> {
        let l = lctx(r);
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        super::mk_forall_fvars(r.inner_mut(), &l, &xs, ty.clone())
    }

    /// `mkForallParams params type`: `mkForallFVars … |>.run {}` (an empty local context).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.mkForallParams", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn pure_mk_forall_params(
        r: &mut LcnfInferTypeM<'_>,
        params: LArray<Param>,
        ty: &Expr,
    ) -> Res<Expr> {
        super::mk_forall_params(r.inner_mut(), &params, ty.clone())
    }

    /// `withLocalDecl binderName type binderInfo k`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.withLocalDecl", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed, repr(x3 = u8))]
    pub fn with_local_decl(
        r: &mut LcnfInferTypeM<'_>,
        n: Name,
        ty: Expr,
        bi: BinderInfo,
        k: Obj,
    ) -> Res<Obj> {
        let fvar_id = crate::compiler::lcnf::compiler_m::mk_fresh_fvar_id(r.inner_mut());
        let l2 = crate::data::vocab::local_context::mk_local_decl(
            lctx(r),
            fvar_id.clone(),
            n,
            ty,
            bi,
            lean_types::lean::local_context::LocalDeclKind::Default,
        );
        r.with_ctx(&l2, |r| {
            Closure::cast_ref(&k)
                .call(r, vec![Expr::fvar(fvar_id).into_obj()])
                .map_err(Exception::from_obj)
        })
    }

    /// `getLevel? type`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.getLevel?", boxed)]
    pub fn get_level_q(r: &mut LcnfInferTypeM<'_>, ty: Expr) -> Res<lean_types::Option<Level>> {
        let l = lctx(r);
        Ok(lean_types::Option::from_option(super::get_level_q(
            r.inner_mut(),
            &l,
            &ty,
        )?))
    }

    /// `inferAppType e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.inferAppType", boxed)]
    pub fn pure_infer_app_type(r: &mut LcnfInferTypeM<'_>, e: Expr) -> Res<Expr> {
        let l = lctx(r);
        super::infer_app_type(r.inner_mut(), &l, &e)
    }

    /// `inferAppTypeCore fType args`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.inferAppTypeCore", boxed)]
    pub fn infer_app_type_core(
        r: &mut LcnfInferTypeM<'_>,
        f_type: Expr,
        args: LArray<Arg>,
    ) -> Res<Expr> {
        let l = lctx(r);
        super::infer_app_type_core(r.inner_mut(), &l, f_type, &args)
    }

    /// `inferArgType arg`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.inferArgType", boxed)]
    pub fn infer_arg_type(r: &mut LcnfInferTypeM<'_>, arg: Arg) -> Res<Expr> {
        let l = lctx(r);
        super::infer_arg_type(r.inner_mut(), &l, &arg)
    }

    /// `inferForallType e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.inferForallType", boxed)]
    pub fn infer_forall_type(r: &mut LcnfInferTypeM<'_>, e: Expr) -> Res<Expr> {
        let l = lctx(r);
        super::infer_forall_type(r.inner_mut(), &l, &e)
    }

    /// `inferForallType.go e fvars`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.InferType.0.Lean.Compiler.LCNF.InferType.Pure.inferForallType.go", owned_slots = [0], boxed)]
    pub fn infer_forall_type_go(
        r: &mut LcnfInferTypeM<'_>,
        e: Expr,
        fvars: LArray<Expr>,
    ) -> Res<Expr> {
        let l = lctx(r);
        super::infer_forall_go(r.inner_mut(), &l, e, fvars.iter().cloned().collect())
    }

    /// `inferLambdaType e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.inferLambdaType", boxed)]
    pub fn infer_lambda_type(r: &mut LcnfInferTypeM<'_>, e: Expr) -> Res<Expr> {
        let l = lctx(r);
        super::infer_lambda_type(r.inner_mut(), &l, &e)
    }

    /// `inferLambdaType.go e fvars all`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.InferType.0.Lean.Compiler.LCNF.InferType.Pure.inferLambdaType.go", owned_slots = [0], boxed)]
    pub fn infer_lambda_type_go(
        r: &mut LcnfInferTypeM<'_>,
        e: Expr,
        fvars: LArray<Expr>,
        all: LArray<Expr>,
    ) -> Res<Expr> {
        let l = lctx(r);
        super::infer_lambda_go(
            r.inner_mut(),
            &l,
            e,
            fvars.iter().cloned().collect(),
            all.iter().cloned().collect(),
        )
    }

    /// `inferLetValueType e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.inferLetValueType", boxed)]
    pub fn infer_let_value_type(r: &mut LcnfInferTypeM<'_>, v: LetValue) -> Res<Expr> {
        let l = lctx(r);
        super::infer_let_value_type(r.inner_mut(), &l, &v)
    }

    /// `inferProjType structName idx s`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.inferProjType", boxed)]
    pub fn infer_proj_type(
        r: &mut LcnfInferTypeM<'_>,
        struct_name: Name,
        idx: Nat,
        s: FVarId,
    ) -> Res<Expr> {
        let l = lctx(r);
        super::infer_proj_type(r.inner_mut(), &l, &struct_name, &idx, &s)
    }

    /// `inferType e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.InferType.Pure.inferType", boxed)]
    pub fn pure_infer_type(r: &mut LcnfInferTypeM<'_>, e: Expr) -> Res<Expr> {
        let l = lctx(r);
        super::infer_type_in(r.inner_mut(), &l, &e)
    }
}
