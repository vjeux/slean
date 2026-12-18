//! Port entries of `Lean.Compiler.LCNF.CompilerM` (`src/Lean/Compiler/LCNF/CompilerM.lean`,
//! Copyright Lean FRO, Apache 2.0) on lean-obj's safe API: the compiler monad's local-context
//! queries, erasure, fresh declarations, in-place updates and the free-variable normalizer
//! (over `compiler_m.rs`' helpers).

use crate::compiler::lcnf::compiler_m::{
    FVarSubst, NormFVarResult, find_param, mk_fresh_fvar_id, next_idx, throw_error,
};
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, Code, CodeDecl, CodeDeclView, Decl, DeclApi as _, DeclValueView, FunDecl,
    FunDeclApi as _, LetDecl, LetDeclApi as _, LetValue, LetValueView, Param, ParamApi as _,
    Purity, SignatureApi as _,
};
use lean_types::lean::compiler::lcnf::compiler_m::{ContextApi as _, Phase};
use lean_types::lean::compiler::lcnf::config_options::ConfigOptions;
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_rt::containers::hash_map::HashMapExt;

type Res<T> = Result<T, Exception>;

fn name1(s: &str) -> Name {
    Name::str(Name::anonymous(), LString::new(s))
}

/// `Phase.toPurity`.
pub fn phase_to_purity(p: Phase) -> Purity {
    if p as u8 == 2 {
        Purity::Impure
    } else {
        Purity::Pure
    }
}

/// `getPhase`.
pub fn get_phase(m: &CompilerM<'_>) -> Phase {
    m.ctx().phase()
}

/// `getPurity`.
pub fn get_purity(m: &CompilerM<'_>) -> Purity {
    phase_to_purity(get_phase(m))
}

fn unknown<T>(m: &mut CompilerM<'_>, what: &str, f: &FVarId) -> Res<T> {
    let msg = crate::m!(what, f.name().clone());
    throw_error(m, msg)
}

/// `getType fvarId`.
pub fn get_type(m: &mut CompilerM<'_>, f: &FVarId) -> Res<Expr> {
    let pu = get_purity(m);
    let found = if let Some(d) = find_let_decl(m, pu, f) {
        Some(d.r#type().clone())
    } else if let Some(p) = find_param(m, pu, f) {
        Some(p.r#type().clone())
    } else {
        find_fun_decl(m, pu, f).map(|d| d.r#type().clone())
    };
    match found {
        Some(t) => Ok(t),
        None => unknown(m, "unknown free variable ", f),
    }
}

/// `getBinderName fvarId`.
pub fn get_binder_name(m: &mut CompilerM<'_>, f: &FVarId) -> Res<Name> {
    let pu = get_purity(m);
    let found = if let Some(d) = find_let_decl(m, pu, f) {
        Some(d.binder_name().clone())
    } else if let Some(p) = find_param(m, pu, f) {
        Some(p.binder_name().clone())
    } else {
        find_fun_decl(m, pu, f).map(|d| d.binder_name().clone())
    };
    match found {
        Some(n) => Ok(n),
        None => unknown(m, "unknown free variable ", f),
    }
}

/// `findLetDecl? fvarId`.
#[inline]
pub fn find_let_decl(m: &CompilerM<'_>, pu: Purity, f: &FVarId) -> Option<LetDecl> {
    crate::compiler::lcnf::lctx_store::find_let_decl(m, pu, f)
}

/// `findFunDecl? fvarId`.
#[inline]
pub fn find_fun_decl(m: &CompilerM<'_>, pu: Purity, f: &FVarId) -> Option<FunDecl> {
    crate::compiler::lcnf::lctx_store::find_fun_decl(m, pu, f)
}

/// `findLetValue? fvarId`.
pub fn find_let_value(m: &CompilerM<'_>, pu: Purity, f: &FVarId) -> Option<LetValue> {
    find_let_decl(m, pu, f).map(|d| d.value().clone())
}

/// `isConstructorApp fvarId`.
pub fn is_constructor_app(m: &CompilerM<'_>, pu: Purity, f: &FVarId) -> bool {
    let Some(v) = find_let_value(m, pu, f) else {
        return false;
    };
    let LetValueView::Const { decl_name, .. } = v.view() else {
        return false;
    };
    let env = m.inner().env().clone();
    matches!(
        crate::env::environment::find_q(env, decl_name.clone(), false)
            .get()
            .map(|c| c.view()),
        Some(ConstantInfoView::CtorInfo { .. })
    )
}

/// `getParam fvarId`.
pub fn get_param(m: &mut CompilerM<'_>, pu: Purity, f: &FVarId) -> Res<Param> {
    match find_param(m, pu, f) {
        Some(p) => Ok(p),
        None => unknown(m, "unknown parameter ", f),
    }
}

/// `getLetDecl fvarId`.
pub fn get_let_decl(m: &mut CompilerM<'_>, pu: Purity, f: &FVarId) -> Res<LetDecl> {
    match find_let_decl(m, pu, f) {
        Some(d) => Ok(d),
        None => unknown(m, "unknown let-declaration ", f),
    }
}

/// `getFunDecl fvarId`.
pub fn get_fun_decl(m: &mut CompilerM<'_>, pu: Purity, f: &FVarId) -> Res<FunDecl> {
    match find_fun_decl(m, pu, f) {
        Some(d) => Ok(d),
        None => unknown(m, "unknown local function ", f),
    }
}

/// `eraseCodeDecl decl`.
pub fn erase_code_decl(m: &mut CompilerM<'_>, pu: Purity, d: &CodeDecl) {
    match d.view() {
        CodeDeclView::Let { decl } => {
            let decl = decl.clone();
            crate::compiler::lcnf::lctx_store::erase_let_decl(m, pu, &decl)
        }
        CodeDeclView::Jp { decl } | CodeDeclView::Fun { decl, .. } => {
            let decl = decl.clone();
            crate::compiler::lcnf::lctx_store::erase_fun_decl(m, pu, &decl, true)
        }
        _ => {}
    }
}

/// `eraseDecl decl`.
pub fn erase_decl(m: &mut CompilerM<'_>, pu: Purity, d: &Decl) {
    let ps = d.to_signature().params().clone();
    crate::compiler::lcnf::lctx_store::erase_params(m, pu, &ps);
    if let DeclValueView::Code { code } = d.value().view() {
        let code = code.clone();
        crate::compiler::lcnf::lctx_store::erase_code(m, pu, &code);
    }
}

/// `mkFreshBinderName binderName`.
pub fn mk_fresh_binder_name(m: &mut CompilerM<'_>, binder_name: Name) -> Name {
    let i = next_idx(m);
    Name::num(binder_name, i)
}

/// `ensureNotAnonymous binderName baseName`.
pub fn ensure_not_anonymous(m: &mut CompilerM<'_>, binder_name: Name, base: Name) -> Name {
    if binder_name == Name::anonymous() {
        mk_fresh_binder_name(m, base)
    } else {
        binder_name
    }
}

/// `mkParam binderName type borrow`.
pub fn mk_param(
    m: &mut CompilerM<'_>,
    pu: Purity,
    binder_name: Name,
    ty: Expr,
    borrow: bool,
) -> Param {
    let f = mk_fresh_fvar_id(m);
    let n = ensure_not_anonymous(m, binder_name, name1("_y"));
    let p = Param::mk(f, n, ty, borrow);
    let p2 = p.clone();
    crate::compiler::lcnf::lctx_store::add_param(m, pu, p2);
    p
}

/// `mkLetDecl binderName type value`.
pub fn mk_let_decl(
    m: &mut CompilerM<'_>,
    pu: Purity,
    binder_name: Name,
    ty: Expr,
    value: LetValue,
) -> LetDecl {
    let f = mk_fresh_fvar_id(m);
    let n = ensure_not_anonymous(m, binder_name, name1("_x"));
    let d = LetDecl::mk(f, n, ty, value);
    let d2 = d.clone();
    crate::compiler::lcnf::lctx_store::add_let_decl(m, pu, d2);
    d
}

/// `mkFunDecl binderName type params value`.
pub fn mk_fun_decl(
    m: &mut CompilerM<'_>,
    pu: Purity,
    binder_name: Name,
    ty: Expr,
    params: LArray<Param>,
    value: Code,
) -> FunDecl {
    let f = mk_fresh_fvar_id(m);
    let n = ensure_not_anonymous(m, binder_name, name1("_f"));
    let d = FunDecl::mk(f, n, params, ty, value);
    let d2 = d.clone();
    crate::compiler::lcnf::lctx_store::add_fun_decl(m, pu, d2);
    d
}

/// `mkLetDeclErased`.
pub fn mk_let_decl_erased(m: &mut CompilerM<'_>, pu: Purity) -> LetDecl {
    let n = mk_fresh_binder_name(m, name1("_x"));
    mk_let_decl(
        m,
        pu,
        n,
        crate::compiler::lcnf::types::erased_expr(),
        LetValue::erased(),
    )
}

/// `mkReturnErased`.
pub fn mk_return_erased(m: &mut CompilerM<'_>, pu: Purity) -> Code {
    let d = mk_let_decl_erased(m, pu);
    let f = d.fvar_id().clone();
    Code::r#let(d, Code::r#return(f))
}

/// `Param.update p type` (`updateParamImp`).
pub fn update_param(m: &mut CompilerM<'_>, pu: Purity, p: Param, ty: Expr) -> Param {
    if ty.ptr_eq(p.r#type()) {
        return p;
    }
    let p = p.with_type(ty);
    let p2 = p.clone();
    crate::compiler::lcnf::lctx_store::add_param(m, pu, p2);
    p
}

/// `Param.updateBorrow p borrow` (`updateParamBorrowImp`).
pub fn update_param_borrow(m: &mut CompilerM<'_>, pu: Purity, p: Param, borrow: bool) -> Param {
    if borrow == p.borrow() {
        return p;
    }
    let p = p.with_borrow(borrow);
    let p2 = p.clone();
    crate::compiler::lcnf::lctx_store::add_param(m, pu, p2);
    p
}

/// `LetDecl.update decl type value` (`updateLetDeclImp`).
pub fn update_let_decl(
    m: &mut CompilerM<'_>,
    pu: Purity,
    d: LetDecl,
    ty: Expr,
    value: LetValue,
) -> LetDecl {
    if ty.ptr_eq(d.r#type()) && value.ptr_eq(d.value()) {
        return d;
    }
    let d = d.with_type(ty).with_value(value);
    let d2 = d.clone();
    crate::compiler::lcnf::lctx_store::add_let_decl(m, pu, d2);
    d
}

/// `FunDecl.update decl type params value` (`updateFunDeclImp`).
pub fn update_fun_decl(
    m: &mut CompilerM<'_>,
    pu: Purity,
    d: FunDecl,
    ty: Expr,
    params: LArray<Param>,
    value: Code,
) -> FunDecl {
    if ty.ptr_eq(d.r#type())
        && params.as_obj().ptr_eq(d.params().as_obj())
        && value.ptr_eq(d.value())
    {
        return d;
    }
    let d = FunDecl::mk(
        d.fvar_id().clone(),
        d.binder_name().clone(),
        params,
        ty,
        value,
    );
    let d2 = d.clone();
    crate::compiler::lcnf::lctx_store::add_fun_decl(m, pu, d2);
    d
}

/// `mkFreshJpName`.
pub fn mk_fresh_jp_name(m: &mut CompilerM<'_>) -> Name {
    mk_fresh_binder_name(m, name1("_jp"))
}

/// `getConfig`.
pub fn get_config(m: &CompilerM<'_>) -> ConfigOptions {
    m.ctx().config().clone()
}

/// A substitution passed as an object.
fn subst(s: &Obj) -> FVarSubst {
    FVarSubst::from_obj(s.clone())
}

/// A Lean `Option` of a Rust one.
fn opt<T: Value>(x: Option<T>) -> lean_types::Option<T> {
    match x {
        Some(v) => lean_types::Option::some(v),
        None => lean_types::Option::none(),
    }
}

/// The `NormFVarResult` object.
fn norm_fvar_result_obj(r: NormFVarResult) -> Obj {
    match r {
        NormFVarResult::Fvar(f) => Obj::new_ctor(0, [f.into_obj()], 0).finish(),
        NormFVarResult::Erased => Obj::boxed(1),
    }
}

/// Port entries of `Lean.Compiler.LCNF.CompilerM`.
pub mod entries {
    use super::*;

    /// `Phase.toPurity`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Phase.toPurity", boxed, repr(x0 = u8), ret_repr = u8)]
    pub fn phase_to_purity(p: Phase) -> Purity {
        super::phase_to_purity(p)
    }
    /// `getPhase`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getPhase", boxed, red_arg(x0 borrowed, void), red_arg_boxed, ret_repr = u8)]
    pub fn get_phase(m: &mut CompilerM<'_>) -> Res<Phase> {
        Ok(super::get_phase(m))
    }
    /// `getPurity`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getPurity", boxed, red_arg(x0 borrowed, void), red_arg_boxed, ret_repr = u8)]
    pub fn get_purity(m: &mut CompilerM<'_>) -> Res<Purity> {
        Ok(super::get_purity(m))
    }
    /// `inBasePhase`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.inBasePhase", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn in_base_phase(m: &mut CompilerM<'_>) -> Res<bool> {
        Ok(super::get_phase(m) as u8 == 0)
    }
    /// `getType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getType", boxed)]
    pub fn get_type(m: &mut CompilerM<'_>, f: FVarId) -> Res<Expr> {
        super::get_type(m, &f)
    }
    /// `getBinderName`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getBinderName", boxed)]
    pub fn get_binder_name(m: &mut CompilerM<'_>, f: FVarId) -> Res<Name> {
        super::get_binder_name(m, &f)
    }
    /// `findParam?`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.findParam?", boxed, red_arg(x0, x1 borrowed, x3 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn find_param_q(
        m: &mut CompilerM<'_>,
        pu: Purity,
        f: &FVarId,
    ) -> Res<lean_types::Option<Param>> {
        Ok(opt(find_param(m, pu, f)))
    }
    /// `findLetDecl?`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.findLetDecl?", boxed, red_arg(x0, x1 borrowed, x3 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn find_let_decl_q(
        m: &mut CompilerM<'_>,
        pu: Purity,
        f: &FVarId,
    ) -> Res<lean_types::Option<LetDecl>> {
        Ok(opt(super::find_let_decl(m, pu, f)))
    }
    /// `findFunDecl?`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.findFunDecl?", boxed, red_arg(x0, x1 borrowed, x3 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn find_fun_decl_q(
        m: &mut CompilerM<'_>,
        pu: Purity,
        f: &FVarId,
    ) -> Res<lean_types::Option<FunDecl>> {
        Ok(opt(super::find_fun_decl(m, pu, f)))
    }
    /// `findLetValue?`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.findLetValue?", boxed, red_arg(x0, x1 borrowed, x3 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn find_let_value_q(
        m: &mut CompilerM<'_>,
        pu: Purity,
        f: &FVarId,
    ) -> Res<lean_types::Option<LetValue>> {
        Ok(opt(super::find_let_value(m, pu, f)))
    }
    /// `isConstructorApp` (at `.pure`, as its compiled code resolves `findLetValue?`).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isConstructorApp", boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn is_constructor_app(m: &mut CompilerM<'_>, f: &FVarId) -> Res<bool> {
        Ok(super::is_constructor_app(m, Purity::Pure, f))
    }
    /// `Arg.isConstructorApp`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Arg.isConstructorApp", boxed, red_arg(x1 borrowed, x3 borrowed, x5 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn arg_is_constructor_app(m: &mut CompilerM<'_>, _pu: Purity, a: &Arg) -> Res<bool> {
        Ok(match a.view() {
            ArgView::Fvar { fvar_id } => super::is_constructor_app(m, Purity::Pure, fvar_id),
            _ => false,
        })
    }
    /// `getParam`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getParam", boxed, repr(x0 = u8))]
    pub fn get_param(m: &mut CompilerM<'_>, pu: Purity, f: FVarId) -> Res<Param> {
        super::get_param(m, pu, &f)
    }
    /// `getLetDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getLetDecl", boxed, repr(x0 = u8))]
    pub fn get_let_decl(m: &mut CompilerM<'_>, pu: Purity, f: FVarId) -> Res<LetDecl> {
        super::get_let_decl(m, pu, &f)
    }
    /// `getFunDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getFunDecl", boxed, repr(x0 = u8))]
    pub fn get_fun_decl(m: &mut CompilerM<'_>, pu: Purity, f: FVarId) -> Res<FunDecl> {
        super::get_fun_decl(m, pu, &f)
    }
    /// `eraseLetDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.eraseLetDecl", boxed, red_arg(x0, x1 borrowed, x3 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn erase_let_decl(m: &mut CompilerM<'_>, pu: Purity, d: &LetDecl) -> Res<()> {
        let d = d.clone();
        crate::compiler::lcnf::lctx_store::erase_let_decl(m, pu, &d);
        Ok(())
    }
    /// `eraseFunDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.eraseFunDecl", boxed, red_arg(x0, x1 borrowed, x2, x4 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn erase_fun_decl(
        m: &mut CompilerM<'_>,
        pu: Purity,
        d: &FunDecl,
        recursive: bool,
    ) -> Res<()> {
        let d = d.clone();
        crate::compiler::lcnf::lctx_store::erase_fun_decl(m, pu, &d, recursive);
        Ok(())
    }
    /// `eraseCode`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.eraseCode", boxed, red_arg(x0, x1 borrowed, x3 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn erase_code(m: &mut CompilerM<'_>, pu: Purity, c: &Code) -> Res<()> {
        let c = c.clone();
        crate::compiler::lcnf::lctx_store::erase_code(m, pu, &c);
        Ok(())
    }
    /// `eraseParam`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.eraseParam", boxed, red_arg(x0, x1 borrowed, x3 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn erase_param(m: &mut CompilerM<'_>, pu: Purity, p: &Param) -> Res<()> {
        let p = p.clone();
        crate::compiler::lcnf::lctx_store::erase_param(m, pu, &p);
        Ok(())
    }
    /// `eraseParams`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.eraseParams", boxed, red_arg(x0, x1 borrowed, x3 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn erase_params(m: &mut CompilerM<'_>, pu: Purity, ps: &LArray<Param>) -> Res<()> {
        let ps = ps.clone();
        crate::compiler::lcnf::lctx_store::erase_params(m, pu, &ps);
        Ok(())
    }
    /// `eraseCodeDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.eraseCodeDecl", boxed, red_arg(x0, x1 borrowed, x3 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn erase_code_decl(m: &mut CompilerM<'_>, pu: Purity, d: &CodeDecl) -> Res<()> {
        super::erase_code_decl(m, pu, d);
        Ok(())
    }
    /// `eraseCodeDecls`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.eraseCodeDecls", boxed, repr(x0 = u8))]
    pub fn erase_code_decls(m: &mut CompilerM<'_>, pu: Purity, ds: &LArray<CodeDecl>) -> Res<()> {
        for d in ds.iter() {
            super::erase_code_decl(m, pu, d);
        }
        Ok(())
    }
    /// `eraseDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.eraseDecl", boxed, repr(x0 = u8))]
    pub fn erase_decl(m: &mut CompilerM<'_>, pu: Purity, d: Decl) -> Res<()> {
        super::erase_decl(m, pu, &d);
        Ok(())
    }
    /// `Decl.erase decl`: `eraseDecl decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.erase", boxed, repr(x0 = u8))]
    pub fn decl_erase(m: &mut CompilerM<'_>, pu: Purity, d: Decl) -> Res<()> {
        super::erase_decl(m, pu, &d);
        Ok(())
    }
    /// `mkAuxParam type borrow`: `mkParam (← mkFreshBinderName `_y) type borrow`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkAuxParam", boxed, repr(x0 = u8))]
    pub fn mk_aux_param(m: &mut CompilerM<'_>, pu: Purity, ty: Expr, borrow: bool) -> Res<Param> {
        let n = super::mk_fresh_binder_name(m, name1("_y"));
        Ok(super::mk_param(m, pu, n, ty, borrow))
    }
    /// `Phase.ofNat n`: the constructor at index `n`, the last one for any larger index.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Phase.ofNat", boxed, ret_repr = u8)]
    pub fn phase_of_nat(n: &lean_obj::Nat) -> Phase {
        match n.to_u64() {
            Some(0) => Phase::Base,
            Some(1) => Phase::Mono,
            _ => Phase::Impure,
        }
    }
    /// `normExprImp.go`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.normExprImp.go", boxed, repr(x0 = u8))]
    pub fn norm_expr_imp_go(_pu: Purity, s: &Obj, translator: bool, e: Expr) -> Expr {
        crate::compiler::lcnf::compiler_m::norm_expr_go(&subst(s), &e, translator)
    }
    /// `normExprImp.goApp`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.normExprImp.goApp", boxed, repr(x0 = u8))]
    pub fn norm_expr_imp_go_app(_pu: Purity, s: &Obj, translator: bool, e: Expr) -> Expr {
        crate::compiler::lcnf::compiler_m::norm_expr_go_app(&subst(s), &e, translator)
    }
    /// `normExprImp`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.normExprImp", boxed, repr(x0 = u8))]
    pub fn norm_expr_imp(_pu: Purity, s: &Obj, e: Expr, translator: bool) -> Expr {
        crate::compiler::lcnf::compiler_m::norm_expr_imp(&subst(s), &e, translator)
    }
    /// `normFVarImp`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normFVarImp", boxed, red_arg(x1 borrowed, x2, x3), red_arg_boxed, repr(x0 = u8))]
    pub fn norm_fvar_imp(
        _pu: Purity,
        s: &Obj,
        f: FVarId,
        translator: bool,
    ) -> lean_types::lean::compiler::lcnf::compiler_m::NormFVarResult {
        lean_types::lean::compiler::lcnf::compiler_m::NormFVarResult::from_obj(
            norm_fvar_result_obj(crate::compiler::lcnf::compiler_m::norm_fvar_imp(
                &subst(s),
                &f,
                translator,
            )),
        )
    }
    /// `normArgImp`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.normArgImp", boxed, repr(x0 = u8))]
    pub fn norm_arg_imp(_pu: Purity, s: &Obj, a: Arg, translator: bool) -> Arg {
        crate::compiler::lcnf::compiler_m::norm_arg_imp(&subst(s), &a, translator)
    }
    /// `normArgsImp`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.normArgsImp", boxed, repr(x0 = u8))]
    pub fn norm_args_imp(_pu: Purity, s: &Obj, args: LArray<Arg>, translator: bool) -> LArray<Arg> {
        crate::compiler::lcnf::compiler_m::norm_args_imp(&subst(s), &args, translator)
    }
    /// `normLetValueImp`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.normLetValueImp", boxed, repr(x0 = u8))]
    pub fn norm_let_value_imp(_pu: Purity, s: &Obj, v: LetValue, translator: bool) -> LetValue {
        crate::compiler::lcnf::compiler_m::norm_let_value_imp(&subst(s), &v, translator)
    }
    /// `mkFreshBinderName`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkFreshBinderName", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn mk_fresh_binder_name(m: &mut CompilerM<'_>, binder_name: Name) -> Res<Name> {
        Ok(super::mk_fresh_binder_name(m, binder_name))
    }
    /// `ensureNotAnonymous`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ensureNotAnonymous", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed)]
    pub fn ensure_not_anonymous(m: &mut CompilerM<'_>, binder_name: Name, base: Name) -> Res<Name> {
        Ok(super::ensure_not_anonymous(m, binder_name, base))
    }
    /// `mkParam`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkParam", boxed, repr(x0 = u8))]
    pub fn mk_param(
        m: &mut CompilerM<'_>,
        pu: Purity,
        binder_name: Name,
        ty: Expr,
        borrow: bool,
    ) -> Res<Param> {
        Ok(super::mk_param(m, pu, binder_name, ty, borrow))
    }
    /// `mkLetDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkLetDecl", boxed, repr(x0 = u8))]
    pub fn mk_let_decl(
        m: &mut CompilerM<'_>,
        pu: Purity,
        binder_name: Name,
        ty: Expr,
        value: LetValue,
    ) -> Res<LetDecl> {
        Ok(super::mk_let_decl(m, pu, binder_name, ty, value))
    }
    /// `mkFunDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkFunDecl", boxed, repr(x0 = u8))]
    pub fn mk_fun_decl(
        m: &mut CompilerM<'_>,
        pu: Purity,
        binder_name: Name,
        ty: Expr,
        params: LArray<Param>,
        value: Code,
    ) -> Res<FunDecl> {
        Ok(super::mk_fun_decl(m, pu, binder_name, ty, params, value))
    }
    /// `mkLetDeclErased`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkLetDeclErased", boxed, repr(x0 = u8))]
    pub fn mk_let_decl_erased(m: &mut CompilerM<'_>, pu: Purity) -> Res<LetDecl> {
        Ok(super::mk_let_decl_erased(m, pu))
    }
    /// `mkReturnErased`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkReturnErased", boxed, repr(x0 = u8))]
    pub fn mk_return_erased(m: &mut CompilerM<'_>, pu: Purity) -> Res<Code> {
        Ok(super::mk_return_erased(m, pu))
    }
    /// `updateParamImp`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.updateParamImp", boxed, red_arg(x0, x1, x2, x4 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn update_param_imp(m: &mut CompilerM<'_>, pu: Purity, p: Param, ty: Expr) -> Res<Param> {
        Ok(super::update_param(m, pu, p, ty))
    }
    /// `updateParamBorrowImp`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.updateParamBorrowImp", boxed, red_arg(x0, x1, x2, x4 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn update_param_borrow_imp(
        m: &mut CompilerM<'_>,
        pu: Purity,
        p: Param,
        borrow: bool,
    ) -> Res<Param> {
        Ok(super::update_param_borrow(m, pu, p, borrow))
    }
    /// `updateLetDeclImp`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.updateLetDeclImp", boxed, red_arg(x0, x1, x2, x3, x5 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn update_let_decl_imp(
        m: &mut CompilerM<'_>,
        pu: Purity,
        d: LetDecl,
        ty: Expr,
        value: LetValue,
    ) -> Res<LetDecl> {
        Ok(super::update_let_decl(m, pu, d, ty, value))
    }
    /// `LetDecl.updateValue`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LetDecl.updateValue", boxed, red_arg(x0, x1, x2, x4 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn let_decl_update_value(
        m: &mut CompilerM<'_>,
        pu: Purity,
        d: LetDecl,
        value: LetValue,
    ) -> Res<LetDecl> {
        let ty = d.r#type().clone();
        Ok(super::update_let_decl(m, pu, d, ty, value))
    }
    /// `updateFunDeclImp`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.updateFunDeclImp", boxed, red_arg(x0, x1, x2, x3, x4, x6 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn update_fun_decl_imp(
        m: &mut CompilerM<'_>,
        pu: Purity,
        d: FunDecl,
        ty: Expr,
        params: LArray<Param>,
        value: Code,
    ) -> Res<FunDecl> {
        Ok(super::update_fun_decl(m, pu, d, ty, params, value))
    }
    /// `FunDecl.update'`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.update'", boxed, red_arg(x0, x1, x2, x3, x5 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn fun_decl_update_prime(
        m: &mut CompilerM<'_>,
        pu: Purity,
        d: FunDecl,
        ty: Expr,
        value: Code,
    ) -> Res<FunDecl> {
        let ps = d.params().clone();
        Ok(super::update_fun_decl(m, pu, d, ty, ps, value))
    }
    /// `FunDecl.updateValue`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.updateValue", boxed, red_arg(x0, x1, x2, x4 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn fun_decl_update_value(
        m: &mut CompilerM<'_>,
        pu: Purity,
        d: FunDecl,
        value: Code,
    ) -> Res<FunDecl> {
        let (ty, ps) = (d.r#type().clone(), d.params().clone());
        Ok(super::update_fun_decl(m, pu, d, ty, ps, value))
    }
    /// `replaceExprFVars`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.replaceExprFVars", boxed, red_arg(x0, x1, x2 borrowed, x3, void), red_arg_boxed, repr(x0 = u8))]
    pub fn replace_expr_fvars(
        m: &mut CompilerM<'_>,
        _pu: Purity,
        e: Expr,
        s: &Obj,
        translator: bool,
    ) -> Res<Expr> {
        let _ = m;
        Ok(crate::compiler::lcnf::compiler_m::norm_expr_imp(
            &subst(s),
            &e,
            translator,
        ))
    }
    /// `replaceFVars`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.replaceFVars", boxed, repr(x0 = u8))]
    pub fn replace_fvars(
        m: &mut CompilerM<'_>,
        pu: Purity,
        code: Code,
        s: &Obj,
        translator: bool,
    ) -> Res<Code> {
        crate::compiler::lcnf::compiler_m::norm_code_at(m, pu, &subst(s), &code, translator)
    }
    /// `normFunDeclImp decl` in `NormalizerM pu t` (the handle's context the substitution).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normFunDeclImp", boxed, repr(x0 = u8))]
    pub fn norm_fun_decl_imp(
        m: &mut lean_types::monad::NormalizerM<'_>,
        pu: Purity,
        t: bool,
        decl: FunDecl,
    ) -> Res<FunDecl> {
        let s = subst(m.ctx());
        crate::compiler::lcnf::compiler_m::norm_fun_decl_at(m.inner_mut(), pu, &s, &decl, t)
    }
    /// `normCodeImp code` in `NormalizerM pu t` (the handle's context the substitution).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normCodeImp", boxed, repr(x0 = u8))]
    pub fn norm_code_imp(
        m: &mut lean_types::monad::NormalizerM<'_>,
        pu: Purity,
        t: bool,
        code: Code,
    ) -> Res<Code> {
        let s = subst(m.ctx());
        crate::compiler::lcnf::compiler_m::norm_code_at(m.inner_mut(), pu, &s, &code, t)
    }
    /// `mkFreshJpName`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.mkFreshJpName", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn mk_fresh_jp_name(m: &mut CompilerM<'_>) -> Res<Name> {
        Ok(super::mk_fresh_jp_name(m))
    }
    /// `getConfig`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getConfig", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn get_config(m: &mut CompilerM<'_>) -> Res<ConfigOptions> {
        Ok(super::get_config(m))
    }
}

/// Port entries of `Lean.Compiler.LCNF.CompilerM`'s monad-generic substitution interface
/// (`src/Lean/Compiler/LCNF/CompilerM.lean`): `MonadFVarSubst`/`MonadFVarSubstState`'s lifting
/// instances, `addSubst`/`addFVarSubst` and the `norm*` wrappers over the current substitution.
pub mod subst_entries {
    use super::*;
    use lean_obj::closure::Closure;
    type MonadI = lean_types::init::prelude::Monad<Obj>;
    use lean_types::lean::compiler::lcnf::compiler_m::{
        MonadFVarSubst as MFSG, MonadFVarSubstState as MFSSG,
    };
    type MFS = MFSG<Obj>;
    type MFSS = MFSSG<Obj>;

    lean_obj::import! {
        pap fn fvar_id_beq_pap() -> Closure = "l_Lean_instBEqFVarId_beq___boxed" / 2;
        pap fn fvar_id_hash_pap() -> Closure = "l_Lean_instHashableFVarId_hash___boxed" / 1;
        pap fn add_subst_lam_0_pap(beq: Obj, hash: Obj, fvar_id: Obj, arg: Obj) -> Closure = "l_Lean_Compiler_LCNF_addSubst___redArg___lam__0" / 5;
        pap fn add_fvar_subst_lam_0_pap(fvar_id2: Obj, beq: Obj, hash: Obj, fvar_id: Obj) -> Closure = "l_Lean_Compiler_LCNF_addFVarSubst___redArg___lam__0" / 5;
        pap fn subst_state_lift_lam_0_pap(modify: Obj, lift: Obj) -> Closure = "l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg___lam__0" / 3;
        pap fn norm_fvar_lam_0_pap(fvar_id: Obj, t: Obj, pure: Obj) -> Closure = "l_Lean_Compiler_LCNF_normFVar___redArg___lam__0___boxed" / 4;
        pap fn norm_expr_lam_0_pap(pu: Obj, t: Obj, e: Obj, pure: Obj) -> Closure = "l_Lean_Compiler_LCNF_normExpr___redArg___lam__0___boxed" / 5;
        pap fn norm_arg_lam_0_pap(pu: Obj, arg: Obj, t: Obj, pure: Obj) -> Closure = "l_Lean_Compiler_LCNF_normArg___redArg___lam__0___boxed" / 5;
        pap fn norm_let_value_lam_0_pap(pu: Obj, e: Obj, t: Obj, pure: Obj) -> Closure = "l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0___boxed" / 5;
        pap fn norm_args_lam_0_pap(pu: Obj, args: Obj, t: Obj, pure: Obj) -> Closure = "l_Lean_Compiler_LCNF_normArgs___redArg___lam__0___boxed" / 5;
    }

    fn app(f: &Obj, args: Vec<Obj>) -> Obj {
        Closure::cast_ref(f).apply(args)
    }

    fn field(o: &Obj, i: usize) -> Obj {
        o.ctor().expect("an instance").field(i).clone()
    }

    /// The monad's `pure` and `bind`.
    fn pure_bind(monad: &Obj) -> (Obj, Obj) {
        (field(&field(monad, 0), 1), field(monad, 1))
    }

    fn e() -> Obj {
        Obj::boxed(0)
    }

    /// `instMonadFVarSubstOfMonadLift`: `getSubst := liftM getSubst`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instMonadFVarSubstOfMonadLift", erased = [2, 3], boxed, red_arg(x4, x5), repr(x0 = u8))]
    pub fn inst_monad_fvar_subst_of_monad_lift(
        _pu: Purity,
        _t: bool,
        lift: lean_types::init::prelude::MonadLift<Obj>,
        get_subst: MFS,
    ) -> MFS {
        MFS::from_obj(app(lift.as_obj(), vec![e(), get_subst.into_obj()]))
    }

    /// `instMonadFVarSubstStateOfMonadLift`: `modifySubst f := liftM (modifySubst f)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instMonadFVarSubstStateOfMonadLift", erased = [1, 2], boxed, red_arg(x3, x4), repr(x0 = u8))]
    pub fn inst_monad_fvar_subst_state_of_monad_lift(
        _pu: Purity,
        lift: lean_types::init::prelude::MonadLift<Obj>,
        modify: MFSS,
    ) -> MFSS {
        MFSS::from_obj(subst_state_lift_lam_0_pap(modify.into_obj(), lift.into_obj()).into_obj())
    }

    /// `instMonadFVarSubstStateOfMonadLift._redArg._lam_0 modify lift f`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instMonadFVarSubstStateOfMonadLift._redArg._lam_0")]
    pub fn inst_monad_fvar_subst_state_of_monad_lift_lam_0(modify: Obj, lift: Obj, f: Obj) -> Obj {
        app(&lift, vec![e(), app(&modify, vec![f])])
    }

    /// `addSubst fvarId arg`: `modifySubst (·.insert fvarId arg)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.addSubst", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
    pub fn add_subst(_pu: Purity, modify: MFSS, fvar_id: FVarId, arg: Arg) -> Obj {
        let k = add_subst_lam_0_pap(
            fvar_id_beq_pap().into_obj(),
            fvar_id_hash_pap().into_obj(),
            fvar_id.into_obj(),
            arg.into_obj(),
        );
        app(modify.as_obj(), vec![k.into_obj()])
    }

    /// `addSubst._redArg._lam_0 _ _ fvarId arg s`: `s.insert fvarId arg`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.addSubst._redArg._lam_0")]
    pub fn add_subst_lam_0(_beq: Obj, _hash: Obj, fvar_id: Obj, arg: Obj, s: Obj) -> Obj {
        subst(&s)
            .insert(FVarId::from_obj(fvar_id), Arg::from_obj(arg))
            .into_obj()
    }

    /// `addFVarSubst fvarId fvarId'`: `modifySubst (·.insert fvarId (.fvar fvarId'))`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.addFVarSubst", erased = [0], boxed, red_arg(x2, x3, x4), repr(x1 = u8))]
    pub fn add_fvar_subst(_pu: Purity, modify: MFSS, fvar_id: FVarId, fvar_id2: FVarId) -> Obj {
        let k = add_fvar_subst_lam_0_pap(
            fvar_id2.into_obj(),
            fvar_id_beq_pap().into_obj(),
            fvar_id_hash_pap().into_obj(),
            fvar_id.into_obj(),
        );
        app(modify.as_obj(), vec![k.into_obj()])
    }

    /// `addFVarSubst._redArg._lam_0 fvarId' _ _ fvarId s`: `s.insert fvarId (.fvar fvarId')`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.addFVarSubst._redArg._lam_0")]
    pub fn add_fvar_subst_lam_0(fvar_id2: Obj, _beq: Obj, _hash: Obj, fvar_id: Obj, s: Obj) -> Obj {
        let arg = Obj::new_ctor(1, [fvar_id2], 0).finish();
        subst(&s)
            .insert(FVarId::from_obj(fvar_id), Arg::from_obj(arg))
            .into_obj()
    }

    /// `normFVar fvarId`: `return normFVarImp (← getSubst) fvarId t`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normFVar", erased = [0], boxed, red_arg(x2, x3, x4, x5), red_arg_boxed, repr(x1 = u8))]
    pub fn norm_fvar(_pu: Purity, t: bool, get_subst: MFS, monad: MonadI, fvar_id: FVarId) -> Obj {
        let (pure, bind) = pure_bind(monad.as_obj());
        let get_subst = get_subst.into_obj();
        let k = norm_fvar_lam_0_pap(fvar_id.into_obj(), Obj::boxed(t as usize), pure);
        app(&bind, vec![e(), e(), get_subst, k.into_obj()])
    }

    /// `normFVar._redArg._lam_0 fvarId t pure s`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normFVar._redArg._lam_0", boxed)]
    pub fn norm_fvar_lam_0(fvar_id: Obj, t: u8, pure: Obj, s: &Obj) -> Obj {
        let r = crate::compiler::lcnf::compiler_m::norm_fvar_imp(
            &subst(s),
            &FVarId::from_obj(fvar_id),
            t != 0,
        );
        app(&pure, vec![e(), norm_fvar_result_obj(r)])
    }

    /// `normExpr e`: `return normExprImp (← getSubst) e t`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normExpr", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed, repr(x1 = u8))]
    pub fn norm_expr(pu: Purity, t: bool, get_subst: MFS, monad: MonadI, ex: Expr) -> Obj {
        let (pure, bind) = pure_bind(monad.as_obj());
        let get_subst = get_subst.into_obj();
        let k = norm_expr_lam_0_pap(
            Obj::boxed(pu as usize),
            Obj::boxed(t as usize),
            ex.into_obj(),
            pure,
        );
        app(&bind, vec![e(), e(), get_subst, k.into_obj()])
    }

    /// `normExpr._redArg._lam_0 pu t e pure s`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normExpr._redArg._lam_0", boxed)]
    pub fn norm_expr_lam_0(_pu: u8, t: u8, ex: Obj, pure: Obj, s: &Obj) -> Obj {
        let r =
            crate::compiler::lcnf::compiler_m::norm_expr_go(&subst(s), &Expr::from_obj(ex), t != 0);
        app(&pure, vec![e(), r.into_obj()])
    }

    /// `normArg arg`: `return normArgImp (← getSubst) arg t`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normArg", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed, repr(x1 = u8))]
    pub fn norm_arg(pu: Purity, t: bool, get_subst: MFS, monad: MonadI, arg: Arg) -> Obj {
        let (pure, bind) = pure_bind(monad.as_obj());
        let get_subst = get_subst.into_obj();
        let k = norm_arg_lam_0_pap(
            Obj::boxed(pu as usize),
            arg.into_obj(),
            Obj::boxed(t as usize),
            pure,
        );
        app(&bind, vec![e(), e(), get_subst, k.into_obj()])
    }

    /// `normArg._redArg._lam_0 pu arg t pure s`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normArg._redArg._lam_0", boxed)]
    pub fn norm_arg_lam_0(_pu: u8, arg: Obj, t: u8, pure: Obj, s: &Obj) -> Obj {
        let r =
            crate::compiler::lcnf::compiler_m::norm_arg_imp(&subst(s), &Arg::from_obj(arg), t != 0);
        app(&pure, vec![e(), r.into_obj()])
    }

    /// `normLetValue e`: `return normLetValueImp (← getSubst) e t`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normLetValue", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed, repr(x1 = u8))]
    pub fn norm_let_value(pu: Purity, t: bool, get_subst: MFS, monad: MonadI, v: LetValue) -> Obj {
        let (pure, bind) = pure_bind(monad.as_obj());
        let get_subst = get_subst.into_obj();
        let k = norm_let_value_lam_0_pap(
            Obj::boxed(pu as usize),
            v.into_obj(),
            Obj::boxed(t as usize),
            pure,
        );
        app(&bind, vec![e(), e(), get_subst, k.into_obj()])
    }

    /// `normLetValue._redArg._lam_0 pu e t pure s`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normLetValue._redArg._lam_0", boxed)]
    pub fn norm_let_value_lam_0(_pu: u8, v: Obj, t: u8, pure: Obj, s: &Obj) -> Obj {
        let r = crate::compiler::lcnf::compiler_m::norm_let_value_imp(
            &subst(s),
            &LetValue::from_obj(v),
            t != 0,
        );
        app(&pure, vec![e(), r.into_obj()])
    }

    /// `normArgs args`: `return normArgsImp (← getSubst) args t`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normArgs", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed, repr(x1 = u8))]
    pub fn norm_args(pu: Purity, t: bool, get_subst: MFS, monad: MonadI, args: LArray<Arg>) -> Obj {
        let (pure, bind) = pure_bind(monad.as_obj());
        let get_subst = get_subst.into_obj();
        let k = norm_args_lam_0_pap(
            Obj::boxed(pu as usize),
            args.into_obj(),
            Obj::boxed(t as usize),
            pure,
        );
        app(&bind, vec![e(), e(), get_subst, k.into_obj()])
    }

    /// `normArgs._redArg._lam_0 pu args t pure s`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normArgs._redArg._lam_0", boxed)]
    pub fn norm_args_lam_0(_pu: u8, args: Obj, t: u8, pure: Obj, s: &Obj) -> Obj {
        let r = crate::compiler::lcnf::compiler_m::norm_args_imp(
            &subst(s),
            &LArray::from_obj(args),
            t != 0,
        );
        app(&pure, vec![e(), r.into_obj()])
    }

    /// `normExprCore s e translator`: `normExprImp s e translator`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normExprCore", boxed, repr(x0 = u8))]
    pub fn norm_expr_core(_pu: Purity, s: &Obj, ex: Expr, translator: bool) -> Expr {
        crate::compiler::lcnf::compiler_m::norm_expr_go(&subst(s), &ex, translator)
    }
}

/// Port entries of `Lean.Compiler.LCNF.CompilerM` (`src/Lean/Compiler/LCNF/CompilerM.lean`):
/// `CompilerM`'s `Monad` and `AddMessageContext` instances, `withPhase`, `modifyLCtx`,
/// `CompilerM.run`, `NormalizerM`'s `MonadFVarSubst` instance, the normalizers generic over a
/// monad lifting `CompilerM`, and `CacheExtension`.
pub mod m_entries {
    use super::*;
    use lean_obj::closure::{Closure, est_out};
    use lean_obj::monad::MonadHandle as _;
    use lean_types::init::prelude::{BEq, Hashable, Inhabited, Monad as MonadG, MonadLiftT};
    use lean_types::lean::compiler::lcnf::compiler_m::{
        CacheExtension, Context, MonadFVarSubst, NormFVarResult, NormFVarResultView, State,
    };
    use lean_types::monad::CoreM;

    type MonadI = MonadG<Obj>;
    type Lift = MonadLiftT<Obj, Obj>;
    type MFS = MonadFVarSubst<Obj>;

    lean_obj::import! {
        fn state_ref_t_inst_monad(m: Obj) -> Obj = "l_StateRefT_x27_instMonad___redArg";
        pap fn reader_map_pap(f: Obj) -> Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        pap fn reader_map_const_pap(f: Obj) -> Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
        pap fn reader_seq_right_pap(x: Obj) -> Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        pap fn reader_seq_left_pap(x: Obj) -> Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        pap fn reader_seq_pap(x: Obj) -> Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pap fn reader_t_read_pap(a: Obj, b: Obj, m: Obj) -> Closure = "l_ReaderT_read___boxed" / 4;
        pap fn compiler_m_pure_pap() -> Closure = "l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed" / 7;
        pap fn compiler_m_bind_pap() -> Closure = "l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed" / 9;
        pap fn add_message_context_lam_0_pap() -> Closure = "l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___boxed" / 6;
        pap fn update_param_imp_pap(pu: Obj, p: Obj, ty: Obj) -> Closure = "l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___boxed" / 8;
        pap fn update_let_decl_imp_pap(pu: Obj, decl: Obj, ty: Obj, v: Obj) -> Closure = "l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___boxed" / 9;
        pap fn mk_return_erased_pap(pu: Obj) -> Closure = "l_Lean_Compiler_LCNF_mkReturnErased___boxed" / 6;
        pap fn norm_fun_decl_imp_pap(pu: Obj, t: Obj, decl: Obj, s: Obj) -> Closure = "l_Lean_Compiler_LCNF_normFunDeclImp___boxed" / 9;
        pap fn norm_code_imp_pap(pu: Obj, t: Obj, code: Obj, s: Obj) -> Closure = "l_Lean_Compiler_LCNF_normCodeImp___boxed" / 9;
        pap fn norm_param_lam_0_pap(pu: Obj, p: Obj, lift: Obj) -> Closure = "l_Lean_Compiler_LCNF_normParam___redArg___lam__0___boxed" / 4;
        pap fn norm_param_lam_1_pap(pu: Obj, t: Obj, ty: Obj, pure: Obj) -> Closure = "l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed" / 5;
        pap fn norm_param_boxed_pap(e: Obj, pu: Obj, t: Obj, lift: Obj, monad: Obj, get_subst: Obj) -> Closure = "l_Lean_Compiler_LCNF_normParam___boxed" / 7;
        fn map_mono_m_go(e1: Obj, e2: Obj, monad: Obj, f: Obj, i: Obj, xs: Obj) -> Obj = "l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go";
        pap fn norm_let_decl_lam_0_pap(pu: Obj, decl: Obj, lift: Obj, ty: Obj) -> Closure = "l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0___boxed" / 5;
        pap fn norm_let_decl_lam_1_pap(pu: Obj, v: Obj, t: Obj, pure: Obj) -> Closure = "l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1___boxed" / 5;
        pap fn norm_let_decl_lam_2_pap(pu: Obj, decl: Obj, lift: Obj, v: Obj, t: Obj, pure: Obj, bind: Obj, get_subst: Obj) -> Closure = "l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2___boxed" / 9;
        pap fn norm_fun_decl_lam_0_pap(pu: Obj, t: Obj, decl: Obj, lift: Obj) -> Closure = "l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0___boxed" / 5;
        pap fn norm_code_lam_0_pap(pu: Obj, t: Obj, code: Obj, lift: Obj) -> Closure = "l_Lean_Compiler_LCNF_normCode___redArg___lam__0___boxed" / 5;
    }

    lean_obj::global! {
        pub static CORE_INST_MONAD: Obj = "l_Lean_Core_instMonadCoreM";
    }

    fn app(f: &Obj, args: Vec<Obj>) -> Obj {
        Closure::cast_ref(f).apply(args)
    }

    fn field(o: &Obj, i: usize) -> Obj {
        o.ctor().expect("a structure").field(i).clone()
    }

    fn e() -> Obj {
        Obj::boxed(0)
    }

    fn bx(b: bool) -> Obj {
        Obj::boxed(b as usize)
    }

    /// `ReaderT ρ m`'s `Monad` over `m`'s, with the given `pure` and `bind`
    /// (`ReaderT.instMonad`'s functor and sequencing over `m`'s).
    fn reader_monad(base: &Obj, pure: Obj, bind: Obj) -> Obj {
        let app_inst = field(base, 0);
        let functor = field(&app_inst, 0);
        let f = Obj::new_ctor(
            0,
            [
                reader_map_pap(functor.clone()).into_obj(),
                reader_map_const_pap(functor).into_obj(),
            ],
            0,
        )
        .finish();
        let a = Obj::new_ctor(
            0,
            [
                f,
                pure,
                reader_seq_pap(field(&app_inst, 2)).into_obj(),
                reader_seq_left_pap(field(&app_inst, 3)).into_obj(),
                reader_seq_right_pap(field(&app_inst, 4)).into_obj(),
            ],
            0,
        )
        .finish();
        Obj::new_ctor(0, [a, bind], 0).finish()
    }

    /// `instMonadCompilerM`: `ReaderT CompilerM.Context (StateRefT CompilerM.State CoreM)`'s
    /// `Monad`, with its own `pure` and `bind`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.instMonadCompilerM",
        module = "Lean.Compiler.LCNF.CompilerM"
    )]
    pub fn inst_monad_compiler_m() -> Obj {
        let st = state_ref_t_inst_monad(CORE_INST_MONAD.get().clone());
        reader_monad(
            &st,
            compiler_m_pure_pap().into_obj(),
            compiler_m_bind_pap().into_obj(),
        )
    }

    /// `instMonadCompilerM._lam_0 a`: `pure a`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instMonadCompilerM._lam_0", erased = [0], world, boxed)]
    pub fn inst_monad_compiler_m_lam_0(a: Obj, _c: &Obj, _s: &Obj, _cc: &Obj, _cs: &Obj) -> Obj {
        est_out(Ok(a))
    }

    /// `instMonadCompilerM._lam_1 x f`: `x >>= f`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instMonadCompilerM._lam_1", erased = [0, 1], world, boxed)]
    pub fn inst_monad_compiler_m_lam_1(
        x: Obj,
        f: Obj,
        c: &Obj,
        s: &Obj,
        cc: &Obj,
        cs: &Obj,
    ) -> Obj {
        let args = || vec![c.clone(), s.clone(), cc.clone(), cs.clone(), e()];
        let r = app(&x, args());
        match lean_obj::closure::decode_est_out(r) {
            Ok(v) => {
                let mut a = vec![v];
                a.extend(args());
                app(&f, a)
            }
            Err(err) => est_out(Err(err)),
        }
    }

    /// `withPhase phase x`: `x` with the context's phase replaced.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.withPhase", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, repr(x1 = u8))]
    pub fn with_phase(m: &mut CompilerM<'_>, phase: Phase, x: Obj) -> Res<Obj> {
        let ctx = Context::mk(phase, m.ctx().config().clone());
        m.with_ctx(&ctx, |m| Closure::cast_ref(&x).call(m, vec![]))
            .map_err(Exception::from_obj)
    }

    /// `modifyLCtx f`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.modifyLCtx", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn modify_lctx(m: &mut CompilerM<'_>, f: Obj) -> Res<()> {
        crate::compiler::lcnf::compiler_m::modify_lctx(m, |lctx| {
            lean_types::lean::compiler::lcnf::l_ctx::LCtx::from_obj(app(&f, vec![lctx.into_obj()]))
        });
        Ok(())
    }

    /// `instAddMessageContextCompilerM`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.instAddMessageContextCompilerM",
        module = "Lean.Compiler.LCNF.CompilerM"
    )]
    pub fn inst_add_message_context_compiler_m() -> Obj {
        add_message_context_lam_0_pap().into_obj()
    }

    /// `instAddMessageContextCompilerM._lam_0 msgData`: `msgData` under the environment, the
    /// local context (as a `LocalContext` of the current purity) and the options.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.instAddMessageContextCompilerM._lam_0",
        world,
        boxed
    )]
    pub fn inst_add_message_context_compiler_m_lam_0(
        msg: Obj,
        c: &Obj,
        s: &Obj,
        cc: &Obj,
        cs: &Obj,
    ) -> Obj {
        let core_st =
            lean_types::externs::init::system::st::r_ref_get_(<lean_types::init::system::st::Ref<
                Obj,
                Obj,
            > as Value>::cast_ref(cs));
        let env = field(&core_st, 0);
        let st =
            lean_types::externs::init::system::st::r_ref_get_(<lean_types::init::system::st::Ref<
                Obj,
                Obj,
            > as Value>::cast_ref(s));
        let phase = Context::cast_ref(c).phase();
        let pu = phase_to_purity(phase);
        let lctx = match crate::compiler::lcnf::lctx_store::lctx_of_cell(s.addr()) {
            Some(l) => crate::compiler::lcnf::l_ctx::entries::to_local_context(&l, pu),
            None => crate::compiler::lcnf::l_ctx::entries::to_local_context(
                lean_types::lean::compiler::lcnf::l_ctx::LCtx::cast_ref(&field(&st, 0)),
                pu,
            ),
        };
        let opts = crate::env::core_m_ops::checked_options(
            lean_types::lean::core_m::Context::cast_ref(cc),
        );
        // `{}` : `MetavarContext`.
        let mctx = crate::lean_globals::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
            .get()
            .as_obj()
            .clone();
        let dctx = Obj::new_ctor(0, [env, mctx, lctx.into_obj(), opts.into_obj()], 0).finish();
        est_out(Ok(Obj::new_ctor(3, [dctx, msg], 0).finish()))
    }

    /// `instMonadFVarSubstNormalizerM`: `getSubst := read`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instMonadFVarSubstNormalizerM", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8))]
    pub fn inst_monad_fvar_subst_normalizer_m(_pu: Purity, _t: bool) -> MFS {
        MFS::from_obj(reader_t_read_pap(e(), e(), inst_monad_compiler_m()).into_obj())
    }

    /// `CompilerM.run x s phase`: `x` under `{ phase, config := toConfigOptions (← getOptions) }`
    /// from the state `s`, its final state dropped.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CompilerM.run", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, void), red_arg_boxed, repr(x3 = u8))]
    pub fn compiler_m_run(m: &mut CoreM<'_>, x: Obj, s: State, phase: Phase) -> Res<Obj> {
        let config = crate::compiler::lcnf::config_options::to_config_options(m.options());
        let ctx = Context::mk(phase, config);
        let (r, _) = lean_obj::monad::Layer::run(&ctx, s, m.reborrow(), |m2| {
            let mut m3 = m2.reborrow();
            Closure::cast_ref(&x).call(&mut m3, vec![])
        });
        r.map_err(Exception::from_obj)
    }

    /// `normParam p`: `p.update (← normExpr p.type)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normParam", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6), red_arg_boxed, repr(x1 = u8))]
    pub fn norm_param(
        pu: Purity,
        t: bool,
        lift: Lift,
        monad: MonadI,
        get_subst: MFS,
        p: Param,
    ) -> Obj {
        let m = monad.into_obj();
        let (pure, bind) = (field(&field(&m, 0), 1), field(&m, 1));
        let p = p.into_obj();
        let ty = field(&p, 2);
        let k = norm_param_lam_0_pap(bx(pu as u8 != 0), p, lift.into_obj()).into_obj();
        let ne = norm_param_lam_1_pap(bx(pu as u8 != 0), bx(t), ty, pure).into_obj();
        let x = app(&bind, vec![e(), e(), get_subst.into_obj(), ne]);
        app(&bind, vec![e(), e(), x, k])
    }

    /// `normParam._redArg._lam_0 pu p lift ty`: `liftM (p.update ty)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normParam._redArg._lam_0", boxed)]
    pub fn norm_param_lam_0(pu: u8, p: Obj, lift: Obj, ty: Obj) -> Obj {
        app(
            &lift,
            vec![
                e(),
                update_param_imp_pap(Obj::boxed(pu as usize), p, ty).into_obj(),
            ],
        )
    }

    /// `normParam._redArg._lam_1 pu t ty pure s`: `pure (normExprImp s ty t)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normParam._redArg._lam_1", boxed)]
    pub fn norm_param_lam_1(_pu: u8, t: u8, ty: Obj, pure: Obj, s: &Obj) -> Obj {
        let r =
            crate::compiler::lcnf::compiler_m::norm_expr_go(&subst(s), &Expr::from_obj(ty), t != 0);
        app(&pure, vec![e(), r.into_obj()])
    }

    /// `normParams ps`: `ps.mapMonoM normParam`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normParams", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6), red_arg_boxed, repr(x1 = u8))]
    pub fn norm_params(
        pu: Purity,
        t: bool,
        lift: Lift,
        monad: MonadI,
        get_subst: MFS,
        ps: LArray<Param>,
    ) -> Obj {
        let m = monad.into_obj();
        let f = norm_param_boxed_pap(
            e(),
            bx(pu as u8 != 0),
            bx(t),
            lift.into_obj(),
            m.clone(),
            get_subst.into_obj(),
        );
        map_mono_m_go(e(), e(), m, f.into_obj(), Obj::boxed(0), ps.into_obj())
    }

    /// `normLetDecl decl`: `decl.update (← normExpr decl.type) (← normLetValue decl.value)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normLetDecl", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6), red_arg_boxed, repr(x1 = u8))]
    pub fn norm_let_decl(
        pu: Purity,
        t: bool,
        lift: Lift,
        monad: MonadI,
        get_subst: MFS,
        decl: LetDecl,
    ) -> Obj {
        let m = monad.into_obj();
        let (pure, bind) = (field(&field(&m, 0), 1), field(&m, 1));
        let decl = decl.into_obj();
        let (ty, v) = (field(&decl, 2), field(&decl, 3));
        let get_subst = get_subst.into_obj();
        let k = norm_let_decl_lam_2_pap(
            bx(pu as u8 != 0),
            decl,
            lift.into_obj(),
            v,
            bx(t),
            pure.clone(),
            bind.clone(),
            get_subst.clone(),
        )
        .into_obj();
        let ne = norm_param_lam_1_pap(bx(pu as u8 != 0), bx(t), ty, pure).into_obj();
        let x = app(&bind, vec![e(), e(), get_subst, ne]);
        app(&bind, vec![e(), e(), x, k])
    }

    /// `normLetDecl._redArg._lam_0 pu decl lift ty v`: `liftM (decl.update ty v)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normLetDecl._redArg._lam_0", boxed)]
    pub fn norm_let_decl_lam_0(pu: u8, decl: Obj, lift: Obj, ty: Obj, v: Obj) -> Obj {
        let u = update_let_decl_imp_pap(Obj::boxed(pu as usize), decl, ty, v);
        app(&lift, vec![e(), u.into_obj()])
    }

    /// `normLetDecl._redArg._lam_1 pu v t pure s`: `pure (normLetValueImp s v t)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normLetDecl._redArg._lam_1", boxed)]
    pub fn norm_let_decl_lam_1(_pu: u8, v: Obj, t: u8, pure: Obj, s: &Obj) -> Obj {
        let r = crate::compiler::lcnf::compiler_m::norm_let_value_imp(
            &subst(s),
            &LetValue::from_obj(v),
            t != 0,
        );
        app(&pure, vec![e(), r.into_obj()])
    }

    /// `normLetDecl._redArg._lam_2 … ty`: the value normalized, then the declaration updated.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normLetDecl._redArg._lam_2", boxed)]
    pub fn norm_let_decl_lam_2(
        pu: u8,
        decl: Obj,
        lift: Obj,
        v: Obj,
        t: u8,
        pure: Obj,
        bind: Obj,
        get_subst: Obj,
        ty: Obj,
    ) -> Obj {
        let k = norm_let_decl_lam_0_pap(Obj::boxed(pu as usize), decl, lift, ty).into_obj();
        let nv = norm_let_decl_lam_1_pap(Obj::boxed(pu as usize), v, Obj::boxed(t as usize), pure)
            .into_obj();
        let x = app(&bind, vec![e(), e(), get_subst, nv]);
        app(&bind, vec![e(), e(), x, k])
    }

    /// `withNormFVarResult result x`: `x fvarId` for `.fvar fvarId`, else `mkReturnErased`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.withNormFVarResult", erased = [0], boxed, red_arg(x1, x2, x4, x5), red_arg_boxed, repr(x1 = u8))]
    pub fn with_norm_fvar_result(
        pu: Purity,
        lift: Lift,
        _monad: &MonadI,
        result: NormFVarResult,
        x: Obj,
    ) -> Obj {
        match result.view() {
            NormFVarResultView::Fvar { fvar_id } => app(&x, vec![fvar_id.clone().into_obj()]),
            NormFVarResultView::Erased => app(
                lift.as_obj(),
                vec![e(), mk_return_erased_pap(bx(pu as u8 != 0)).into_obj()],
            ),
        }
    }

    /// `normFunDecl decl`: `normFunDeclImp decl (← getSubst)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normFunDecl", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6), red_arg_boxed, repr(x1 = u8))]
    pub fn norm_fun_decl(
        pu: Purity,
        t: bool,
        lift: Lift,
        monad: MonadI,
        get_subst: MFS,
        decl: FunDecl,
    ) -> Obj {
        let bind = field(monad.as_obj(), 1);
        let k = norm_fun_decl_lam_0_pap(bx(pu as u8 != 0), bx(t), decl.into_obj(), lift.into_obj());
        app(&bind, vec![e(), e(), get_subst.into_obj(), k.into_obj()])
    }

    /// `normFunDecl._redArg._lam_0 pu t decl lift s`: `liftM (normFunDeclImp decl s)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normFunDecl._redArg._lam_0", boxed)]
    pub fn norm_fun_decl_lam_0(pu: u8, t: u8, decl: Obj, lift: Obj, s: Obj) -> Obj {
        let x = norm_fun_decl_imp_pap(Obj::boxed(pu as usize), Obj::boxed(t as usize), decl, s);
        app(&lift, vec![e(), x.into_obj()])
    }

    /// `normCode code`: `normCodeImp code (← getSubst)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normCode", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6), red_arg_boxed, repr(x1 = u8))]
    pub fn norm_code(
        pu: Purity,
        t: bool,
        lift: Lift,
        monad: MonadI,
        get_subst: MFS,
        code: Code,
    ) -> Obj {
        let bind = field(monad.as_obj(), 1);
        let k = norm_code_lam_0_pap(bx(pu as u8 != 0), bx(t), code.into_obj(), lift.into_obj());
        app(&bind, vec![e(), e(), get_subst.into_obj(), k.into_obj()])
    }

    /// `normCode._redArg._lam_0 pu t code lift s`: `liftM (normCodeImp code s)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.normCode._redArg._lam_0", boxed)]
    pub fn norm_code_lam_0(pu: u8, t: u8, code: Obj, lift: Obj, s: Obj) -> Obj {
        let x = norm_code_imp_pap(Obj::boxed(pu as usize), Obj::boxed(t as usize), code, s);
        app(&lift, vec![e(), x.into_obj()])
    }

    lean_obj::import! {
        pap fn eio_pure_pap(e1: Obj, e2: Obj, a: Obj) -> Closure = "l_instMonadEIO___aux__5___boxed" / 4;
        pap fn cache_replay_pap(beq: Obj, hash: Obj, inh: Obj) -> Closure = "l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1___boxed" / 7;
        pap fn cache_replay_step_pap(beq: Obj, hash: Obj, map: Obj, inh: Obj) -> Closure = "l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___boxed" / 6;
        pap fn cache_insert_lam_0_pap(a: Obj, beq: Obj, hash: Obj, b: Obj) -> Closure = "l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___lam__0" / 5;
    }

    crate::static_name! {
        CACHE_EXTENSION_REGISTER = "Lean.Compiler.LCNF.CacheExtension.register";
    }

    type PHashMap = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Obj, Obj>;

    /// `([], {})`: a cache extension's initial state.
    fn cache_empty() -> Obj {
        use slean_rt::containers::PersistentHashMapExt as _;
        // The empty map (its shape is the same for any key and value types).
        let empty =
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Expr, Name>::empty();
        Obj::new_ctor(
            0,
            [lean_types::List::<Obj>::nil().into_obj(), empty.into_obj()],
            0,
        )
        .finish()
    }

    /// `CacheExtension.register`: an environment extension of `(List α × PHashMap α β)`, from
    /// `([], {})`, synchronous, replaying the entries a newer state added.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CacheExtension.register", erased = [0, 1], io, boxed, red_arg(x2, x3, x4, void), red_arg_boxed)]
    pub fn cache_extension_register(
        beq: BEq<Obj>,
        hash: Hashable<Obj>,
        inh: Inhabited<Obj>,
    ) -> Result<CacheExtension<Obj, Obj>, lean_types::init::system::io_error::Error> {
        use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
        let replay = cache_replay_pap(beq.into_obj(), hash.into_obj(), inh.into_obj());
        let ext = crate::env::environment::register_env_extension(
            eio_pure_pap(e(), e(), cache_empty()).into_obj(),
            lean_types::Option::some(replay.into_obj()),
            AsyncMode::sync(),
            CACHE_EXTENSION_REGISTER.get().clone(),
            false,
            false,
        )?;
        Ok(CacheExtension::from_obj(ext.into_obj()))
    }

    /// `CacheExtension.register._redArg._lam_1 … oldState newState _ s`: the entries `newState`
    /// added after `oldState`, added to `s`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CacheExtension.register._redArg._lam_1", boxed)]
    pub fn cache_extension_register_lam_1(
        beq: Obj,
        hash: Obj,
        inh: Obj,
        old_state: &Obj,
        new_state: Obj,
        _new_entries: &Obj,
        s: Obj,
    ) -> Obj {
        let (new_list, new_map) = (field(&new_state, 0), field(&new_state, 1));
        let old_list = field(old_state, 0);
        let step = cache_replay_step_pap(beq, hash, new_map, inh).into_obj();
        let entries = crate::env::environment::take_new_entries(
            lean_types::List::<Obj>::from_obj(new_list),
            lean_types::List::<Obj>::cast_ref(&old_list),
        );
        let mut s = s;
        for x in entries.iter() {
            s = app(&step, vec![s, x.clone()]);
        }
        s
    }

    /// `CacheExtension.register._redArg._lam_0 beq hash newMap inh s e`:
    /// `(e :: s.1, s.2.insert e (newMap.find! e))`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CacheExtension.register._redArg._lam_0", boxed)]
    pub fn cache_extension_register_lam_0(
        beq: Obj,
        hash: Obj,
        new_map: &Obj,
        inh: &Obj,
        s: Obj,
        x: Obj,
    ) -> Obj {
        use lean_types::prelude::*;
        let (beq, hash) = (BEq::<Obj>::from_obj(beq), Hashable::<Obj>::from_obj(hash));
        let found = crate::data::data::persistent_hash_map::find_q(
            beq.clone(),
            hash.clone(),
            PHashMap::cast_ref(new_map),
            x.clone(),
        );
        let v = match found.get() {
            Some(v) => v.clone(),
            None => lean_types::externs::init::prelude::panic_core(
                Inhabited::<Obj>::cast_ref(inh),
                LString::new(
                    "PANIC at Lean.PersistentHashMap.find! Lean.Data.PersistentHashMap:178:14: key is not in the map",
                ),
            ),
        };
        let list = Obj::new_ctor(1, [x.clone(), field(&s, 0)], 0).finish();
        let map = crate::data::data::persistent_hash_map::insert(
            beq,
            hash,
            PHashMap::from_obj(field(&s, 1)),
            x,
            v,
        );
        Obj::new_ctor(0, [list, map.into_obj()], 0).finish()
    }

    /// `CacheExtension.insert ext a b`: `modifyEnv (ext.modifyState · fun ⟨as, m⟩ => (a :: as,
    /// m.insert a b))`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CacheExtension.insert", erased = [0, 1], boxed, red_arg(x2, x3, x5, x6, x7, x9 borrowed, void), red_arg_boxed)]
    pub fn cache_extension_insert(
        m: &mut CoreM<'_>,
        beq: BEq<Obj>,
        hash: Hashable<Obj>,
        _inh: &Inhabited<Obj>,
        ext: CacheExtension<Obj, Obj>,
        a: Obj,
        b: Obj,
    ) -> Res<()> {
        use lean_types::lean::environment::{EnvExtension, EnvExtensionApi as _};
        let ext = EnvExtension::<Obj>::from_obj(ext.into_obj());
        let f = cache_insert_lam_0_pap(a, beq.into_obj(), hash.into_obj(), b).into_obj();
        m.modify_env(|env| {
            let env = if lean_types::lean::environment::EnvExtensionApi::log_writes(&ext) {
                crate::env::environment::panic_unlogged_write(ext.clone(), &env)
            } else {
                env
            };
            crate::env::environment::modify_state_core(
                ext.clone(),
                env,
                f,
                &ext.async_mode().clone(),
                Name::anonymous(),
                true,
            )
        });
        Ok(())
    }

    /// `CacheExtension.insert._redArg._lam_0 a beq hash b s`: `(a :: s.1, s.2.insert a b)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CacheExtension.insert._redArg._lam_0")]
    pub fn cache_extension_insert_lam_0(a: Obj, beq: Obj, hash: Obj, b: Obj, s: Obj) -> Obj {
        let list = Obj::new_ctor(1, [a.clone(), field(&s, 0)], 0).finish();
        let map = crate::data::data::persistent_hash_map::insert(
            BEq::<Obj>::from_obj(beq),
            Hashable::<Obj>::from_obj(hash),
            PHashMap::from_obj(field(&s, 1)),
            a,
            b,
        );
        Obj::new_ctor(0, [list, map.into_obj()], 0).finish()
    }

    /// `CacheExtension.find? ext a`: `(ext.getState (← getEnv)).2.find? a`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CacheExtension.find?", erased = [0, 1], boxed, red_arg(x2, x3, x5 borrowed, x6, x8 borrowed, void), red_arg_boxed)]
    pub fn cache_extension_find_q(
        m: &mut CoreM<'_>,
        beq: BEq<Obj>,
        hash: Hashable<Obj>,
        _inh: &Inhabited<Obj>,
        ext: &CacheExtension<Obj, Obj>,
        a: Obj,
    ) -> Res<lean_types::Option<Obj>> {
        use lean_types::lean::environment::{EnvExtension, EnvExtensionApi as _};
        use lean_types::prelude::*;
        let ext = EnvExtension::<Obj>::cast_ref(ext.as_obj());
        let s = crate::env::environment::get_state_unsafe(
            &Inhabited::mk(cache_empty()),
            ext,
            m.env(),
            &ext.async_mode().clone(),
            Name::anonymous(),
            false,
        );
        Ok(crate::data::data::persistent_hash_map::find_q(
            beq,
            hash,
            PHashMap::cast_ref(&field(&s, 1)),
            a,
        ))
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "compiler_m_ports/derived.rs"]
pub mod derived;
