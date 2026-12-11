//! Port entries of `Lean.Compiler.LCNF.CompilerM` (`src/Lean/Compiler/LCNF/CompilerM.lean`,
//! Copyright Lean FRO, Apache 2.0) on lean-obj's safe API: the compiler monad's local-context
//! queries, erasure, fresh declarations, in-place updates and the free-variable normalizer
//! (over `compiler_m.rs`' helpers).

use crate::lcnf::compiler_m::{
    FVarSubst, NormFVarResult, find_param, lctx_add_fun_decl, lctx_add_let_decl, lctx_add_param,
    mk_fresh_fvar_id, modify_lctx, next_idx, norm_code, throw_error,
};
use lean_containers::hash_map::HashMapExt;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, Code, CodeDecl, CodeDeclView, Decl, DeclApi as _, DeclValueView, FunDecl,
    FunDeclApi as _, LetDecl, LetDeclApi as _, LetValue, LetValueView, Param, ParamApi as _,
    Purity, SignatureApi as _,
};
use lean_types::lean::compiler::lcnf::compiler_m::{ContextApi as _, Phase, StateApi as _};
use lean_types::lean::compiler::lcnf::config_options::ConfigOptions;
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;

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
    let msg = slean_core::m!(what, f.name().clone());
    throw_error(m, msg)
}

/// `getType fvarId`.
pub fn get_type(m: &mut CompilerM<'_>, f: &FVarId) -> Res<Expr> {
    let pu = get_purity(m);
    let found = m.with_state(|s| {
        let l = s.lctx();
        let (lets, params, funs) = match pu {
            Purity::Pure => (l.let_decls_pure(), l.params_pure(), l.fun_decls_pure()),
            Purity::Impure => (
                l.let_decls_impure(),
                l.params_impure(),
                l.fun_decls_impure(),
            ),
        };
        if let Some(d) = lets.get(f) {
            Some(d.r#type().clone())
        } else if let Some(p) = params.get(f) {
            Some(p.r#type().clone())
        } else {
            funs.get(f).map(|d| d.r#type().clone())
        }
    });
    match found {
        Some(t) => Ok(t),
        None => unknown(m, "unknown free variable ", f),
    }
}

/// `getBinderName fvarId`.
pub fn get_binder_name(m: &mut CompilerM<'_>, f: &FVarId) -> Res<Name> {
    let pu = get_purity(m);
    let found = m.with_state(|s| {
        let l = s.lctx();
        let (lets, params, funs) = match pu {
            Purity::Pure => (l.let_decls_pure(), l.params_pure(), l.fun_decls_pure()),
            Purity::Impure => (
                l.let_decls_impure(),
                l.params_impure(),
                l.fun_decls_impure(),
            ),
        };
        if let Some(d) = lets.get(f) {
            Some(d.binder_name().clone())
        } else if let Some(p) = params.get(f) {
            Some(p.binder_name().clone())
        } else {
            funs.get(f).map(|d| d.binder_name().clone())
        }
    });
    match found {
        Some(n) => Ok(n),
        None => unknown(m, "unknown free variable ", f),
    }
}

/// `findLetDecl? fvarId`.
pub fn find_let_decl(m: &CompilerM<'_>, pu: Purity, f: &FVarId) -> Option<LetDecl> {
    m.with_state(|s| {
        let l = s.lctx();
        match pu {
            Purity::Pure => l.let_decls_pure().get(f).cloned(),
            Purity::Impure => l.let_decls_impure().get(f).cloned(),
        }
    })
}

/// `findFunDecl? fvarId`.
pub fn find_fun_decl(m: &CompilerM<'_>, pu: Purity, f: &FVarId) -> Option<FunDecl> {
    m.with_state(|s| {
        let l = s.lctx();
        match pu {
            Purity::Pure => l.fun_decls_pure().get(f).cloned(),
            Purity::Impure => l.fun_decls_impure().get(f).cloned(),
        }
    })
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
        lean_calls::lean::environment::environment_find_q_(env, decl_name.clone(), false)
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
            modify_lctx(m, |l| crate::lcnf::l_ctx::erase_let_decl(l, pu, &decl))
        }
        CodeDeclView::Jp { decl } | CodeDeclView::Fun { decl, .. } => {
            let decl = decl.clone();
            modify_lctx(m, |l| {
                crate::lcnf::l_ctx::erase_fun_decl(l, pu, &decl, true)
            })
        }
        _ => {}
    }
}

/// `eraseDecl decl`.
pub fn erase_decl(m: &mut CompilerM<'_>, pu: Purity, d: &Decl) {
    let ps = d.to_signature().params().clone();
    modify_lctx(m, |l| crate::lcnf::l_ctx::erase_params(l, pu, &ps));
    if let DeclValueView::Code { code } = d.value().view() {
        let code = code.clone();
        modify_lctx(m, |l| crate::lcnf::l_ctx::erase_code(pu, &code, l));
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
    modify_lctx(m, |l| lctx_add_param(l, pu, p2));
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
    modify_lctx(m, |l| lctx_add_let_decl(l, pu, d2));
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
    modify_lctx(m, |l| lctx_add_fun_decl(l, pu, d2));
    d
}

/// `mkLetDeclErased`.
pub fn mk_let_decl_erased(m: &mut CompilerM<'_>, pu: Purity) -> LetDecl {
    let n = mk_fresh_binder_name(m, name1("_x"));
    mk_let_decl(
        m,
        pu,
        n,
        crate::lcnf::types::erased_expr(),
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
    modify_lctx(m, |l| lctx_add_param(l, pu, p2));
    p
}

/// `Param.updateBorrow p borrow` (`updateParamBorrowImp`).
pub fn update_param_borrow(m: &mut CompilerM<'_>, pu: Purity, p: Param, borrow: bool) -> Param {
    if borrow == p.borrow() {
        return p;
    }
    let p = p.with_borrow(borrow);
    let p2 = p.clone();
    modify_lctx(m, |l| lctx_add_param(l, pu, p2));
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
    modify_lctx(m, |l| lctx_add_let_decl(l, pu, d2));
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
    modify_lctx(m, |l| lctx_add_fun_decl(l, pu, d2));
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
    pub fn phase_to_purity(p: Phase) -> Purity {
        super::phase_to_purity(p)
    }
    /// `getPhase`.
    pub fn get_phase(m: &mut CompilerM<'_>) -> Res<Phase> {
        Ok(super::get_phase(m))
    }
    /// `getPurity`.
    pub fn get_purity(m: &mut CompilerM<'_>) -> Res<Purity> {
        Ok(super::get_purity(m))
    }
    /// `inBasePhase`.
    pub fn in_base_phase(m: &mut CompilerM<'_>) -> Res<bool> {
        Ok(super::get_phase(m) as u8 == 0)
    }
    /// `getType`.
    pub fn get_type(m: &mut CompilerM<'_>, f: FVarId) -> Res<Expr> {
        super::get_type(m, &f)
    }
    /// `getBinderName`.
    pub fn get_binder_name(m: &mut CompilerM<'_>, f: FVarId) -> Res<Name> {
        super::get_binder_name(m, &f)
    }
    /// `findParam?`.
    pub fn find_param_q(
        m: &mut CompilerM<'_>,
        pu: Purity,
        f: &FVarId,
    ) -> Res<lean_types::Option<Param>> {
        Ok(opt(find_param(m, pu, f)))
    }
    /// `findLetDecl?`.
    pub fn find_let_decl_q(
        m: &mut CompilerM<'_>,
        pu: Purity,
        f: &FVarId,
    ) -> Res<lean_types::Option<LetDecl>> {
        Ok(opt(super::find_let_decl(m, pu, f)))
    }
    /// `findFunDecl?`.
    pub fn find_fun_decl_q(
        m: &mut CompilerM<'_>,
        pu: Purity,
        f: &FVarId,
    ) -> Res<lean_types::Option<FunDecl>> {
        Ok(opt(super::find_fun_decl(m, pu, f)))
    }
    /// `findLetValue?`.
    pub fn find_let_value_q(
        m: &mut CompilerM<'_>,
        pu: Purity,
        f: &FVarId,
    ) -> Res<lean_types::Option<LetValue>> {
        Ok(opt(super::find_let_value(m, pu, f)))
    }
    /// `isConstructorApp` (at `.pure`, as its compiled code resolves `findLetValue?`).
    pub fn is_constructor_app(m: &mut CompilerM<'_>, f: &FVarId) -> Res<bool> {
        Ok(super::is_constructor_app(m, Purity::Pure, f))
    }
    /// `Arg.isConstructorApp`.
    pub fn arg_is_constructor_app(m: &mut CompilerM<'_>, _pu: Purity, a: &Arg) -> Res<bool> {
        Ok(match a.view() {
            ArgView::Fvar { fvar_id } => super::is_constructor_app(m, Purity::Pure, fvar_id),
            _ => false,
        })
    }
    /// `getParam`.
    pub fn get_param(m: &mut CompilerM<'_>, pu: Purity, f: FVarId) -> Res<Param> {
        super::get_param(m, pu, &f)
    }
    /// `getLetDecl`.
    pub fn get_let_decl(m: &mut CompilerM<'_>, pu: Purity, f: FVarId) -> Res<LetDecl> {
        super::get_let_decl(m, pu, &f)
    }
    /// `getFunDecl`.
    pub fn get_fun_decl(m: &mut CompilerM<'_>, pu: Purity, f: FVarId) -> Res<FunDecl> {
        super::get_fun_decl(m, pu, &f)
    }
    /// `eraseLetDecl`.
    pub fn erase_let_decl(m: &mut CompilerM<'_>, pu: Purity, d: &LetDecl) -> Res<()> {
        let d = d.clone();
        modify_lctx(m, |l| crate::lcnf::l_ctx::erase_let_decl(l, pu, &d));
        Ok(())
    }
    /// `eraseFunDecl`.
    pub fn erase_fun_decl(
        m: &mut CompilerM<'_>,
        pu: Purity,
        d: &FunDecl,
        recursive: bool,
    ) -> Res<()> {
        let d = d.clone();
        modify_lctx(m, |l| {
            crate::lcnf::l_ctx::erase_fun_decl(l, pu, &d, recursive)
        });
        Ok(())
    }
    /// `eraseCode`.
    pub fn erase_code(m: &mut CompilerM<'_>, pu: Purity, c: &Code) -> Res<()> {
        let c = c.clone();
        modify_lctx(m, |l| crate::lcnf::l_ctx::erase_code(pu, &c, l));
        Ok(())
    }
    /// `eraseParam`.
    pub fn erase_param(m: &mut CompilerM<'_>, pu: Purity, p: &Param) -> Res<()> {
        let p = p.clone();
        modify_lctx(m, |l| crate::lcnf::l_ctx::erase_param(l, pu, &p));
        Ok(())
    }
    /// `eraseParams`.
    pub fn erase_params(m: &mut CompilerM<'_>, pu: Purity, ps: &LArray<Param>) -> Res<()> {
        let ps = ps.clone();
        modify_lctx(m, |l| crate::lcnf::l_ctx::erase_params(l, pu, &ps));
        Ok(())
    }
    /// `eraseCodeDecl`.
    pub fn erase_code_decl(m: &mut CompilerM<'_>, pu: Purity, d: &CodeDecl) -> Res<()> {
        super::erase_code_decl(m, pu, d);
        Ok(())
    }
    /// `eraseCodeDecls`.
    pub fn erase_code_decls(m: &mut CompilerM<'_>, pu: Purity, ds: &LArray<CodeDecl>) -> Res<()> {
        for d in ds.iter() {
            super::erase_code_decl(m, pu, d);
        }
        Ok(())
    }
    /// `eraseDecl`.
    pub fn erase_decl(m: &mut CompilerM<'_>, pu: Purity, d: Decl) -> Res<()> {
        super::erase_decl(m, pu, &d);
        Ok(())
    }
    /// `Decl.erase decl`: `eraseDecl decl`.
    pub fn decl_erase(m: &mut CompilerM<'_>, pu: Purity, d: Decl) -> Res<()> {
        super::erase_decl(m, pu, &d);
        Ok(())
    }
    /// `mkAuxParam type borrow`: `mkParam (← mkFreshBinderName `_y) type borrow`.
    pub fn mk_aux_param(m: &mut CompilerM<'_>, pu: Purity, ty: Expr, borrow: bool) -> Res<Param> {
        let n = super::mk_fresh_binder_name(m, name1("_y"));
        Ok(super::mk_param(m, pu, n, ty, borrow))
    }
    /// `Phase.ofNat n`: the constructor at index `n`, the last one for any larger index.
    pub fn phase_of_nat(n: &lean_obj::Nat) -> Phase {
        match n.to_u64() {
            Some(0) => Phase::Base,
            Some(1) => Phase::Mono,
            _ => Phase::Impure,
        }
    }
    /// `normExprImp.go`.
    pub fn norm_expr_imp_go(_pu: Purity, s: &Obj, translator: bool, e: Expr) -> Expr {
        crate::lcnf::compiler_m::norm_expr_go(&subst(s), &e, translator)
    }
    /// `normExprImp.goApp`.
    pub fn norm_expr_imp_go_app(_pu: Purity, s: &Obj, translator: bool, e: Expr) -> Expr {
        crate::lcnf::compiler_m::norm_expr_go_app(&subst(s), &e, translator)
    }
    /// `normExprImp`.
    pub fn norm_expr_imp(_pu: Purity, s: &Obj, e: Expr, translator: bool) -> Expr {
        crate::lcnf::compiler_m::norm_expr_imp(&subst(s), &e, translator)
    }
    /// `normFVarImp`.
    pub fn norm_fvar_imp(
        _pu: Purity,
        s: &Obj,
        f: FVarId,
        translator: bool,
    ) -> lean_types::lean::compiler::lcnf::compiler_m::NormFVarResult {
        lean_types::lean::compiler::lcnf::compiler_m::NormFVarResult::from_obj(
            norm_fvar_result_obj(crate::lcnf::compiler_m::norm_fvar_imp(
                &subst(s),
                &f,
                translator,
            )),
        )
    }
    /// `normArgImp`.
    pub fn norm_arg_imp(_pu: Purity, s: &Obj, a: Arg, translator: bool) -> Arg {
        crate::lcnf::compiler_m::norm_arg_imp(&subst(s), &a, translator)
    }
    /// `normArgsImp`.
    pub fn norm_args_imp(_pu: Purity, s: &Obj, args: LArray<Arg>, translator: bool) -> LArray<Arg> {
        crate::lcnf::compiler_m::norm_args_imp(&subst(s), &args, translator)
    }
    /// `normLetValueImp`.
    pub fn norm_let_value_imp(_pu: Purity, s: &Obj, v: LetValue, translator: bool) -> LetValue {
        crate::lcnf::compiler_m::norm_let_value_imp(&subst(s), &v, translator)
    }
    /// `mkFreshBinderName`.
    pub fn mk_fresh_binder_name(m: &mut CompilerM<'_>, binder_name: Name) -> Res<Name> {
        Ok(super::mk_fresh_binder_name(m, binder_name))
    }
    /// `ensureNotAnonymous`.
    pub fn ensure_not_anonymous(m: &mut CompilerM<'_>, binder_name: Name, base: Name) -> Res<Name> {
        Ok(super::ensure_not_anonymous(m, binder_name, base))
    }
    /// `mkParam`.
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
    pub fn mk_let_decl_erased(m: &mut CompilerM<'_>, pu: Purity) -> Res<LetDecl> {
        Ok(super::mk_let_decl_erased(m, pu))
    }
    /// `mkReturnErased`.
    pub fn mk_return_erased(m: &mut CompilerM<'_>, pu: Purity) -> Res<Code> {
        Ok(super::mk_return_erased(m, pu))
    }
    /// `updateParamImp`.
    pub fn update_param_imp(m: &mut CompilerM<'_>, pu: Purity, p: Param, ty: Expr) -> Res<Param> {
        Ok(super::update_param(m, pu, p, ty))
    }
    /// `updateParamBorrowImp`.
    pub fn update_param_borrow_imp(
        m: &mut CompilerM<'_>,
        pu: Purity,
        p: Param,
        borrow: bool,
    ) -> Res<Param> {
        Ok(super::update_param_borrow(m, pu, p, borrow))
    }
    /// `updateLetDeclImp`.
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
    pub fn replace_expr_fvars(
        m: &mut CompilerM<'_>,
        _pu: Purity,
        e: Expr,
        s: &Obj,
        translator: bool,
    ) -> Res<Expr> {
        let _ = m;
        Ok(crate::lcnf::compiler_m::norm_expr_imp(
            &subst(s),
            &e,
            translator,
        ))
    }
    /// `replaceFVars`.
    pub fn replace_fvars(
        m: &mut CompilerM<'_>,
        _pu: Purity,
        code: Code,
        s: &Obj,
        translator: bool,
    ) -> Res<Code> {
        norm_code(m, &subst(s), &code, translator)
    }
    /// `mkFreshJpName`.
    pub fn mk_fresh_jp_name(m: &mut CompilerM<'_>) -> Res<Name> {
        Ok(super::mk_fresh_jp_name(m))
    }
    /// `getConfig`.
    pub fn get_config(m: &mut CompilerM<'_>) -> Res<ConfigOptions> {
        Ok(super::get_config(m))
    }
}
