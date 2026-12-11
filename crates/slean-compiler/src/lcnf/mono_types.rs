//! Port of `Lean.Compiler.LCNF.MonoTypes` (`src/Lean/Compiler/LCNF/MonoTypes.lean`): `toMonoType`,
//! base phase types to mono phase types (arrows and constants, no dependencies or universes).
//! `erasedExpr`/`anyExpr` are Lean's own objects.

use lean_calls::lean::compiler::lcnf::types::{ANY_EXPR, ERASED_EXPR};
use lean_obj::LArray;
use lean_types::List;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// Whether `n` is the one-component name `s`.
pub(crate) fn name_is1(n: &Name, s: &str) -> bool {
    match n.view() {
        NameView::Str { pre, str } => {
            str.as_str() == s && matches!(pre.view(), NameView::Anonymous)
        }
        _ => false,
    }
}

/// `e matches .const n _`.
fn is_const_of(e: &Expr, s: &str) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if name_is1(decl_name, s))
}

/// `getParamTypes`.
fn get_param_types(mut ty: &Expr) -> Vec<Expr> {
    let mut r = Vec::new();
    while let ExprView::ForallE {
        binder_type, body, ..
    } = ty.view()
    {
        r.push(binder_type.clone());
        ty = body;
    }
    r
}

fn head_beta(e: &Expr) -> Expr {
    lean_calls::lean::expr::head_beta(e.clone())
}

fn instantiate1(e: &Expr, v: &Expr) -> Expr {
    lean_calls::lean::expr::instantiate1(e, v)
}

/// `toMonoType`.
pub(crate) fn to_mono_type(m: &mut CoreM<'_>, ty: &Expr) -> Res<Expr> {
    let ty = head_beta(ty);
    match ty.view() {
        ExprView::Const { .. } => visit_app(m, &ty, &[]),
        ExprView::App { .. } => {
            // `withApp`.
            let mut args = Vec::new();
            let mut f = &ty;
            while let ExprView::App { r#fn, arg } = f.view() {
                args.push(arg.clone());
                f = r#fn;
            }
            args.reverse();
            let f = f.clone();
            visit_app(m, &f, &args)
        }
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let mono_b = to_mono_type(m, &instantiate1(body, ANY_EXPR.get()))?;
            if is_const_of(&mono_b, "lcErased") {
                return Ok(ERASED_EXPR.get().clone());
            }
            let d = to_mono_type(m, binder_type)?;
            Ok(Expr::forall_e(binder_name.clone(), d, mono_b, binder_info))
        }
        ExprView::Sort { .. } => Ok(ERASED_EXPR.get().clone()),
        ExprView::Mdata { data_0, expr } => {
            let b = to_mono_type(m, expr)?;
            Ok(Expr::mdata(data_0.clone(), b))
        }
        _ => Ok(ANY_EXPR.get().clone()),
    }
}

/// `toMonoType.visitApp`.
fn visit_app(m: &mut CoreM<'_>, f: &Expr, args: &[Expr]) -> Res<Expr> {
    let ExprView::Const { decl_name, us } = f.view() else {
        return Ok(ANY_EXPR.get().clone());
    };
    if name_is1(decl_name, "lcErased") {
        return Ok(ERASED_EXPR.get().clone());
    }
    if name_is1(decl_name, "lcAny") {
        return Ok(ANY_EXPR.get().clone());
    }
    if let Some(info) =
        lean_calls::lean::compiler::lcnf::mono_types::has_trivial_structure_q(m, decl_name.clone())?
            .get()
            .cloned()
    {
        let ctor_type = lean_calls::lean::compiler::lcnf::base_types::get_other_decl_base_type(
            m,
            info.ctor_name().clone(),
            List::nil(),
        )?;
        let num_params = info
            .num_params()
            .to_u64()
            .map_or(usize::MAX, |n| n as usize);
        let ps: LArray<Expr> = args.iter().take(num_params).cloned().collect();
        let inst = lean_calls::lean::compiler::lcnf::types::instantiate_forall(m, ctor_type, &ps)?;
        let field_idx = info.field_idx().to_u64().map_or(usize::MAX, |n| n as usize);
        let field_ty = get_param_types(&inst)
            .into_iter()
            .nth(field_idx)
            .expect("toMonoType: the trivial structure's field type");
        return to_mono_type(m, &field_ty);
    }
    let mut result = Expr::r#const(decl_name.clone(), List::nil());
    let mut ty = lean_calls::lean::compiler::lcnf::base_types::get_other_decl_base_type(
        m,
        decl_name.clone(),
        us.clone(),
    )?;
    if is_const_of(&ty, "lcErased") {
        return Ok(ERASED_EXPR.get().clone());
    }
    for arg in args {
        let ty_hb = head_beta(&ty);
        let ExprView::ForallE {
            binder_type: d,
            body: b,
            ..
        } = ty_hb.view()
        else {
            unreachable!("toMonoType: an argument beyond the type's arrows");
        };
        let arg = head_beta(arg);
        let new_arg = if is_const_of(d, "lcErased") || matches!(d.view(), ExprView::Sort { .. }) {
            to_mono_type(m, &arg)?
        } else {
            ANY_EXPR.get().clone()
        };
        result = Expr::app(result, new_arg);
        ty = instantiate1(b, &arg);
    }
    Ok(result)
}

/// `Lean.Compiler.LCNF.toMonoType`.
pub fn to_mono_type_entry(m: &mut CoreM<'_>, ty: Expr) -> Res<Expr> {
    to_mono_type(m, &ty)
}

/// `Lean.Compiler.LCNF.getParamTypes type`: the binder types of `type`'s leading `forallE`s.
pub fn get_param_types_entry(ty: Expr) -> LArray<Expr> {
    LArray::from_vec(get_param_types(&ty))
}

/// `getParamTypes.go type r`: `r` with the binder types of `type`'s leading `forallE`s pushed.
pub fn get_param_types_go(ty: Expr, r: LArray<Expr>) -> LArray<Expr> {
    let mut v: Vec<Expr> = r.iter().cloned().collect();
    v.extend(get_param_types(&ty));
    LArray::from_vec(v)
}

/// `toMonoType.visitApp f args`.
pub fn to_mono_type_visit_app(m: &mut CoreM<'_>, f: Expr, args: LArray<Expr>) -> Res<Expr> {
    let args: Vec<Expr> = args.iter().cloned().collect();
    visit_app(m, &f, &args)
}

lean_obj::global! {
    /// `trivialStructureInfoExt : MapDeclarationExtension (Option TrivialStructureInfo)`.
    pub static TRIVIAL_STRUCTURE_INFO_EXT: lean_obj::Obj = "l___private_Lean_Compiler_LCNF_MonoTypes_0__Lean_Compiler_LCNF_trivialStructureInfoExt";
}

/// `hasTrivialStructure? declName` (lines 33–34): `Irrelevant.hasTrivialStructure?` over the
/// persisted `trivialStructureInfoExt`.
pub fn has_trivial_structure_q(
    m: &mut CoreM<'_>,
    decl_name: Name,
) -> Res<lean_types::Option<lean_types::lean::compiler::lcnf::irrelevant::TrivialStructureInfo>> {
    let ext = lean_types::lean::env_extension::MapDeclarationExtension::from_obj(
        TRIVIAL_STRUCTURE_INFO_EXT.get().clone(),
    );
    super::irrelevant::has_trivial_structure_q(m, &ext, &decl_name)
}
