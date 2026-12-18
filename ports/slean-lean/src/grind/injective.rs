//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Injective.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): `[grind inj]` theorems (`Function.Injective f`), indexed by
//! the constant function symbols of `f`.
//!
//! Safe code over MetaM and lean-types views.

use crate::core::rt::message::indent_expr;
use crate::grind::handles::Res;
use crate::m;
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::head_index::{HeadIndex, HeadIndexApi};
use lean_types::lean::meta::tactic::grind::e_match_theorem::PatternArgKind;
use lean_types::lean::meta::tactic::grind::extension::{
    Entry, EntryApi, InjectiveTheorem, InjectiveTheoremApi,
};
use lean_types::lean::meta::tactic::grind::theorems::{Origin, OriginApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

crate::name! {
    FUNCTION_INJECTIVE = "Function.Injective",
    CLS_INJ = "grind.inj",
}

fn throw_meta<T>(m: &mut MetaM<'_>, msg: lean_types::lean::message::MessageData) -> Res<T> {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
    let r = m.inner().ref_();
    let msg = m.add_message_context(msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `getSymbols.go e` (private): the constant heads of `e`'s applications, through the relevant
/// and type-former arguments.
fn collect_go(m: &mut MetaM<'_>, e: &Expr, names: &mut Vec<Name>) -> Res<()> {
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(());
    }
    let (f, args) = app_fn_args(e);
    if let ExprView::Const { decl_name, .. } = f.view() {
        names.push(decl_name.clone());
    }
    let kinds =
        crate::grind::emt_collect::get_pattern_arg_kinds(m, f.clone(), Nat::small(args.len()))?;
    for (i, arg) in args.iter().enumerate() {
        let kind = kinds.get(i).map_or(PatternArgKind::Relevant, |k| k.get());
        if matches!(kind, PatternArgKind::Relevant | PatternArgKind::TypeFormer) {
            collect_go(m, arg, names)?;
        }
    }
    Ok(())
}

/// `e.getAppFn` and `e.getAppArgs`.
fn app_fn_args(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut f = e.clone();
    let mut args = Vec::new();
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        let next = r#fn.clone();
        f = next;
    }
    args.reverse();
    (f, args)
}

/// `getSymbols proof hasUniverses` (private): the constant symbols of `f` in the proof's
/// conclusion `Function.Injective f`, in `NameSet` order (`Name.quickCmp`).
fn get_symbols(m: &mut MetaM<'_>, proof: &Expr, has_universes: bool) -> Res<List<HeadIndex>> {
    let ty = m.infer_type(proof.clone())?;
    m.forall_telescope(ty, false, |m, xs, ty| {
        if !is_app_of_arity(&ty, FUNCTION_INJECTIVE.get(), 3) {
            return throw_meta(
                m,
                m!(
                    "invalid `[grind inj]` theorem, resulting type is not of the form `Function.Injective <fun>`",
                    indent_expr(&ty)
                ),
            );
        }
        if xs.is_empty() && has_universes {
            return throw_meta(
                m,
                m!(
                    "invalid `[grind inj]` theorem, theorem has universe levels, but no hypotheses",
                    indent_expr(&ty)
                ),
            );
        }
        let arg = match ty.view() {
            ExprView::App { arg, .. } => arg.clone(),
            _ => ty.clone(),
        };
        let f = crate::data::vocab::expr3::eta(arg);
        let mut names = Vec::new();
        if let ExprView::Const { decl_name, .. } = f.view() {
            names.push(decl_name.clone());
        } else {
            collect_go(m, &f, &mut names)?;
        }
        names.sort_by(slean_rt::containers::name::quick_cmp);
        names.dedup_by(|a, b| slean_rt::containers::name::quick_cmp(a, b) == std::cmp::Ordering::Equal);
        if names.is_empty() {
            return throw_meta(
                m,
                m!(
                    "invalid `[grind inj]` theorem, injective function must use at least one constant function symbol",
                    indent_expr(&f)
                ),
            );
        }
        Ok(List::from_vec(names.into_iter().map(HeadIndex::r#const).collect()))
    })
}

fn is_app_of_arity(e: &Expr, n: &Name, arity: usize) -> bool {
    let (f, args) = app_fn_args(e);
    args.len() == arity && matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `symbolsToNames s` (private).
fn symbols_to_names(s: &List<HeadIndex>) -> Vec<Name> {
    s.iter()
        .map(|h| match h.view() {
            lean_types::lean::head_index::HeadIndexView::Const { const_name } => const_name.clone(),
            _ => Name::anonymous(),
        })
        .collect()
}

/// `mkInjectiveTheorem declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkInjectiveTheorem", boxed)]
pub fn mk_injective_theorem(m: &mut MetaM<'_>, decl_name: Name) -> Res<InjectiveTheorem> {
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let proof = crate::grind::theorems::get_proof_for_decl(m, decl_name.clone())?;
    let has_universes = !matches!(
        crate::data::vocab::declaration::level_params(&info).view(),
        lean_types::containers::ListView::Nil
    );
    let symbols = get_symbols(m, &proof, has_universes)?;
    let names = symbols_to_names(&symbols);
    let dn = decl_name.clone();
    crate::core::rt::trace::trace(m, CLS_INJ.get(), move || {
        m!(
            crate::core::rt::message::of_name(&dn),
            ": ",
            crate::core::rt::message::of_list(List::from_vec(
                names
                    .iter()
                    .map(crate::core::rt::message::of_name)
                    .collect()
            ))
        )
    })?;
    Ok(InjectiveTheorem::mk(
        LArray::new(),
        proof,
        symbols,
        Origin::decl(decl_name),
    ))
}

/// `Extension.addInjectiveAttr ext declName attrKind`.
#[lean_obj::lean_export("Lean.Meta.Grind.Extension.addInjectiveAttr", boxed, repr(x2 = u8))]
pub fn extension_add_injective_attr(
    m: &mut MetaM<'_>,
    ext: lean_obj::Obj,
    decl_name: Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    let thm = mk_injective_theorem(m, decl_name)?;
    crate::grind::handles::scoped_env_extension_add(
        m,
        &ext,
        Entry::inj(thm).into_obj(),
        attr_kind,
    )?;
    Ok(())
}
