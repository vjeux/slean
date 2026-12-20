//! `Lean.Meta.Tactic.Symm` (`Lean/Meta/Tactic/Symm.lean`): `@[symm]` lemmas applied to terms and
//! goals (`Expr.getSymmLems`, `Expr.applySymm`, `MVarId.applySymm`, `MVarId.applySymmAt`,
//! `MVarId.symmSaturate`).

use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{get_tag, get_type, set_tag, throw_error};

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

/// `tgt.getSymmLems`: the `@[symm]` lemmas for the relation of `tgt : r a b`.
pub fn get_symm_lems(m: &mut MetaM<'_>, tgt: &Expr) -> MetaResult<Vec<Name>> {
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi};
    type Tree = lean_types::lean::meta::discr_tree::types::DiscrTree<Name>;
    let rel = match tgt.view() {
        ExprView::App { r#fn, .. } => match r#fn.view() {
            ExprView::App { r#fn: rel, .. } => Some(rel.clone()),
            _ => None,
        },
        _ => None,
    };
    let Some(rel) = rel else {
        let msg = m!(
            "Symmetry lemmas only apply to binary relations, not",
            indent_expr(tgt)
        );
        return throw_error(m, msg);
    };
    let ext: ScopedEnvExtension<lean_obj::Obj, lean_obj::Obj, Tree> = ScopedEnvExtension::from_obj(
        crate::lean_globals::lean::meta::tactic::symm::SYMM_EXT
            .get()
            .clone(),
    );
    let inh = ::lean_obj::retype(crate::meta::discr_tree::basic::exports::inst_inhabited());
    let async_mode = ext.ext().to_env_extension().async_mode();
    let tree: Tree =
        crate::env::typed::scoped_ext_get_state(&inh, &ext, m.env(), async_mode, false);
    Ok(crate::meta::discr_tree::main::get_match(m, &tree, rel)?
        .iter()
        .cloned()
        .collect())
}

fn no_lemma_error<T>(m: &mut MetaM<'_>, tgt: &Expr) -> MetaResult<T> {
    let note = crate::data::vocab::message::message_note(m!(
        "Additional symmetry lemmas can be registered using the `[symm]` attribute"
    ));
    let msg = calls::message_append(
        m!("No applicable symmetry lemma found for", indent_expr(tgt)),
        note,
    );
    throw_error(m, msg)
}

/// `lems.toList.firstM act <|> throwError …`: MetaM's `<|>` restores the state between
/// alternatives.
fn first_m<R>(
    m: &mut MetaM<'_>,
    lems: &[Name],
    tgt: &Expr,
    mut act: impl FnMut(&mut MetaM<'_>, &Name) -> MetaResult<R>,
) -> MetaResult<R> {
    for lem in lems {
        let s = m.save_state()?;
        // `Meta.orElse`: `try x catch _ => restoreState s; y` (`Core.tryCatch`).
        let r = lean_obj::except::try_catch(
            m,
            |m| act(m, lem).map(Some),
            |m, _| {
                m.restore(&s)?;
                Ok(None)
            },
        )?;
        if let Some(r) = r {
            return Ok(r);
        }
    }
    // `firstM` on an empty list is `failure`; the outer `<|>` restores and throws the message.
    no_lemma_error(m, tgt)
}

fn failure<T>(m: &mut MetaM<'_>) -> MetaResult<T> {
    throw_error(m, calls::string_to_message_data("failed"))
}

fn throw_invalid_symm_lemma<T>(m: &mut MetaM<'_>, lem: &Name) -> MetaResult<T> {
    throw_error(
        m,
        m!(
            "Invalid symmetry lemma `",
            crate::data::vocab::message_format::of_const_name_port(lem.clone(), false),
            "`. (Please report this issue.)"
        ),
    )
}

fn postprocess_symm_args(
    m: &mut MetaM<'_>,
    lem: &Name,
    g_q: Option<&MVarId>,
    xs: &[Expr],
    bis: &[lean_types::lean::expr::BinderInfo],
) -> MetaResult<Option<lean_types::lean::message::MessageData>> {
    let tactic_name = crate::core::rt::names::name(&["symm"]);
    let dummy_g = MVarId::mk(Name::anonymous());
    let g_ref = g_q.unwrap_or(&dummy_g);
    let synth_err = lean_obj::except::try_catch(
        m,
        |m| {
            crate::meta::meta_tactic::apply::synth_app_instances(
                m,
                &tactic_name,
                g_ref,
                xs,
                bis,
                true,
                false,
            )?;
            Ok(None)
        },
        |_m, ex| {
            let ex_msg = crate::core::rt::imports::exception_to_message_data(ex);
            Ok(Some(m!(
                "Cannot apply symmetry lemma `",
                crate::data::vocab::message_format::of_const_name_port(lem.clone(), false),
                "`: ",
                ex_msg
            )))
        },
    )?;
    if synth_err.is_some() {
        return Ok(synth_err);
    }
    for x in xs {
        if let ExprView::Mvar { mvar_id } = x.view() {
            if m.get_expr_mvar_assignment(mvar_id).is_none() {
                return Ok(Some(m!(
                    "Cannot solve for all arguments of symmetry lemma `",
                    crate::data::vocab::message_format::of_const_name_port(lem.clone(), false),
                    "`."
                )));
            }
        }
    }
    Ok(None)
}

fn throw_symm_errors<T>(
    m: &mut MetaM<'_>,
    errors: Vec<lean_types::lean::message::MessageData>,
    tgt: &Expr,
) -> MetaResult<T> {
    if errors.is_empty() {
        let note = crate::data::vocab::message::message_note(m!(
            "Additional symmetry lemmas can be registered using the `[symm]` attribute"
        ));
        let msg = calls::message_append(
            m!("No applicable symmetry lemma found for", indent_expr(tgt)),
            note,
        );
        throw_error(m, msg)
    } else {
        let mut iter = errors.into_iter();
        let mut acc = iter.next().expect("non-empty");
        for e in iter {
            acc = calls::message_append(acc, m!("\n\n", e));
        }
        throw_error(m, acc)
    }
}

/// `e.applySymm`: a proof of `b ~ a` from `e : a ~ b` (Lean v4.38 `Lean/Meta/Tactic/Symm.lean`).
pub fn expr_apply_symm(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    expr_apply_symm_with(m, e, true)
}

pub fn expr_apply_symm_with(
    m: &mut MetaM<'_>,
    e: &Expr,
    synth_instances: bool,
) -> MetaResult<Expr> {
    let ty = m.infer_type(e.clone())?;
    let tgt = crate::data::vocab::expr2::cleanup_annotations(m.instantiate_mvars(ty));
    let lems = get_symm_lems(m, &tgt)?;
    let s = m.save_state()?;
    let mut errors = Vec::new();
    for lem in lems.iter() {
        m.restore(&s)?;
        let c = calls::mk_const_with_fresh_mvar_levels(m, lem.clone())?;
        let ct = m.infer_type(c.clone())?;
        let (xs, bis, _) = m.with_transparency(TransparencyMode::Reducible, |m| {
            calls::forall_meta_telescope_reducing(m, ct, None)
        })?;
        let Some(last) = xs.last() else {
            return throw_invalid_symm_lemma(m, lem);
        };
        let ExprView::Mvar { mvar_id: h } = last.view() else {
            return throw_invalid_symm_lemma(m, lem);
        };
        let h = h.clone();
        let h_ty = get_type(m, &h)?;
        if !m.is_def_eq(h_ty.clone(), tgt.clone())? {
            let mismatch = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                m,
                tgt.clone(),
                h_ty,
                lean_types::Option::none(),
                &lean_obj::LArray::new(),
            )?;
            let err = crate::core::rt::trace::TraceM::add_message_context(
                m,
                m!(
                    "Cannot apply symmetry lemma `",
                    crate::data::vocab::message_format::of_const_name_port(lem.clone(), false),
                    "`. Expression ",
                    mismatch
                ),
            )?;
            errors.push(err);
            continue;
        }
        calls::assign(m, &h, e.clone());
        if synth_instances {
            let n_init = xs.len().saturating_sub(1);
            if let Some(err) = postprocess_symm_args(m, lem, None, &xs[..n_init], &bis[..n_init])? {
                errors.push(crate::core::rt::trace::TraceM::add_message_context(m, err)?);
                continue;
            }
        }
        return Ok(m.instantiate_mvars(crate::tactic::expr_util::mk_app_n(c, xs)));
    }
    throw_symm_errors(m, errors, &tgt)
}

/// `g.applySymm`: `g : a ~ b` to a goal `b ~ a` (Lean v4.38 `Lean/Meta/Tactic/Symm.lean`).
pub fn mvar_apply_symm(m: &mut MetaM<'_>, g: &MVarId) -> MetaResult<MVarId> {
    let ty = get_type(m, g)?;
    let tgt = crate::data::vocab::expr2::cleanup_annotations(m.instantiate_mvars(ty));
    let lems = get_symm_lems(m, &tgt)?;
    let s = m.save_state()?;
    let mut errors = Vec::new();
    for lem in lems.iter() {
        m.restore(&s)?;
        let c = calls::mk_const_with_fresh_mvar_levels(m, lem.clone())?;
        let ct = m.infer_type(c.clone())?;
        let (xs, bis, body) = m.with_transparency(TransparencyMode::Reducible, |m| {
            calls::forall_meta_telescope_reducing(m, ct, None)
        })?;
        let Some(last) = xs.last() else {
            return throw_invalid_symm_lemma(m, lem);
        };
        let ExprView::Mvar { mvar_id: g2 } = last.view() else {
            return throw_invalid_symm_lemma(m, lem);
        };
        let g2 = g2.clone();
        let tag = get_tag(m, g)?;
        set_tag(m, &g2, tag);
        if !m.is_def_eq(tgt.clone(), body.clone())? {
            let mismatch = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                m,
                tgt.clone(),
                body,
                lean_types::Option::none(),
                &lean_obj::LArray::new(),
            )?;
            let err = crate::core::rt::trace::TraceM::add_message_context(
                m,
                m!(
                    "Cannot apply symmetry lemma `",
                    crate::data::vocab::message_format::of_const_name_port(lem.clone(), false),
                    "`. Goal ",
                    mismatch
                ),
            )?;
            errors.push(err);
            continue;
        }
        calls::assign(m, g, crate::tactic::expr_util::mk_app_n(c, xs.clone()));
        let n_init = xs.len().saturating_sub(1);
        if let Some(err) = postprocess_symm_args(m, lem, Some(g), &xs[..n_init], &bis[..n_init])? {
            errors.push(crate::core::rt::trace::TraceM::add_message_context(m, err)?);
            continue;
        }
        return Ok(g2);
    }
    throw_symm_errors(m, errors, &tgt)
}

/// `g.applySymmAt h`: the hypothesis `h : a ~ b` replaced by `b ~ a`.
pub fn apply_symm_at(m: &mut MetaM<'_>, h: &FVarId, g: &MVarId) -> MetaResult<MVarId> {
    let h2 = expr_apply_symm(m, &Expr::fvar(h.clone()))?;
    let r = crate::tactic::meta::tactic::replace::replace(m, g, h, h2, None, None)?;
    Ok(r.mvar_id)
}

/// `g.symmSaturate`: `h_symm : b ~ a` added for each hypothesis `h : a ~ b` with a `@[symm]`
/// lemma, unless an equal type is already there.
pub fn symm_saturate(m: &mut MetaM<'_>, g: &MVarId) -> MetaResult<MVarId> {
    m.with_mvar_context(g, |m| {
        let mut g2 = g.clone();
        let hyps: Vec<Expr> = calls::lctx_decls(&m.lctx())
            .iter()
            .filter(|d| !d.is_implementation_detail())
            .map(|d| Expr::fvar(d.fvar_id().clone()))
            .collect();
        let mut types = Vec::new();
        for h in &hyps {
            types.push(m.infer_type(h.clone())?);
        }
        for h in &hyps {
            let r = lean_obj::except::try_catch(
                m,
                |m| {
                    let symm = expr_apply_symm(m, h)?;
                    let symm_type = m.infer_type(symm.clone())?;
                    let mut found = false;
                    for t in &types {
                        if m.is_def_eq(symm_type.clone(), t.clone())? {
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        let ExprView::Fvar { fvar_id } = h.view() else {
                            unreachable!("a local hypothesis");
                        };
                        let user_name = match m.get_fvar_decl(fvar_id)?.view() {
                            lean_types::lean::local_context::LocalDeclView::Cdecl {
                                user_name,
                                ..
                            }
                            | lean_types::lean::local_context::LocalDeclView::Ldecl {
                                user_name,
                                ..
                            } => user_name.clone(),
                            _ => unreachable!(),
                        };
                        let name = slean_init::core_data::init::meta::defs::name_append_after(
                            user_name,
                            lean_obj::LString::new("_symm"),
                        );
                        let (_, g3) =
                            crate::tactic::meta::tactic::assert::note(m, &g2, name, symm, None)?;
                        return Ok(Some(g3));
                    }
                    Ok(None)
                },
                |_, _| Ok(None),
            )?;
            if let Some(g3) = r {
                g2 = g3;
            }
        }
        Ok(g2)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;
    use lean_obj::LArray;

    #[lean_obj::lean_export("Lean.Expr.getSymmLems", boxed)]
    pub fn get_symm_lems(m: &mut MetaM<'_>, tgt: Expr) -> MetaResult<LArray<Name>> {
        crate::tactic::init_ports();
        Ok(LArray::from_vec(super::get_symm_lems(m, &tgt)?))
    }

    #[lean_obj::lean_export("Lean.Expr.applySymm", boxed)]
    pub fn expr_apply_symm(m: &mut MetaM<'_>, e: Expr, synth_instances: bool) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::expr_apply_symm_with(m, &e, synth_instances)
    }

    #[lean_obj::lean_export("Lean.MVarId.applySymm", boxed)]
    pub fn mvar_apply_symm(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::mvar_apply_symm(m, &g)
    }

    #[lean_obj::lean_export("Lean.MVarId.applySymmAt", boxed)]
    pub fn apply_symm_at(m: &mut MetaM<'_>, h: FVarId, g: MVarId) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::apply_symm_at(m, &h, &g)
    }

    #[lean_obj::lean_export("Lean.MVarId.symmSaturate", boxed)]
    pub fn symm_saturate(m: &mut MetaM<'_>, g: MVarId) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::symm_saturate(m, &g)
    }
}
