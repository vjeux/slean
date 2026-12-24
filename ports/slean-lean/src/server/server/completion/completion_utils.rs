//! Port of `Lean.Server.Completion.CompletionUtils` (`src/Lean/Server/Completion/CompletionUtils.lean`): identifier
//! minimization and the type names dot completion resolves against. The two `visit` helpers (in
//! `StateRefT (Array Name) MetaM`) are ported inside their callers and stay compiled as symbols.

use crate::meta::basic::MetaOps;
use lean_obj::LArray;
use lean_obj::except::try_catch;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::data::open_decl::{OpenDecl, OpenDeclView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

// ---------------------------------------------------------------------------------------------
// Identifiers.

fn get_prefix(n: &Name) -> Name {
    match n.view() {
        NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre.clone(),
        _ => Name::anonymous(),
    }
}

/// `Lean.Server.Completion.minimizeGlobalIdentifierInContext currNamespace openDecls id`: the
/// shortest name of `id` in the current namespace and under the open declarations.
pub fn minimize_global_identifier_in_context(
    curr_namespace: Name,
    open_decls: &List<OpenDecl>,
    id: Name,
) -> Name {
    let mut minimized = minimize_global_identifier_in_context_shorten_in_current_namespace(
        id.clone(),
        curr_namespace,
    );
    for open_decl in open_decls.iter() {
        let candidate = match open_decl.view() {
            OpenDeclView::Simple { ns, except } => {
                let candidate =
                    minimize_global_identifier_in_context_shorten_in_open_namespace(id.clone(), ns);
                if !except.iter().any(|e| *e == candidate) {
                    Some(candidate)
                } else {
                    None
                }
            }
            OpenDeclView::Explicit {
                id: alias,
                decl_name,
            } => {
                if *decl_name == id {
                    Some(alias.clone())
                } else {
                    None
                }
            }
            _ => unreachable!(),
        };
        if let Some(candidate) = candidate
            && crate::data::data::name::get_num_parts(&candidate)
                < crate::data::data::name::get_num_parts(&minimized)
        {
            minimized = candidate;
        }
    }
    minimized
}

/// `minimizeGlobalIdentifierInContext.shortenInCurrentNamespace id currentNamespace`.
pub fn minimize_global_identifier_in_context_shorten_in_current_namespace(
    id: Name,
    current_namespace: Name,
) -> Name {
    let mut current_namespace = current_namespace;
    loop {
        if matches!(current_namespace.view(), NameView::Anonymous) {
            return id;
        }
        let maybe_shortened = minimize_global_identifier_in_context_shorten_in_open_namespace(
            id.clone(),
            &current_namespace,
        );
        if maybe_shortened != id {
            return maybe_shortened;
        }
        current_namespace = get_prefix(&current_namespace);
    }
}

/// `minimizeGlobalIdentifierInContext.shortenInOpenNamespace id openNamespace`.
pub fn minimize_global_identifier_in_context_shorten_in_open_namespace(
    id: Name,
    open_namespace: &Name,
) -> Name {
    if *open_namespace == id {
        id
    } else {
        slean_init::core_data::init::meta::defs::name_replace_prefix(
            id,
            open_namespace,
            &Name::anonymous(),
        )
    }
}

// ---------------------------------------------------------------------------------------------
// Dot completion.

/// `Lean.Server.Completion.unfoldDefinitionGuarded? e`: `unfoldDefinition? e`, `none` on an
/// exception.
pub fn unfold_definition_guarded_q(m: &mut MetaM<'_>, e: Expr) -> Result<LOption<Expr>, Exception> {
    try_catch(
        m,
        |m| crate::meta::whnf::exports::unfold_definition_q(m, e, false),
        |_, _| Ok(LOption::none()),
    )
}

/// `getAllParentStructures typeName` at `MetaM`.
fn get_all_parent_structures(
    m: &mut MetaM<'_>,
    type_name: Name,
) -> Result<LArray<Name>, Exception> {
    Ok(crate::env::structure::direct::get_all_parent_structures(
        m, &type_name,
    ))
}

/// `Lean.Server.Completion.getDotCompletionTypeNames type`: the head constant of `type`, its
/// parent structures, then those of each unfolding.
pub fn get_dot_completion_type_names(
    m: &mut MetaM<'_>,
    r#type: Expr,
) -> Result<LArray<Name>, Exception> {
    let mut names: Vec<Name> = Vec::new();
    let mut ty = r#type;
    loop {
        let head = crate::data::vocab::expr::get_app_fn(&ty);
        let ExprView::Const {
            decl_name: type_name,
            ..
        } = head.view()
        else {
            break;
        };
        let type_name = type_name.clone();
        names.push(type_name.clone());
        if crate::env::structure::is_structure(m.env(), type_name.clone()) {
            for parent_name in get_all_parent_structures(m, type_name)?.iter() {
                names.push(parent_name.clone());
            }
        }
        match unfold_definition_guarded_q(m, ty)?.get() {
            Some(t) => ty = t.clone(),
            None => break,
        }
    }
    Ok(LArray::from_vec(names))
}

/// `getDotIdCompletionTypeNames.visit type`, the state a Rust vector.
fn dot_id_visit(m: &mut MetaM<'_>, r#type: Expr, names: &mut Vec<Name>) -> Result<(), Exception> {
    try_catch(
        m,
        |m| {
            let ty = try_catch(
                m,
                |m| crate::meta::whnf::whnf_core_unfolding_annotations(m, r#type.clone()),
                |_, _| Ok(r#type.clone()),
            )?;
            if matches!(ty.view(), ExprView::ForallE { .. }) {
                m.forall_telescope(ty, false, |m, _, ty| dot_id_visit(m, ty, names))
            } else {
                let ty = m.instantiate_mvars(ty);
                let head = crate::data::vocab::expr::get_app_fn(&ty);
                let ExprView::Const {
                    decl_name: type_name,
                    ..
                } = head.view()
                else {
                    return Ok(());
                };
                names.push(type_name.clone());
                if let Some(t) = unfold_definition_guarded_q(m, ty.clone())?.get() {
                    dot_id_visit(m, t.clone(), names)?;
                }
                Ok(())
            }
        },
        |_, _| Ok(()),
    )
}

/// `Lean.Server.Completion.getDotIdCompletionTypeNames type`: the type names `.id` notation
/// resolves against (errors ignored).
pub fn get_dot_id_completion_type_names(
    m: &mut MetaM<'_>,
    r#type: Expr,
) -> Result<LArray<Name>, Exception> {
    let mut names = Vec::new();
    dot_id_visit(m, r#type, &mut names)?;
    Ok(LArray::from_vec(names))
}
