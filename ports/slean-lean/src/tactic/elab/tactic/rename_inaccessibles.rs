//! Port of Lean v4.36.0's `Lean.Elab.Tactic.RenameInaccessibles`
//! (Lean/Elab/Tactic/RenameInaccessibles.lean): naming a goal's inaccessible or shadowed
//! hypotheses (`next x y => …`, `case tag x y => …`).

use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, SyntaxApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId, MVarId};
use lean_types::lean::metavar_context::{MetavarDeclApi, MetavarKind};
use lean_types::monad::{MetaM, TermFamily, TermM};
use lean_types::prelude::*;

static K_BINDER_IDENT: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    K_BINDER_IDENT.set(crate::tactic::elab::deriving::dotted(&[
        "Lean",
        "binderIdent",
    ]));
}

fn meta<'m, 'a>(t: &'m mut TermM<'a>) -> &'m mut MetaM<'a> {
    t.inner_mut()
}

/// `` `(binderIdent| $h:ident) ``: the identifier of a `binderIdent` that is not a hole.
fn binder_ident(stx: &Syntax) -> Option<Syntax> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), K_BINDER_IDENT.get()) {
        return None;
    }
    let h = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(0));
    if slean_init::core_data::init::prelude::syntax_is_ident(&h) {
        Some(h)
    } else {
        None
    }
}

/// `renameInaccessibles mvarId hs`: a copy of the goal whose last inaccessible or shadowed
/// hypotheses are named by `hs` (the last name for the last such hypothesis), the original goal
/// assigned to it.
pub fn rename_inaccessibles(
    t: &mut TermM<'_>,
    mvar_id: &MVarId,
    hs: &[Syntax],
) -> MetaResult<MVarId> {
    if hs.is_empty() {
        return Ok(mvar_id.clone());
    }
    let mvar_decl = meta(t).get_mvar_decl(mvar_id)?;
    let mut lctx = mvar_decl.lctx().clone();
    let mut hs: Vec<Syntax> = hs.to_vec();
    let mut info: Vec<(FVarId, Syntax)> = Vec::new();
    let mut found: Vec<Name> = Vec::new();
    let n = calls::nat_to_usize(&crate::data::vocab::local_context::num_indices(
        lctx.clone(),
    ));
    let Some(caller_scopes) = hs.iter().find_map(|h| {
        binder_ident(h).map(|h| {
            slean_init::core_data::init::prelude::extract_macro_scopes(
                slean_init::core_data::init::prelude::syntax_get_id(&h),
            )
        })
    }) else {
        return Ok(mvar_id.clone());
    };
    for i in 0..n {
        let j = n - i - 1;
        let Some(local_decl) = crate::data::vocab::local_context::get_at_q(&lctx, &Nat::small(j))
            .get()
            .cloned()
        else {
            continue;
        };
        if crate::data::vocab::local_context::is_implementation_detail(&local_decl) {
            continue;
        }
        let user_name = crate::data::vocab::local_context::user_name(&local_decl);
        let inaccessible = !crate::elab::util::macro_scopes_view_equal_scope(
            &slean_init::core_data::init::prelude::extract_macro_scopes(user_name.clone()),
            &caller_scopes,
        );
        let shadowed = found.iter().any(|f| calls::name_beq(f, &user_name));
        if inaccessible || shadowed {
            let back = hs.last().cloned().unwrap_or_else(|| {
                calls::lean_panic("Error: index out of bounds");
                Syntax::missing()
            });
            if let Some(h) = binder_ident(&back) {
                let fvar_id = crate::data::vocab::local_context::fvar_id(&local_decl);
                lctx = crate::data::vocab::local_context::lctx_set_user_name(
                    lctx,
                    fvar_id.clone(),
                    slean_init::core_data::init::prelude::syntax_get_id(&h),
                );
                info.push((fvar_id, h));
            }
            hs.pop();
            if hs.is_empty() {
                break;
            }
        }
        found.push(user_name);
    }
    if !hs.is_empty() {
        crate::core::rt::log::log_error(
            t,
            calls::string_to_message_data("too many variable names provided"),
        )?;
    }
    let mvar_new = crate::meta::meta_basic::mk_fresh_expr_mvar_at(
        meta(t),
        lctx,
        mvar_decl.local_instances().clone(),
        mvar_decl.r#type().clone(),
        MetavarKind::SyntheticOpaque as u8,
        mvar_decl.user_name().clone(),
        Nat::small(0),
    );
    let new_id = crate::data::vocab::expr::mvar_id_bang(&mvar_new);
    // The info pairs as Lean arrays (the closure's captures).
    let fvars = LArray::from_vec(info.iter().map(|(f, _)| f.clone()).collect::<Vec<_>>());
    let stxs = LArray::from_vec(info.into_iter().map(|(_, s)| s).collect::<Vec<Syntax>>());
    let caps = vec![new_id.clone().into_obj(), fvars.into_obj(), stxs.into_obj()];
    let x = Closure::from_monadic_fn_with::<TermFamily>(caps, 0, |t, c, _| {
        let ctx_id = MVarId::cast_ref(&c[0]);
        let fvars = LArray::<lean_types::lean::expr::FVarId>::cast_ref(&c[1]);
        let stxs = LArray::<Syntax>::cast_ref(&c[2]);
        let r = (|| -> MetaResult<()> {
            let decl = meta(t).get_mvar_decl(ctx_id)?;
            let mctx = crate::core::rt::core_m::copy_of(meta(t).ctx())
                .with_lctx(decl.lctx().clone())
                .with_local_instances(decl.local_instances().clone());
            t.with_inner(
                |m| m.rebind(&mctx),
                |t| -> MetaResult<()> {
                    for (fvar_id, stx) in fvars.iter().zip(stxs.iter()) {
                        crate::elab::binders::add_local_var_info(
                            t,
                            stx.clone(),
                            Expr::fvar(fvar_id.clone()),
                        )?;
                    }
                    Ok(())
                },
            )
        })();
        r.map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
    });
    crate::tactic::elab::tactic::basic::with_save_info_context_term(t, |t| {
        x.call(t, Vec::new()).map(drop).map_err(Exception::from_obj)
    })?;
    calls::assign(meta(t), mvar_id, mvar_new);
    Ok(new_id)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.renameInaccessibles", boxed)]
    pub fn rename_inaccessibles(t: &mut TermM<'_>, mvar_id: MVarId, hs: Obj) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        let hs: Vec<Syntax> = LArray::<Syntax>::from_obj(hs).iter().cloned().collect();
        super::rename_inaccessibles(t, &mvar_id, &hs)
    }
}
