//! Port of Lean v4.36.0's `src/Lean/Elab/Deriving/Util.lean` (Copyright (c) 2020 Microsoft
//! Corporation, Apache 2.0): the deriving handlers' shared helpers that build no syntax:
//! `mkInductArgNames`, `mkContext`, `mkDiscrs`. The quotation-built helpers (`mkInductiveApp`,
//! `mkImplicitBinders`, `mkInstImplicitBinders`, `mkInstName`, `mkLocalInstanceLetDecls`,
//! `mkLet`, `mkInstanceCmds`, `mkDiscr`, `mkHeader`, `withoutExposeFromCtors`) stay compiled,
//! per frontend's convention (kernel-perf track since Dec 9).

use lean_obj::{LArray, LString};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfoView, InductiveVal};
use lean_types::lean::elab::deriving::util::{Context, ContextApi, Header};
use lean_types::lean::exception::Exception;
use lean_types::monad::TermM;
use lean_types::prelude::*;
use slean_core::rt::message::{MessageData, of_str};
use slean_meta::basic::MetaOps;

type Res<T> = Result<T, Exception>;

crate::name! {
    ELAB_DERIVING = "Elab.Deriving",
}

/// `mkInductArgNames indVal`: a fresh name for each of the type's arguments, after its binder.
pub fn mk_induct_arg_names(m: &mut TermM<'_>, ind_val: &InductiveVal) -> Res<Vec<Name>> {
    let ty = ind_val.to_constant_val().r#type().clone();
    m.inner_mut()
        .forall_telescope_reducing(ty, false, false, |m, xs, _| {
            let mut names = Vec::with_capacity(xs.len());
            for x in xs {
                let fvar_id = lean_calls::lean::expr::fvar_id_bang(x);
                let decl = slean_meta::imports::fvar_id_get_decl(m, fvar_id)?;
                use lean_types::lean::local_context::LocalDeclView;
                let user_name = match decl.view() {
                    LocalDeclView::Cdecl { user_name, .. }
                    | LocalDeclView::Ldecl { user_name, .. } => user_name.clone(),
                    LocalDeclView::_Phantom(..) => unreachable!(),
                };
                let base = lean_calls::init::prelude::erase_macro_scopes(&user_name);
                names.push(lean_calls::lean::core_m::mk_fresh_user_name(
                    m.inner_mut(),
                    base,
                )?);
            }
            Ok(names)
        })
}

/// `getConstInfoInduct typeName`: the inductive, or the "is not an inductive type" error.
fn get_const_info_induct(m: &mut TermM<'_>, name: &Name) -> Res<InductiveVal> {
    use slean_core::rt::core_m::CoreOps;
    let env = m.inner().inner().env();
    if let Some(info) =
        lean_calls::lean::environment::environment_find_q_(env, name.clone(), false).get()
        && let ConstantInfoView::InductInfo { val } = info.view()
    {
        return Ok(val.clone());
    }
    let msg = MessageData::compose(
        MessageData::compose(
            of_str("`"),
            lean_calls::lean::message::of_const_name(name.clone(), false),
        ),
        of_str("` is not an inductive type"),
    );
    slean_meta::imports::throw_error_meta(m.inner_mut(), msg)
}

/// `mkContext className fnPrefix typeName supportsRec`: the instance's name, the mutual block's
/// inductives and their auxiliary function names, and whether they need `partial`.
pub fn mk_context(
    m: &mut TermM<'_>,
    class_name: &Name,
    fn_prefix: &str,
    type_name: &Name,
    supports_rec: bool,
) -> Res<Context> {
    let ind_val = get_const_info_induct(m, type_name)?;
    let all: Vec<Name> = ind_val.all().iter().cloned().collect();
    let mut type_infos = Vec::with_capacity(all.len());
    for n in &all {
        type_infos.push(get_const_info_induct(m, n)?);
    }
    let inst_name = lean_calls::lean::elab::deriving::util::mk_inst_name(
        m,
        class_name.clone(),
        type_name.clone(),
    )?;
    let mut aux = Vec::new();
    if all.len() == 1 {
        aux.push(lean_calls::init::prelude::name_append(
            inst_name.clone(),
            lean_calls::init::prelude::mk_simple(LString::new(fn_prefix)),
        ));
    } else {
        for i in 0..all.len() {
            let s = format!("{fn_prefix}_{}", i + 1);
            aux.push(lean_calls::init::prelude::name_append(
                inst_name.clone(),
                lean_calls::init::prelude::mk_simple(LString::new(&s)),
            ));
        }
    }
    slean_core::rt::trace::trace(m, ELAB_DERIVING.get(), || {
        let names = aux.iter().rev().fold(lean_types::List::nil(), |l, n| {
            lean_types::List::cons(lean_calls::lean::message::of_name(n.clone()), l)
        });
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    of_str("instName: "),
                    lean_calls::lean::message::of_name(inst_name.clone()),
                ),
                of_str(" auxFunNames: "),
            ),
            lean_calls::lean::message::of_list(names),
        )
    })?;
    let use_partial = !ind_val.num_nested().is_zero()
        || type_infos.len() > 1
        || (ind_val.is_rec() && !supports_rec);
    Ok(Context::mk(
        inst_name,
        LArray::from_vec(type_infos),
        LArray::from_vec(aux),
        use_partial,
    ))
}

/// `mkDiscrs header indVal`: the match discriminants, the indices then the targets.
pub fn mk_discrs(
    m: &mut TermM<'_>,
    header: &Header,
    ind_val: &InductiveVal,
) -> Res<LArray<lean_types::init::prelude::TSyntax>> {
    let n = ind_val
        .num_params()
        .to_u64()
        .map_or(usize::MAX, |v| v as usize);
    let mut discrs = Vec::new();
    for a in header.arg_names().iter().skip(n) {
        discrs.push(lean_calls::lean::elab::deriving::util::mk_discr(
            m,
            a.clone(),
        )?);
    }
    for t in header.target_names().iter() {
        discrs.push(lean_calls::lean::elab::deriving::util::mk_discr(
            m,
            t.clone(),
        )?);
    }
    Ok(LArray::from_vec(discrs))
}

// ----- C entries (the compiled signatures' argument forms)

/// `mkInductArgNames indVal`.
pub fn entry_mk_induct_arg_names(m: &mut TermM<'_>, ind_val: InductiveVal) -> Res<LArray<Name>> {
    Ok(LArray::from_vec(mk_induct_arg_names(m, &ind_val)?))
}

/// `mkContext className fnPrefix typeName supportsRec`.
pub fn entry_mk_context(
    m: &mut TermM<'_>,
    class_name: Name,
    fn_prefix: LString,
    type_name: Name,
    supports_rec: bool,
) -> Res<Context> {
    mk_context(m, &class_name, fn_prefix.as_str(), &type_name, supports_rec)
}

/// `mkDiscrs header indVal`.
pub fn entry_mk_discrs(
    m: &mut TermM<'_>,
    header: Header,
    ind_val: InductiveVal,
) -> Res<LArray<lean_types::init::prelude::TSyntax>> {
    mk_discrs(m, &header, &ind_val)
}
