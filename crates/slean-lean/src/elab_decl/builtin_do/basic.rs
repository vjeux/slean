//! Port of Lean v4.36.0's `src/Lean/Elab/BuiltinDo/Basic.lean` (Copyright (c) 2025 Lean FRO
//! LLC, Apache 2.0; author Sebastian Graf): binding the result of a `do` element.

use crate::elab_decl::dm::{self, DoElabM, R, do_fn};
use crate::elab_decl::do_::basic::{
    add_local_var_info, elab_do_elem, get_fvar_from_user_name, get_id,
    with_lctx_keeping_mut_var_defs_r,
};
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Syntax, TSyntax};
use lean_types::lean::elab::r#do::basic::{DoElemCont, DoElemContApi, DoElemContKind};
use lean_types::lean::expr::Expr;
use lean_types::{Option as LOption, OptionApi};

/// `elabDoIdDecl x xType? rhs k kind`: `rhs`, its result bound to `x : xType` while `k` runs.
#[lean_obj::lean_export("Lean.Elab.Do.elabDoIdDecl", boxed, repr(x4 = u8))]
pub fn elab_do_id_decl(
    m: &mut DoElabM<'_>,
    x: TSyntax,
    x_type_q: LOption<TSyntax>,
    rhs: TSyntax,
    k: Obj,
    kind: DoElemContKind,
) -> R<Expr> {
    let ty_stx = match x_type_q.get() {
        Some(t) => Syntax::from_obj(t.clone().into_obj()),
        None => Syntax::from_obj(
            slean_init::core_data::init::meta::defs::mk_hole(Syntax::cast_ref(x.as_obj()), false)
                .into_obj(),
        ),
    };
    let x_type = crate::elab::term::term_elab_m::elab_type(dm::term(m), ty_stx)?;
    let lctx = dm::lctx(m);
    let ctx = dm::ctx(m).clone();
    // store the surrounding reference for error messages in `k`
    let r = dm::get_ref(m);
    let xid = get_id(&x);
    let x2 = x.clone();
    let cont_k = do_fn(0, move |m, _| {
        let (lctx, ctx, x, k) = (lctx.clone(), ctx.clone(), x2.clone(), k.clone());
        dm::with_ref(m, &r, |m| {
            let n = get_id(&x);
            with_lctx_keeping_mut_var_defs_r(m, lctx, &ctx, n.clone(), |m| {
                let f = get_fvar_from_user_name(m, n)?;
                add_local_var_info(m, x, f)?;
                dm::run(m, &k, vec![])
            })
        })
    });
    let cont = DoElemCont::mk(xid, x_type, cont_k.into_obj(), kind);
    elab_do_elem(m, rhs, cont, true)
}
