//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Structural/IndPred.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): `andProj`, `withFunTypes` and `mkIndPredBRecOnMotive`. The
//! recursive-application replacement (`replaceIndPredRecApps`, with its matcher side effects) and
//! `mkIndPredBRecOnF` stay compiled for now.

use crate::options::name_of;
use lean_obj::{LeanLazy, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprApi};

static AND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["And"]));

/// `andProj i n e`: the `i`th projection of `e`, a conjunction of `n` propositions.
pub fn and_proj(i: Nat, n: Nat, e: Expr) -> Expr {
    let (Some(mut i), Some(mut n)) = (i.to_u64(), n.to_u64()) else {
        // Past `u64`, neither index reaches its base case before the expression runs out.
        return e;
    };
    let mut e = e;
    loop {
        match (i, n) {
            (0, 1) => return e,
            (0, k) if k >= 1 => return Expr::proj(AND.get().clone(), Nat::from_u64(0), e),
            (i2, k) if i2 >= 1 && k >= 1 => {
                e = Expr::proj(AND.get().clone(), Nat::from_u64(1), e);
                i = i2 - 1;
                n = k - 1;
            }
            _ => return e,
        }
    }
}

// ------------------------------------------------------------------ the `brecOn` motive and types

use lean_obj::{LArray, Obj, Value};
use lean_types::lean::exception::Exception;
use lean_types::monad::MetaM;

/// `mkIndPredBRecOnMotive recArgInfo value funType`: the `.brecOn` motive of one function,
/// `fun indicesMajor => ∀ others, funType xs`.
pub fn mk_ind_pred_b_rec_on_motive(
    m: &mut MetaM<'_>,
    rec_arg_info: lean_types::lean::elab::pre_definition::structural::rec_arg_info::RecArgInfo,
    value: Expr,
    fun_type: Expr,
) -> Result<Expr, Exception> {
    use lean_types::ProdApi;
    let (ctx, xs, _) = crate::port_util::lambda_telescope_ctx(m, value, false)?;
    m.with_ctx(&ctx, |m| {
        let ty = lean_calls::lean::expr::mk_app_n(fun_type, &xs);
        let p =
            lean_calls::lean::elab::pre_definition::structural::rec_arg_info::pick_indices_major(
                rec_arg_info,
                xs.clone(),
            );
        let motive =
            lean_calls::lean::meta::basic::mk_forall_f_vars(m, p.snd(), ty, false, true, true, 1)?;
        lean_calls::lean::meta::basic::mk_lambda_f_vars(
            m,
            p.fst(),
            motive,
            false,
            true,
            false,
            true,
            1,
        )
    })
}

/// `withLetDecl n type val k`'s context and variable (`k` runs after it in Rust).
fn with_let_decl_ctx(
    m: &mut MetaM<'_>,
    n: Name,
    ty: Expr,
    val: Expr,
) -> Result<(lean_types::lean::meta::basic::Context, Expr), Exception> {
    use lean_types::{Prod, ProdApi};
    let k = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
        1,
        |mm, args| {
            let x = args.into_iter().next().expect("the let variable");
            Ok(Prod::new(mm.ctx().clone(), Expr::from_obj(x)).into_obj())
        },
    );
    let r: Obj = lean_calls::lean::meta::basic::with_let_decl_imp::<Obj>(
        m,
        n,
        ty,
        val,
        k.into_obj(),
        false,
        0,
    )?;
    let p = Prod::<lean_types::lean::meta::basic::Context, Expr>::from_obj(r);
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `withFunTypes values k`: `k` with a `funTypeᵢ := fun xs => α` let variable per value
/// `fun xs => (x : α)`.
pub fn with_fun_types(m: &mut MetaM<'_>, values: LArray<Expr>, k: Obj) -> Result<Obj, Exception> {
    with_fun_types_go(m, values, k, Nat::from_u64(0), LArray::new())
}

/// `withFunTypes.go values k i res`.
pub fn with_fun_types_go(
    m: &mut MetaM<'_>,
    values: LArray<Expr>,
    k: Obj,
    i: Nat,
    res: LArray<Expr>,
) -> Result<Obj, Exception> {
    let idx = i.to_u64().map(|i| i as usize);
    let Some(value) = idx.and_then(|i| values.get(i).cloned()) else {
        return lean_obj::closure::Closure::from_obj(k)
            .call(m, vec![res.into_obj()])
            .map_err(Exception::from_obj);
    };
    let (ctx, xs, body) = crate::port_util::lambda_telescope_ctx(m, value, false)?;
    m.with_ctx(&ctx, |m| {
        let ty = lean_calls::lean::meta::basic::infer_type(m, body)?;
        let ty = lean_calls::lean::expr::head_beta(ty);
        let fun_type = lean_calls::lean::meta::basic::mk_lambda_f_vars(
            m, &xs, ty, false, true, false, true, 1,
        )?;
        let fun_type_ty = lean_calls::lean::meta::basic::infer_type(m, fun_type.clone())?;
        let next = i.add(&Nat::from_u64(1));
        let name = lean_calls::init::meta::defs::append_index_after(
            crate::options::name_of(&["funType"]),
            next.clone(),
        );
        let (ctx2, x) = with_let_decl_ctx(m, name, fun_type_ty, fun_type)?;
        let mut res2: Vec<Expr> = res.iter().cloned().collect();
        res2.push(x);
        m.with_ctx(&ctx2, |m| {
            with_fun_types_go(m, values.clone(), k.clone(), next, LArray::from_vec(res2))
        })
    })
}
