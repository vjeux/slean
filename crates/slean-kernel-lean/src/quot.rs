//! Quotient types (`kernel/quot.h`, `kernel/quot.cpp` of Lean v4.36.0).

use crate::declaration::*;
use crate::environment::{Environment, plain};
use crate::exception::R;
use crate::expr::*;
use crate::instantiate::is_equal;
use crate::level::mk_univ_param;
use crate::local_ctx::LocalCtx;
use crate::name::*;
use crate::obj::{Obj, list_head, list_length, list_of};

// `initialize_quot`'s persistent names (C++ builds them at initialization, outside any heartbeat
// budget; `LeanLazy` builds them on first use under a heartbeat save/restore).
static QUOT: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| mk_name(&["Quot"]));
static QUOT_LIFT: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| mk_name(&["Quot", "lift"]));
static QUOT_IND: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| mk_name(&["Quot", "ind"]));
static QUOT_MK: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| mk_name(&["Quot", "mk"]));
static TMP_PREFIX: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| mk_name(&["_uniq"]));

/// `initialize_quot` (plus `name_generator`'s default prefix `_uniq`).
pub fn initialize_quot() {
    for n in [&QUOT, &QUOT_LIFT, &QUOT_IND, &QUOT_MK, &TMP_PREFIX] {
        n.get();
    }
}

/// A default `name_generator` (prefix `_uniq`).
fn default_ngen() -> NameGenerator {
    NameGenerator::new(TMP_PREFIX.get())
}

/// `quot_reduce_rec`.
pub fn quot_reduce_rec(e: &Obj, mut whnf: impl FnMut(&Obj) -> R<Obj>) -> R<Option<Obj>> {
    let f = get_app_fn(e);
    if !is_const(f) {
        return Ok(None);
    }
    let (mk_pos, arg_pos) = if name_eq(const_name(f), QUOT_LIFT.get()) {
        (5, 3)
    } else if name_eq(const_name(f), QUOT_IND.get()) {
        (4, 3)
    } else {
        return Ok(None);
    };
    let mut args: Args = Args::new();
    get_app_args(e, &mut args);
    if args.len() <= mk_pos {
        return Ok(None);
    }
    let mk = whnf(&args[mk_pos])?;
    let mk_fn = get_app_fn(&mk);
    if !is_const(mk_fn) || !name_eq(const_name(mk_fn), QUOT_MK.get()) || get_app_num_args(&mk) != 3
    {
        return Ok(None);
    }
    let f = &args[arg_pos];
    let mut r = mk_app(f, app_arg(&mk));
    let elim_arity = mk_pos + 1;
    if args.len() > elim_arity {
        r = mk_app_n(&r, &args[elim_arity..]);
    }
    Ok(Some(r))
}

fn check_eq_type(env: &Environment) -> R<()> {
    let eq_name = mk_name(&["Eq"]);
    let eq_info = env.get(&eq_name)?;
    drop(eq_name);
    if !eq_info.is_inductive() {
        return Err(plain(
            "failed to initialize quot module, environment does not have 'Eq' type",
        ));
    }
    let eq_val = eq_info.to_inductive_val();
    if list_length(eq_info.get_lparams()) != 1 {
        return Err(plain(
            "failed to initialize quot module, unexpected number of universe params at 'Eq' type",
        ));
    }
    if list_length(eq_val.ind_cnstrs()) != 1 {
        return Err(plain(
            "failed to initialize quot module, unexpected number of constructors for 'Eq' type",
        ));
    }
    let mut lctx = LocalCtx::new();
    let mut g = default_ngen();
    {
        let u = mk_univ_param(list_head(eq_info.get_lparams()));
        let alpha =
            lctx.mk_local_decl(&mut g, &mk_name(&["α"]), &mk_sort(&u), BinderInfo::Implicit);
        let prop = mk_prop();
        let a1 = mk_arrow(&alpha, &prop);
        let a2 = mk_arrow(&alpha, &a1);
        let expected_eq_type = lctx.mk_pi(std::slice::from_ref(&alpha), &a2, false);
        if !is_equal(&expected_eq_type, eq_info.get_type()) {
            return Err(plain(
                "failed to initialize quot module, 'Eq' has an expected type",
            ));
        }
    }
    {
        let eq_refl_info = env.get(list_head(eq_val.ind_cnstrs()))?;
        let u = mk_univ_param(list_head(eq_refl_info.get_lparams()));
        let alpha =
            lctx.mk_local_decl(&mut g, &mk_name(&["α"]), &mk_sort(&u), BinderInfo::Implicit);
        let a = lctx.mk_local_decl(&mut g, &mk_name(&["a"]), &alpha, BinderInfo::Default);
        let us = list_of(std::slice::from_ref(&u));
        let eq_c = mk_const(&mk_name(&["Eq"]), &us);
        let app = mk_app_n(&eq_c, &[alpha.clone(), a.clone(), a.clone()]);
        let expected_eq_refl_type = lctx.mk_pi(&[alpha, a], &app, false);
        if !is_equal(eq_refl_info.get_type(), &expected_eq_refl_type) {
            return Err(plain(
                "failed to initialize quot module, unexpected type for 'Eq' type constructor",
            ));
        }
    }
    Ok(())
}

/// `environment::add_quot`.
pub fn add_quot(env: &Environment) -> R<Environment> {
    if env.is_quot_initialized() {
        return Ok(env.clone());
    }
    check_eq_type(env)?;
    env.check_name_pub(QUOT.get())?;
    env.check_name_pub(QUOT_MK.get())?;
    env.check_name_pub(QUOT_LIFT.get())?;
    env.check_name_pub(QUOT_IND.get())?;
    let mut new_env = env.clone();
    let u_name = mk_name(&["u"]);
    let mut lctx = LocalCtx::new();
    let mut g = default_ngen();
    let u = mk_univ_param(&u_name);
    let sort_u = mk_sort(&u);
    let mut alpha = lctx.mk_local_decl(&mut g, &mk_name(&["α"]), &sort_u, BinderInfo::Implicit);
    let rt = mk_arrow(&alpha, &mk_arrow(&alpha, &mk_prop()));
    let mut r = lctx.mk_local_decl(&mut g, &mk_name(&["r"]), &rt, BinderInfo::Default);
    drop(rt);
    {
        let t = lctx.mk_pi(&[alpha.clone(), r.clone()], &sort_u, false);
        let v = mk_quot_val(
            QUOT.get(),
            &list_of(std::slice::from_ref(&u_name)),
            &t,
            QuotKind::Type,
        );
        new_env.add_core(&ConstantInfo::of_quot_val(&v));
    }
    let mut quot_r = mk_app_n(
        &mk_const(QUOT.get(), &list_of(std::slice::from_ref(&u))),
        &[alpha.clone(), r.clone()],
    );
    let mut a = lctx.mk_local_decl(&mut g, &mk_name(&["a"]), &alpha, BinderInfo::Default);
    {
        let t = lctx.mk_pi(&[alpha.clone(), r.clone(), a.clone()], &quot_r, false);
        let v = mk_quot_val(
            QUOT_MK.get(),
            &list_of(std::slice::from_ref(&u_name)),
            &t,
            QuotKind::Mk,
        );
        new_env.add_core(&ConstantInfo::of_quot_val(&v));
    }
    lctx = LocalCtx::new();
    alpha = lctx.mk_local_decl(&mut g, &mk_name(&["α"]), &sort_u, BinderInfo::Implicit);
    let rt = mk_arrow(&alpha, &mk_arrow(&alpha, &mk_prop()));
    r = lctx.mk_local_decl(&mut g, &mk_name(&["r"]), &rt, BinderInfo::Implicit);
    drop(rt);
    quot_r = mk_app_n(
        &mk_const(QUOT.get(), &list_of(std::slice::from_ref(&u))),
        &[alpha.clone(), r.clone()],
    );
    a = lctx.mk_local_decl(&mut g, &mk_name(&["a"]), &alpha, BinderInfo::Default);
    let v_name = mk_name(&["v"]);
    let v = mk_univ_param(&v_name);
    let sort_v = mk_sort(&v);
    let mut beta = lctx.mk_local_decl(&mut g, &mk_name(&["β"]), &sort_v, BinderInfo::Implicit);
    let f = lctx.mk_local_decl(
        &mut g,
        &mk_name(&["f"]),
        &mk_arrow(&alpha, &beta),
        BinderInfo::Default,
    );
    let b = lctx.mk_local_decl(&mut g, &mk_name(&["b"]), &alpha, BinderInfo::Default);
    let r_a_b = mk_app_n(&r, &[a.clone(), b.clone()]);
    let f_a_eq_f_b = mk_app_n(
        &mk_const(&mk_name(&["Eq"]), &list_of(std::slice::from_ref(&v))),
        &[beta.clone(), mk_app(&f, &a), mk_app(&f, &b)],
    );
    let sanity = lctx.mk_pi(
        &[a.clone(), b.clone()],
        &mk_arrow(&r_a_b, &f_a_eq_f_b),
        false,
    );
    {
        let names_uv = list_of(&[u_name.clone(), v_name.clone()]);
        let body = mk_arrow(&sanity, &mk_arrow(&quot_r, &beta));
        let t = lctx.mk_pi(
            &[alpha.clone(), r.clone(), beta.clone(), f.clone()],
            &body,
            false,
        );
        let qv = mk_quot_val(QUOT_LIFT.get(), &names_uv, &t, QuotKind::Lift);
        new_env.add_core(&ConstantInfo::of_quot_val(&qv));
    }
    beta = lctx.mk_local_decl(
        &mut g,
        &mk_name(&["β"]),
        &mk_arrow(&quot_r, &mk_prop()),
        BinderInfo::Implicit,
    );
    let quot_mk_a = mk_app_n(
        &mk_const(QUOT_MK.get(), &list_of(std::slice::from_ref(&u))),
        &[alpha.clone(), r.clone(), a.clone()],
    );
    let all_quot = lctx.mk_pi(std::slice::from_ref(&a), &mk_app(&beta, &quot_mk_a), false);
    let qv = lctx.mk_local_decl(&mut g, &mk_name(&["q"]), &quot_r, BinderInfo::Default);
    let beta_q = mk_app(&beta, &qv);
    {
        let inner = lctx.mk_pi(std::slice::from_ref(&qv), &beta_q, false);
        let body = mk_pi(&mk_name(&["mk"]), &all_quot, &inner, BinderInfo::Default);
        let t = lctx.mk_pi(&[alpha.clone(), r.clone(), beta.clone()], &body, false);
        let v = mk_quot_val(
            QUOT_IND.get(),
            &list_of(std::slice::from_ref(&u_name)),
            &t,
            QuotKind::Ind,
        );
        new_env.add_core(&ConstantInfo::of_quot_val(&v));
    }
    new_env.mark_quot_initialized_pub();
    Ok(new_env)
}
