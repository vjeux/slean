//! Instance lambdas of LCNF monads that FR46's generated instance objects close over (spec 016
//! FR46): `CSE.instMonadFVarSubstMPureFalse` (LCNF/CSE.lean), `Simp.instMonadSimpM`
//! (LCNF/Simp/SimpM.lean) and `Specialize.instMonadScopeSpecializeM` (LCNF/Specialize.lean). Each
//! takes the monad's context slots as compiled code passes them (borrowed) and returns the
//! `EST.Out` (`ok` constructor 0, `error` 1, one field), as their IR does.

use lean_obj::{Obj, Value};

/// `EST.Out.ok v`.
fn ok(v: Obj) -> Obj {
    Obj::new_ctor(0, [v], 0).finish()
}

/// `app f args` with the world as the last argument.
fn app(f: &Obj, mut args: Vec<Obj>) -> Obj {
    args.push(Obj::boxed(0));
    lean_obj::closure::Closure::from_obj(f.clone()).apply(args)
}

/// `instMonadFVarSubstMPureFalse`'s `getSubst` (`_lam_0`): the first slot's field 1.
pub fn cse_get_subst(s0: &Obj, _s1: &Obj, _s2: &Obj, _s3: &Obj, _s4: &Obj, _s5: &Obj) -> Obj {
    ok(s0.ctor().expect("a constructor object").field(1).clone())
}

/// `instMonadSimpM`'s `pure a` (`_lam_0`).
pub fn simp_m_pure(
    a: Obj,
    _s0: &Obj,
    _s1: &Obj,
    _s2: &Obj,
    _s3: &Obj,
    _s4: &Obj,
    _s5: &Obj,
    _s6: &Obj,
) -> Obj {
    ok(a)
}

/// `instMonadSimpM`'s `x >>= f` (`_lam_1`): `x` run on the slots, then `f` on its value; an
/// error passed on.
pub fn simp_m_bind(
    x: Obj,
    f: Obj,
    s0: &Obj,
    s1: &Obj,
    s2: &Obj,
    s3: &Obj,
    s4: &Obj,
    s5: &Obj,
    s6: &Obj,
) -> Obj {
    let slots = || {
        vec![
            s0.clone(),
            s1.clone(),
            s2.clone(),
            s3.clone(),
            s4.clone(),
            s5.clone(),
            s6.clone(),
        ]
    };
    match lean_obj::closure::decode_est_out(app(&x, slots())) {
        Ok(v) => {
            let mut args = vec![v];
            args.extend(slots());
            app(&f, args)
        }
        Err(e) => Obj::new_ctor(1, [e], 0).finish(),
    }
}

/// `instMonadScopeSpecializeM`'s `getScope` (`_lam_0`): the context's (first slot's) field 0.
pub fn specialize_m_get_scope(
    ctx: &Obj,
    _s1: &Obj,
    _s2: &Obj,
    _s3: &Obj,
    _s4: &Obj,
    _s5: &Obj,
    _s6: &Obj,
) -> Obj {
    ok(ctx.ctor().expect("a constructor object").field(0).clone())
}

/// `instMonadScopeSpecializeM`'s `withScope f x` (`_lam_1`): `x` run with the context's scope
/// (`Context.mk`'s field 0) replaced by `f` of it.
pub fn specialize_m_with_scope(
    f: Obj,
    x: Obj,
    ctx: &Obj,
    s1: &Obj,
    s2: &Obj,
    s3: &Obj,
    s4: &Obj,
    s5: &Obj,
) -> Obj {
    let c = ctx.ctor().expect("a constructor object");
    let scope = app_pure(&f, c.field(0).clone());
    let ctx = Obj::new_ctor(
        0,
        [
            scope,
            c.field(1).clone(),
            c.field(2).clone(),
            c.field(3).clone(),
        ],
        0,
    )
    .finish();
    app(
        &x,
        vec![
            ctx,
            s1.clone(),
            s2.clone(),
            s3.clone(),
            s4.clone(),
            s5.clone(),
        ],
    )
}

/// `app f a` for a pure function.
fn app_pure(f: &Obj, a: Obj) -> Obj {
    lean_obj::closure::Closure::from_obj(f.clone()).apply1(a)
}
