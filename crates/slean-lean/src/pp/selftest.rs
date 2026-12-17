//! The differential test's entry points for this crate's monad-generic ports
//! (crates/slean-elab-decl/tests/lean/sub_expr_generic.lean): each `@[extern "l_SleanElabDecl_*"]`
//! declaration there is a `native` `export!` entry here. The plain one runs the generic port on the
//! caller's dictionaries; the `Orig` one calls the generic compiled symbol through an `import!` item (the
//! generated entry). The test compares the two. No `unsafe`: the entries are `export!`'s generated glue. spec 022 FR10.

use lean_obj::{Nat, Obj};
use lean_types::init::control::basic::MonadControlT;
use lean_types::init::prelude::{
    Inhabited, Monad, MonadLiftT, MonadReaderOf, MonadStateOf, MonadWithReaderOf, Name,
};
use lean_types::lean::expr::Expr;

type M = Monad<Obj>;
type Rd = MonadReaderOf<Obj>;
type Wr = MonadWithReaderOf<Obj>;
type Ctl = MonadControlT<Obj, Obj>;

lean_obj::export! {
    native fn l_SleanElabDecl_descend(_a: _ O, _m: _ O, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, child: lean_types::lean::expr::Expr, idx: lean_obj::Nat, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::descend;
    native fn l_SleanElabDecl_descendOrig(_a: _ O, _m: _ O, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, child: lean_types::lean::expr::Expr, idx: lean_obj::Nat, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::descend_orig;
    native fn l_SleanElabDecl_withAppFn(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_app_fn;
    native fn l_SleanElabDecl_withAppFnOrig(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_app_fn_orig;
    native fn l_SleanElabDecl_withAppArg(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_app_arg;
    native fn l_SleanElabDecl_withAppArgOrig(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_app_arg_orig;
    native fn l_SleanElabDecl_withType(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, lift: lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_type;
    native fn l_SleanElabDecl_withTypeOrig(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, lift: lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_type_orig;
    native fn l_SleanElabDecl_withAppFnArgs(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, xf: lean_obj::Obj, xa: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_app_fn_args;
    native fn l_SleanElabDecl_withAppFnArgsOrig(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, xf: lean_obj::Obj, xa: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_app_fn_args_orig;
    native fn l_SleanElabDecl_withBoundedAppFnArgs(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, max_args: lean_obj::Nat, xf: lean_obj::Obj, xa: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_bounded_app_fn_args;
    native fn l_SleanElabDecl_withBoundedAppFnArgsOrig(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, max_args: lean_obj::Nat, xf: lean_obj::Obj, xa: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_bounded_app_fn_args_orig;
    native fn l_SleanElabDecl_withBoundedAppFn(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, max_args: lean_obj::Nat, xf: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_bounded_app_fn;
    native fn l_SleanElabDecl_withBoundedAppFnOrig(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, max_args: lean_obj::Nat, xf: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_bounded_app_fn_orig;
    native fn l_SleanElabDecl_withBindingDomain(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_binding_domain;
    native fn l_SleanElabDecl_withBindingDomainOrig(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_binding_domain_orig;
}

lean_obj::export! {
    native fn l_SleanElabDecl_withBindingBodyPrime(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, control: lean_types::init::control::basic::MonadControlT<lean_obj::Obj, lean_obj::Obj>, _b: _ O, n: lean_types::init::prelude::Name, v: lean_obj::Obj, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_binding_body_prime;
    native fn l_SleanElabDecl_withBindingBodyPrimeOrig(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, control: lean_types::init::control::basic::MonadControlT<lean_obj::Obj, lean_obj::Obj>, _b: _ O, n: lean_types::init::prelude::Name, v: lean_obj::Obj, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_binding_body_prime_orig;
    native fn l_SleanElabDecl_withBindingBody(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, control: lean_types::init::control::basic::MonadControlT<lean_obj::Obj, lean_obj::Obj>, n: lean_types::init::prelude::Name, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_binding_body;
    native fn l_SleanElabDecl_withBindingBodyOrig(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, control: lean_types::init::control::basic::MonadControlT<lean_obj::Obj, lean_obj::Obj>, n: lean_types::init::prelude::Name, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_binding_body_orig;
    native fn l_SleanElabDecl_withProj(_a: _ O, inhabited: lean_types::init::prelude::Inhabited<lean_obj::Obj>, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_proj;
    native fn l_SleanElabDecl_withProjOrig(_a: _ O, inhabited: lean_types::init::prelude::Inhabited<lean_obj::Obj>, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_proj_orig;
    native fn l_SleanElabDecl_withMDataExpr(_a: _ O, inhabited: lean_types::init::prelude::Inhabited<lean_obj::Obj>, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_m_data_expr;
    native fn l_SleanElabDecl_withMDataExprOrig(_a: _ O, inhabited: lean_types::init::prelude::Inhabited<lean_obj::Obj>, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_m_data_expr_orig;
    native fn l_SleanElabDecl_withLetVarType(_a: _ O, inhabited: lean_types::init::prelude::Inhabited<lean_obj::Obj>, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_let_var_type;
    native fn l_SleanElabDecl_withLetVarTypeOrig(_a: _ O, inhabited: lean_types::init::prelude::Inhabited<lean_obj::Obj>, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_let_var_type_orig;
    native fn l_SleanElabDecl_withLetValue(_a: _ O, inhabited: lean_types::init::prelude::Inhabited<lean_obj::Obj>, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_let_value;
    native fn l_SleanElabDecl_withLetValueOrig(_a: _ O, inhabited: lean_types::init::prelude::Inhabited<lean_obj::Obj>, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_let_value_orig;
    native fn l_SleanElabDecl_withLetBody(_a: _ O, inhabited: lean_types::init::prelude::Inhabited<lean_obj::Obj>, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, control: lean_types::init::control::basic::MonadControlT<lean_obj::Obj, lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_let_body;
    native fn l_SleanElabDecl_withLetBodyOrig(_a: _ O, inhabited: lean_types::init::prelude::Inhabited<lean_obj::Obj>, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, control: lean_types::init::control::basic::MonadControlT<lean_obj::Obj, lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_let_body_orig;
    native fn l_SleanElabDecl_withNaryFn(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_nary_fn;
    native fn l_SleanElabDecl_withNaryFnOrig(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_nary_fn_orig;
    native fn l_SleanElabDecl_withNaryArg(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, arg_idx: lean_obj::Nat, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::with_nary_arg;
    native fn l_SleanElabDecl_withNaryArgOrig(_a: _ O, _m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, reader: lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>, wr: lean_types::init::prelude::MonadWithReaderOf<lean_obj::Obj>, arg_idx: lean_obj::Nat, x: lean_obj::Obj) -> lean_obj::Obj = crate::pp::selftest::with_nary_arg_orig;
    native fn l_SleanElabDecl_nextExtraPos(_m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, state: lean_types::init::prelude::MonadStateOf<lean_obj::Obj>) -> lean_obj::Obj = crate::pp::sub_expr_generic::entries::next_extra_pos;
    native fn l_SleanElabDecl_nextExtraPosOrig(_m: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, state: lean_types::init::prelude::MonadStateOf<lean_obj::Obj>) -> lean_obj::Obj = crate::pp::selftest::next_extra_pos_orig;
}

/// `descend` through its generic symbol.
pub fn descend_orig(wr: Wr, child: Expr, idx: Nat, x: Obj) -> Obj {
    crate::pp::sub_expr_generic::entries::descend(wr, child, idx, x)
}
/// `withAppFn` through its generic symbol.
pub fn with_app_fn_orig(monad: M, reader: Rd, wr: Wr, x: Obj) -> Obj {
    crate::pp::sub_expr_generic::entries::with_app_fn(monad, reader, wr, x)
}
/// `withAppArg` through its generic symbol.
pub fn with_app_arg_orig(monad: M, reader: Rd, wr: Wr, x: Obj) -> Obj {
    crate::pp::sub_expr_generic::entries::with_app_arg(monad, reader, wr, x)
}
/// `withType` through its generic symbol.
pub fn with_type_orig(monad: M, reader: Rd, wr: Wr, lift: MonadLiftT<Obj, Obj>, x: Obj) -> Obj {
    crate::pp::sub_expr_generic::entries::with_type(monad, reader, wr, lift, x)
}
/// `withAppFnArgs` through its generic symbol.
pub fn with_app_fn_args_orig(monad: M, reader: Rd, wr: Wr, xf: Obj, xa: Obj) -> Obj {
    crate::pp::sub_expr_generic::entries::with_app_fn_args(monad, reader, wr, xf, xa)
}
/// `withBoundedAppFnArgs` through its generic symbol.
pub fn with_bounded_app_fn_args_orig(
    monad: M,
    reader: Rd,
    wr: Wr,
    max_args: Nat,
    xf: Obj,
    xa: Obj,
) -> Obj {
    crate::pp::sub_expr_generic::entries::with_bounded_app_fn_args(
        monad, reader, wr, max_args, xf, xa,
    )
}
/// `withBoundedAppFn` through its generic symbol.
pub fn with_bounded_app_fn_orig(monad: M, reader: Rd, wr: Wr, max_args: Nat, xf: Obj) -> Obj {
    crate::pp::sub_expr_generic::entries::with_bounded_app_fn(monad, reader, wr, max_args, xf)
}
/// `withBindingDomain` through its generic symbol.
pub fn with_binding_domain_orig(monad: M, reader: Rd, wr: Wr, x: Obj) -> Obj {
    crate::pp::sub_expr_generic::entries::with_binding_domain(monad, reader, wr, x)
}
/// `withBindingBody'` through its generic symbol.
pub fn with_binding_body_prime_orig(
    monad: M,
    reader: Rd,
    wr: Wr,
    control: Ctl,
    n: Name,
    v: Obj,
    x: Obj,
) -> Obj {
    crate::pp::sub_expr_generic::entries::with_binding_body_prime(
        monad, reader, wr, control, n, v, x,
    )
}
/// `withBindingBody` through its generic symbol.
pub fn with_binding_body_orig(monad: M, reader: Rd, wr: Wr, control: Ctl, n: Name, x: Obj) -> Obj {
    crate::pp::sub_expr_generic::entries::with_binding_body(monad, reader, wr, control, n, x)
}
/// `withProj` through its generic symbol.
pub fn with_proj_orig(inhabited: Inhabited<Obj>, monad: M, reader: Rd, wr: Wr, x: Obj) -> Obj {
    crate::pp::sub_expr_generic::entries::with_proj(inhabited, monad, reader, wr, x)
}
/// `withMDataExpr` through its generic symbol.
pub fn with_m_data_expr_orig(
    inhabited: Inhabited<Obj>,
    monad: M,
    reader: Rd,
    wr: Wr,
    x: Obj,
) -> Obj {
    crate::pp::sub_expr_generic::entries::with_m_data_expr(inhabited, monad, reader, wr, x)
}
/// `withLetVarType` through its generic symbol.
pub fn with_let_var_type_orig(
    inhabited: Inhabited<Obj>,
    monad: M,
    reader: Rd,
    wr: Wr,
    x: Obj,
) -> Obj {
    crate::pp::sub_expr_generic::entries::with_let_var_type(inhabited, monad, reader, wr, x)
}
/// `withLetValue` through its generic symbol.
pub fn with_let_value_orig(inhabited: Inhabited<Obj>, monad: M, reader: Rd, wr: Wr, x: Obj) -> Obj {
    crate::pp::sub_expr_generic::entries::with_let_value(inhabited, monad, reader, wr, x)
}
/// `withLetBody` through its generic symbol.
pub fn with_let_body_orig(
    inhabited: Inhabited<Obj>,
    monad: M,
    reader: Rd,
    wr: Wr,
    control: Ctl,
    x: Obj,
) -> Obj {
    crate::pp::sub_expr_generic::entries::with_let_body(inhabited, monad, reader, wr, control, x)
}
/// `withNaryFn` through its generic symbol.
pub fn with_nary_fn_orig(monad: M, reader: Rd, wr: Wr, x: Obj) -> Obj {
    crate::pp::sub_expr_generic::entries::with_nary_fn(monad, reader, wr, x)
}
/// `withNaryArg` through its generic symbol.
pub fn with_nary_arg_orig(monad: M, reader: Rd, wr: Wr, arg_idx: Nat, x: Obj) -> Obj {
    crate::pp::sub_expr_generic::entries::with_nary_arg(monad, reader, wr, arg_idx, x)
}
/// `nextExtraPos` through its generic symbol.
pub fn next_extra_pos_orig(monad: M, state: MonadStateOf<Obj>) -> Obj {
    crate::pp::sub_expr_generic::entries::next_extra_pos(monad, state)
}

/// The entry points, referenced so that the linker keeps them.
pub fn probes() -> Vec<*const ()> {
    vec![
        l_SleanElabDecl_descend as *const (),
        l_SleanElabDecl_descendOrig as *const (),
        l_SleanElabDecl_withAppFn as *const (),
        l_SleanElabDecl_withAppFnOrig as *const (),
        l_SleanElabDecl_withAppArg as *const (),
        l_SleanElabDecl_withAppArgOrig as *const (),
        l_SleanElabDecl_withType as *const (),
        l_SleanElabDecl_withTypeOrig as *const (),
        l_SleanElabDecl_withAppFnArgs as *const (),
        l_SleanElabDecl_withAppFnArgsOrig as *const (),
        l_SleanElabDecl_withBoundedAppFnArgs as *const (),
        l_SleanElabDecl_withBoundedAppFnArgsOrig as *const (),
        l_SleanElabDecl_withBoundedAppFn as *const (),
        l_SleanElabDecl_withBoundedAppFnOrig as *const (),
        l_SleanElabDecl_withBindingDomain as *const (),
        l_SleanElabDecl_withBindingDomainOrig as *const (),
        l_SleanElabDecl_withBindingBodyPrime as *const (),
        l_SleanElabDecl_withBindingBodyPrimeOrig as *const (),
        l_SleanElabDecl_withBindingBody as *const (),
        l_SleanElabDecl_withBindingBodyOrig as *const (),
        l_SleanElabDecl_withProj as *const (),
        l_SleanElabDecl_withProjOrig as *const (),
        l_SleanElabDecl_withMDataExpr as *const (),
        l_SleanElabDecl_withMDataExprOrig as *const (),
        l_SleanElabDecl_withLetVarType as *const (),
        l_SleanElabDecl_withLetVarTypeOrig as *const (),
        l_SleanElabDecl_withLetValue as *const (),
        l_SleanElabDecl_withLetValueOrig as *const (),
        l_SleanElabDecl_withLetBody as *const (),
        l_SleanElabDecl_withLetBodyOrig as *const (),
        l_SleanElabDecl_withNaryFn as *const (),
        l_SleanElabDecl_withNaryFnOrig as *const (),
        l_SleanElabDecl_withNaryArg as *const (),
        l_SleanElabDecl_withNaryArgOrig as *const (),
        l_SleanElabDecl_nextExtraPos as *const (),
        l_SleanElabDecl_nextExtraPosOrig as *const (),
    ]
}
