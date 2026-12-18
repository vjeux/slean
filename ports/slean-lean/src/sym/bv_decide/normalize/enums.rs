//! Port of the first-order parts of Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/Enums.lean` (Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0): the enum translation's name scheme (`getBitVecSize`, `mkRealizedName`,
//! `isRealizedName?`, `enumToBitVecType?`) and its simprocs (`enumToBitVecCtor`,
//! `enumEqToBitVecEq`). The realizers (`realizeConst` continuations), `mkCondChain` and
//! `enumCases` (closure arguments) and `enumsPass` stay Lean's.

use crate::core::rt::trace::MetaStack;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::simp::simp_m::{Result as R, ResultApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::SimpM;
use lean_types::prelude::*;
use slean_rt::containers::HashMapExt;

type Res<T> = Result<T, Exception>;

crate::name! {
    EQ = "Eq",
    BITVEC_OF_NAT = "BitVec.ofNat",
}

const ENUM_TO_BIT_VEC_SUFFIX: &str = "enumToBitVec";
const EQ_IFF_ENUM_TO_BIT_VEC_EQ_SUFFIX: &str = "eq_iff_enumToBitVec_eq";
const ENUM_TO_BIT_VEC_LE_SUFFIX: &str = "enumToBitVec_le";
const MATCH_EQ_COND_SUFFIX: &str = "eq_cond_enumToBitVec";

/// `getBitVecSize domainSize`: the bits that index `domainSize` constructors.
pub fn get_bit_vec_size(domain_size: &Nat) -> Nat {
    let bv_size = slean_init::arith::init::data::nat::log2::log2(domain_size);
    if slean_rt::nat::pow(&Nat::small(2), &bv_size) == *domain_size {
        bv_size
    } else {
        bv_size.add(&Nat::small(1))
    }
}

/// `mkRealizedName env declName suffix`: `declName.suffix`, private.
pub fn mk_realized_name(env: &LeanEnvironment, decl_name: &Name, suffix: &str) -> Name {
    crate::core::modifiers::mk_private_name(env, Name::str(decl_name.clone(), LString::new(suffix)))
}

/// `isRealizedName?.isSupportedSuffix s`.
pub fn is_supported_suffix(s: &str) -> bool {
    s == ENUM_TO_BIT_VEC_SUFFIX
        || s == EQ_IFF_ENUM_TO_BIT_VEC_EQ_SUFFIX
        || s == ENUM_TO_BIT_VEC_LE_SUFFIX
        || s == MATCH_EQ_COND_SUFFIX
}

/// `isRealizedName? env name`: the declaration and suffix a realized name was made from.
pub fn is_realized_name_q(env: &LeanEnvironment, name: &Name) -> Option<(Name, LString)> {
    let NameView::Str { pre: p, str: s } = name.view() else {
        return None;
    };
    if !is_supported_suffix(s.as_str()) {
        return None;
    }
    let unexported = crate::env::environment::set_exporting(env.clone(), false);
    let cands = [
        p.clone(),
        crate::core::private_name::private_to_user_name(p.clone()),
    ];
    let decl_name = cands
        .into_iter()
        .find(|c| crate::env::environment::contains(unexported.clone(), c.clone(), true))?;
    if !lean_types::externs::init::prelude::name_beq(
        name,
        &mk_realized_name(env, &decl_name, s.as_str()),
    ) {
        return None;
    }
    Some((decl_name, s.clone()))
}

/// `enumToBitVecType? env fn`: the enum an `enumToBitVec` function translates.
pub fn enum_to_bit_vec_type_q(env: &LeanEnvironment, f: &Name) -> Option<Name> {
    let NameView::Str { str: s, .. } = f.view() else {
        return None;
    };
    if s.as_str() != ENUM_TO_BIT_VEC_SUFFIX {
        return None;
    }
    let unexported = crate::env::environment::set_exporting(env.clone(), false);
    let found = crate::env::environment::find_q(unexported, f.clone(), false);
    let decl = found.get()?;
    let ty = crate::data::vocab::declaration::ci_type(decl);
    let ExprView::ForallE { binder_type, .. } = ty.view() else {
        return None;
    };
    let ExprView::Const {
        decl_name: enum_type,
        ..
    } = binder_type.view()
    else {
        return None;
    };
    if !lean_types::externs::init::prelude::name_beq(
        f,
        &mk_realized_name(env, enum_type, ENUM_TO_BIT_VEC_SUFFIX),
    ) {
        return None;
    }
    Some(enum_type.clone())
}

/// `enumToBitVecCtor e`: `T.enumToBitVec T.ctor` as the constructor's index.
pub fn enum_to_bit_vec_ctor(d: &mut SimpM<'_>, e: &Expr) -> Res<R> {
    let rfl = || R::rfl(false, false);
    let ExprView::App { r#fn, arg } = e.view() else {
        return Ok(rfl());
    };
    let ExprView::Const { decl_name: f, .. } = r#fn.view() else {
        return Ok(rfl());
    };
    let ExprView::Const { decl_name: a, .. } = arg.view() else {
        return Ok(rfl());
    };
    let env = {
        use crate::core::rt::core_m::CoreOps;
        d.meta_m().inner().env()
    };
    let Some(p) = enum_to_bit_vec_type_q(&env, f) else {
        return Ok(rfl());
    };
    if !super::procs::is_enum_type(d.meta_m_mut(), &p)? {
        return Ok(rfl());
    }
    let info = crate::core::rt::monad_env::get_const_info(d.meta_m_mut(), p.clone())?;
    let ConstantInfoView::InductInfo { val } = info.view() else {
        // `unreachable!` at `SimpM`: the panic, then `SimpM`'s `default` (`throwError "<default>"`).
        return crate::sym::simp::simp_m::panic_default(
            d,
            "PANIC at _private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.enumToBitVecCtor Lean.Meta.Tactic.BVDecide.Normalize.Enums:423:51: unreachable code has been reached",
        );
    };
    let ctors: Vec<Name> = val.ctors().iter().cloned().collect();
    let Some(idx) = ctors
        .iter()
        .position(|c| lean_types::externs::init::prelude::name_beq(c, a))
    else {
        return Ok(rfl());
    };
    let bv_size = get_bit_vec_size(&Nat::from_u64(ctors.len() as u64));
    let v = Nat::from_u64(idx as u64).modulo(&slean_rt::nat::pow(&Nat::small(2), &bv_size));
    let lit = Expr::app(
        Expr::app(
            Expr::r#const(BITVEC_OF_NAT.get().clone(), lean_types::List::nil()),
            crate::data::vocab::expr::mk_nat_lit(bv_size),
        ),
        crate::data::vocab::expr::mk_nat_lit(v),
    );
    let ground = crate::sym::sym_m::share(d.inner_mut().inner_mut(), lit)?;
    let proof = crate::meta::app_builder::exports::mk_eq_refl(d.meta_m_mut(), ground.clone())?;
    Ok(R::step(ground, proof, true, false))
}

/// `enumEqToBitVecEq index e`: an equation of enums as one of their translations.
pub fn enum_eq_to_bit_vec_eq(
    d: &mut SimpM<'_>,
    index: &HashMap<Name, lean_types::lean::meta::tactic::bv_decide::normalize::enums::EnumInfo>,
    e: &Expr,
) -> Res<R> {
    let rfl = || R::rfl(false, false);
    let (h, args) = crate::sym::expr_match::safe::spine(e);
    let Some(a) = crate::sym::expr_match::safe::app_of(&h, &args, EQ.get(), 3) else {
        return Ok(rfl());
    };
    let (alpha, lhs, rhs) = (a[0].clone(), a[1].clone(), a[2].clone());
    let head = crate::data::vocab::expr::get_app_fn_prime(&alpha);
    let ExprView::Const { decl_name: ty, .. } = head.view() else {
        return Ok(rfl());
    };
    let Some(info) = index.get(ty) else {
        return Ok(rfl());
    };
    let info = info.clone();
    let m = d.meta_m_mut();
    let lhs_bv = crate::meta::app_builder::exports::mk_app_m(
        m,
        info.to_bit_vec().clone(),
        LArray::from_vec(vec![lhs.clone()]),
    )?;
    let rhs_bv = crate::meta::app_builder::exports::mk_app_m(
        m,
        info.to_bit_vec().clone(),
        LArray::from_vec(vec![rhs.clone()]),
    )?;
    let expr2 = crate::meta::app_builder::exports::mk_eq(m, lhs_bv, rhs_bv)?;
    let lemma = crate::meta::app_builder::exports::mk_app_m(
        m,
        info.to_bit_vec_lemma().clone(),
        LArray::from_vec(vec![lhs, rhs]),
    )?;
    let proof = crate::meta::app_builder::exports::mk_prop_ext(m, lemma)?;
    let expr2 = crate::sym::sym_m::share(d.inner_mut().inner_mut(), expr2)?;
    Ok(R::step(expr2, proof, false, false))
}

// ----- The realizers, `mkCondChain`, `enumCases`, `enumsPass` (Enums.lean:41-544)

crate::name! {
    BIT_VEC = "BitVec",
    IFF = "Iff",
    BEQ = "BEq",
    BEQ_BEQ = "BEq.beq",
    COND = "cond",
    LE = "LE",
    LE_LE = "LE.le",
    UNIT = "Unit",
    UNIT_UNIT = "Unit.unit",
    BIT_VEC_EQ_IFF_EQ_OF_INV = "BitVec.eq_iff_eq_of_inv",
    BINDER_X = "x",
    BINDER_Y = "y",
    BINDER_A = "a",
    BINDER_H = "h",
    BINDER_INVERSE = "inverse",
    TRACE_BV = "Meta.Tactic.bv",
}

/// The module and private prefix of the panic messages.
const MODULE: &str = "Lean.Meta.Tactic.BVDecide.Normalize.Enums";
const PRIVATE: &str =
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize";
const UNREACHABLE: &str = "unreachable code has been reached";

type MetaM<'a> = lean_types::monad::MetaM<'a>;

lean_obj::import! {
    /// `xs[i]!` on a `List` (`List.get!Internal`): the panic and `default` when out of range.
    fn list_get_bang(inst: &lean_obj::Obj, xs: &lean_obj::Obj, i: Nat) -> lean_obj::Obj = "l_List_get_x21Internal___redArg";
}

/// `(default : Expr)` as its `Inhabited` instance.
fn inhabited_expr() -> lean_types::init::prelude::Inhabited<Expr> {
    crate::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .clone()
}

/// `(default : Name)` (`Name.anonymous`) as its `Inhabited` instance.
fn inhabited_name() -> lean_types::init::prelude::Inhabited<Name> {
    lean_types::init::prelude::Inhabited::from_obj(Name::anonymous().into_obj())
}

/// `toExpr n` for a `Nat` (`mkNatLit`).
fn nat_expr(n: Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n)
}

/// `toExpr (BitVec.ofNat w v)`: `BitVec.ofNat w (v % 2^w)`.
fn bit_vec_expr(w: &Nat, v: &Nat) -> Expr {
    let v = v.modulo(&slean_rt::nat::pow(&Nat::small(2), w));
    Expr::app(
        Expr::app(
            Expr::r#const(BITVEC_OF_NAT.get().clone(), lean_types::List::nil()),
            nat_expr(w.clone()),
        ),
        nat_expr(v),
    )
}

/// `mkApp (mkConst ``BitVec) (toExpr w)` (also `toTypeExpr (BitVec w)`).
fn bit_vec_type(w: &Nat) -> Expr {
    Expr::app(
        Expr::r#const(BIT_VEC.get().clone(), lean_types::List::nil()),
        nat_expr(w.clone()),
    )
}

fn const0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

/// `[0]` as universe levels.
fn levels_zero() -> lean_types::List<lean_types::lean::level::Level> {
    use lean_types::lean::level::{Level, LevelApi};
    lean_types::List::cons(Level::zero(), lean_types::List::nil())
}

/// `levelParams.map mkLevelParam`.
fn level_params_of(
    names: &lean_types::List<Name>,
) -> lean_types::List<lean_types::lean::level::Level> {
    use lean_types::lean::level::{Level, LevelApi};
    lean_types::List::from_vec(names.iter().map(|n| Level::param(n.clone())).collect())
}

/// `mkRecOnName declName`.
fn mk_rec_on_name(decl_name: &Name) -> Name {
    Name::str(decl_name.clone(), LString::new("recOn"))
}

fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
}

fn env_of(m: &MetaM<'_>) -> LeanEnvironment {
    use crate::core::rt::core_m::CoreOps;
    m.inner().env()
}

fn with_local_decl_d<T>(
    m: &mut MetaM<'_>,
    n: &Name,
    ty: Expr,
    k: impl FnOnce(&mut MetaM<'_>, Expr) -> Res<T>,
) -> Res<T> {
    use crate::meta::basic::MetaOps;
    m.with_local_decl(
        n.clone(),
        lean_types::lean::expr::BinderInfo::Default,
        ty,
        k,
    )
}

/// `withLocalDeclsDND declInfos k`: the declarations one after the other (`withLocalDecls.loop`).
fn with_local_decls_dnd<T>(
    m: &mut MetaM<'_>,
    decls: &[(Name, Expr)],
    acc: Vec<Expr>,
    k: &mut dyn FnMut(&mut MetaM<'_>, &[Expr]) -> Res<T>,
) -> Res<T> {
    if acc.len() < decls.len() {
        let (n, ty) = decls[acc.len()].clone();
        with_local_decl_d(m, &n, ty, move |m, x| {
            let mut acc = acc;
            acc.push(x);
            with_local_decls_dnd(m, decls, acc, k)
        })
    } else {
        k(m, &acc)
    }
}

/// `mkLambdaFVars xs e` with its defaults.
fn mk_lambda_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> Res<Expr> {
    crate::meta::binding::exports::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

/// `mkForallFVars xs e` with its defaults.
fn mk_forall_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> Res<Expr> {
    crate::meta::binding::exports::mk_forall_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

/// `mkLetFVars xs e` with its defaults.
fn mk_let_fvars(m: &mut MetaM<'_>, xs: &[Expr], e: Expr) -> Res<Expr> {
    crate::meta::binding::exports::mk_let_fvars(
        m,
        &LArray::from_vec(xs.to_vec()),
        e,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

fn mk_arrow(m: &mut MetaM<'_>, d: Expr, b: Expr) -> Res<Expr> {
    crate::env::core_m_ops::mk_arrow(m.inner_mut(), d, b)
}

fn mk_eq(m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<Expr> {
    crate::meta::app_builder::exports::mk_eq(m, a, b)
}

fn mk_eq_refl(m: &mut MetaM<'_>, a: Expr) -> Res<Expr> {
    crate::meta::app_builder::exports::mk_eq_refl(m, a)
}

fn mk_app_m(m: &mut MetaM<'_>, c: &Name, args: Vec<Expr>) -> Res<Expr> {
    crate::meta::app_builder::exports::mk_app_m(m, c.clone(), LArray::from_vec(args))
}

/// `addDecl decl`.
fn add_decl(m: &mut MetaM<'_>, decl: lean_types::lean::declaration::Declaration) -> Res<()> {
    crate::env::add_decl::add_decl(m.inner_mut(), decl, false).map(drop)
}

/// `.thmDecl { name, levelParams, type, value }` (`all := [name]`).
fn thm_decl(
    name: &Name,
    level_params: lean_types::List<Name>,
    ty: Expr,
    value: Expr,
) -> lean_types::lean::declaration::Declaration {
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, Declaration, DeclarationApi, TheoremVal, TheoremValApi,
    };
    Declaration::thm_decl(TheoremVal::mk(
        ConstantVal::mk(name.clone(), level_params, ty),
        value,
        lean_types::List::cons(name.clone(), lean_types::List::nil()),
    ))
}

/// `let .inductInfo info ← getConstInfo declName | unreachable!` at `decl` (`line:col`).
fn induct_info_or_panic(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    decl: &str,
    line: usize,
    col: usize,
) -> Res<lean_types::lean::declaration::InductiveVal> {
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    match info.view() {
        ConstantInfoView::InductInfo { val } => Ok(val.clone()),
        _ => crate::meta::imports::panic_meta(
            m,
            &format!("{PRIVATE}.{decl}"),
            MODULE,
            line,
            col,
            UNREACHABLE,
        ),
    }
}

/// `realizeConst forConst constName body` with a Rust body over `caps`.
fn realize_const(
    m: &mut MetaM<'_>,
    for_const: &Name,
    const_name: &Name,
    caps: Vec<lean_obj::Obj>,
    body: fn(&mut MetaM<'_>, &[lean_obj::Obj]) -> Res<()>,
) -> Res<()> {
    use lean_obj::Value as _;
    let act = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        0,
        move |m, caps, _| {
            body(m, caps)
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(lean_obj::Value::into_obj)
        },
    );
    crate::meta::realize::exports::realize_const(
        m,
        for_const.clone(),
        const_name.clone(),
        act.into_obj(),
    )
    .map(drop)
}

/// `getEnumToBitVecFor declName`: `declName.enumToBitVec : declName → BitVec w` (realized), the
/// map from each constructor to its index.
pub fn get_enum_to_bit_vec_for(m: &mut MetaM<'_>, decl_name: &Name) -> Res<Name> {
    use lean_obj::Value as _;
    let name = mk_realized_name(&env_of(m), decl_name, ENUM_TO_BIT_VEC_SUFFIX);
    realize_const(
        m,
        decl_name,
        &name,
        vec![decl_name.clone().into_obj(), name.clone().into_obj()],
        |m, caps| enum_to_bit_vec_body(m, Name::cast_ref(&caps[0]), Name::cast_ref(&caps[1])),
    )?;
    Ok(name)
}

fn enum_to_bit_vec_body(m: &mut MetaM<'_>, decl_name: &Name, name: &Name) -> Res<()> {
    use crate::core::rt::message::{MessageData, of_str};
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, Declaration, DeclarationApi, DefinitionSafety, DefinitionVal,
        DefinitionValApi, InductiveValApi, ReducibilityHints, ReducibilityHintsApi,
    };
    use lean_types::lean::level::{Level, LevelApi};
    let env = env_of(m);
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::InductInfo {
        val: inductive_info,
    } = info.view()
    else {
        let msg = MessageData::compose(
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            of_str(" is not an inductive."),
        );
        return crate::meta::imports::throw_error_meta(m, msg);
    };
    let inductive_info = inductive_info.clone();
    if !super::procs::is_enum_type(m, decl_name)? {
        let msg = MessageData::compose(
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            of_str(" is not an enum inductive."),
        );
        return crate::meta::imports::throw_error_meta(m, msg);
    }
    let domain_size = inductive_info.ctors().iter().count() as u64;
    let bv_size = get_bit_vec_size(&Nat::from_u64(domain_size));
    let bv_type = bit_vec_type(&bv_size);
    let level_param_names = inductive_info.to_constant_val().level_params().clone();
    let level_params = level_params_of(&level_param_names);
    let decl_type = Expr::r#const(decl_name.clone(), level_params.clone());
    let translator = with_local_decl_d(m, BINDER_X.get(), decl_type.clone(), |m, x| {
        let motive = Expr::lam(
            Name::anonymous(),
            decl_type.clone(),
            bv_type.clone(),
            lean_types::lean::expr::BinderInfo::Default,
        );
        let rec_levels = lean_types::List::cons(Level::succ(Level::zero()), level_params.clone());
        let rec_on = Expr::app(
            Expr::app(Expr::r#const(mk_rec_on_name(decl_name), rec_levels), motive),
            x.clone(),
        );
        let translator = (0..domain_size).fold(rec_on, |acc, i| {
            Expr::app(acc, bit_vec_expr(&bv_size, &Nat::from_u64(i)))
        });
        mk_lambda_fvars(m, &[x], translator)
    })?;
    let ty = mk_arrow(m, decl_type, bv_type)?;
    let height = crate::env::environment::get_max_height(env, translator.clone());
    add_decl(
        m,
        Declaration::defn_decl(DefinitionVal::mk(
            ConstantVal::mk(name.clone(), level_param_names, ty),
            translator,
            ReducibilityHints::regular(height.wrapping_add(1)),
            DefinitionSafety::Safe,
            lean_types::List::cons(name.clone(), lean_types::List::nil()),
        )),
    )
}

/// `mkCondChain input retType discrs values acc`: `bif input == discrs 0 then values[0] else ...`
/// around `acc`, the `BEq (BitVec w)` instance synthesized once (`go`). `discrs i` is the value
/// of `BitVec.ofNat w`'s argument.
pub fn mk_cond_chain(
    m: &mut MetaM<'_>,
    w: &Nat,
    input: &Expr,
    discrs: &dyn Fn(usize) -> Nat,
    values: &[Expr],
    acc: Expr,
) -> Res<Expr> {
    let inst_beq = crate::meta::synth_instance::exports::synth_instance(
        m,
        Expr::app(
            Expr::r#const(BEQ.get().clone(), levels_zero()),
            bit_vec_type(w),
        ),
        lean_types::Option::none(),
    )?;
    let mut acc = acc;
    for (counter, value) in values.iter().enumerate() {
        let eq = mk_app_n(
            Expr::r#const(BEQ_BEQ.get().clone(), levels_zero()),
            &[
                bit_vec_type(w),
                inst_beq.clone(),
                input.clone(),
                bit_vec_expr(w, &discrs(counter)),
            ],
        );
        acc = mk_app_m(m, COND.get(), vec![eq, value.clone(), acc])?;
    }
    Ok(acc)
}

/// `enumCases declName motive value context f`: `declName.recOn motive value (f c₀) (f c₁) ...`.
pub fn enum_cases<C>(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    motive: Expr,
    value: Expr,
    context: &[C],
    f: &mut dyn FnMut(&mut MetaM<'_>, &C) -> Res<Expr>,
) -> Res<Expr> {
    let mut args = vec![
        lean_types::Option::some(motive),
        lean_types::Option::some(value),
    ];
    for c in context {
        args.push(lean_types::Option::some(f(m, c)?));
    }
    crate::meta::app_builder::exports::mk_app_opt_m(
        m,
        mk_rec_on_name(decl_name),
        LArray::from_vec(args),
    )
}

/// `getEqIffEnumToBitVecEqFor declName`: the realized `∀ (x y : declName), x = y ↔
/// x.enumToBitVec = y.enumToBitVec`, proved through an inverse of `enumToBitVec`.
pub fn get_eq_iff_enum_to_bit_vec_eq_for(m: &mut MetaM<'_>, decl_name: &Name) -> Res<Name> {
    use lean_obj::Value as _;
    let name = mk_realized_name(&env_of(m), decl_name, EQ_IFF_ENUM_TO_BIT_VEC_EQ_SUFFIX);
    realize_const(
        m,
        decl_name,
        &name,
        vec![decl_name.clone().into_obj(), name.clone().into_obj()],
        |m, caps| eq_iff_body(m, Name::cast_ref(&caps[0]), Name::cast_ref(&caps[1])),
    )?;
    Ok(name)
}

fn eq_iff_body(m: &mut MetaM<'_>, decl_name: &Name, name: &Name) -> Res<()> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::declaration::InductiveValApi;
    let inductive_info = induct_info_or_panic(m, decl_name, "getEqIffEnumToBitVecEqFor", 158, 60)?;
    let level_param_names = inductive_info.to_constant_val().level_params().clone();
    let level_params = level_params_of(&level_param_names);
    let enum_to_bit_vec =
        Expr::r#const(get_enum_to_bit_vec_for(m, decl_name)?, level_params.clone());
    let ctors: Vec<Name> = inductive_info.ctors().iter().cloned().collect();
    let bv_size = get_bit_vec_size(&Nat::from_u64(ctors.len() as u64));
    let bv_type = bit_vec_type(&bv_size);
    let decl_type = Expr::r#const(decl_name.clone(), level_params.clone());
    // ∀ (x y : declName), x = y ↔ enumToBitVec x = enumToBitVec y
    let ty = with_local_decl_d(m, BINDER_X.get(), decl_type.clone(), |m, x| {
        with_local_decl_d(m, BINDER_Y.get(), decl_type.clone(), |m, y| {
            let lhs = mk_eq(m, x.clone(), y.clone())?;
            let rhs = mk_eq(
                m,
                Expr::app(enum_to_bit_vec.clone(), x.clone()),
                Expr::app(enum_to_bit_vec.clone(), y.clone()),
            )?;
            let statement = Expr::app(Expr::app(const0(IFF.get()), lhs), rhs);
            mk_forall_fvars(m, &[x, y], statement)
        })
    })?;
    // the inverse of enumToBitVec
    let inverse_value = with_local_decl_d(m, BINDER_X.get(), bv_type.clone(), |m, x| {
        let ctor_exprs: Vec<Expr> = ctors
            .iter()
            .map(|c| Expr::r#const(c.clone(), level_params.clone()))
            .collect();
        let head = ::lean_obj::retype(
            slean_init::core_data::init::data::list::basic_aux::list_head_bang(
                ::lean_obj::retype_ref(&inhabited_expr()),
                ::lean_obj::retype_ref(&lean_types::List::from_vec(ctor_exprs.clone())),
            ),
        );
        let inv = mk_cond_chain(
            m,
            &bv_size,
            &x,
            &|i| Nat::from_u64(i as u64),
            &ctor_exprs,
            head,
        )?;
        mk_lambda_fvars(m, &[x], inv)
    })?;
    let inv_type = mk_arrow(m, bv_type, decl_type.clone())?;
    let value = m.with_let_decl(
        BINDER_INVERSE.get().clone(),
        inv_type,
        inverse_value,
        false,
        0,
        |m, inv| {
            let to_bv_to_enum =
                |e: Expr| Expr::app(inv.clone(), Expr::app(enum_to_bit_vec.clone(), e));
            let inv_proof = with_local_decl_d(m, BINDER_X.get(), decl_type.clone(), |m, x| {
                let motive = with_local_decl_d(m, BINDER_Y.get(), decl_type.clone(), |m, y| {
                    let eq = mk_eq(m, to_bv_to_enum(y.clone()), y.clone())?;
                    mk_lambda_fvars(m, &[y], eq)
                })?;
                let proof = enum_cases(m, decl_name, motive, x.clone(), &ctors, &mut |m, c| {
                    mk_eq_refl(
                        m,
                        to_bv_to_enum(Expr::r#const(c.clone(), level_params.clone())),
                    )
                })?;
                mk_lambda_fvars(m, &[x], proof)
            })?;
            let value = mk_app_m(
                m,
                BIT_VEC_EQ_IFF_EQ_OF_INV.get(),
                vec![enum_to_bit_vec.clone(), inv.clone(), inv_proof],
            )?;
            mk_let_fvars(m, &[inv], value)
        },
    )?;
    add_decl(m, thm_decl(name, level_param_names, ty, value))
}

/// `getEnumToBitVecLeFor declName`: the realized `∀ (x : declName), x.enumToBitVec ≤
/// BitVec.ofNat w (domainSize - 1)`, by cases and `decide`.
pub fn get_enum_to_bit_vec_le_for(m: &mut MetaM<'_>, decl_name: &Name) -> Res<Name> {
    use lean_obj::Value as _;
    let name = mk_realized_name(&env_of(m), decl_name, ENUM_TO_BIT_VEC_LE_SUFFIX);
    realize_const(
        m,
        decl_name,
        &name,
        vec![decl_name.clone().into_obj(), name.clone().into_obj()],
        |m, caps| le_body(m, Name::cast_ref(&caps[0]), Name::cast_ref(&caps[1])),
    )?;
    Ok(name)
}

fn le_body(m: &mut MetaM<'_>, decl_name: &Name, name: &Name) -> Res<()> {
    use lean_types::lean::declaration::InductiveValApi;
    let inductive_info = induct_info_or_panic(m, decl_name, "getEnumToBitVecLeFor", 217, 60)?;
    let level_param_names = inductive_info.to_constant_val().level_params().clone();
    let level_params = level_params_of(&level_param_names);
    let enum_to_bit_vec =
        Expr::r#const(get_enum_to_bit_vec_for(m, decl_name)?, level_params.clone());
    let ctors: Vec<Name> = inductive_info.ctors().iter().cloned().collect();
    let domain_size = ctors.len() as u64;
    let bv_size = get_bit_vec_size(&Nat::from_u64(domain_size));
    let bv_type = bit_vec_type(&bv_size);
    let decl_type = Expr::r#const(decl_name.clone(), level_params.clone());
    let max_value = bit_vec_expr(&bv_size, &Nat::from_u64(domain_size.saturating_sub(1)));
    let inst_le = crate::meta::synth_instance::exports::synth_instance(
        m,
        Expr::app(
            Expr::r#const(LE.get().clone(), levels_zero()),
            bv_type.clone(),
        ),
        lean_types::Option::none(),
    )?;
    let mk_statement = |e: Expr| {
        mk_app_n(
            Expr::r#const(LE_LE.get().clone(), levels_zero()),
            &[
                bv_type.clone(),
                inst_le.clone(),
                Expr::app(enum_to_bit_vec.clone(), e),
                max_value.clone(),
            ],
        )
    };
    // ∀ (x : declName), enumToBitVec x ≤ BitVec.ofNat bvSize (domainSize - 1)
    let (ty, value) = with_local_decl_d(m, BINDER_X.get(), decl_type, |m, x| {
        let statement = mk_statement(x.clone());
        let motive = mk_lambda_fvars(m, &[x.clone()], statement.clone())?;
        let cases = enum_cases(m, decl_name, motive, x.clone(), &ctors, &mut |m, c| {
            let statement = mk_statement(Expr::r#const(c.clone(), level_params.clone()));
            crate::meta::app_builder::exports::mk_decide_proof(m, statement)
        })?;
        let ty = mk_forall_fvars(m, &[x.clone()], statement)?;
        let value = mk_lambda_fvars(m, &[x], cases)?;
        Ok((ty, value))
    })?;
    add_decl(m, thm_decl(name, level_param_names, ty, value))
}

/// The matcher's type `∀ motive (x : discrType) ...` and levels for `getMatchEqCondForAux`'s
/// handlers: the level parameter names, the motive's universe (the last one), and `discrType`.
fn matcher_shape(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    handler: &str,
    line: usize,
) -> Res<(lean_types::List<Name>, lean_types::lean::level::Level, Expr)> {
    use lean_types::lean::level::{Level, LevelApi};
    let match_const_info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let level_param_names = crate::data::vocab::declaration::level_params(&match_const_info);
    let u = Level::param(::lean_obj::retype(
        slean_init::core_data::init::data::list::basic_aux::list_get_last_bang(
            ::lean_obj::retype_ref(&inhabited_name()),
            ::lean_obj::retype_ref(&level_param_names),
        ),
    ));
    let ty = crate::data::vocab::declaration::ci_type(&match_const_info);
    let discr_type = match ty.view() {
        ExprView::ForallE { body, .. } => match body.view() {
            ExprView::ForallE { binder_type, .. } => Some(binder_type.clone()),
            _ => None,
        },
        _ => None,
    };
    let Some(discr_type) = discr_type else {
        return crate::meta::imports::panic_meta(
            m,
            &format!("{PRIVATE}.getMatchEqCondForAux.{handler}"),
            MODULE,
            line,
            73,
            UNREACHABLE,
        );
    };
    Ok((level_param_names, u, discr_type))
}

/// `getMatchEqCondForAux.handleSimpleEnum declName thmName inductiveInfo ctors`: the theorem
/// that a match on every constructor is a `cond` chain on `enumToBitVec`.
pub fn handle_simple_enum(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    thm_name: &Name,
    inductive_info: &lean_types::lean::declaration::InductiveVal,
    ctors: &[lean_types::lean::declaration::ConstructorVal],
) -> Res<lean_types::lean::declaration::Declaration> {
    use lean_obj::Value as _;
    use lean_types::lean::declaration::{ConstructorValApi, InductiveValApi};
    let (level_param_names, u, discr_type) = matcher_shape(m, decl_name, "handleSimpleEnum", 272)?;
    let level_params = level_params_of(&level_param_names);
    let induct_name = inductive_info.to_constant_val().name().clone();
    let (ty, value) = with_local_decl_d(m, BINDER_A.get(), Expr::sort(u), |m, a| {
        with_local_decl_d(m, BINDER_X.get(), discr_type.clone(), |m, x| {
            let h_type = mk_arrow(m, const0(UNIT.get()), a.clone())?;
            let h_binders: Vec<(Name, Expr)> = ctors
                .iter()
                .map(|_| (BINDER_H.get().clone(), h_type.clone()))
                .collect();
            with_local_decls_dnd(m, &h_binders, Vec::new(), &mut |m, hs| {
                let mut args = vec![
                    Expr::lam(
                        BINDER_X.get().clone(),
                        discr_type.clone(),
                        a.clone(),
                        lean_types::lean::expr::BinderInfo::Default,
                    ),
                    x.clone(),
                ];
                args.extend(hs.iter().cloned());
                let lhs = mk_app_n(
                    Expr::r#const(decl_name.clone(), level_params.clone()),
                    &args,
                );
                let enum_to_bit_vec = get_enum_to_bit_vec_for(m, &induct_name)?;
                let domain_size = inductive_info.ctors().iter().count() as u64;
                let bv_size = get_bit_vec_size(&Nat::from_u64(domain_size));
                let applied_hs: Vec<Expr> = hs
                    .iter()
                    .map(|h| Expr::app(h.clone(), const0(UNIT_UNIT.get())))
                    .collect();
                let input = mk_app_m(m, &enum_to_bit_vec, vec![x.clone()])?;
                let first = Expr::from_obj(list_get_bang(
                    inhabited_expr().as_obj(),
                    lean_types::List::from_vec(applied_hs.clone()).as_obj(),
                    Nat::small(0),
                ));
                let rhs = mk_cond_chain(
                    m,
                    &bv_size,
                    &input,
                    &|i| ctors[i].cidx().clone(),
                    &applied_hs,
                    first,
                )?;
                let ty = mk_eq(m, lhs, rhs)?;
                let motive = mk_lambda_fvars(m, &[x.clone()], ty.clone())?;
                let mut sorted_hs: Vec<(Nat, Expr)> = hs
                    .iter()
                    .enumerate()
                    .map(|(i, h)| (ctors[i].cidx().clone(), h.clone()))
                    .collect();
                sorted_hs.sort_by(|p, q| p.0.cmp(&q.0));
                let cases = enum_cases(
                    m,
                    &induct_name,
                    motive,
                    x.clone(),
                    &sorted_hs,
                    &mut |m, h| mk_eq_refl(m, Expr::app(h.1.clone(), const0(UNIT_UNIT.get()))),
                )?;
                let mut fvars = vec![a.clone(), x.clone()];
                fvars.extend(hs.iter().cloned());
                let ty = mk_forall_fvars(m, &fvars, ty)?;
                let value = mk_lambda_fvars(m, &fvars, cases)?;
                Ok((ty, value))
            })
        })
    })?;
    Ok(thm_decl(thm_name, level_param_names, ty, value))
}

/// `getMatchEqCondForAux.handleEnumWithDefault declName thmName inductiveInfo ctors`: the same for
/// a match with a default alternative, which covers the other constructors (`intersperseDefault`).
pub fn handle_enum_with_default(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    thm_name: &Name,
    inductive_info: &lean_types::lean::declaration::InductiveVal,
    ctors: &[lean_types::lean::declaration::ConstructorVal],
) -> Res<lean_types::lean::declaration::Declaration> {
    use lean_types::lean::declaration::{ConstructorValApi, InductiveValApi};
    let (level_param_names, u, discr_type) =
        matcher_shape(m, decl_name, "handleEnumWithDefault", 312)?;
    let level_params = level_params_of(&level_param_names);
    let induct_name = inductive_info.to_constant_val().name().clone();
    let (ty, value) = with_local_decl_d(m, BINDER_A.get(), Expr::sort(u), |m, a| {
        with_local_decl_d(m, BINDER_X.get(), discr_type.clone(), |m, x| {
            let h_type = mk_arrow(m, const0(UNIT.get()), a.clone())?;
            let mut h_binders: Vec<(Name, Expr)> = ctors
                .iter()
                .map(|_| (BINDER_H.get().clone(), h_type.clone()))
                .collect();
            let default_type = mk_arrow(m, discr_type.clone(), a.clone())?;
            h_binders.push((BINDER_H.get().clone(), default_type));
            with_local_decls_dnd(m, &h_binders, Vec::new(), &mut |m, hs| {
                let mut args = vec![
                    Expr::lam(
                        BINDER_X.get().clone(),
                        discr_type.clone(),
                        a.clone(),
                        lean_types::lean::expr::BinderInfo::Default,
                    ),
                    x.clone(),
                ];
                args.extend(hs.iter().cloned());
                let lhs = mk_app_n(
                    Expr::r#const(decl_name.clone(), level_params.clone()),
                    &args,
                );
                let enum_to_bit_vec = get_enum_to_bit_vec_for(m, &induct_name)?;
                let all_ctors: Vec<Name> = inductive_info.ctors().iter().cloned().collect();
                let bv_size = get_bit_vec_size(&Nat::from_u64(all_ctors.len() as u64));
                // `hs` holds the concrete alternatives and the default one, so it is not empty.
                let (hdefault, concrete) = hs.split_last().expect("the default alternative");
                let applied_default = Expr::app(hdefault.clone(), x.clone());
                let applied_concrete: Vec<Expr> = concrete
                    .iter()
                    .map(|h| Expr::app(h.clone(), const0(UNIT_UNIT.get())))
                    .collect();
                let input = mk_app_m(m, &enum_to_bit_vec, vec![x.clone()])?;
                let rhs = mk_cond_chain(
                    m,
                    &bv_size,
                    &input,
                    &|i| ctors[i].cidx().clone(),
                    &applied_concrete,
                    applied_default,
                )?;
                let ty = mk_eq(m, lhs, rhs)?;
                let motive = mk_lambda_fvars(m, &[x.clone()], ty.clone())?;
                let mut sorted: Vec<(Nat, Expr)> = concrete
                    .iter()
                    .enumerate()
                    .map(|(i, h)| (ctors[i].cidx().clone(), h.clone()))
                    .collect();
                sorted.sort_by(|p, q| p.0.cmp(&q.0));
                let discr_params = crate::data::vocab::expr::const_levels_bang(&discr_type);
                let case_proofs = intersperse_default(&all_ctors, hdefault, &discr_params, &sorted);
                let cases = enum_cases(
                    m,
                    &induct_name,
                    motive,
                    x.clone(),
                    &case_proofs,
                    &mut |m, h| mk_eq_refl(m, h.1.clone()),
                )?;
                let mut fvars = vec![a.clone(), x.clone()];
                fvars.extend(hs.iter().cloned());
                let ty = mk_forall_fvars(m, &fvars, ty)?;
                let value = mk_lambda_fvars(m, &fvars, cases)?;
                Ok((ty, value))
            })
        })
    })?;
    Ok(thm_decl(thm_name, level_param_names, ty, value))
}

/// `handleEnumWithDefault.intersperseDefault hs 0 []`: for each constructor index, the concrete
/// alternative applied to `()` or the default one applied to the constructor.
fn intersperse_default(
    ctors: &[Name],
    hdefault: &Expr,
    discr_params: &lean_types::List<lean_types::lean::level::Level>,
    hs: &[(Nat, Expr)],
) -> Vec<(Nat, Expr)> {
    let mut out = Vec::new();
    let mut hs = hs;
    for (idx, ctor) in ctors.iter().enumerate() {
        let idx_nat = Nat::from_u64(idx as u64);
        match hs.split_first() {
            Some(((cidx, h), tail)) if *cidx == idx_nat => {
                out.push((idx_nat, Expr::app(h.clone(), const0(UNIT_UNIT.get()))));
                hs = tail;
            }
            _ => {
                let ctor = Expr::r#const(ctor.clone(), discr_params.clone());
                out.push((idx_nat, Expr::app(hdefault.clone(), ctor)));
            }
        }
    }
    out
}

/// `getMatchEqCondForAux declName kind`: the realized `cond`-chain theorem of a supported match.
pub fn get_match_eq_cond_for_aux(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    kind: &lean_types::lean::meta::tactic::bv_decide::normalize::basic::MatchKind,
) -> Res<Name> {
    use lean_obj::Value as _;
    let name = mk_realized_name(&env_of(m), decl_name, MATCH_EQ_COND_SUFFIX);
    realize_const(
        m,
        decl_name,
        &name,
        vec![
            decl_name.clone().into_obj(),
            name.clone().into_obj(),
            kind.clone().into_obj(),
        ],
        |m, caps| {
            use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
                MatchKind, MatchKindView,
            };
            let (decl_name, name) = (Name::cast_ref(&caps[0]), Name::cast_ref(&caps[1]));
            let decl = match MatchKind::cast_ref(&caps[2]).view() {
                MatchKindView::SimpleEnum { info, ctors } => {
                    let ctors: Vec<_> = ctors.iter().cloned().collect();
                    handle_simple_enum(m, decl_name, name, info, &ctors)?
                }
                MatchKindView::EnumWithDefault { info, ctors } => {
                    let ctors: Vec<_> = ctors.iter().cloned().collect();
                    handle_enum_with_default(m, decl_name, name, info, &ctors)?
                }
                MatchKindView::_Phantom(..) => unreachable!(),
            };
            add_decl(m, decl)
        },
    )?;
    Ok(name)
}

/// `getMatchEqCondFor declName`: the theorem of a supported match, else an error.
pub fn get_match_eq_cond_for(m: &mut MetaM<'_>, decl_name: &Name) -> Res<Name> {
    use crate::core::rt::message::{MessageData, of_str};
    if let Some(kind) = super::procs::is_supported_match(m, decl_name)? {
        return get_match_eq_cond_for_aux(m, decl_name, &kind);
    }
    let msg = MessageData::compose(
        MessageData::compose(
            of_str(&format!(
                "{MATCH_EQ_COND_SUFFIX} lemma could not be established for "
            )),
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
        ),
        of_str(""),
    );
    crate::meta::imports::throw_error_meta(m, msg)
}

type PreM<'a> = lean_types::monad::PreProcessM<'a>;

fn meta<'b, 'a>(m: &'b mut PreM<'a>) -> &'b mut MetaM<'a> {
    m.meta_m_mut()
}

/// A Lean simproc from a Rust one over `caps`.
fn simproc(
    caps: Vec<lean_obj::Obj>,
    f: fn(&mut SimpM<'_>, &[lean_obj::Obj], &Expr) -> Res<R>,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::SimpFamily>(
        caps,
        1,
        move |d, caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            f(d, caps, &e)
                .map(lean_obj::Value::into_obj)
                .map_err(lean_obj::Value::into_obj)
        },
    )
    .into_obj()
}

/// `enumsPass.run'`: the realized translations and lemmas of the interesting enums and matchers,
/// the hypotheses simplified with them, then the domain bounds (`postprocess`).
pub fn enums_run(m: &mut PreM<'_>) -> Res<bool> {
    use lean_obj::Value as _;
    use lean_types::lean::meta::sym::simp::simp_m::{Config, ConfigApi, Methods, MethodsApi};
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
        PreProcessContextApi, PreProcessStateApi, TypeAnalysisApi,
    };
    use lean_types::lean::meta::tactic::bv_decide::normalize::enums::{EnumInfo, EnumInfoApi};
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
    use slean_rt::containers::HashSetExt;
    let goal = m.with_state(|s| super::basic::target_mvar_id(s.target()));
    super::basic::with_mvar_context(m, &goal, |m| {
        let analysis = m.with_state(|s| s.type_analysis().clone());
        let interesting_enums = analysis.interesting_enums().clone();
        // invariant: if there is no interesting enums there also can't be interesting matchers
        if interesting_enums.is_empty() {
            return Ok(false);
        }
        let types: Vec<Name> = interesting_enums.fold(Vec::new(), |mut v, n| {
            v.push(n.clone());
            v
        });
        let mut relevant_lemmas = super::basic::empty_theorems();
        let mut to_bit_vec_fns: HashSet<Name> = HashSet::empty();
        let mut enum_index: HashMap<Name, EnumInfo> = HashMap::empty();
        for ty in &types {
            let lemma = get_eq_iff_enum_to_bit_vec_eq_for(meta(m), ty)?;
            let enum_to_bit_vec = get_enum_to_bit_vec_for(meta(m), ty)?;
            enum_index =
                enum_index.insert(ty.clone(), EnumInfo::mk(enum_to_bit_vec.clone(), lemma));
            to_bit_vec_fns = to_bit_vec_fns.insert(enum_to_bit_vec);
        }
        let matchers = analysis
            .interesting_matchers()
            .fold(Vec::new(), |mut v, k, kind| {
                v.push((k.clone(), kind.clone()));
                v
            });
        for (matcher, kind) in &matchers {
            let lemma = get_match_eq_cond_for_aux(meta(m), matcher, kind)?;
            let thm = crate::sym::simp::theorems::entry_mk_theorem_from_decl(meta(m), lemma)?;
            relevant_lemmas = crate::sym::simp::theorems::theorems_insert(relevant_lemmas, thm);
        }
        let methods: Methods = default_methods();
        let fns = to_bit_vec_fns.into_obj();
        let ite = simproc(vec![fns.clone()], |d, caps, e| {
            super::procs::apply_ite_simproc(d, HashSet::<Name>::cast_ref(&caps[0]), e)
        });
        let cond = simproc(vec![fns], |d, caps, e| {
            super::procs::apply_cond_simproc(d, HashSet::<Name>::cast_ref(&caps[0]), e)
        });
        // `>>` is right-associative (`syntax:60 term:61 " >> " term:60`).
        let pre = super::basic::simproc_and_then(
            methods.pre().clone(),
            super::basic::simproc_and_then(ite, cond),
        );
        let enum_eq = simproc(vec![enum_index.into_obj()], |d, caps, e| {
            enum_eq_to_bit_vec_eq(d, HashMap::<Name, EnumInfo>::cast_ref(&caps[0]), e)
        });
        let ctor = simproc(Vec::new(), |d, _, e| enum_to_bit_vec_ctor(d, e));
        let post = super::basic::simproc_and_then(
            methods.post().clone(),
            super::basic::simproc_and_then(
                super::basic::theorems_rewrite_simproc(relevant_lemmas),
                super::basic::simproc_and_then(enum_eq, ctor),
            ),
        );
        let mut methods = methods.with_pre(pre).with_post(post);
        // Desugaring matches could have potentially revealed new opportunities to do stuff with
        // structures. Thus we must also re run lemmas that handle structure projections in the
        // presence of control flow.
        let cfg = m.ctx().config().clone();
        methods = super::type_analysis::add_default_type_analysis_lemmas(m, methods)?;
        if cfg.structures() {
            methods =
                crate::sym::bv_decide::normalize::structures::entry_add_structure_simp_lemmas(
                    m, methods,
                )?;
        }
        // same for fixed integers
        if cfg.fixed_int() {
            methods = super::int_to_bit_vec::add_int_to_bit_vec_lemmas(m, &goal, methods)?;
        }
        let cfg = m.ctx().config().clone();
        let config = Config::mk(cfg.max_steps().clone(), Nat::small(2));
        if super::basic::map_simp_hyps(m, &methods, &config)? {
            return Ok(true);
        }
        postprocess(m, &goal)?;
        Ok(false)
    })
}

/// `{}`: `Sym.Simp.Methods` whose procedures return `.rfl`.
fn default_methods() -> lean_types::lean::meta::sym::simp::simp_m::Methods {
    use lean_types::lean::meta::sym::simp::simp_m::{Methods, MethodsApi};
    let rfl = || simproc(Vec::new(), |_, _, _| Ok(R::rfl(false, false)));
    Methods::mk(rfl(), rfl())
}

/// `PreProcessM.pushHyp hyp`.
fn push_hyp(
    m: &mut PreM<'_>,
    hyp: lean_types::lean::meta::tactic::bv_decide::normalize::hyp::Hyp,
) -> Res<()> {
    use crate::core::rt::message::{MessageData, of_expr, of_str};
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::PreProcessStateApi;
    use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::HypApi;
    let t = hyp.r#type().clone();
    crate::core::rt::trace::trace(m, TRACE_BV.get(), || {
        MessageData::compose(of_str("Learned hypothesis: "), of_expr(&t))
    })?;
    m.state().update(|s| {
        let hyps = s.hypotheses().clone().push(hyp);
        s.with_hypotheses(hyps)
    });
    Ok(())
}

/// `Expr.forEachWhere`'s pointer cache (`ForEachExprWhere.cacheSize` slots).
const FOR_EACH_CACHE_SIZE: usize = 8192 - 1;

/// `enumsPass.postprocess goal`: for each `T.enumToBitVec v` in the hypotheses whose enum `T` has
/// a domain that is not a power of two, the hypothesis `T.enumToBitVec v ≤ domainSize - 1`.
pub fn postprocess(m: &mut PreM<'_>, goal: &lean_types::lean::expr::MVarId) -> Res<()> {
    use lean_obj::Value as _;
    use lean_types::lean::declaration::InductiveValApi;
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
        PreProcessStateApi, TypeAnalysisApi,
    };
    use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{
        Hyp, HypApi, HypSource, HypSourceApi,
    };
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    use slean_rt::containers::HashSetExt;
    super::basic::with_mvar_context(m, goal, |m| {
        let analysis = m.with_state(|s| s.type_analysis().clone());
        let enums = analysis.interesting_enums().fold(Vec::new(), |mut v, n| {
            v.push(n.clone());
            v
        });
        let mut relevant_index: HashSet<Name> = HashSet::empty();
        for e in &enums {
            let info = get_const_info_induct(meta(m), e)?;
            let domain_size = info.ctors().iter().count() as u64;
            if domain_size.is_power_of_two() {
                continue;
            }
            relevant_index = relevant_index.insert(e.clone());
        }
        // The pointers `seen` holds, and the expressions themselves (kept alive).
        let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
        let mut seen_keep: Vec<Expr> = Vec::new();
        let hyps: Vec<Hyp> = m.with_state(|s| s.hypotheses().iter().cloned().collect());
        for hyp in hyps {
            // `hyp.type.forEachWhere (stopWhenVisited := true) filter processor`
            let mut visited: Vec<Option<Expr>> = vec![None; FOR_EACH_CACHE_SIZE];
            let mut checked: HashSet<Expr> = HashSet::empty();
            let mut todo = vec![hyp.r#type().clone()];
            while let Some(e) = todo.pop() {
                let h = e.as_obj().addr();
                let slot = h % FOR_EACH_CACHE_SIZE;
                if visited[slot]
                    .as_ref()
                    .is_some_and(|k| k.as_obj().addr() == h)
                {
                    continue;
                }
                visited[slot] = Some(e.clone());
                if is_enum_to_bit_vec_app(&e) {
                    if !checked.contains(&e) {
                        checked = checked.insert(e.clone());
                        // `processor e`
                        if !seen.contains(&h) {
                            if let Some((enum_type, val)) = enum_to_bit_vec_arg(m, &e)? {
                                if relevant_index.contains(&enum_type) {
                                    let le = get_enum_to_bit_vec_le_for(meta(m), &enum_type)?;
                                    let v = mk_app_m(meta(m), &le, vec![val])?;
                                    let sym = m.inner_mut().inner_mut().inner_mut();
                                    let value = crate::sym::sym_m::share(sym, v)?;
                                    let ty =
                                        crate::sym::infer_type::infer_type(sym, value.clone())?;
                                    push_hyp(
                                        m,
                                        Hyp::mk(
                                            Name::anonymous(),
                                            ty,
                                            value,
                                            HypSource::enum_domain(enum_type),
                                        ),
                                    )?;
                                    seen.insert(h);
                                    seen_keep.push(e.clone());
                                }
                            }
                        }
                        continue;
                    }
                }
                // The children, visited left to right (pushed in reverse).
                match e.view() {
                    ExprView::ForallE {
                        binder_type, body, ..
                    }
                    | ExprView::Lam {
                        binder_type, body, ..
                    } => {
                        todo.push(body.clone());
                        todo.push(binder_type.clone());
                    }
                    ExprView::LetE {
                        r#type,
                        value,
                        body,
                        ..
                    } => {
                        todo.push(body.clone());
                        todo.push(value.clone());
                        todo.push(r#type.clone());
                    }
                    ExprView::App { r#fn, arg } => {
                        todo.push(arg.clone());
                        todo.push(r#fn.clone());
                    }
                    ExprView::Mdata { expr, .. } => todo.push(expr.clone()),
                    ExprView::Proj { r#struct, .. } => todo.push(r#struct.clone()),
                    _ => {}
                }
            }
        }
        Ok(())
    })
}

/// `filter e`: `e` is `T.enumToBitVec _` without loose bound variables.
fn is_enum_to_bit_vec_app(e: &Expr) -> bool {
    let ExprView::App { r#fn, .. } = e.view() else {
        return false;
    };
    let ExprView::Const { decl_name, .. } = r#fn.view() else {
        return false;
    };
    let NameView::Str { str: s, .. } = decl_name.view() else {
        return false;
    };
    s.as_str() == ENUM_TO_BIT_VEC_SUFFIX && !crate::data::vocab::expr::has_loose_bvars(e)
}

/// `let .app (.const fn ..) val := e | unreachable!; let some enumType := enumToBitVecType? env fn`.
fn enum_to_bit_vec_arg(m: &mut PreM<'_>, e: &Expr) -> Res<Option<(Name, Expr)>> {
    let parts = match e.view() {
        ExprView::App { r#fn, arg } => match r#fn.view() {
            ExprView::Const { decl_name, .. } => Some((decl_name.clone(), arg.clone())),
            _ => None,
        },
        _ => None,
    };
    let Some((f, val)) = parts else {
        return crate::meta::imports::panic_meta(
            meta(m),
            &format!("{PRIVATE}.enumsPass.postprocess"),
            MODULE,
            534,
            43,
            UNREACHABLE,
        );
    };
    Ok(enum_to_bit_vec_type_q(&env_of(meta(m)), &f).map(|t| (t, val)))
}

/// `getConstInfoInduct constName`.
fn get_const_info_induct(
    m: &mut MetaM<'_>,
    n: &Name,
) -> Res<lean_types::lean::declaration::InductiveVal> {
    use crate::core::rt::message::{MessageData, of_str};
    let found = crate::env::environment::find_q(env_of(m), n.clone(), false)
        .get()
        .cloned();
    let info = found.and_then(|i| match i.view() {
        ConstantInfoView::InductInfo { val } => Some(val.clone()),
        _ => None,
    });
    match info {
        Some(val) => Ok(val),
        None => {
            let msg = MessageData::compose(
                MessageData::compose(
                    of_str("`"),
                    crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                ),
                of_str("` is not an inductive type"),
            );
            crate::meta::imports::throw_error_meta(m, msg)
        }
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `getBitVecSize domainSize`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.getBitVecSize",
    boxed
)]
pub fn entry_get_bit_vec_size(domain_size: &Nat) -> Nat {
    get_bit_vec_size(domain_size)
}

/// `mkRealizedName env declName suffix`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.mkRealizedName",
    boxed
)]
pub fn entry_mk_realized_name(env: &LeanEnvironment, decl_name: Name, suffix: LString) -> Name {
    mk_realized_name(env, &decl_name, suffix.as_str())
}

/// `isRealizedName?.isSupportedSuffix s`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.isRealizedName?.isSupportedSuffix",
    boxed
)]
pub fn entry_is_supported_suffix(s: &LString) -> bool {
    is_supported_suffix(s.as_str())
}

/// `isRealizedName? env name`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.isRealizedName?"
)]
pub fn entry_is_realized_name_q(
    env: LeanEnvironment,
    name: Name,
) -> lean_types::Option<lean_types::Prod<Name, LString>> {
    match is_realized_name_q(&env, &name) {
        Some((d, s)) => lean_types::Option::some(lean_types::Prod::new(d, s)),
        None => lean_types::Option::none(),
    }
}

/// `enumToBitVecType? env fn`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.enumToBitVecType?")]
pub fn entry_enum_to_bit_vec_type_q(env: LeanEnvironment, f: Name) -> lean_types::Option<Name> {
    match enum_to_bit_vec_type_q(&env, &f) {
        Some(n) => lean_types::Option::some(n),
        None => lean_types::Option::none(),
    }
}

/// `enumToBitVecCtor e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.enumToBitVecCtor",
    boxed
)]
pub fn entry_enum_to_bit_vec_ctor(d: &mut SimpM<'_>, e: Expr) -> Res<R> {
    enum_to_bit_vec_ctor(d, &e)
}

/// `enumEqToBitVecEq index e`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.enumEqToBitVecEq", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_enum_eq_to_bit_vec_eq(
    d: &mut SimpM<'_>,
    index: &HashMap<Name, lean_types::lean::meta::tactic::bv_decide::normalize::enums::EnumInfo>,
    e: &Expr,
) -> Res<R> {
    enum_eq_to_bit_vec_eq(d, index, e)
}

/// `enumToBitVecSuffix`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.enumToBitVecSuffix",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Enums"
)]
pub fn entry_enum_to_bit_vec_suffix() -> LString {
    LString::new(ENUM_TO_BIT_VEC_SUFFIX)
}

/// `eqIffEnumToBitVecEqSuffix`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.eqIffEnumToBitVecEqSuffix",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Enums"
)]
pub fn entry_eq_iff_enum_to_bit_vec_eq_suffix() -> LString {
    LString::new(EQ_IFF_ENUM_TO_BIT_VEC_EQ_SUFFIX)
}

/// `enumToBitVecLeSuffix`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.enumToBitVecLeSuffix",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Enums"
)]
pub fn entry_enum_to_bit_vec_le_suffix() -> LString {
    LString::new(ENUM_TO_BIT_VEC_LE_SUFFIX)
}

/// `matchEqCondSuffix`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.matchEqCondSuffix",
    module = "Lean.Meta.Tactic.BVDecide.Normalize.Enums"
)]
pub fn entry_match_eq_cond_suffix() -> LString {
    LString::new(MATCH_EQ_COND_SUFFIX)
}

/// `getEnumToBitVecFor declName`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.getEnumToBitVecFor",
    boxed
)]
pub fn entry_get_enum_to_bit_vec_for(m: &mut MetaM<'_>, decl_name: Name) -> Res<Name> {
    get_enum_to_bit_vec_for(m, &decl_name)
}

/// `getEqIffEnumToBitVecEqFor declName`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.getEqIffEnumToBitVecEqFor",
    boxed
)]
pub fn entry_get_eq_iff_enum_to_bit_vec_eq_for(m: &mut MetaM<'_>, decl_name: Name) -> Res<Name> {
    get_eq_iff_enum_to_bit_vec_eq_for(m, &decl_name)
}

/// `getEnumToBitVecLeFor declName`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.getEnumToBitVecLeFor",
    boxed
)]
pub fn entry_get_enum_to_bit_vec_le_for(m: &mut MetaM<'_>, decl_name: Name) -> Res<Name> {
    get_enum_to_bit_vec_le_for(m, &decl_name)
}

/// `getMatchEqCondForAux declName kind`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.getMatchEqCondForAux",
    boxed
)]
pub fn entry_get_match_eq_cond_for_aux(
    m: &mut MetaM<'_>,
    decl_name: Name,
    kind: lean_types::lean::meta::tactic::bv_decide::normalize::basic::MatchKind,
) -> Res<Name> {
    get_match_eq_cond_for_aux(m, &decl_name, &kind)
}

/// `getMatchEqCondForAux.handleSimpleEnum declName thmName inductiveInfo ctors`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.getMatchEqCondForAux.handleSimpleEnum",
    boxed
)]
pub fn entry_handle_simple_enum(
    m: &mut MetaM<'_>,
    decl_name: Name,
    thm_name: Name,
    inductive_info: lean_types::lean::declaration::InductiveVal,
    ctors: LArray<lean_types::lean::declaration::ConstructorVal>,
) -> Res<lean_types::lean::declaration::Declaration> {
    let ctors: Vec<_> = ctors.iter().cloned().collect();
    handle_simple_enum(m, &decl_name, &thm_name, &inductive_info, &ctors)
}

/// `getMatchEqCondForAux.handleEnumWithDefault declName thmName inductiveInfo ctors`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.getMatchEqCondForAux.handleEnumWithDefault",
    boxed
)]
pub fn entry_handle_enum_with_default(
    m: &mut MetaM<'_>,
    decl_name: Name,
    thm_name: Name,
    inductive_info: lean_types::lean::declaration::InductiveVal,
    ctors: LArray<lean_types::lean::declaration::ConstructorVal>,
) -> Res<lean_types::lean::declaration::Declaration> {
    let ctors: Vec<_> = ctors.iter().cloned().collect();
    handle_enum_with_default(m, &decl_name, &thm_name, &inductive_info, &ctors)
}

/// `getMatchEqCondFor declName`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.getMatchEqCondFor",
    boxed
)]
pub fn entry_get_match_eq_cond_for(m: &mut MetaM<'_>, decl_name: Name) -> Res<Name> {
    get_match_eq_cond_for(m, &decl_name)
}

/// `enumsPass._lam_5`: `enumsPass.run'`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.enumsPass._lam_5",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_enums_run(m: &mut PreM<'_>) -> Res<lean_obj::Obj> {
    Ok(lean_obj::Obj::boxed(enums_run(m)? as usize))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_enumspass_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_enumsPass___lam__5___boxed" / 12;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.enumsPass", module = "Lean.Meta.Tactic.BVDecide.Normalize.Enums")] pub c_l_lean_meta_tactic_bvdecide_normalize_enumspass "Lean.Meta.Tactic.BVDecide.Normalize.enumsPass" = {
        let v1159_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_enumspass_lam_5_boxed_0());
        let v1158_x_1 = s("enums");
        let v1159_x_2 = f_l_lean_name_mkstr1(v1158_x_1.clone());
        ctor(0, [v1159_x_2.clone(), v1159_x_1.clone()], 0).finish()
    } }
}
