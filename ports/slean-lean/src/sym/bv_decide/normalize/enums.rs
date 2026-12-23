//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/Enums.lean` (Copyright (c)
//! 2025 Lean FRO, LLC, Apache 2.0): the pre processing pass for enum inductive types. It realizes
//! mappings from the enum inductives of the goal to sufficiently large `BitVec`s (with their
//! equality and bound lemmas, and `cond` chains for their supported matches), rewrites with them,
//! constant folds the mappings of constructors (`enumToBitVecCtor`), and bounds the mappings'
//! values where the enum's size is not a power of two (`enumsPass.postprocess`). The reserved-name
//! predicate and action that realize the lemmas on demand are in `sym/meta_startup.rs`.

use crate::core::rt::trace::MetaStack;
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::TypeAnalysisApi;
use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, OriginApi, SimpTheorems};
use lean_types::lean::meta::tactic::simp::types::{Simprocs, Step, StepApi};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::PreProcessM;
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, HashSetExt};

type Res<T> = Result<T, Exception>;

crate::name! {
    BITVEC_OF_NAT = "BitVec.ofNat",
    ITE = "ite",
    ENUM_TO_BIT_VEC_CTOR = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.enumToBitVecCtor",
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

/// `Name.str declName suffix`: the name of one of `declName`'s translations.
fn realized_name(decl_name: &Name, suffix: &str) -> Name {
    Name::str(decl_name.clone(), LString::new(suffix))
}

// ----- The realizers, `mkCondChain` and `enumCases` (Enums.lean:40-344)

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
    let name = realized_name(decl_name, ENUM_TO_BIT_VEC_SUFFIX);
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
    if !crate::meta_match::constructions::no_confusion::is_enum_type(m, decl_name)? {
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
    let name = realized_name(decl_name, EQ_IFF_ENUM_TO_BIT_VEC_EQ_SUFFIX);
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
    let inductive_info = induct_info_or_panic(m, decl_name, "getEqIffEnumToBitVecEqFor", 122, 60)?;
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
    let name = realized_name(decl_name, ENUM_TO_BIT_VEC_LE_SUFFIX);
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
    let inductive_info = induct_info_or_panic(m, decl_name, "getEnumToBitVecLeFor", 181, 60)?;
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

/// The matcher's type `∀ (motive : discrType → Sort u) ...` and levels for `getMatchEqCondForAux`'s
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
        ExprView::ForallE { binder_type, .. } => match binder_type.view() {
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
    let (level_param_names, u, discr_type) = matcher_shape(m, decl_name, "handleSimpleEnum", 236)?;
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
        matcher_shape(m, decl_name, "handleEnumWithDefault", 276)?;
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
    let name = realized_name(decl_name, MATCH_EQ_COND_SUFFIX);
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
    if let Some(kind) = super::type_analysis::is_supported_match(m, decl_name)? {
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

/// `enumToBitVecCtor e`: `EnumInductive.enumToBitVec x` with `x` a constructor, constant folded
/// to the constructor's index as a `BitVec`.
pub fn enum_to_bit_vec_ctor(m: &mut lean_types::monad::MetaSimpM<'_>, e: &Expr) -> Res<Step> {
    let cont = || Step::r#continue(lean_types::Option::none());
    let ExprView::App { r#fn, arg } = e.view() else {
        return Ok(cont());
    };
    let ExprView::Const { decl_name: f, .. } = r#fn.view() else {
        return Ok(cont());
    };
    let ExprView::Const { decl_name: arg, .. } = arg.view() else {
        return Ok(cont());
    };
    let NameView::Str { pre: p, str: s } = f.view() else {
        return Ok(cont());
    };
    if s.as_str() != ENUM_TO_BIT_VEC_SUFFIX {
        return Ok(cont());
    }
    let p = p.clone();
    if !crate::meta_match::constructions::no_confusion::is_enum_type(m.meta_m_mut(), &p)? {
        return Ok(cont());
    }
    let info = crate::core::rt::monad_env::get_const_info(m.meta_m_mut(), p.clone())?;
    let ConstantInfoView::InductInfo {
        val: inductive_info,
    } = info.view()
    else {
        return crate::meta::imports::panic_meta(
            m.meta_m_mut(),
            &format!("{PRIVATE}.enumToBitVecCtor"),
            MODULE,
            386,
            51,
            UNREACHABLE,
        );
    };
    use lean_types::lean::declaration::InductiveValApi as _;
    let ctors: Vec<Name> = inductive_info.ctors().iter().cloned().collect();
    let Some(ctor_idx) = ctors
        .iter()
        .position(|c| lean_types::externs::init::prelude::name_beq(c, arg))
    else {
        return Ok(cont());
    };
    let bv_size = get_bit_vec_size(&Nat::from_u64(ctors.len() as u64));
    let expr = bit_vec_expr(&bv_size, &Nat::from_u64(ctor_idx as u64));
    Ok(Step::done(crate::simp::types::mk_result(expr, None, true)))
}

lean_obj::import! {
    /// `enumToBitVecCtor` as a `Simp.Simproc` closure.
    pap fn enum_to_bit_vec_ctor_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_Normalize_Enums_0__Lean_Meta_Tactic_BVDecide_Normalize_enumToBitVecCtor___boxed" / 9;
}

/// The names of a `Std.HashSet Name`, in its iteration order.
fn names_of(set: &HashSet<Name>) -> Vec<Name> {
    set.fold(Vec::new(), |mut v, n| {
        v.push(n.clone());
        v
    })
}

/// `thms.addTheorem (.decl lemma) (mkConst lemma)`.
fn add_lemma(
    m: &mut MetaM<'_>,
    thms: LArray<SimpTheorems>,
    lemma: Name,
) -> Res<LArray<SimpTheorems>> {
    crate::simp::simp_theorems::simp_theorems_array_add_theorem(
        m,
        thms,
        Origin::decl(lemma.clone(), true, false),
        Expr::r#const(lemma, lean_types::List::nil()),
        crate::lean_globals::lean::meta::tactic::simp::simp_theorems::SIMP_GLOBAL_CONFIG
            .get()
            .clone(),
    )
}

/// `enumsPass.run' goal`: in the goal's context (`enumsPass._lam_0`).
pub fn enums_run(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<Option<MVarId>> {
    let g = goal.clone();
    super::basic::with_mvar_context(m, &g, |m| enums_run_body(m, goal))
}

/// `enumsPass.run'`'s body: the hypotheses simplified with the realized translations of the
/// interesting enums and matchers, then `postprocess`; `none` once the goal is closed.
fn enums_run_body(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<Option<MVarId>> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi as _;
    let analysis = super::basic::get_type_analysis(m);
    let interesting_enums = analysis.interesting_enums().clone();
    // invariant: if there is no interesting enums there also can't be interesting matchers
    if interesting_enums.is_empty() {
        return Ok(Some(goal));
    }
    let mut simprocs: Simprocs =
        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_SIMPROCS_DEFAULT
            .get()
            .clone();
    let mut relevant_lemmas: LArray<SimpTheorems> = LArray::new();
    for ty in names_of(&interesting_enums) {
        let lemma = get_eq_iff_enum_to_bit_vec_eq_for(m.meta_m_mut(), &ty)?;
        relevant_lemmas = add_lemma(m.meta_m_mut(), relevant_lemmas, lemma)?;
        let enum_to_bit_vec = get_enum_to_bit_vec_for(m.meta_m_mut(), &ty)?;
        use lean_types::lean::meta::discr_tree::types::{Key, KeyApi as _};
        let path = LArray::from_vec(vec![
            Key::r#const(enum_to_bit_vec.clone(), Nat::small(1)),
            Key::star(),
        ]);
        simprocs = crate::simp::simproc::simprocs_add_core(
            simprocs,
            path,
            ENUM_TO_BIT_VEC_CTOR.get().clone(),
            true,
            lean_types::init::core::Sum::inl(enum_to_bit_vec_ctor_pap().into_obj()),
        );
        let path = super::apply_control_flow::mk_apply_unary_control_discr_path(
            ty.clone(),
            Nat::small(0),
            enum_to_bit_vec.clone(),
            ITE.get().clone(),
            Nat::small(5),
        );
        simprocs = super::structures::add_apply_ite_simproc(simprocs, path);
        let path = super::apply_control_flow::mk_apply_unary_control_discr_path(
            ty.clone(),
            Nat::small(0),
            enum_to_bit_vec,
            COND.get().clone(),
            Nat::small(4),
        );
        simprocs = super::structures::add_apply_cond_simproc(simprocs, path);
    }
    let matchers = analysis
        .interesting_matchers()
        .fold(Vec::new(), |mut v, k, kind| {
            v.push((k.clone(), kind.clone()));
            v
        });
    for (matcher, kind) in &matchers {
        let lemma = get_match_eq_cond_for_aux(m.meta_m_mut(), matcher, kind)?;
        relevant_lemmas = add_lemma(m.meta_m_mut(), relevant_lemmas, lemma)?;
    }
    // Desugaring matches could have potentially revealed new opportunities to do stuff with
    // structures. Thus we must also re run lemmas that handle structure projections in the
    // presence of control flow.
    let cfg = super::basic::get_config(m);
    relevant_lemmas = super::type_analysis::add_default_type_analysis_lemmas(m, relevant_lemmas)?;
    if cfg.structures() {
        (simprocs, relevant_lemmas) =
            super::structures::add_structure_simp_lemmas(m, simprocs, relevant_lemmas)?;
    }
    // same for fixed integers
    if cfg.fixed_int() {
        let thms = crate::simp::simp_theorems::exports::simp_extension_get_theorems(
            m.meta_m_mut().inner_mut(),
            crate::lean_globals::lean::meta::tactic::bv_decide::attr::META_INT_TO_BIT_VEC_EXT.get(),
        )?;
        relevant_lemmas = relevant_lemmas.push(thms);
    }
    let config = slean_init::lean_globals::init::meta_types::INST_INHABITED_CONFIG_DEFAULT
        .get()
        .clone()
        .with_fail_if_unchanged(false)
        // leanprover/lean4/pull/7509
        .with_implicit_def_eq_proofs(false)
        .with_max_steps(cfg.max_steps().clone())
        .with_instances(true);
    let congr_theorems = crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(
        m.meta_m_mut().inner_mut(),
    )?;
    let simp_ctx = crate::simp::types::mk_context(
        m.meta_m_mut(),
        config,
        relevant_lemmas,
        congr_theorems,
        crate::data::data::options::empty(),
    );
    let hyps = crate::meta::tactic_util::get_prop_hyps(m.meta_m_mut())?;
    let (result, _) = crate::simp::main::simp_goal(
        m.meta_m_mut(),
        goal,
        simp_ctx,
        LArray::new().push(simprocs),
        lean_types::Option::none(),
        true,
        LArray::from_vec(hyps),
        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
            .get()
            .clone(),
    )?;
    let Some((_, new_goal)) = result else {
        return Ok(None);
    };
    postprocess(m.meta_m_mut(), new_goal).map(Some)
}

/// `enumsPass.postprocess goal |>.run' {}`: for each `T.enumToBitVec v` in the hypotheses (once
/// per term, over all of them: `seen`, besides `forEachWhere`'s own cache), the hypothesis
/// `T.enumToBitVec v ≤ domainSize - 1` asserted.
pub fn postprocess(m: &mut MetaM<'_>, goal: MVarId) -> Res<MVarId> {
    let g = goal.clone();
    m.with_mvar_context(&g, |m| {
        // `PostProcessState`: the bound hypotheses, and the terms they bound.
        let mut hyps: Vec<crate::meta::meta_tactic::assert::Hypothesis> = Vec::new();
        let mut seen: HashSet<Expr> = HashSet::empty();
        for hyp in crate::meta::tactic_util::get_prop_hyps(m)? {
            let ty = crate::meta::meta_basic::exports::fvar_id_get_type(m, hyp)?;
            let ty = m.instantiate_mvars(ty);
            crate::data::util::for_each_expr_where::for_each_where(
                &ty,
                is_enum_to_bit_vec_app,
                |e| {
                    // It is important that we maintain our own cache here in addition to the one
                    // of `forEachWhere`: two hypotheses could contain the same term, and its
                    // bound must not be duplicated.
                    if seen.contains(e) {
                        return Ok(());
                    }
                    let (enum_type, val) = enum_to_bit_vec_arg(m, e)?;
                    let le = get_enum_to_bit_vec_le_for(m, &enum_type)?;
                    let value = mk_app_m(m, &le, vec![val])?;
                    let ty = m.infer_type(value.clone())?;
                    hyps.push(crate::meta::meta_tactic::assert::Hypothesis {
                        user_name: Name::anonymous(),
                        ty,
                        value,
                        binder_info: lean_types::lean::expr::BinderInfo::Default,
                        kind: lean_types::lean::local_context::LocalDeclKind::Default,
                    });
                    seen = std::mem::replace(&mut seen, HashSet::empty()).insert(e.clone());
                    Ok(())
                },
                true,
            )?;
        }
        if hyps.is_empty() {
            Ok(goal)
        } else {
            let (_, goal) = crate::meta::meta_tactic::assert::assert_hypotheses(m, &goal, &hyps)?;
            Ok(goal)
        }
    })
}

/// `postprocess`' `filter e`: `e` is `T.enumToBitVec _` without loose bound variables.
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

/// `postprocess`' `let .app (.const (.str enumType _) ..) val := e | unreachable!`.
fn enum_to_bit_vec_arg(m: &mut MetaM<'_>, e: &Expr) -> Res<(Name, Expr)> {
    let parts = match e.view() {
        ExprView::App { r#fn, arg } => match r#fn.view() {
            ExprView::Const { decl_name, .. } => match decl_name.view() {
                NameView::Str { pre, .. } => Some((pre.clone(), arg.clone())),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    };
    match parts {
        Some(parts) => Ok(parts),
        None => crate::meta::imports::panic_meta(
            m,
            &format!("{PRIVATE}.enumsPass.postprocess"),
            MODULE,
            481,
            58,
            UNREACHABLE,
        ),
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

/// `enumToBitVecCtor e`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Enums.0.Lean.Meta.Tactic.BVDecide.Normalize.enumToBitVecCtor",
    monad = MetaSimpM,
    boxed
)]
pub fn entry_enum_to_bit_vec_ctor(m: &mut lean_types::monad::MetaSimpM<'_>, e: Expr) -> Res<Step> {
    enum_to_bit_vec_ctor(m, &e)
}

/// `enumToBitVecSuffix`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.enumToBitVecSuffix",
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

/// `enumsPass._lam_1`: `enumsPass.run'`, the function its constant's closure runs.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.enumsPass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_enums_run(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(enums_run(m, goal)?))
}

/// `enumsPass._lam_0 goal`: `enumsPass.run'`'s body in the goal's context.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.enumsPass._lam_0",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_enums_run_body(
    m: &mut PreProcessM<'_>,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(enums_run_body(m, goal)?))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_enumspass_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_enumsPass___lam__1___boxed" / 8;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.enumsPass", module = "Lean.Meta.Tactic.BVDecide.Normalize.Enums")] pub c_l_lean_meta_tactic_bvdecide_normalize_enumspass "Lean.Meta.Tactic.BVDecide.Normalize.enumsPass" = {
        let v_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_enumspass_lam_1_boxed_0());
        let v_name = s("enums");
        let v_x_2 = f_l_lean_name_mkstr1(v_name.clone());
        ctor(0, [v_x_2.clone(), v_x_1.clone()], 0).finish()
    } }
}
