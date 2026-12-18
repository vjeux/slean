//! Port of Lean v4.36.0's `src/Lean/Meta/MethodSpecs.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: the names of the `@[method_specs]` theorems (`mkSpecTheoremName`,
//! `isSpecThmLikeSuffix`, `startsWithFollowedByNumber`, `isSpecThmNameFor`), building them
//! (`getMethodSpecsInfo`, `getParam`, `rewriteThm`, `genSpecs`) and looking them up
//! (`getMethodSpecTheorem(s)`).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use lean_obj::LString;

/// `mkSpecTheoremName env instName privateSpecs suffix`.
pub fn mk_spec_theorem_name(
    env: &Environment,
    inst_name: &Name,
    private_specs: bool,
    suffix: &LString,
) -> Name {
    let thm_name = Name::str(inst_name.clone(), suffix.clone());
    if private_specs {
        crate::core::modifiers::mk_private_name(env, thm_name)
    } else {
        thm_name
    }
}

/// `String.Slice.isNat`: decimal digits, `_` allowed only between digits, not empty.
fn slice_is_nat(s: &str) -> bool {
    let mut last_was_digit = false;
    for c in s.chars() {
        if c == '_' {
            if !last_was_digit {
                return false;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return false;
        }
    }
    last_was_digit
}

/// `startsWithFollowedByNumber s p`: `(s.dropPrefix? p).any (·.isNat)`.
pub fn starts_with_followed_by_number(s: &str, p: &str) -> bool {
    s.strip_prefix(p).is_some_and(slice_is_nat)
}

/// `isSpecThmLikeSuffix fieldName s`.
pub fn is_spec_thm_like_suffix(field_name: &Name, s: &str) -> bool {
    let f = slean_init::core_data::init::data::to_string::name::name_to_string(
        field_name.clone(),
        true,
    );
    let f = f.as_str();
    s == format!("{f}_spec") || starts_with_followed_by_number(s, &format!("{f}_spec_"))
}

// ---------------------------------------------------------------------------------------------
// Building and finding the theorems

use crate::core::rt::core_m::{CoreM, CoreResult};
use crate::core::rt::message::{MessageData, of_level, of_list, of_name, of_text};
use crate::core::rt::trace::{add_trace, is_tracing_enabled_for};
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Value};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::meta::method_specs::{
    MethodSpecTheorem, MethodSpecsAttrData, MethodSpecsInfo,
};
use lean_types::monad::MetaFamily;

type R<T> = MetaResult<T>;

crate::static_name! {
    C_METHOD_SPECS = "Meta.MethodSpecs";
}

fn throw<T>(m: &mut MetaM<'_>, msg: MessageData) -> R<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

fn of_const_name(n: &Name) -> MessageData {
    crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
}

fn msg_levels(us: &List<Level>) -> MessageData {
    let v: Vec<Level> = us.iter().cloned().collect();
    let mut l = List::nil();
    for u in v.iter().rev() {
        l = List::cons(of_level(u), l);
    }
    of_list(l)
}

/// `getConstInfoDefn constName`.
fn get_const_info_defn(
    m: &mut MetaM<'_>,
    n: &Name,
) -> R<lean_types::lean::declaration::DefinitionVal> {
    match crate::meta::imports::environment_find_q(&m.env(), n)
        .as_ref()
        .map(|c| c.view())
    {
        Some(ConstantInfoView::DefnInfo { val }) => Ok(val.clone()),
        _ => throw(m, m!("`", of_const_name(n), "` is not a definition")),
    }
}

/// `getMethodSpecsInfo instName`.
pub fn get_method_specs_info(m: &mut MetaM<'_>, inst_name: &Name) -> R<MethodSpecsInfo> {
    let inst_info = get_const_info_defn(m, inst_name)?;
    let cval = inst_info.to_constant_val().clone();
    let inst_ty = cval.r#type().clone();
    let Some(cls_name) = m.is_class(inst_ty.clone())? else {
        let msg = m!(
            "expected `",
            of_const_name(inst_name),
            "` to be a type class instance, but its type",
            crate::data::vocab::message_inline::inline_expr(inst_ty.clone(), Nat::small(30)),
            "does not look like a class."
        );
        return throw(m, msg);
    };
    let inst_arity =
        m.forall_telescope_reducing(inst_ty.clone(), false, false, |_, xs, _| Ok(xs.len()))?;
    let Some(struct_info) =
        crate::env::structure::get_structure_info_q(m.env().clone(), cls_name.clone())
            .get()
            .cloned()
    else {
        return throw(m, m!("`", of_const_name(&cls_name), "` is not a structure"));
    };
    let level_params: List<Level> = List::from_vec(
        cval.level_params()
            .iter()
            .map(|n| Level::param(n.clone()))
            .collect(),
    );
    let value = inst_info.value().clone();
    crate::meta::imports::lambda_telescope_imp(
        m,
        value,
        true,
        false,
        true,
        false,
        None,
        false,
        |m, xs, body| {
            let xs_arr = LArray::from_vec(xs.to_vec());
            let inst = xs.iter().fold(
                Expr::r#const(cval.name().clone(), level_params.clone()),
                |f, x| Expr::app(f, x.clone()),
            );
            let cls_app =
                crate::meta::basic_misc::exports::instantiate_forall(m, inst_ty.clone(), &xs_arr)?;
            let is_ctor_app = crate::meta::dec_level::is_constructor_app(m, &body)?;
            if !(xs.len() == inst_arity && is_ctor_app) {
                return throw(
                    m,
                    m!(
                        "the definition of `",
                        of_const_name(inst_name),
                        "` does not have the expected shape"
                    ),
                );
            }
            let field_names: Vec<Name> = struct_info.field_names().iter().cloned().collect();
            let args = body.get_app_args();
            let args = &args[args.len().saturating_sub(field_names.len())..];
            let mut field_impls = Vec::new();
            let mut thms = Vec::new();
            let mut private_specs = false;
            for (field, arg) in field_names.iter().zip(args.iter()) {
                if crate::meta::infer_type::is_proof(m, arg)? {
                    continue;
                }
                let arg = crate::data::vocab::expr3::eta(arg.clone());
                let f = arg.get_app_fn();
                let ys = arg.get_app_args();
                let ExprView::Const {
                    decl_name: impl_name,
                    us,
                } = f.view()
                else {
                    return throw(
                        m,
                        m!(
                            "field `",
                            of_name(field),
                            "` of the instance is not an application of a constant"
                        ),
                    );
                };
                let (impl_name, us) = (impl_name.clone(), us.clone());
                if !us.iter().eq(level_params.iter()) {
                    let msg = m!(
                        "function `",
                        f.clone(),
                        "` is called with universe parameters\n  ",
                        msg_levels(&us),
                        "\nwhich differs from the instances' universe parameters\n  ",
                        msg_levels(&level_params)
                    );
                    return throw(m, msg);
                }
                if xs != &ys[..] {
                    return throw(
                        m,
                        m!(
                            "function `",
                            f.clone(),
                            "` does not take its arguments in the same order as the instance"
                        ),
                    );
                }
                if !crate::env::environment::has_exposed_body(m.env().clone(), impl_name.clone()) {
                    private_specs = true;
                }
                let Some(field_info) = crate::env::structure::get_field_info_q(
                    m.env().clone(),
                    cls_name.clone(),
                    field.clone(),
                )
                .get()
                .cloned() else {
                    let msg = m!(
                        "internal error: could not find field ",
                        of_name(field),
                        " in structure ",
                        of_name(&cls_name)
                    );
                    return throw(m, msg);
                };
                let lhs = arg.clone();
                let cls_us = match cls_app.get_app_fn().view() {
                    ExprView::Const { us, .. } => us.clone(),
                    _ => crate::data::vocab::expr::const_levels_bang(&cls_app.get_app_fn()),
                };
                let proj_fn = Expr::r#const(field_info.proj_fn().clone(), cls_us);
                let rhs = cls_app
                    .get_app_args()
                    .iter()
                    .chain(std::iter::once(&inst))
                    .fold(proj_fn, |f, a| Expr::app(f, a.clone()));
                let eq = crate::meta::app_builder::mk_eq(m, lhs.clone(), rhs.clone())?;
                let thm = crate::meta::imports::mk_forall_fvars(
                    m,
                    &xs_arr,
                    eq.clone(),
                    false,
                    true,
                    true,
                    BinderInfo::Implicit,
                )?;
                if !m.is_def_eq(lhs, rhs)? {
                    return throw(
                        m,
                        m!(
                            "internal error: equation `",
                            eq,
                            "` does not hold definitionally"
                        ),
                    );
                }
                field_impls.push((field.clone(), impl_name.clone()));
                thms.push(MethodSpecTheorem::mk(
                    impl_name,
                    cval.level_params().clone(),
                    thm,
                ));
            }
            if is_tracing_enabled_for(m.inner(), C_METHOD_SPECS.get()) {
                let mut impls = List::nil();
                for (a, b) in field_impls.iter().rev() {
                    let pair = crate::data::vocab::message::message_paren(m!(
                        of_name(a),
                        ",",
                        of_format_line(),
                        of_name(b)
                    ));
                    impls = List::cons(pair, impls);
                }
                let mut tys = List::nil();
                for t in thms.iter().rev() {
                    tys = List::cons(crate::core::rt::message::of_expr(t.r#type()), tys);
                }
                let msg = m!(
                    "MethodSpecs for ",
                    of_name(inst_name),
                    ":\n",
                    of_list(impls),
                    "\nthms: ",
                    of_list(tys),
                    "\nprivateSpecs: ",
                    of_text(if private_specs { "true" } else { "false" })
                );
                add_trace(m, C_METHOD_SPECS.get(), msg)?;
            }
            Ok(MethodSpecsInfo::mk(
                cls_name.clone(),
                private_specs,
                LArray::from_vec(
                    field_impls
                        .into_iter()
                        .map(|(a, b)| lean_types::Prod::new(a, b))
                        .collect(),
                ),
                LArray::from_vec(thms),
            ))
        },
    )
}

fn of_format_line() -> MessageData {
    crate::core::rt::message::of_format(lean_types::init::data::format::basic::Format::line())
}

/// `MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
fn run_meta<T>(core: &mut CoreM<'_>, f: impl FnOnce(&mut MetaM<'_>) -> R<T>) -> CoreResult<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `getParam instName _stx` (the attribute's preflight check).
pub fn get_param(core: &mut CoreM<'_>, inst_name: &Name) -> CoreResult<MethodSpecsAttrData> {
    let info = run_meta(core, |m| get_method_specs_info(m, inst_name))?;
    Ok(MethodSpecsAttrData::mk(
        info.cls_name().clone(),
        info.private_specs(),
    ))
}

fn get_attr_param(env: &Environment, n: &Name) -> Option<MethodSpecsAttrData> {
    crate::env::attributes::get_param_q(
        crate::lean_globals::lean::meta::method_specs::INST_INHABITED_METHOD_SPECS_ATTR_DATA
            .get()
            .clone(),
        crate::lean_globals::lean::meta::method_specs::METHOD_SPECS_ATTR.get(),
        env.clone(),
        n.clone(),
    )
    .get()
    .cloned()
}

/// `isSpecThmNameFor env name`.
///
/// Every global name resolution asks the reserved-name predicates about each candidate, so this
/// runs for almost every identifier the elaborator resolves. Two shortcuts keep Lean's answer:
/// - `isSpecThmLikeSuffix fieldName s` holds only when `s` is `{fieldName}_spec` or starts with
///   `{fieldName}_spec_`, so a last component without `_spec` matches no field of any class and
///   the answer is `none` whatever `methodSpecsAttr` holds (its lookups have no effect);
/// - `[p, privateToUserName p].firstM` tries `p` twice when `p` is not private
///   (`privateToUserName` returns it unchanged), and the second try repeats the first's answer.
pub fn is_spec_thm_name_for(env: &Environment, name: &Name) -> Option<Name> {
    let NameView::Str { pre: p, str: s } = name.view() else {
        return None;
    };
    if !s.as_str().contains("_spec") {
        return None;
    }
    if let Some(p) = spec_thm_name_for_prefix(env, name, p, s) {
        return Some(p);
    }
    if !crate::core::private_name::is_private_name(p) {
        return None;
    }
    let up = crate::core::private_name::private_to_user_name(p.clone());
    spec_thm_name_for_prefix(env, name, &up, s)
}

/// `isSpecThmNameFor`'s `firstM` body for one candidate instance name `p`. The class may not be
/// visible (a private name checked in the exported environment): no structure info, no match.
fn spec_thm_name_for_prefix(env: &Environment, name: &Name, p: &Name, s: &LString) -> Option<Name> {
    use lean_types::lean::structure::StructureInfoApi as _;
    let attr_data = get_attr_param(env, p)?;
    let cls_info =
        crate::env::structure::get_structure_info_q(env.clone(), attr_data.cls_name().clone())
            .get()
            .cloned()?;
    let found = cls_info.field_names().iter().any(|field_name| {
        is_spec_thm_like_suffix(field_name, s.as_str())
            && *name == mk_spec_theorem_name(env, p, attr_data.private_specs(), s)
    });
    found.then(|| p.clone())
}

/// `rewriteThm ctx simprocs eqThmName destThmName`.
pub fn rewrite_thm(
    m: &mut MetaM<'_>,
    ctx: lean_types::lean::meta::tactic::simp::types::Context,
    simprocs: lean_types::lean::meta::tactic::simp::types::Simprocs,
    eq_thm_name: &Name,
    dest_thm_name: &Name,
) -> R<()> {
    use lean_types::lean::meta::tactic::simp::types::ResultApi as _;
    let thm_info = crate::meta::imports::get_const_val_ref(m, &eq_thm_name)?;
    let stats = crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
        .get()
        .clone();
    let r = crate::simp::main::exports::meta_simp(
        m,
        thm_info.r#type().clone(),
        ctx,
        LArray::from_vec(vec![simprocs]),
        lean_types::Option::none(),
        &stats,
    )?;
    let result = r.fst().clone();
    if is_tracing_enabled_for(m.inner(), C_METHOD_SPECS.get()) {
        let msg = m!(
            "type for ",
            of_name(dest_thm_name),
            ":",
            crate::core::rt::message::indent_expr(result.expr())
        );
        add_trace(m, C_METHOD_SPECS.get(), msg)?;
    }
    let lps: List<Level> = List::from_vec(
        thm_info
            .level_params()
            .iter()
            .map(|n| Level::param(n.clone()))
            .collect(),
    );
    let eq_thm_app = Expr::r#const(eq_thm_name.clone(), lps);
    let proof = crate::simp::types::exports::result_get_proof(m, result.clone())?;
    let eq_mp = Expr::r#const(
        Name::str(
            Name::str(Name::anonymous(), LString::new("Eq")),
            LString::new("mp"),
        ),
        List::cons(Level::zero(), List::nil()),
    );
    let value = [
        thm_info.r#type().clone(),
        result.expr().clone(),
        proof,
        eq_thm_app,
    ]
    .into_iter()
    .fold(eq_mp, Expr::app);
    let decl = lean_types::lean::declaration::Declaration::thm_decl(
        lean_types::lean::declaration::TheoremVal::mk(
            lean_types::lean::declaration::ConstantVal::mk(
                dest_thm_name.clone(),
                thm_info.level_params().clone(),
                result.expr().clone(),
            ),
            value,
            // `all`'s default `[name]` (TheoremVal, Lean/Declaration.lean:135)
            List::cons(dest_thm_name.clone(), List::nil()),
        ),
    );
    crate::env::add_decl::add_decl(m.core_mut(), decl, false)?;
    Ok(())
}

/// `genSpecs.doRealize instName`.
fn gen_specs_do_realize(m: &mut MetaM<'_>, inst_name: &Name) -> R<()> {
    let info = get_method_specs_info(m, inst_name)?;
    let private_specs = info.private_specs();
    let body = |m: &mut MetaM<'_>| -> R<()> {
        let ext = crate::lean_globals::lean::meta::method_specs::METHOD_SPECS_SIMP_EXTENSION
            .get()
            .clone();
        let mut s =
            crate::simp::simp_theorems::exports::simp_extension_get_theorems(m.core_mut(), &ext)?;
        for thm in info.thms().iter() {
            if is_tracing_enabled_for(m.inner(), C_METHOD_SPECS.get()) {
                let msg = m!(
                    "adding simp theorem for ",
                    of_name(thm.name()),
                    " : ",
                    thm.r#type().clone()
                );
                add_trace(m, C_METHOD_SPECS.get(), msg)?;
            }
            let lps = LArray::from_vec(thm.level_params().iter().cloned().collect());
            let st = crate::simp::simp_theorems::exports::mk_dsimp_theorem(
                m,
                lean_types::lean::meta::tactic::simp::simp_theorems::Origin::other(
                    thm.name().clone(),
                ),
                lps,
                thm.r#type().clone(),
                true,
                Nat::small(1000),
                crate::lean_globals::lean::meta::tactic::simp::simp_theorems::SIMP_GLOBAL_CONFIG
                    .get()
                    .clone(),
            )?;
            s = crate::simp::simp_theorems::exports::add_simp_theorem(s, st);
        }
        let congr =
            crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.core_mut())?;
        let config = slean_init::lean_globals::init::meta_types::INST_INHABITED_CONFIG_DEFAULT
            .get()
            .clone();
        let ctx = crate::simp::types::exports::mk_context(
            m,
            config,
            LArray::from_vec(vec![s]),
            congr,
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
        )?;
        let simprocs = crate::simp::simproc::exports::get_simprocs(m.core_mut())?;
        let env = m.env().clone();
        for p in info.field_impls().iter() {
            let (field_name, impl_name) = (p.fst().clone(), p.snd().clone());
            let field = slean_init::core_data::init::data::to_string::name::name_to_string(
                field_name.clone(),
                true,
            );
            let Some(unfold_thm) = crate::meta::eqns::get_unfold_eqn_for_q(m, &impl_name, true)?
            else {
                return throw(
                    m,
                    m!(
                        "failed to generate unfolding theorem for ",
                        of_const_name(&impl_name)
                    ),
                );
            };
            let thm_name = mk_spec_theorem_name(
                &env,
                inst_name,
                private_specs,
                &LString::new(&format!("{}_spec", field.as_str())),
            );
            rewrite_thm(m, ctx.clone(), simprocs.clone(), &unfold_thm, &thm_name)?;
            if let Some(eqn_thms) = crate::meta::eqns::get_eqns_for_q(m, &impl_name)? {
                for (i, eqn_thm) in eqn_thms.iter().enumerate() {
                    let suffix = format!("{}_spec_{}", field.as_str(), i + 1);
                    let thm_name = mk_spec_theorem_name(
                        &env,
                        inst_name,
                        private_specs,
                        &LString::new(&suffix),
                    );
                    rewrite_thm(m, ctx.clone(), simprocs.clone(), eqn_thm, &thm_name)?;
                }
            }
        }
        Ok(())
    };
    if private_specs {
        crate::meta::abstract_nested_proofs::without_exporting(m, body)
    } else {
        body(m)
    }
}

/// `genSpecs instName`.
pub fn gen_specs(m: &mut MetaM<'_>, inst_name: &Name) -> R<()> {
    let info = get_method_specs_info(m, inst_name)?;
    let first = match info.field_impls().get(0) {
        Some(p) => p.fst().clone(),
        None => {
            let d: lean_types::Prod<Name, Name> = lean_types::externs::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::mk(lean_types::Prod::new(
                    Name::anonymous(),
                    Name::anonymous(),
                )),
                LString::new("Error: index out of bounds"),
            );
            d.fst().clone()
        }
    };
    let field = slean_init::core_data::init::data::to_string::name::name_to_string(first, true);
    let key = mk_spec_theorem_name(
        &m.env(),
        inst_name,
        info.private_specs(),
        &LString::new(&format!("{}_spec", field.as_str())),
    );
    // `realizeConst` may run the action on another thread: the instance name is the closure's
    // capture (spec 003 FR13).
    let realize = Closure::from_monadic_fn_with::<MetaFamily>(
        vec![inst_name.clone().into_obj()],
        0,
        |m, caps, _| match gen_specs_do_realize(m, Name::cast_ref(&caps[0])) {
            Ok(()) => Ok(lean_obj::Obj::boxed(0)),
            Err(e) => Err(e.into_obj()),
        },
    );
    crate::meta::realize::realize_const(m, inst_name.clone(), key, realize.into_obj())?;
    Ok(())
}

/// `getMethodSpecTheorem instName op`.
pub fn get_method_spec_theorem(m: &mut MetaM<'_>, inst_name: &Name, op: &str) -> R<Option<Name>> {
    let env = m.env().clone();
    let Some(info) = get_attr_param(&env, inst_name) else {
        return Ok(None);
    };
    let thm_name = mk_spec_theorem_name(
        &env,
        inst_name,
        info.private_specs(),
        &LString::new(&format!("{op}_spec")),
    );
    Ok(Some(
        crate::meta::reserved_name_action::realize_global_const_no_overload_core(
            m.core_mut(),
            thm_name,
        )?,
    ))
}

/// `getMethodSpecTheorems instName op`.
pub fn get_method_spec_theorems(
    m: &mut MetaM<'_>,
    inst_name: &Name,
    op: &str,
) -> R<Option<Vec<Name>>> {
    let Some(info) = get_attr_param(&m.env(), inst_name) else {
        return Ok(None);
    };
    let thm_name = mk_spec_theorem_name(
        &m.env(),
        inst_name,
        info.private_specs(),
        &LString::new(&format!("{op}_spec")),
    );
    crate::meta::reserved_name_action::realize_global_const_no_overload_core(
        m.core_mut(),
        thm_name,
    )?;
    let mut i = 0usize;
    let mut thms = Vec::new();
    let env = m.env().clone();
    loop {
        let suffix = format!("{op}_spec_{}", i + 1);
        let thm_name = mk_spec_theorem_name(
            &m.env(),
            inst_name,
            info.private_specs(),
            &LString::new(&suffix),
        );
        if crate::env::environment::contains_on_branch(&env, &thm_name) {
            thms.push(thm_name);
            i += 1;
        } else {
            break;
        }
    }
    Ok(Some(thms))
}

/// The compiled entries.
pub mod exports {

    #[lean_obj::lean_export("_private.Lean.Meta.MethodSpecs.0.Lean.getMethodSpecsInfo", boxed)]
    pub fn get_method_specs_info(m: &mut MetaM<'_>, inst_name: Name) -> R<MethodSpecsInfo> {
        super::get_method_specs_info(m, &inst_name)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MethodSpecs.0.Lean.getParam", boxed, red_arg(x0, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn get_param(
        m: &mut CoreM<'_>,
        inst_name: Name,
        _stx: &lean_types::init::prelude::Syntax,
    ) -> CoreResult<MethodSpecsAttrData> {
        super::get_param(m, &inst_name)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MethodSpecs.0.Lean.isSpecThmNameFor")]
    pub fn is_spec_thm_name_for(env: Environment, name: Name) -> lean_types::Option<Name> {
        lean_types::Option::from_option(super::is_spec_thm_name_for(&env, &name))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MethodSpecs.0.Lean.rewriteThm", boxed)]
    pub fn rewrite_thm(
        m: &mut MetaM<'_>,
        ctx: lean_types::lean::meta::tactic::simp::types::Context,
        simprocs: lean_types::lean::meta::tactic::simp::types::Simprocs,
        eq_thm_name: Name,
        dest_thm_name: Name,
    ) -> R<()> {
        super::rewrite_thm(m, ctx, simprocs, &eq_thm_name, &dest_thm_name)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MethodSpecs.0.Lean.genSpecs", boxed)]
    pub fn gen_specs(m: &mut MetaM<'_>, inst_name: Name) -> R<()> {
        super::gen_specs(m, &inst_name)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MethodSpecs.0.Lean.genSpecs.doRealize", boxed)]
    pub fn gen_specs_do_realize(m: &mut MetaM<'_>, inst_name: Name) -> R<()> {
        super::gen_specs_do_realize(m, &inst_name)
    }
    #[lean_obj::lean_export("Lean.getMethodSpecTheorem", boxed, red_arg(x0, x1, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn get_method_spec_theorem(
        m: &mut MetaM<'_>,
        inst_name: Name,
        op: LString,
    ) -> R<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(
            super::get_method_spec_theorem(m, &inst_name, op.as_str())?,
        ))
    }
    #[lean_obj::lean_export("Lean.getMethodSpecTheorems", boxed)]
    pub fn get_method_spec_theorems(
        m: &mut MetaM<'_>,
        inst_name: Name,
        op: LString,
    ) -> R<lean_types::Option<LArray<Name>>> {
        Ok(lean_types::Option::from_option(
            super::get_method_spec_theorems(m, &inst_name, op.as_str())?.map(LArray::from_vec),
        ))
    }
    use super::*;

    #[lean_obj::lean_export("_private.Lean.Meta.MethodSpecs.0.Lean.mkSpecTheoremName", boxed)]
    pub fn mk_spec_theorem_name(
        env: &Environment,
        inst_name: Name,
        private_specs: bool,
        suffix: LString,
    ) -> Name {
        super::mk_spec_theorem_name(env, &inst_name, private_specs, &suffix)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.MethodSpecs.0.Lean.startsWithFollowedByNumber",
        boxed
    )]
    pub fn starts_with_followed_by_number(s: LString, p: &LString) -> bool {
        super::starts_with_followed_by_number(s.as_str(), p.as_str())
    }
    #[lean_obj::lean_export("_private.Lean.Meta.MethodSpecs.0.Lean.isSpecThmLikeSuffix", boxed)]
    pub fn is_spec_thm_like_suffix(field_name: Name, s: LString) -> bool {
        super::is_spec_thm_like_suffix(&field_name, s.as_str())
    }
    /// `isSpecThmLikeSuffixCandidate s`: `s.endsWith "_spec" || s.contains "_spec_"`, the
    /// last components a spec theorem name can have (the reserved-name predicate's filter).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.MethodSpecs.0.Lean.isSpecThmLikeSuffixCandidate",
        boxed
    )]
    pub fn is_spec_thm_like_suffix_candidate(s: &LString) -> bool {
        let s = s.as_str();
        s.ends_with("_spec") || s.contains("_spec_")
    }
}
