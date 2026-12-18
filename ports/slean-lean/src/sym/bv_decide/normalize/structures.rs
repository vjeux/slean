//! Port of `structuresPass`'s body and `structuresPass.postprocess` from Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/Structures.lean` (Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0): hypotheses about the fields of the interesting structures in the local context,
//! then the structure simp lemmas. `addStructureSimpLemmas` stays compiled.

use crate::core::rt::message::{MessageData, of_expr, of_str};
use crate::meta::basic::MetaOps;
use crate::sym::bv_decide::normalize::basic::{map_simp_hyps, target_mvar_id, with_mvar_context};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::simp::simp_m::{
    Config, ConfigApi, Methods, MethodsApi, Result as R, ResultApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    PreProcessContextApi, PreProcessStateApi, TypeAnalysisApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{
    Hyp, HypApi, HypSource, HypSourceApi,
};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::{PreProcessM, SimpFamily, SymM};
use lean_types::prelude::*;
use slean_rt::containers::HashSetExt;

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
    H = "h",
}

fn sym<'b, 'a>(m: &'b mut PreProcessM<'a>) -> &'b mut SymM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

/// `{}`: `Sym.Simp.Methods` whose procedures return `.rfl`.
fn default_methods() -> Methods {
    let rfl = || {
        Closure::from_monadic_fn::<SimpFamily>(1, |_d, _args| Ok(R::rfl(false, false).into_obj()))
            .into_obj()
    };
    Methods::mk(rfl(), rfl())
}

fn get_app(e: &Expr) -> (Expr, Vec<Expr>) {
    let (f, args) = crate::sym::elab::pre_definition::structural::b_rec_on::get_app(e);
    (f, args.to_vec())
}

/// `getConstInfo declName` (an inductive type or a constructor), `throwError` on another kind.
fn const_info(
    m: &mut PreProcessM<'_>,
    n: &Name,
    what: &str,
) -> Res<lean_types::lean::declaration::ConstantInfo> {
    use crate::core::rt::core_m::CoreOps;
    let env = sym(m).inner().inner().env();
    let found = crate::env::environment::find_q(env, n.clone(), false)
        .get()
        .cloned();
    match found {
        Some(i) => Ok(i),
        None => {
            let msg = MessageData::compose(
                MessageData::compose(
                    of_str("`"),
                    crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                ),
                of_str(what),
            );
            crate::meta::imports::throw_error_meta(sym(m).inner_mut(), msg)
        }
    }
}

/// `PreProcessM.addHyps hyps`.
fn add_hyps(m: &mut PreProcessM<'_>, hyps: Vec<Hyp>) -> Res<()> {
    for hyp in &hyps {
        let t = hyp.r#type().clone();
        crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
            MessageData::compose(of_str("Learned hypothesis: "), of_expr(&t))
        })?;
    }
    let old: Vec<Hyp> = m.with_state(|s| s.hypotheses().iter().cloned().collect());
    let all = LArray::from_vec(old.into_iter().chain(hyps).collect());
    m.state().update(|s| s.with_hypotheses(all));
    Ok(())
}

/// `structuresPass.postprocess goal`: the hypotheses simplified with the structure and default
/// type-analysis lemmas.
pub fn postprocess(m: &mut PreProcessM<'_>, goal: &MVarId) -> Res<bool> {
    with_mvar_context(m, goal, |m| {
        let methods = add_structure_simp_lemmas(m, default_methods())?;
        let methods = super::type_analysis::add_default_type_analysis_lemmas(m, methods)?;
        let cfg = m.ctx().config().clone();
        let config = Config::mk(cfg.max_steps().clone(), Nat::small(2));
        map_simp_hyps(m, &methods, &config)
    })
}

type Item = (Expr, Name, lean_types::List<Level>, Vec<Expr>);

/// `structuresPass.run'`.
pub fn structures_run(m: &mut PreProcessM<'_>) -> Res<bool> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi};
    use lean_types::lean::structure::StructureInfoApi;
    let interesting = m.with_state(|s| s.type_analysis().interesting_structures().clone());
    if interesting.is_empty() {
        return Ok(false);
    }
    let goal = m.with_state(|s| target_mvar_id(s.target()));
    with_mvar_context(m, &goal, |m| {
        let mut worklist: Vec<Item> = Vec::new();
        let lctx = sym(m).inner().lctx().clone();
        for decl in crate::sym::elab::pre_definition::eqns::lctx_decls_pub(&lctx) {
            if crate::data::vocab::local_context::is_let(&decl, false)
                || crate::data::vocab::local_context::is_implementation_detail(&decl)
            {
                continue;
            }
            let ty = crate::data::vocab::local_context::ty(&decl);
            let (f, args) = get_app(&ty);
            let ExprView::Const { decl_name, us } = f.view() else {
                continue;
            };
            if interesting.contains(decl_name) {
                let fv = Expr::fvar(crate::data::vocab::local_context::fvar_id(&decl));
                let v = crate::sym::sym_m::share(sym(m), fv)?;
                worklist.push((v, decl_name.clone(), us.clone(), args));
            }
        }
        let mut new_hyps: Vec<Hyp> = Vec::new();
        let env = sym(m).inner().inner().env();
        while let Some((value, struct_const, us, params)) = worklist.pop() {
            let fields =
                crate::env::structure::get_structure_info(env.clone(), struct_const.clone())
                    .field_names()
                    .len();
            let ind_info = const_info(m, &struct_const, "` is not an inductive type")?;
            let ConstantInfoView::InductInfo { val } = ind_info.view() else {
                let msg = MessageData::compose(
                    MessageData::compose(
                        of_str("`"),
                        crate::data::vocab::message_format::of_const_name_port(
                            struct_const.clone(),
                            false,
                        ),
                    ),
                    of_str("` is not an inductive type"),
                );
                return crate::meta::imports::throw_error_meta(sym(m).inner_mut(), msg);
            };
            let ctor = match val.ctors().iter().next() {
                Some(c) => c.clone(),
                None => {
                    crate::sym::sym_m::lean_panic(
                        "PANIC at List.head! Init.Data.List.BasicAux:80:12: empty list",
                    );
                    Name::anonymous()
                }
            };
            let ctor_info = const_info(m, &ctor, "` is not a constructor")?;
            let ConstantInfoView::CtorInfo { val: ctor_val } = ctor_info.view() else {
                let msg = MessageData::compose(
                    MessageData::compose(
                        of_str("`"),
                        crate::data::vocab::message_format::of_const_name_port(ctor.clone(), false),
                    ),
                    of_str("` is not a constructor"),
                );
                return crate::meta::imports::throw_error_meta(sym(m).inner_mut(), msg);
            };
            let ctor_val = ctor_val.clone();
            let params_arr = LArray::from_vec(params.clone());
            for proj in 0..fields {
                let pv = crate::meta::whnf::exports::mk_proj_fn(
                    sym(m).inner_mut().inner_mut(),
                    ctor_val.clone(),
                    us.clone(),
                    &params_arr,
                    Nat::from_u64(proj as u64),
                    value.clone(),
                )?;
                let proj_value = crate::sym::sym_m::share(sym(m), pv)?;
                let proj_type = crate::sym::infer_type::infer_type(sym(m), proj_value.clone())?;
                if crate::meta::infer_type::is_prop(sym(m).inner_mut(), &proj_type)? {
                    new_hyps.push(Hyp::mk(
                        H.get().clone(),
                        proj_type,
                        proj_value.clone(),
                        HypSource::structure_projection(proj_value),
                    ));
                } else {
                    let (f, args) = get_app(&proj_type);
                    let ExprView::Const { decl_name, us } = f.view() else {
                        continue;
                    };
                    if interesting.contains(decl_name) {
                        worklist.push((proj_value, decl_name.clone(), us.clone(), args));
                    }
                }
            }
        }
        add_hyps(m, new_hyps)?;
        postprocess(m, &goal)
    })
}

/// `structuresPass._lam_1`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.structuresPass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_structures_run(m: &mut PreProcessM<'_>) -> Res<lean_obj::Obj> {
    Ok(lean_obj::Obj::boxed(structures_run(m)? as usize))
}

/// `structuresPass.postprocess goal`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.Structures.0.Lean.Meta.Tactic.BVDecide.Normalize.structuresPass.postprocess",
    boxed
)]
pub fn entry_postprocess(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<bool> {
    postprocess(m, &goal)
}

// ----- `addStructureSimpLemmas`

/// `getConstInfoInduct n` (src/Lean/MonadEnv.lean): the inductive, else ``throwError
/// "`{.ofConstName n}` is not an inductive type"`` (`PreProcessM`'s error context is `MetaM`'s).
fn get_const_info_induct(
    m: &mut PreProcessM<'_>,
    n: Name,
) -> Result<lean_types::lean::declaration::InductiveVal, Exception> {
    use crate::core::rt::trace::TraceM as _;
    let env = m.trace_core().with_state(|s| s.env().clone());
    if let Some(v) = crate::env::monad_env::is_inductive_core_q(env, n.clone()).get() {
        return Ok(v.clone());
    }
    let s = |t: &str| {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(t))
    };
    let msg = MessageData::compose(
        MessageData::compose(
            s("`"),
            crate::data::vocab::message_format::of_const_name_port(n, false),
        ),
        s("` is not an inductive type"),
    );
    let r = m.trace_core().ctx().r#ref().clone();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `getConstVal n` (src/Lean/MonadEnv.lean): `findConstVal? n`, else `throwUnknownConstant n`.
fn get_const_val(
    m: &mut PreProcessM<'_>,
    n: Name,
) -> Result<lean_types::lean::declaration::ConstantVal, Exception> {
    use crate::core::rt::trace::TraceM as _;
    let env = m.trace_core().with_state(|s| s.env().clone());
    match crate::env::environment::find_const_val_q(env, n.clone(), false).get() {
        Some(v) => Ok(v.clone()),
        None => crate::core::rt::monad_env::throw_unknown_constant(m, n),
    }
}

/// `addStructureSimpLemmas.mkConstAppWithMVars declName`: `declName ?m₁ … ?mₙ`, a pattern for
/// the ext theorems of `declName`.
fn mk_const_app_with_mvars(m: &mut lean_types::monad::MetaM<'_>, decl_name: Name) -> Res<Expr> {
    use lean_types::ProdApi;
    let c = crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(m, decl_name)?;
    let ty = crate::meta::infer_type::exports::infer_type_imp(m, c.clone())?;
    let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
        m,
        ty,
        lean_types::Option::none(),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    Ok(crate::meta::imports::mk_app_n(c, r.fst()))
}

/// `addStructureSimpLemmas.findExtIffThms info`: the `_iff` forms of the ext theorems of the
/// type that exist.
fn find_ext_iff_thms(
    m: &mut lean_types::monad::MetaM<'_>,
    info: &lean_types::lean::declaration::InductiveVal,
) -> Res<Vec<Name>> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::init::prelude::NameView;
    use lean_types::lean::declaration::{ConstantValApi, InductiveValApi};
    use lean_types::lean::meta::tactic::ext::ExtTheoremApi;
    let pat = mk_const_app_with_mvars(m, info.to_constant_val().name().clone())?;
    let thms = crate::tactic_meta::meta::tactic::ext::exports::get_ext_theorems(m, pat)?;
    let env = m.inner().env();
    let mut out = Vec::new();
    for thm in thms.iter() {
        let NameView::Str { pre: root, str: s } = thm.decl_name().view() else {
            continue;
        };
        let ext_iff = Name::str(
            root.clone(),
            lean_obj::LString::new(&format!("{}_iff", s.as_str())),
        );
        if crate::env::environment::contains(env.clone(), ext_iff.clone(), true) {
            out.push(ext_iff);
        }
    }
    Ok(out)
}

/// `addStructureSimpLemmas methods`: the interesting structures' `ext_iff` theorems after the
/// methods' `post`; pushing their projections into `ite`/`cond` and reducing a projection of a
/// constructor after their `pre`.
pub fn add_structure_simp_lemmas(m: &mut PreProcessM<'_>, methods: Methods) -> Res<Methods> {
    use crate::core::rt::trace::MetaStack;
    use lean_types::lean::declaration::{ConstantValApi, InductiveValApi};
    use lean_types::lean::meta::sym::simp::simp_m::MethodsApi;
    use lean_types::lean::meta::tactic::bv_decide::normalize::basic::TypeAnalysisApi;
    use lean_types::lean::meta::tactic::bv_decide::normalize::structures::{ProjInfo, ProjInfoApi};
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    use slean_rt::containers::{HashMapExt, HashSetExt};
    let mut ext_theorems = super::basic::empty_theorems();
    let mut proj_fns: HashSet<Name> = HashSet::empty();
    let mut proj_fn_index: HashMap<Name, ProjInfo> = HashMap::empty();
    let mut ctor_index: HashMap<Name, Nat> = HashMap::empty();
    let interesting = m.with_state(|s| s.type_analysis().interesting_structures().clone());
    let env = {
        use crate::core::rt::core_m::CoreOps;
        sym(m).inner().inner().env()
    };
    let consts: Vec<Name> = interesting.fold(Vec::new(), |mut v, n| {
        v.push(n.clone());
        v
    });
    for c in consts {
        let const_info = get_const_info_induct(m, c.clone())?;
        let ctor = const_info
            .ctors()
            .iter()
            .next()
            .cloned()
            .unwrap_or_else(|| {
                lean_types::externs::init::prelude::panic_core(
                    &lean_types::init::prelude::Inhabited::mk(Name::anonymous()),
                    slean_init::system::init::util::mk_panic_message_with_decl(
                        &lean_obj::LString::new("Init.Data.List.BasicAux"),
                        &lean_obj::LString::new("List.head!"),
                        Nat::small(80),
                        Nat::small(12),
                        &lean_obj::LString::new("empty list"),
                    ),
                )
            });
        let ctor_arity = crate::data::vocab::expr2::get_forall_arity(
            get_const_val(m, ctor.clone())?.r#type().clone(),
        );
        ctor_index = ctor_index.insert(ctor.clone(), ctor_arity);
        for ext_iff_thm in find_ext_iff_thms(m.meta_m_mut(), &const_info)? {
            let t = ext_iff_thm.clone();
            crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), move || {
                MessageData::compose(
                    crate::data::vocab::message_format::string_to_message_data_port(
                        lean_obj::LString::new("Using ext_iff: "),
                    ),
                    crate::data::vocab::message::message_of_name(t),
                )
            })?;
            let thm = crate::sym::simp::theorems::entry_mk_theorem_from_decl(
                m.meta_m_mut(),
                ext_iff_thm,
            )?;
            ext_theorems = crate::sym::simp::theorems::theorems_insert(ext_theorems, thm);
        }
        let struct_info = crate::env::structure::get_structure_info(env.clone(), c.clone());
        let fields = {
            use lean_types::lean::structure::StructureInfoApi;
            struct_info.field_names().len()
        };
        for proj in 0..fields {
            let Some(proj_fn) =
                crate::env::structure::get_proj_fn_q(&struct_info, &Nat::from_u64(proj as u64))
                    .get()
                    .cloned()
            else {
                continue;
            };
            let arity = crate::data::vocab::expr2::get_forall_arity(
                get_const_val(m, proj_fn.clone())?.r#type().clone(),
            );
            proj_fns = proj_fns.insert(proj_fn.clone());
            let info = ProjInfo::mk(
                arity,
                Nat::from_u64(proj as u64).add(const_info.num_params()),
                ctor.clone(),
            );
            proj_fn_index = proj_fn_index.insert(proj_fn, info);
        }
    }
    let post = super::basic::simproc_and_then(
        methods.post().clone(),
        super::basic::theorems_rewrite_simproc(ext_theorems),
    );
    // `methods.pre >> applyIteSimproc projFns >> applyCondSimproc projFns >> projCtorProc …`
    let ite = Closure::from_monadic_fn_with::<SimpFamily>(
        vec![proj_fns.clone().into_obj()],
        1,
        |d, caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            super::procs::apply_ite_simproc(d, HashSet::<Name>::cast_ref(&caps[0]), &e)
                .map(lean_obj::Value::into_obj)
                .map_err(lean_obj::Value::into_obj)
        },
    );
    let cond = Closure::from_monadic_fn_with::<SimpFamily>(
        vec![proj_fns.into_obj()],
        1,
        |d, caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            super::procs::apply_cond_simproc(d, HashSet::<Name>::cast_ref(&caps[0]), &e)
                .map(lean_obj::Value::into_obj)
                .map_err(lean_obj::Value::into_obj)
        },
    );
    let proj_ctor = Closure::from_monadic_fn_with::<SimpFamily>(
        vec![proj_fn_index.into_obj(), ctor_index.into_obj()],
        1,
        |d, caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            super::procs::proj_ctor_proc(
                d,
                HashMap::<Name, ProjInfo>::cast_ref(&caps[0]),
                HashMap::<Name, Nat>::cast_ref(&caps[1]),
                &e,
            )
            .map(lean_obj::Value::into_obj)
            .map_err(lean_obj::Value::into_obj)
        },
    );
    let pre = super::basic::simproc_and_then(
        methods.pre().clone(),
        super::basic::simproc_and_then(
            ite.into_obj(),
            super::basic::simproc_and_then(cond.into_obj(), proj_ctor.into_obj()),
        ),
    );
    Ok(Methods::mk(pre, post))
}

/// `addStructureSimpLemmas methods`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.addStructureSimpLemmas", boxed)]
pub fn entry_add_structure_simp_lemmas(m: &mut PreProcessM<'_>, methods: Methods) -> Res<Methods> {
    add_structure_simp_lemmas(m, methods)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_structurespass_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_structuresPass___lam__1___boxed" / 12;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.structuresPass", module = "Lean.Meta.Tactic.BVDecide.Normalize.Structures")] pub c_l_lean_meta_tactic_bvdecide_normalize_structurespass "Lean.Meta.Tactic.BVDecide.Normalize.structuresPass" = {
        let v1177_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_structurespass_lam_1_boxed_0());
        let v1176_x_1 = s("structures");
        let v1177_x_2 = f_l_lean_name_mkstr1(v1176_x_1.clone());
        ctor(0, [v1177_x_2.clone(), v1177_x_1.clone()], 0).finish()
    } }
}
