//! `Lean.Meta.Tactic.ElimInfo` (`Lean/Meta/Tactic/ElimInfo.lean`): what `induction` and `cases`
//! know about an eliminator (`getElimExprInfo`, `getElimInfo`, `addImplicitTargets`,
//! `mkCustomEliminator`).
//!
//! Not ported yet (the compiled originals run): the custom eliminator extension and its
//! attributes, `getCustomEliminators`, `getCustomEliminator?`.

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::expr_util::app_fn_args;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use lean_obj::{LArray, LeanStatic, Nat};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, MVarId};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::meta::tactic::elim_info::{
    CustomEliminator, CustomEliminatorApi, ElimAltInfo, ElimAltInfoApi, ElimInfo, ElimInfoApi,
};
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static TRACE_INDUCTION: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    TRACE_INDUCTION.set(
        ["Elab", "induction"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
}

fn small(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

/// `altArity motive n t`: the binders of an alternative's type, and whether its conclusion is a
/// `motive` application.
pub fn alt_arity(motive: &Expr, n: usize, t: &Expr) -> (usize, bool) {
    match t.view() {
        ExprView::ForallE { body, .. } | ExprView::LetE { body, .. } => {
            alt_arity(motive, n + 1, body)
        }
        _ => (n, calls::expr_eqv(&app_fn_args(t).0, motive)),
    }
}

fn fvar_decl_parts(m: &mut MetaM<'_>, x: &Expr) -> MetaResult<(Name, Expr, BinderInfo)> {
    let ExprView::Fvar { fvar_id } = x.view() else {
        unreachable!("a telescope variable");
    };
    let d = m.get_fvar_decl(fvar_id)?;
    Ok(match d.view() {
        LocalDeclView::Cdecl {
            user_name,
            r#type,
            bi,
            ..
        } => (user_name.clone(), r#type.clone(), bi),
        LocalDeclView::Ldecl {
            user_name, r#type, ..
        } => (user_name.clone(), r#type.clone(), BinderInfo::Default),
        _ => unreachable!(),
    })
}

/// `getElimExprInfo elimExpr baseDeclName?`.
pub fn get_elim_expr_info(
    m: &mut MetaM<'_>,
    elim_expr: Expr,
    base_decl_name: Option<&Name>,
) -> MetaResult<ElimInfo> {
    let elim_type = m.infer_type(elim_expr.clone())?;
    trace(m, TRACE_INDUCTION.get(), || {
        m!(
            "eliminator",
            indent_expr(&elim_expr),
            "\nhas type",
            indent_expr(&elim_type)
        )
    })?;
    let et = elim_type.clone();
    m.forall_telescope_reducing(elim_type.clone(), false, false, |m, xs, ty| {
        let (motive, motive_args) = app_fn_args(&ty);
        if !matches!(motive.view(), ExprView::Fvar { .. }) {
            let msg = m!(
                "Expected resulting type of eliminator to be an application of one of its parameters (the motive), but found",
                indent_expr(&ty)
            );
            return throw_error(m, msg);
        }
        let targets: Vec<Expr> = motive_args
            .iter()
            .take_while(|a| matches!(a.view(), ExprView::Fvar { .. }))
            .cloned()
            .collect();
        let num_complex = motive_args.len() - targets.len();
        let motive_type = m.infer_type(motive.clone())?;
        let n_args = motive_args.len();
        m.forall_telescope_reducing(motive_type.clone(), false, false, |m, motive_params, result| {
            if motive_params.len() != n_args {
                let msg = m!(
                    "Expected ",
                    n_args,
                    " parameters at motive type, got ",
                    motive_params.len(),
                    ":",
                    indent_expr(&motive_type)
                );
                return throw_error(m, msg);
            }
            if !matches!(result.view(), ExprView::Sort { .. }) {
                let msg = m!("Motive result type must be a sort, not", indent_expr(&motive_type));
                return throw_error(m, msg);
            }
            Ok(())
        })?;
        let Some(motive_pos) = xs.iter().position(|x| calls::expr_eqv(x, &motive)) else {
            let msg = m!("Unexpected eliminator type", indent_expr(&et));
            return throw_error(m, msg);
        };
        let mut targets_pos = Vec::new();
        for t in &targets {
            match xs.iter().position(|x| calls::expr_eqv(x, t)) {
                Some(p) => targets_pos.push(Nat::small(p)),
                None => {
                    let msg = m!("Unexpected eliminator type", indent_expr(&et));
                    return throw_error(m, msg);
                }
            }
        }
        let env = m.env();
        let mut alts = Vec::new();
        for x in xs.iter() {
            if calls::expr_eqv(x, &motive) || targets.iter().any(|t| calls::expr_eqv(t, x)) {
                continue;
            }
            let (name, x_type, bi) = fvar_decl_parts(m, x)?;
            if bi != BinderInfo::Default {
                continue;
            }
            let (num_fields, proves_motive) = alt_arity(&motive, 0, &x_type);
            let decl_name = base_decl_name.and_then(|base| {
                let alt = calls::name_append(base, &name);
                crate::env::environment::contains(env.clone(), alt.clone(), true).then_some(alt)
            });
            alts.push(ElimAltInfo::mk(
                name,
                match decl_name {
                    Some(n) => lean_types::Option::some(n),
                    None => lean_types::Option::none(),
                },
                Nat::small(num_fields),
                proves_motive,
            ));
        }
        Ok(ElimInfo::mk(
            elim_expr.clone(),
            elim_type.clone(),
            Nat::small(motive_pos),
            LArray::from_vec(targets_pos),
            LArray::from_vec(alts),
            Nat::small(num_complex),
        ))
    })
}

/// `getElimInfo elimName baseDeclName?`.
pub fn get_elim_info(
    m: &mut MetaM<'_>,
    elim_name: &Name,
    base_decl_name: Option<&Name>,
) -> MetaResult<ElimInfo> {
    let e =
        crate::meta::meta_basic::exports::mk_const_with_fresh_mvar_levels(m, elim_name.clone())?;
    get_elim_expr_info(m, e, base_decl_name)
}

fn name_is_anonymous(n: &Name) -> bool {
    matches!(n.view(), NameView::Anonymous)
}

/// `addImplicitTargets elimInfo targets`: the eliminator's implicit targets (fresh
/// metavariables, which must get assigned) interleaved with the explicit `targets`.
pub fn add_implicit_targets(
    m: &mut MetaM<'_>,
    elim_info: &ElimInfo,
    targets: &[Expr],
) -> MetaResult<Vec<Expr>> {
    let targets_pos: Vec<usize> = elim_info.targets_pos().iter().map(small).collect();
    let mut ty = elim_info.elim_type().clone();
    let mut arg_idx = 0;
    let mut target_idx = 0;
    let mut implicits: Vec<MVarId> = Vec::new();
    let mut out: Vec<Expr> = Vec::new();
    loop {
        let t = m.with_transparency(TransparencyMode::Default, |m| m.whnf(ty.clone()))?;
        let ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = t.view()
        else {
            if target_idx != targets.len() {
                let msg = m!("Too many targets for `", elim_info.elim_expr().clone(), "`");
                return throw_error(m, msg);
            }
            break;
        };
        if targets_pos.contains(&arg_idx) {
            if binder_info == BinderInfo::Default {
                if target_idx >= targets.len() {
                    let msg = m!(
                        "Insufficient number of targets for `",
                        elim_info.elim_expr().clone(),
                        "`"
                    );
                    return throw_error(m, msg);
                }
                let target = targets[target_idx].clone();
                let target_type = m.infer_type(target.clone())?;
                if !m.is_def_eq(binder_type.clone(), target_type.clone())? {
                    let expected = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                        m,
                        target_type,
                        binder_type.clone(),
                        lean_types::Option::none(),
                        &LArray::new(),
                    )?;
                    let msg = m!("Invalid target:", indent_expr(&target), "\n", expected);
                    return throw_error(m, msg);
                }
                ty = calls::instantiate1(body, &target);
                out.push(target);
                target_idx += 1;
            } else {
                let mvar = calls::mk_fresh_expr_mvar(
                    m,
                    binder_type.clone(),
                    MetavarKind::Natural,
                    binder_name.clone(),
                )?;
                ty = calls::instantiate1(body, &mvar);
                if let ExprView::Mvar { mvar_id } = mvar.view() {
                    implicits.push(mvar_id.clone());
                }
                out.push(mvar);
            }
        } else {
            let mvar = calls::mk_fresh_expr_mvar(
                m,
                binder_type.clone(),
                MetavarKind::Natural,
                names::anonymous(),
            )?;
            ty = calls::instantiate1(body, &mvar);
        }
        arg_idx += 1;
    }
    for g in &implicits {
        if m.get_expr_mvar_assignment(g).is_some() {
            continue;
        }
        let decl = m.get_mvar_decl(g)?;
        let name = lean_types::lean::metavar_context::MetavarDeclApi::user_name(&decl).clone();
        if name_is_anonymous(&name) || calls::has_macro_scopes(&name) {
            return throw_error(
                m,
                calls::string_to_message_data("Failed to infer implicit target"),
            );
        }
        let msg = m!("Failed to infer implicit target `", name, "`");
        return throw_error(m, msg);
    }
    Ok(out.into_iter().map(|e| m.instantiate_mvars(e)).collect())
}

/// `mkCustomEliminator elimName induction`: the eliminator's key, its explicit targets' type
/// names.
pub fn mk_custom_eliminator(
    m: &mut MetaM<'_>,
    elim_name: &Name,
    induction: bool,
) -> MetaResult<CustomEliminator> {
    let elim_info = get_elim_info(m, elim_name, None)?;
    let info_type = calls::const_type(m, elim_name)?;
    let targets_pos: Vec<usize> = elim_info.targets_pos().iter().map(small).collect();
    m.forall_telescope_reducing(info_type, false, false, |m, xs, _| {
        let mut type_names = Vec::new();
        for (i, &tp) in targets_pos.iter().enumerate() {
            let x = xs.get(tp).cloned().unwrap_or_else(calls::default_expr);
            let ExprView::Fvar { fvar_id: x_fvar } = x.view() else {
                unreachable!("a telescope variable");
            };
            let x_fvar = x_fvar.clone();
            // Whether a later target depends on `x` (then `x` is an implicit target).
            let mut implicit = false;
            for &tpj in &targets_pos[i + 1..] {
                let y = xs.get(tpj).cloned().unwrap_or_else(calls::default_expr);
                let y_type = m.infer_type(y)?;
                if calls::expr_depends_on(m, &y_type, &x_fvar)? {
                    implicit = true;
                    break;
                }
            }
            if !implicit {
                let x_type = m.infer_type(x.clone())?;
                let head = app_fn_args(&x_type).0;
                let ExprView::Const { decl_name, .. } = head.view() else {
                    let msg = m!("Unexpected eliminator target type", indent_expr(&x_type));
                    return throw_error(m, msg);
                };
                type_names.push(decl_name.clone());
            }
        }
        Ok(CustomEliminator::mk(
            induction,
            LArray::from_vec(type_names),
            elim_name.clone(),
        ))
    })
}

/// The custom eliminators' map key `(induction, typeNames) : Bool × Array Name`, hashed and
/// compared by Lean's instances: `mixHash (hash b) (hash ns)` with `hash true = 11`,
/// `hash false = 13` and `hash ns = ns.foldl (fun r n => mixHash r (hash n)) 7`; `(b₁, ns₁) ==
/// (b₂, ns₂)` is `b₁ == b₂ && ns₁ == ns₂` (`Array.isEqv` over `Name.beq`).
pub struct ElimKeyKind;

impl lean_obj::Kind for ElimKeyKind {
    type View<'a> = &'a lean_obj::Obj;
    fn view(o: &lean_obj::Obj) -> &lean_obj::Obj {
        o
    }
    fn matches(_: &lean_obj::Obj) -> bool {
        true
    }
}

fn elim_key_parts(o: &lean_obj::Obj) -> (bool, &LArray<Name>) {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    let p = lean_types::Prod::<lean_types::Boxed<bool>, LArray<Name>>::cast_ref(o);
    (p.fst().get(), p.snd())
}

impl lean_obj::HashEq for ElimKeyKind {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        use lean_types::hash_eq::mix_hash;
        use slean_rt::containers::key::Key as _;
        let (b, ns) = elim_key_parts(o);
        let hb = if b { 11 } else { 13 };
        let hns = ns.iter().fold(7u64, |r, n| mix_hash(r, n.key_hash()));
        mix_hash(hb, hns)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        use slean_rt::containers::key::Key as _;
        let ((ba, na), (bb, nb)) = (elim_key_parts(a), elim_key_parts(b));
        ba == bb && na.len() == nb.len() && na.iter().zip(nb.iter()).all(|(x, y)| x.key_eq(y))
    }
}

type ElimKey = lean_obj::Lean<ElimKeyKind>;

/// `SMap.insert` at `(Bool × Array Name) ↦ Name` (Lean's `Hashable`/`BEq` instances of the key).
fn smap_insert(map: lean_obj::Obj, key: lean_obj::Obj, value: Name) -> lean_obj::Obj {
    let key = ElimKey::from_obj(key);
    use slean_rt::containers::smap::SMapExt;
    lean_types::lean::data::s_map::SMap::<ElimKey, Name>::from_obj(map)
        .insert(key, value)
        .into_obj()
}

/// `SMap.find?` at the custom eliminators' map.
fn smap_find(map: &lean_obj::Obj, key: lean_obj::Obj) -> Option<Name> {
    use lean_obj::Value as _;
    use slean_rt::containers::smap::SMapExt;
    lean_types::lean::data::s_map::SMap::<ElimKey, Name>::cast_ref(map)
        .find(&ElimKey::from_obj(key))
        .cloned()
}

/// `addCustomEliminator declName attrKind induction`: the eliminator registered in
/// `customEliminatorExt` (`ScopedEnvExtension.add`, with `MetaM`'s `modifyEnv`).
pub fn add_custom_eliminator(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    attr_kind: u8,
    induction: bool,
) -> MetaResult<()> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let e = mk_custom_eliminator(m, decl_name, induction)?;
    let ns = m.inner().ctx().to_cold().curr_namespace().clone();
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        lean_obj::Obj,
        CustomEliminator,
        lean_obj::Obj,
    >::from_obj(
        crate::lean_globals::lean::meta::tactic::elim_info::CUSTOM_ELIMINATOR_EXT
            .get()
            .clone(),
    );
    crate::meta::imports::meta_modify_env(m, |env| {
        crate::env::scoped_env_extension::add_core(
            env,
            ::lean_obj::retype(ext),
            ::lean_obj::retype(e),
            lean_types::lean::attributes::AttributeKind::from_repr(attr_kind),
            ns,
        )
    });
    Ok(())
}

/// `getCustomEliminator? targets induction`: the custom eliminator registered for the head
/// constants of the targets' types, if any.
pub fn get_custom_eliminator_q(
    m: &mut MetaM<'_>,
    targets: &[Expr],
    induction: bool,
) -> MetaResult<Option<Name>> {
    use crate::core::rt::views::ExprExt;
    let mut key = Vec::new();
    for target in targets {
        let ty = m.infer_type(target.clone())?;
        let ty = crate::data::vocab::expr2::head_beta(m.instantiate_mvars(ty));
        let lean_types::lean::expr::ExprView::Const { decl_name, .. } = ty.get_app_fn().view()
        else {
            return Ok(None);
        };
        key.push(decl_name.clone());
    }
    let state = custom_eliminators_state(m.env().into_obj());
    let k =
        lean_types::Prod::new(lean_types::Boxed::new(induction), LArray::from_vec(key)).into_obj();
    Ok(smap_find(&state, k))
}

/// `addCustomEliminatorEntry es e`: `e`'s eliminator registered under `(e.induction,
/// e.typeNames)`.
pub fn add_custom_eliminator_entry(
    es: &lean_types::lean::meta::tactic::elim_info::CustomEliminators,
    e: &lean_types::lean::meta::tactic::elim_info::CustomEliminator,
) -> lean_types::lean::meta::tactic::elim_info::CustomEliminators {
    use lean_types::lean::meta::tactic::elim_info::{
        CustomEliminatorApi, CustomEliminators, CustomEliminatorsApi,
    };
    let key = lean_types::Prod::new(
        lean_types::Boxed::new(e.induction()),
        e.type_names().clone(),
    );
    let map = smap_insert(
        es.map().clone().into_obj(),
        key.into_obj(),
        e.elim_name().clone(),
    );
    CustomEliminators::mk(lean_types::lean::data::s_map::SMap::from_obj(map))
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.getCustomEliminators", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_custom_eliminators(
        c: &mut lean_types::monad::CoreM<'_>,
    ) -> crate::meta::imports::MetaResult<
        lean_types::lean::meta::tactic::elim_info::CustomEliminators,
    > {
        crate::tactic::init_ports();
        Ok(super::get_custom_eliminators(c))
    }

    #[lean_obj::lean_export("Lean.Meta.addCustomEliminator", boxed, repr(x1 = u8))]
    pub fn add_custom_eliminator(
        m: &mut MetaM<'_>,
        decl_name: Name,
        attr_kind: lean_types::lean::attributes::AttributeKind,
        induction: bool,
    ) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::add_custom_eliminator(m, &decl_name, attr_kind as u8, induction)
    }

    #[lean_obj::lean_export("Lean.Meta.getCustomEliminator?", boxed)]
    pub fn get_custom_eliminator_q(
        m: &mut MetaM<'_>,
        targets: &LArray<Expr>,
        induction: bool,
    ) -> MetaResult<lean_types::Option<Name>> {
        crate::tactic::init_ports();
        let ts: Vec<Expr> = targets.iter().cloned().collect();
        super::get_custom_eliminator_q(m, &ts, induction).map(lean_types::Option::from_option)
    }

    #[lean_obj::lean_export("Lean.Meta.addCustomEliminatorEntry")]
    pub fn add_custom_eliminator_entry(
        es: lean_types::lean::meta::tactic::elim_info::CustomEliminators,
        e: lean_types::lean::meta::tactic::elim_info::CustomEliminator,
    ) -> lean_types::lean::meta::tactic::elim_info::CustomEliminators {
        crate::tactic::init_ports();
        super::add_custom_eliminator_entry(&es, &e)
    }
    use lean_types::{Option as LOption, Prod};

    #[lean_obj::lean_export("Lean.Meta.altArity", boxed)]
    pub fn alt_arity(motive: &Expr, n: Nat, t: &Expr) -> Prod<Nat, lean_types::Boxed<bool>> {
        crate::tactic::init_ports();
        let (k, b) = super::alt_arity(motive, small(&n), t);
        Prod::new(Nat::small(k), lean_types::Boxed::new(b))
    }

    #[lean_obj::lean_export("Lean.Meta.getElimExprInfo", boxed)]
    pub fn get_elim_expr_info(
        m: &mut MetaM<'_>,
        elim_expr: Expr,
        base_decl_name: LOption<Name>,
    ) -> MetaResult<ElimInfo> {
        crate::tactic::init_ports();
        super::get_elim_expr_info(m, elim_expr, base_decl_name.get())
    }

    #[lean_obj::lean_export("Lean.Meta.getElimInfo", boxed)]
    pub fn get_elim_info(
        m: &mut MetaM<'_>,
        elim_name: Name,
        base_decl_name: LOption<Name>,
    ) -> MetaResult<ElimInfo> {
        crate::tactic::init_ports();
        super::get_elim_info(m, &elim_name, base_decl_name.get())
    }

    #[lean_obj::lean_export("Lean.Meta.addImplicitTargets", boxed)]
    pub fn add_implicit_targets(
        m: &mut MetaM<'_>,
        elim_info: ElimInfo,
        targets: &LArray<Expr>,
    ) -> MetaResult<LArray<Expr>> {
        crate::tactic::init_ports();
        let targets: Vec<Expr> = targets.iter().cloned().collect();
        Ok(LArray::from_vec(super::add_implicit_targets(
            m, &elim_info, &targets,
        )?))
    }

    #[lean_obj::lean_export("Lean.Meta.mkCustomEliminator", boxed)]
    pub fn mk_custom_eliminator(
        m: &mut MetaM<'_>,
        elim_name: Name,
        induction: bool,
    ) -> MetaResult<CustomEliminator> {
        crate::tactic::init_ports();
        super::mk_custom_eliminator(m, &elim_name, induction)
    }
}

/// `customEliminatorExt.getState env`.
fn custom_eliminators_state(env: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    let ext = crate::lean_globals::lean::meta::tactic::elim_info::CUSTOM_ELIMINATOR_EXT
        .get()
        .clone();
    // `ext.ext.toEnvExtension.asyncMode`
    let field = |o: &lean_obj::Obj, i: usize| o.ctor().expect("a structure").field(i).clone();
    let async_mode = field(&field(&field(&ext, 1), 0), 2);
    let inst = crate::lean_globals::lean::meta::tactic::elim_info::INST_INHABITED_CUSTOM_ELIMINATORS_DEFAULT
        .get()
        .clone()
        .into_obj();
    // The Rust port itself, not its C entry: the signature is checked here.
    crate::env::scoped_env_extension::get_state(
        lean_types::init::prelude::Inhabited::cast_ref(&inst),
        lean_types::lean::scoped_env_extension::ScopedEnvExtension::cast_ref(&ext),
        lean_types::lean::environment::LeanEnvironment::from_obj(env),
        lean_types::lean::environment::AsyncMode::cast_ref(&async_mode),
        false,
    )
}

/// `getCustomEliminators`: the registered custom eliminators.
pub fn get_custom_eliminators(
    c: &mut lean_types::monad::CoreM<'_>,
) -> lean_types::lean::meta::tactic::elim_info::CustomEliminators {
    use crate::core::rt::core_m::CoreOps;
    lean_types::lean::meta::tactic::elim_info::CustomEliminators::from_obj(
        custom_eliminators_state(c.env().into_obj()),
    )
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "elim_info/derived.rs"]
pub mod derived;
