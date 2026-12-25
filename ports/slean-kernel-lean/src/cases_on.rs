//! The `casesOn` construction (`library/constructions/cases_on.cpp` and the helpers it uses from
//! `library/constructions/util.cpp`, `library/util.cpp` and `kernel/declaration.cpp` of Lean
//! v4.36.0): `lean_mk_cases_on`, called by `Lean.mkCasesOn` through `mkCasesOnImp`.
//!
//! `T.casesOn` is `T.rec` with one motive and without induction hypotheses: the motives of the
//! other types of a mutual or nested block become `fun _ => PUnit`, their minor premises
//! `fun _ => PUnit.unit`, and the recursive arguments of `T`'s minor premises are dropped. The
//! port keeps the C++ objects' lifetimes (the buffers live to the end, each minor premise's
//! locals to the end of its step), so the sharing tests of `instantiate` and `abstract` see the
//! same reference counts and the same objects are allocated.

use crate::environment::Imports;
use crate::exception::{KernelError, R, exception};
use crate::local_ctx::{LocalCtx, NameGenerator};
use crate::name::name_to_string;
use lean_obj::{LString, Value as _};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, ConstantVal, Declaration, DefinitionSafety, DefinitionVal,
    InductiveVal, RecursorVal, ReducibilityHints,
};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::prelude::*;
use slean_rt::containers::SMapExt as _;

// The persistent names `initialize_constructions_util` and `initialize_constants` create (C++ builds
// them at initialization, outside any heartbeat budget; `LeanLazy` builds them on first use under a
// heartbeat save/restore).
/// `g_constructions_fresh`: the prefix of the constructions' name generator.
static CNSTR_FRESH: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| mk_name(&["_cnstr_fresh"]));
/// `get_punit_name()`.
static PUNIT: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| mk_name(&["PUnit"]));
/// `get_punit_unit_name()`.
static PUNIT_UNIT: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| mk_name(&["PUnit", "unit"]));

/// The persistent names `initialize_constructions_util` and `initialize_constants` create.
pub(crate) fn initialize_cases_on() {
    CNSTR_FRESH.get();
    PUNIT.get();
    PUNIT_UNIT.get();
}

/// The name `parts` (`name{"A", "B"}`).
pub(crate) fn mk_name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `mk_unit(l)`: `PUnit.{l}`.
fn mk_unit(l: &Level) -> Expr {
    Expr::r#const(PUNIT.get().clone(), List::from_vec(vec![l.clone()]))
}

/// `mk_unit_mk(l)`: `PUnit.unit.{l}`.
fn mk_unit_mk(l: &Level) -> Expr {
    Expr::r#const(PUNIT_UNIT.get().clone(), List::from_vec(vec![l.clone()]))
}

/// `mk_pi_unit(C, unit)`: given `C := As -> Type`, `As -> unit` (default binder infos).
fn mk_pi_unit(c: &Expr, unit: &Expr) -> Expr {
    if let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        ..
    } = c.view()
    {
        let body = mk_pi_unit(body, unit);
        Expr::forall_e(
            binder_name.clone(),
            binder_type.clone(),
            body,
            BinderInfo::Default,
        )
    } else {
        unit.clone()
    }
}

/// `mk_fun_unit(C, unit)`: given `C := As -> Type`, `fun (xs : As) => unit`.
fn mk_fun_unit(c: &Expr, unit: &Expr) -> Expr {
    if let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        ..
    } = c.view()
    {
        let body = mk_fun_unit(body, unit);
        Expr::lam(
            binder_name.clone(),
            binder_type.clone(),
            body,
            BinderInfo::Default,
        )
    } else {
        unit.clone()
    }
}

/// `get_app_fn(e)`: the head of an application.
fn get_app_fn(e: &Expr) -> &Expr {
    let mut e = e;
    while let ExprView::App { r#fn, .. } = e.view() {
        e = r#fn;
    }
    e
}

/// `mk_app(f, args)`.
fn mk_app_n(f: &Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f.clone(), |f, a| Expr::app(f, a.clone()))
}

/// The name of the free variable `e`.
fn fvar_name(e: &Expr) -> &Name {
    match e.view() {
        ExprView::Fvar { fvar_id } => lean_obj::retype_ref(fvar_id),
        _ => panic!("not a free variable"),
    }
}

/// `instantiate(e, s)`.
fn instantiate1(e: &Expr, s: &Expr) -> Expr {
    slean_leanobj::instantiate::instantiate_core(e, std::slice::from_ref(s), false)
}

/// `is_type_former_arg(C_ids, arg)`: `arg`'s head is one of the motives.
fn is_type_former_arg(c_ids: &[Name], arg: &Expr) -> bool {
    match get_app_fn(arg).view() {
        ExprView::Fvar { fvar_id } => {
            let f: &Name = lean_obj::retype_ref(fvar_id);
            c_ids.iter().any(|c| c == f)
        }
        _ => false,
    }
}

/// Whether a constant is unsafe (`constant_info::is_unsafe`).
fn info_is_unsafe(c: &ConstantInfo) -> bool {
    match c.view() {
        ConstantInfoView::AxiomInfo { val } => val.is_unsafe(),
        ConstantInfoView::DefnInfo { val } => val.safety() == DefinitionSafety::Unsafe,
        ConstantInfoView::OpaqueInfo { val } => val.is_unsafe(),
        ConstantInfoView::InductInfo { val } => val.is_unsafe(),
        ConstantInfoView::CtorInfo { val } => val.is_unsafe(),
        ConstantInfoView::RecInfo { val } => val.is_unsafe(),
        _ => false,
    }
}

/// `use_unsafe(env, e)` (`kernel/declaration.cpp`): `e` mentions an unsafe constant.
fn use_unsafe(env: &Imports, e: &Expr) -> bool {
    let mut found = false;
    // `for_each(e, f)` is `for_each_fn<true>`: partial applications are visited as nodes.
    slean_leanobj::for_each::ForEach::<_, true>::new(|e: &Expr| {
        if found {
            return false;
        }
        if let ExprView::Const { decl_name, .. } = e.view()
            && let Ok(info) = as_lean_has(env, decl_name)
            && info_is_unsafe(&info)
        {
            found = true;
            return false;
        }
        true
    })
    .apply(e);
    found
}

/// `mk_definition_inferring_unsafe(env, n, params, t, v, hints)`: a `Declaration.defnDecl`,
/// unsafe when `t` or `v` uses an unsafe constant.
fn mk_definition_inferring_unsafe(
    env: &Imports,
    n: &Name,
    params: &List<Name>,
    t: &Expr,
    v: &Expr,
    hints: ReducibilityHints,
) -> Declaration {
    let unsafe_ = use_unsafe(env, t) || use_unsafe(env, v);
    let safety = if unsafe_ {
        DefinitionSafety::Unsafe
    } else {
        DefinitionSafety::Safe
    };
    let all = List::from_vec(vec![n.clone()]);
    let val = DefinitionVal::mk(
        ConstantVal::mk(n.clone(), params.clone(), t.clone()),
        v.clone(),
        hints,
        safety,
        all.clone(),
    );
    drop(all);
    Declaration::defn_decl(val)
}

/// The inductive value of an `InductInfo`.
fn inductive_val(c: &ConstantInfo) -> Option<&InductiveVal> {
    match c.view() {
        ConstantInfoView::InductInfo { val } => Some(val),
        _ => None,
    }
}

/// The recursor value of a `RecInfo`.
fn recursor_val(c: &ConstantInfo) -> &RecursorVal {
    match c.view() {
        ConstantInfoView::RecInfo { val } => val,
        _ => panic!("not a recursor"),
    }
}

/// A constant's universe parameters.
fn lparams(c: &ConstantInfo) -> &List<Name> {
    match c.view() {
        ConstantInfoView::InductInfo { val } => val.to_constant_val().level_params(),
        ConstantInfoView::RecInfo { val } => val.to_constant_val().level_params(),
        _ => panic!("an inductive type or a recursor"),
    }
}

/// `small(n)`: a count of a constant's record. C++'s `get_small_value()` reads a count past the
/// scalar range as whatever its pointer is; a count no record of Lean's has is refused instead
/// (spec 014 FR78).
fn small(env: &Imports, n: &lean_obj::Nat) -> R<usize> {
    n.as_obj()
        .unbox()
        .ok_or_else(|| crate::exception::other(env, "a recursor's count is past 2^63"))
}

/// The constant that Lean's maps have for `n`, one of the file's own as it is now: for what the kernel checks after it was made of it, and for
/// what's said of a refusal. No check goes by it: it isn't noted ([`crate::environment::Environment::own_of`]).
pub(crate) fn as_lean_has(env: &Imports, n: &Name) -> R<ConstantInfo> {
    let found = env.object().constants_unrecorded().find_prime(n);
    found
        .cloned()
        .ok_or_else(|| KernelError::unknown_constant(env, n.obj()))
}

/// `mk_cases_on(env, n)`.
pub(crate) fn mk_cases_on(env: &Imports, n: &Name) -> R<Declaration> {
    let ind_info: ConstantInfo = as_lean_has(env, n)?;
    let Some(ind_val) = inductive_val(&ind_info) else {
        return Err(exception(&format!(
            "error in 'casesOn' generation, '{}' is not an inductive datatype",
            name_to_string(n)
        )));
    };
    let cases_on_name = Name::str(n.clone(), LString::new("casesOn"));
    let mut lctx = LocalCtx::new();
    // C++ copies the value (`inductive_val ind_val = ...`) and keeps it to the end.
    let ind_val = ind_val.clone();
    let mut ngen = NameGenerator::new(CNSTR_FRESH.get());
    // `mk_rec_name(n)`: `n + name("rec")`.
    let rec_name = Name::str(n.clone(), LString::new("rec"));
    let rec_info = as_lean_has(env, &rec_name)?;
    let rec_val = recursor_val(&rec_info).clone();
    let rv = recursor_val(&rec_info);
    let num_indices = small(env, rv.num_indices())?;
    let num_minors = small(env, rv.num_minors())?;
    let num_motives = small(env, rv.num_motives())?;
    let num_params = small(env, rv.num_params())?;
    let ind_names: Vec<Name> = rv.all().iter().cloned().collect();
    // A free variable for each argument of the recursor: the parameters `As`, the motives
    // `Cs`, the minor premises, the indices and the major premise.
    let mut rec_fvars: Vec<Expr> = Vec::new();
    let mut rec_type = rv.to_constant_val().r#type().clone();
    while let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = rec_type.view()
    {
        let local = lctx.mk_local_decl(&mut ngen, binder_name, binder_type, binder_info);
        rec_type = instantiate1(body, &local);
        rec_fvars.push(local);
    }
    // `casesOn` takes the parameters, the motive of `n`, the minor premises of `n`'s
    // constructors, the indices and the major premise.

    // Universe levels.
    let lps = lparams(&rec_info);
    let lvls: List<Level> = List::from_vec(lps.iter().map(|p| Level::param(p.clone())).collect());
    let elim_to_prop = lps.len() == lparams(&ind_info).len();
    let elim_lvl = if elim_to_prop {
        Level::zero()
    } else {
        lvls.iter().next().expect("a universe level").clone()
    };
    let unit = mk_unit(&elim_lvl);
    let star = mk_unit_mk(&elim_lvl);

    let mut cases_on_params: Vec<Expr> = Vec::new();
    let rec_cnst = Expr::r#const(rec_name.clone(), lvls.clone());
    // The arguments of the recursor in the definition of `casesOn`.
    let mut rec_args: Vec<Expr> = Vec::new();

    // The parameters `As`.
    for fv in &rec_fvars[..num_params] {
        cases_on_params.push(fv.clone());
        rec_args.push(fv.clone());
    }

    // The motives: `n`'s is kept, the others become `fun _ => PUnit`.
    let mut c_ids: Vec<Name> = Vec::new();
    let mut i = num_params;
    let mut c_main_id = Name::anonymous();
    for j in 0..num_motives {
        c_ids.push(fvar_name(&rec_fvars[i]).clone());
        if j < ind_names.len() && &ind_names[j] == n {
            cases_on_params.push(rec_fvars[i].clone());
            rec_args.push(rec_fvars[i].clone());
            c_main_id = fvar_name(&rec_fvars[i]).clone();
        } else {
            let decl = lctx.get_local_decl(fvar_name(&rec_fvars[i]))?;
            let ty = decl.get_type().clone();
            drop(decl);
            rec_args.push(mk_fun_unit(&ty, &unit));
        }
        i += 1;
    }

    // The indices and the major premise.
    for k in 0..num_indices + 1 {
        cases_on_params.push(rec_fvars[num_params + num_motives + num_minors + k].clone());
    }

    // The minor premises.
    let mut process_minor = |minor: &Expr, is_main: bool, lctx: &mut LocalCtx| -> R<()> {
        let mut minor_non_rec_params: Vec<Expr> = Vec::new();
        let mut minor_params: Vec<Expr> = Vec::new();
        let minor_decl = lctx.get_local_decl(fvar_name(minor))?;
        let mut minor_type = minor_decl.get_type().clone();
        while let ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = minor_type.view()
        {
            let curr_type = binder_type.clone();
            let local = lctx.mk_local_decl(&mut ngen, binder_name, &curr_type, binder_info);
            let mut it = curr_type.clone();
            while let ExprView::ForallE { body, .. } = it.view() {
                it = body.clone();
            }
            if is_type_former_arg(&c_ids, &it) {
                if fvar_name(get_app_fn(&it)) == &c_main_id {
                    minor_params.push(local.clone());
                } else {
                    let new_local = lctx.mk_local_decl(
                        &mut ngen,
                        binder_name,
                        &mk_pi_unit(&curr_type, &unit),
                        binder_info,
                    );
                    minor_params.push(new_local);
                }
            } else {
                minor_params.push(local.clone());
                if is_main {
                    minor_non_rec_params.push(local.clone());
                }
            }
            minor_type = instantiate1(body, &local);
            drop(it);
            drop(local);
            drop(curr_type);
        }
        if is_main {
            let new_c_type = lctx.mk_pi(&minor_non_rec_params, &minor_type, false);
            let new_c = lctx.mk_local_decl(
                &mut ngen,
                minor_decl.get_user_name(),
                &new_c_type,
                minor_decl.get_info(),
            );
            drop(new_c_type);
            cases_on_params.push(new_c.clone());
            let new_c_app = mk_app_n(&new_c, &minor_non_rec_params);
            let rec_arg = lctx.mk_lambda(&minor_params, &new_c_app, false);
            rec_args.push(rec_arg);
        } else {
            rec_args.push(lctx.mk_lambda(&minor_params, &star, false));
        }
        Ok(())
    };
    let mut minor_idx = 0;
    for j_name in &ind_names {
        // `J_info` and its `inductive_val` copy live through the constructors' minor premises.
        let j_info = as_lean_has(env, j_name)?;
        let j_val = inductive_val(&j_info)
            .ok_or_else(|| exception("an inductive type of the block"))?
            .clone();
        let num_cnstrs = j_val.ctors().len();
        for _ in 0..num_cnstrs {
            let minor = rec_fvars[num_params + num_motives + minor_idx].clone();
            process_minor(&minor, j_name == n, &mut lctx)?;
            minor_idx += 1;
        }
        drop((j_val, j_info));
    }
    while minor_idx < num_minors {
        let minor = rec_fvars[num_params + num_motives + minor_idx].clone();
        process_minor(&minor, false, &mut lctx)?;
        minor_idx += 1;
    }

    // The indices and the major premise, as arguments of the recursor.
    for k in 0..num_indices + 1 {
        rec_args.push(rec_fvars[num_params + num_motives + num_minors + k].clone());
    }

    let cases_on_type = lctx.mk_pi(&cases_on_params, &rec_type, false);
    let rec_app = mk_app_n(&rec_cnst, &rec_args);
    let cases_on_value = lctx.mk_lambda(&cases_on_params, &rec_app, false);
    drop(rec_app);
    // `reducibility_hints::mk_abbreviation()`: `ReducibilityHints.abbrev`, a scalar.
    let d = mk_definition_inferring_unsafe(
        env,
        &cases_on_name,
        lparams(&rec_info),
        &cases_on_type,
        &cases_on_value,
        ReducibilityHints::abbrev(),
    );
    drop((ind_val, rec_val));
    Ok(d)
}
