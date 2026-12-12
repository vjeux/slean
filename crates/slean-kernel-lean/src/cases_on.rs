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

use crate::declaration::{ConstantInfo, DefinitionSafety, mk_definition_val};
use crate::environment::Environment;
use crate::exception::{R, exception};
use crate::expr::*;
use crate::instantiate::instantiate1;
use crate::level::{lparams_to_levels, mk_level_zero};
use crate::local_ctx::LocalCtx;
use crate::name::{NameGenerator, mk_name, name_eq, name_mk_str, name_to_string};
use crate::obj::{Obj, list_head, list_iter, list_length, list_of};
use slean_leanobj::obj::Expr;
use std::sync::OnceLock;

struct CasesOnGlobals {
    /// `g_constructions_fresh`: the prefix of the constructions' name generator.
    cnstr_fresh: Obj,
    /// `get_punit_name()`, `get_punit_unit_name()`.
    punit: Obj,
    punit_unit: Obj,
}

// SAFETY: persistent objects, never written after initialization.
unsafe impl Send for CasesOnGlobals {}
unsafe impl Sync for CasesOnGlobals {}

static G: OnceLock<CasesOnGlobals> = OnceLock::new();

/// The persistent names `initialize_constructions_util` and `initialize_constants` create.
pub fn initialize_cases_on() {
    G.get_or_init(|| {
        let pn = |parts: &[&str]| {
            let n = mk_name(parts);
            n.mark_persistent();
            n
        };
        CasesOnGlobals {
            cnstr_fresh: pn(&["_cnstr_fresh"]),
            punit: pn(&["PUnit"]),
            punit_unit: pn(&["PUnit", "unit"]),
        }
    });
}

fn g() -> &'static CasesOnGlobals {
    G.get().expect("slean-kernel-lean: initialize() not called")
}

fn is_pi(e: &Obj) -> bool {
    expr_kind(e) == ExprKind::Pi
}

/// `mk_unit(l)`: `PUnit.{l}`.
fn mk_unit(l: &Obj) -> Obj {
    mk_const(&g().punit, &list_of(&[l.clone()]))
}

/// `mk_unit_mk(l)`: `PUnit.unit.{l}`.
fn mk_unit_mk(l: &Obj) -> Obj {
    mk_const(&g().punit_unit, &list_of(&[l.clone()]))
}

/// `mk_pi_unit(C, unit)`: given `C := As -> Type`, `As -> unit` (default binder infos).
fn mk_pi_unit(c: &Obj, unit: &Obj) -> Obj {
    if is_pi(c) {
        let body = mk_pi_unit(binding_body(c), unit);
        mk_pi(
            binding_name(c),
            binding_domain(c),
            &body,
            BinderInfo::Default,
        )
    } else {
        unit.clone()
    }
}

/// `mk_fun_unit(C, unit)`: given `C := As -> Type`, `fun (xs : As) => unit`.
fn mk_fun_unit(c: &Obj, unit: &Obj) -> Obj {
    if is_pi(c) {
        let body = mk_fun_unit(binding_body(c), unit);
        mk_lambda(
            binding_name(c),
            binding_domain(c),
            &body,
            BinderInfo::Default,
        )
    } else {
        unit.clone()
    }
}

/// `is_type_former_arg(C_ids, arg)`: `arg`'s head is one of the motives.
fn is_type_former_arg(c_ids: &[Obj], arg: &Obj) -> bool {
    let f = get_app_fn(arg);
    expr_kind(f) == ExprKind::FVar && c_ids.iter().any(|c| name_eq(c, fvar_name(f)))
}

/// `use_unsafe(env, e)` (`kernel/declaration.cpp`): `e` mentions an unsafe constant.
fn use_unsafe(env: &Environment, e: &Obj) -> bool {
    let mut found = false;
    // SAFETY: `Obj` and `Expr` are both a single `lean_object` pointer.
    let e: &Expr = unsafe { &*(e as *const Obj).cast::<Expr>() };
    // `for_each(e, f)` is `for_each_fn<true>`: partial applications are visited as nodes.
    slean_leanobj::for_each::ForEach::<_, true>::new(|e: &Expr| {
        if found {
            return false;
        }
        // SAFETY: as above.
        let e: &Obj = unsafe { &*(e as *const Expr).cast::<Obj>() };
        if expr_kind(e) == ExprKind::Const
            && let Some(info) = env.find(const_name(e))
            && info.is_unsafe()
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
    env: &Environment,
    n: &Obj,
    params: &Obj,
    t: &Obj,
    v: &Obj,
    hints: &Obj,
) -> Obj {
    let unsafe_ = use_unsafe(env, t) || use_unsafe(env, v);
    let safety = if unsafe_ {
        DefinitionSafety::Unsafe
    } else {
        DefinitionSafety::Safe
    };
    let all = list_of(&[n.clone()]);
    let val = mk_definition_val(n, params, t, v, hints, safety, &all);
    drop(all);
    // `declaration_kind::Definition`.
    Obj::mk_cnstr(1, &[&val])
}

/// `reducibility_hints::mk_abbreviation()`: `ReducibilityHints.abbrev`, the scalar 1.
fn mk_abbreviation() -> Obj {
    Obj::boxed(1)
}

/// `mk_cases_on(env, n)`.
pub fn mk_cases_on(env: &Environment, n: &Obj) -> R<Obj> {
    let ind_info: ConstantInfo = env.get(n)?;
    if !ind_info.is_inductive() {
        return Err(exception(&format!(
            "error in 'casesOn' generation, '{}' is not an inductive datatype",
            name_to_string(n)
        )));
    }
    let cases_on_name = name_mk_str(n, "casesOn");
    let mut lctx = LocalCtx::new();
    // C++ copies the value (`inductive_val ind_val = ...`) and keeps it to the end.
    let ind_val = ind_info.to_inductive_val().obj().clone();
    let mut ngen = NameGenerator::new(&g().cnstr_fresh);
    // `mk_rec_name(n)`: `n + name("rec")`.
    let rec_name = crate::inductive::mk_rec_name(n);
    let rec_info = env.get(&rec_name)?;
    let rec_val = rec_info.to_recursor_val().obj().clone();
    let rv = rec_info.to_recursor_val();
    let num_indices = rv.rec_nindices();
    let num_minors = rv.rec_nminors();
    let num_motives = rv.rec_nmotives();
    let num_params = rv.rec_nparams();
    let ind_names: Vec<Obj> = list_iter(rv.rec_all()).cloned().collect();
    // A free variable for each argument of the recursor: the parameters `As`, the motives
    // `Cs`, the minor premises, the indices and the major premise.
    let mut rec_fvars: Vec<Obj> = Vec::new();
    let mut rec_type = rec_info.get_type().clone();
    while is_pi(&rec_type) {
        let local = lctx.mk_local_decl(
            &mut ngen,
            binding_name(&rec_type),
            binding_domain(&rec_type),
            binding_info(&rec_type),
        );
        rec_type = instantiate1(binding_body(&rec_type), &local);
        rec_fvars.push(local);
    }
    // `casesOn` takes the parameters, the motive of `n`, the minor premises of `n`'s
    // constructors, the indices and the major premise.

    // Universe levels.
    let lvls = lparams_to_levels(rec_info.get_lparams());
    let elim_to_prop = rec_info.get_num_lparams() == ind_info.get_num_lparams();
    let elim_lvl = if elim_to_prop {
        mk_level_zero().clone()
    } else {
        list_head(&lvls).clone()
    };
    let unit = mk_unit(&elim_lvl);
    let star = mk_unit_mk(&elim_lvl);

    let mut cases_on_params: Vec<Obj> = Vec::new();
    let rec_cnst = mk_const(&rec_name, &lvls);
    // The arguments of the recursor in the definition of `casesOn`.
    let mut rec_args: Vec<Obj> = Vec::new();

    // The parameters `As`.
    for fv in &rec_fvars[..num_params] {
        cases_on_params.push(fv.clone());
        rec_args.push(fv.clone());
    }

    // The motives: `n`'s is kept, the others become `fun _ => PUnit`.
    let mut c_ids: Vec<Obj> = Vec::new();
    let mut i = num_params;
    let mut c_main_id = Obj::nil();
    for j in 0..num_motives {
        c_ids.push(fvar_name(&rec_fvars[i]).clone());
        if j < ind_names.len() && name_eq(&ind_names[j], n) {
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
    let mut process_minor = |minor: &Obj, is_main: bool, lctx: &mut LocalCtx| -> R<()> {
        let mut minor_non_rec_params: Vec<Obj> = Vec::new();
        let mut minor_params: Vec<Obj> = Vec::new();
        let minor_decl = lctx.get_local_decl(fvar_name(minor))?;
        let mut minor_type = minor_decl.get_type().clone();
        while is_pi(&minor_type) {
            let curr_type = binding_domain(&minor_type).clone();
            let local = lctx.mk_local_decl(
                &mut ngen,
                binding_name(&minor_type),
                &curr_type,
                binding_info(&minor_type),
            );
            let mut it = curr_type.clone();
            while is_pi(&it) {
                it = binding_body(&it).clone();
            }
            if is_type_former_arg(&c_ids, &it) {
                if name_eq(fvar_name(get_app_fn(&it)), &c_main_id) {
                    minor_params.push(local.clone());
                } else {
                    let new_local = lctx.mk_local_decl(
                        &mut ngen,
                        binding_name(&minor_type),
                        &mk_pi_unit(&curr_type, &unit),
                        binding_info(&minor_type),
                    );
                    minor_params.push(new_local);
                }
            } else {
                minor_params.push(local.clone());
                if is_main {
                    minor_non_rec_params.push(local.clone());
                }
            }
            minor_type = instantiate1(binding_body(&minor_type), &local);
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
        let j_info = env.get(j_name)?;
        let j_val = j_info.to_inductive_val().obj().clone();
        let num_cnstrs = list_length(j_info.to_inductive_val().ind_cnstrs());
        for _ in 0..num_cnstrs {
            let minor = rec_fvars[num_params + num_motives + minor_idx].clone();
            process_minor(&minor, name_eq(j_name, n), &mut lctx)?;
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
    let d = mk_definition_inferring_unsafe(
        env,
        &cases_on_name,
        rec_info.get_lparams(),
        &cases_on_type,
        &cases_on_value,
        &mk_abbreviation(),
    );
    drop((ind_val, rec_val));
    Ok(d)
}
