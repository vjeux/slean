//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.FunInd

#[allow(unused_imports)]
use crate::meta::startup::*;

macro_rules! if_cbv_ver {
    ($($t:tt)*) => {


                $($t)*


    };
}
crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "FunInd"];
    namespace [];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.FunInd.0.initFn._@.Lean.Meta.Tactic.FunInd.922168289._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_fun_ind = 922168289: "Meta.FunInd", false;
}

// ---- Extensions (their descriptors and initial states are global, so built `Shared`) ----

/// `builtin_initialize auxLemmasExt : EnvExtension AuxLemmas ← registerEnvExtension (pure {})
/// (asyncMode := .local)` (Lean.Meta.Tactic.AuxLemma): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.AuxLemma.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.AuxLemma.830486828._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_aux_lemmas_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    register_pure_env_extension(
        empty_phash_map(),
        crate::core::rt::names::name(&["Lean", "Meta", "auxLemmasExt"]),
        AsyncMode::local(),
        false,
    )
}

/// `builtin_initialize extExtension : SimpleScopedEnvExtension ExtTheorem ExtTheorems ←
/// registerSimpleScopedEnvExtension { addEntry := fun { tree, erased } thm => { tree :=
/// tree.insertKeyValue thm.keys thm, erased := erased.erase thm.declName }, initial := {} }`
/// (Lean.Meta.Tactic.Ext): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Ext.0.Lean.Meta.Ext.initFn._@.Lean.Meta.Tactic.Ext.3056382534._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ext_extension() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::lean::meta::tactic::ext::{
        ExtTheorem, ExtTheoremApi as _, ExtTheorems, ExtTheoremsApi as _,
    };
    use slean_rt::containers::PersistentHashSetExt as _;
    let initial = ExtTheorems::mk(
        lean_obj::Value::from_obj(crate::meta::discr_tree::basic::empty().into_obj()),
        lean_obj::Value::from_obj(
            lean_types::lean::data::persistent_hash_set::PersistentHashSet::<
                lean_types::init::prelude::Name,
            >::empty()
            .into_obj(),
        ),
    );
    register_simple_scoped_env_extension(
        crate::core::rt::names::name(&["Lean", "Meta", "Ext", "extExtension"]),
        |s, thm| {
            let s = ExtTheorems::from_obj(s);
            let t = ExtTheorem::cast_ref(&thm).clone();
            let beq = crate::lean_globals::lean::meta::tactic::ext::INST_B_EQ_EXT_THEOREM
                .get()
                .clone();
            let tree = crate::meta::discr_tree::basic::insert_key_value(
                beq.into_obj(),
                lean_obj::Value::from_obj(s.tree().clone().into_obj()),
                t.keys(),
                thm,
            );
            let erased = lean_types::lean::data::persistent_hash_set::PersistentHashSet::<
                lean_types::init::prelude::Name,
            >::from_obj(s.erased().clone().into_obj())
            .erase(t.decl_name());
            ExtTheorems::mk(
                lean_obj::Value::from_obj(tree.into_obj()),
                lean_obj::Value::from_obj(erased.into_obj()),
            )
            .into_obj()
        },
        initial.into_obj(),
        |s| s,
        export_uniform,
    )
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// `builtin_initialize cbvOpaqueExt : CbvOpaqueExtension ← registerSimpleScopedEnvExtension {
/// name := `cbvOpaqueExt, initial := {}, addEntry := fun s n => s.insert n }`
/// (Lean.Meta.Tactic.Cbv.Opaque; a `Std.HashSet Name`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.Opaque.0.Lean.Meta.Tactic.Cbv.initFn._@.Lean.Meta.Tactic.Cbv.Opaque.1973793274._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_cbv_opaque_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    use slean_rt::containers::HashSetExt as _;
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    register_simple_scoped_env_extension(
        crate::core::rt::names::name(&["cbvOpaqueExt"]),
        |s, n| {
            HashSet::<lean_types::init::prelude::Name>::from_obj(s)
                .insert(lean_types::init::prelude::Name::from_obj(n))
                .into_obj()
        },
        HashSet::<lean_types::init::prelude::Name>::empty().into_obj(),
        |s| s,
        export_uniform,
    )
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// `builtin_initialize cbvEvalExt : CbvEvalExtension ← registerSimpleScopedEnvExtension { name :=
/// `cbvEvalExt, initial := {}, addEntry := CbvEvalState.addEntry, exportEntry? := … }`
/// (Lean.Meta.Tactic.Cbv.CbvEvalExt): its `initFn`. An entry exports at every level, a private
/// theorem's privately only, a theorem with no declaration at none.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.CbvEvalExt.0.Lean.Meta.Tactic.Cbv.initFn._@.Lean.Meta.Tactic.Cbv.CbvEvalExt.2896192001._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_cbv_eval_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    use lean_types::lean::meta::tactic::cbv::cbv_eval_ext::{
        CbvEvalEntry, CbvEvalEntryApi as _, CbvEvalState, CbvEvalStateApi as _,
    };
    let initial = CbvEvalState::mk(lean_obj::Obj::boxed(1), lean_obj::Obj::boxed(1));
    register_simple_scoped_env_extension(
        crate::core::rt::names::name(&["cbvEvalExt"]),
        |s, e| {
            crate::tactic_meta::meta::tactic::cbv::cbv_eval_ext::cbv_eval_state_add_entry(
                CbvEvalState::from_obj(s),
                &CbvEvalEntry::from_obj(e),
            )
            .into_obj()
        },
        initial.into_obj(),
        |s| s,
        |_env, e| {
            let entry = CbvEvalEntry::cast_ref(&e).clone();
            let none = lean_types::Option::<lean_obj::Obj>::none().into_obj();
            let some = lean_types::Option::<lean_obj::Obj>::some(e).into_obj();
            match crate::tactic_meta::meta::tactic::cbv::cbv_eval_ext::theorem_decl_name(entry.thm()) {
                None => OLeanEntries::<lean_obj::Obj>::mk(none.clone(), none.clone(), none),
                Some(n) if crate::core::private_name::is_private_name(&n) => {
                    OLeanEntries::<lean_obj::Obj>::mk(none.clone(), none, some)
                }
                Some(_) => OLeanEntries::<lean_obj::Obj>::mk(some.clone(), some.clone(), some),
            }
            .into_obj()
        },
    )
}
}

// ---- Reserved-name actions: they live in a global ref (outside the environment), so they are
// Rust closures, built `Shared`.

/// FunInd's candidate filter for `isFunInductName` (`initFn._lam_0`): `(· matches "induct" |
/// "induct_unfolding" | "mutual_induct" | "mutual_induct_unfolding")`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.initFn._lam_0._@.Lean.Meta.Tactic.FunInd.4281018856._hygCtx._hyg.2",
    boxed
)]
pub fn fun_induct_name_candidate(s: &lean_obj::LString) -> bool {
    crate::meta::startup::is_one_of(
        s,
        &[
            "induct",
            "induct_unfolding",
            "mutual_induct",
            "mutual_induct_unfolding",
        ],
    )
}

/// FunInd's candidate filter for `isFunCasesName` (`initFn._lam_1`): `(· matches "fun_cases" |
/// "fun_cases_unfolding")`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.initFn._lam_1._@.Lean.Meta.Tactic.FunInd.4281018856._hygCtx._hyg.2",
    boxed
)]
pub fn fun_cases_name_candidate(s: &lean_obj::LString) -> bool {
    crate::meta::startup::is_one_of(s, &["fun_cases", "fun_cases_unfolding"])
}

/// FunInd's `builtin_initialize` of `registerReservedNamePredicate (candidate) isFunInductName`,
/// `registerReservedNamePredicate (candidate) isFunCasesName` (both entries) and the action
/// deriving the `induct`/`fun_cases` principles of a safe definition: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.FunInd.0.Lean.Tactic.FunInd.initFn._@.Lean.Meta.Tactic.FunInd.4281018856._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_fun_ind_reserved_names()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_builtin_reserved_name_predicate(fun_induct_candidate_pap(), is_fun_induct_name_pap())?;
    register_builtin_reserved_name_predicate(fun_cases_candidate_pap(), is_fun_cases_name_pap())?;
    register_reserved_name_action(|c, name| {
        use lean_types::init::prelude::NameView;
        let env = crate::core::rt::core_m::CoreOps::env(c);
        let induct = crate::tactic_meta::meta::tactic::fun_ind::is_fun_induct_name(&env, &name);
        let cases =
            !induct && crate::tactic_meta::meta::tactic::fun_ind::is_fun_cases_name(&env, &name);
        if !induct && !cases {
            return Ok(false);
        }
        let NameView::Str { pre: p, str: s } = name.view() else {
            return Ok(false);
        };
        let (p, s) = (p.clone(), s.as_str().to_string());
        if !crate::env::environment::is_safe_definition(env, p.clone()) {
            return Ok(false);
        }
        if induct {
            let unfolding = s.ends_with("_unfolding");
            run_meta(c, |m| {
                crate::tactic_meta::meta::tactic::fun_ind::derive_induction(m, unfolding, &p)
            })?;
        } else {
            let unfolding = s == "fun_cases_unfolding";
            run_meta(c, |m| {
                crate::tactic_meta::meta::tactic::fun_ind::derive_cases(m, unfolding, &p)
            })?;
        }
        Ok(true)
    })
}

lean_obj::import! {
    pap fn is_fun_induct_name_pap() -> lean_obj::closure::Closure = "l_Lean_Tactic_FunInd_isFunInductName___boxed" / 2;
    pap fn is_fun_cases_name_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_FunInd_0__Lean_Tactic_FunInd_isFunCasesName___boxed" / 2;
    pap fn fun_induct_candidate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_FunInd_0__Lean_Tactic_FunInd_initFn___lam__0_00___x40_Lean_Meta_Tactic_FunInd_4281018856____hygCtx___hyg_2____boxed" / 1;
    pap fn fun_cases_candidate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_FunInd_0__Lean_Tactic_FunInd_initFn___lam__1_00___x40_Lean_Meta_Tactic_FunInd_4281018856____hygCtx___hyg_2____boxed" / 1;
}

/// `ext.add b kind` at `CoreM` (`ScopedEnvExtension.add`: the entry at the current namespace).
#[allow(dead_code)]
fn scoped_add_core(
    c: &mut lean_types::monad::CoreM<'_>,
    ext: &lean_obj::Obj,
    b: lean_obj::Obj,
    kind: u8,
) {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let ns = c.ctx().to_cold().curr_namespace().clone();
    let kind = lean_types::lean::attributes::AttributeKind::from_repr(kind);
    let ext = lean_obj::Value::from_obj(ext.clone());
    crate::core::rt::core_m::CoreOps::modify_env(c, |env| {
        crate::env::scoped_env_extension::add_core(env, ext, b, kind, ns)
    });
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.Opaque's `cbv_opaque` attribute's `add` (`_lam_0`): a reducible declaration refused, else
/// `cbvOpaqueExt.add declName kind`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.Opaque.0.Lean.Meta.Tactic.Cbv.initFn._lam_0._@.Lean.Meta.Tactic.Cbv.Opaque.2610012288._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn cbv_opaque_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    decl: lean_obj::Obj,
    _stx: &lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    use lean_types::lean::exception::ExceptionApi as _;
    use crate::core::rt::trace::TraceM as _;
    let name = lean_types::init::prelude::Name::from_obj(decl.clone());
    let env = crate::core::rt::core_m::CoreOps::env(c);
    if matches!(
        crate::env::reducibility_attrs::get_reducibility_status_core(&env, &name),
        lean_types::lean::reducibility_attrs::ReducibilityStatus::Reducible
    ) {
        let msg = crate::m!(
            "`@[cbv_opaque]` cannot be applied to a `@[reducible]` declaration: `",
            crate::data::vocab::message_format::of_const_name_port(name, false),
            "` is reducible, so it is unfolded before `cbv` runs"
        );
        let r = crate::core::rt::core_m::CoreOps::ref_(c);
        let msg = c.add_message_context(msg)?;
        return Err(lean_types::lean::exception::Exception::error(r, msg));
    }
    scoped_add_core(
        c,
        crate::lean_globals::lean::meta::tactic::cbv::opaque::CBV_OPAQUE_EXT.get(),
        decl,
        kind,
    );
    Ok(lean_obj::Obj::boxed(0))
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.Opaque's `cbv_opaque` attribute's `erase` (`_lam_2`; a hoisted constant first): the
/// declaration erased from `cbvOpaqueExt`'s state.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.Opaque.0.Lean.Meta.Tactic.Cbv.initFn._lam_2._@.Lean.Meta.Tactic.Cbv.Opaque.2610012288._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn cbv_opaque_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: &lean_obj::Obj,
    decl: lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    use slean_rt::containers::HashSetExt as _;
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    type S = HashSet<lean_types::init::prelude::Name>;
    let ext = crate::tactic_meta::ext::scoped_ext::<
        lean_types::init::prelude::Name,
        lean_types::init::prelude::Name,
        S,
    >(crate::lean_globals::lean::meta::tactic::cbv::opaque::CBV_OPAQUE_EXT.get());
    let inst = {
        use lean_types::init::prelude::InhabitedApi as _;
        lean_types::init::prelude::Inhabited::mk(S::empty())
    };
    let env = crate::core::rt::core_m::CoreOps::env(c);
    let s = crate::tactic_meta::ext::scoped_get_state(&inst, &ext, env);
    let s = s.erase(&lean_types::init::prelude::Name::from_obj(decl));
    crate::core::rt::core_m::CoreOps::modify_env(c, |env| {
        crate::tactic_meta::ext::scoped_modify_state(&ext, env, vec![s.into_obj()], |caps, _| {
            S::from_obj(caps[0].clone())
        })
    });
    Ok(lean_obj::Obj::boxed(0))
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.Opaque's `builtin_initialize registerBuiltinAttribute { ref := `cbvOpaqueAttr, name :=
/// `cbv_opaque, … }` (after compilation): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.Opaque.0.Lean.Meta.Tactic.Cbv.initFn._@.Lean.Meta.Tactic.Cbv.Opaque.2610012288._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_cbv_opaque_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    register_builtin_attribute(
        crate::core::rt::names::name(&["cbvOpaqueAttr"]),
        crate::core::rt::names::name(&["cbv_opaque"]),
        "Mark declarations that should not be unfolded by the `cbv` tactic",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        cbv_opaque_attr_add_pap(),
        cbv_opaque_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new({
                use slean_rt::containers::HashSetExt as _;
                lean_types::lean_std::data::hash_set::basic::HashSet::<
                    lean_types::init::prelude::Name,
                >::empty()
            })
            .into_inner(),
        )),
    )
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.CbvEvalExt's `cbv_eval` attribute's `add` (`_lam_0`; a hoisted constant first): the
/// theorem's `cbv` rule (`inv` when `stx[1]` is present) built at `MetaM.run`, then
/// `cbvEvalExt.add entry kind`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.CbvEvalExt.0.Lean.Meta.Tactic.Cbv.initFn._lam_0._@.Lean.Meta.Tactic.Cbv.CbvEvalExt.2146700013._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn cbv_eval_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    decl: lean_obj::Obj,
    stx: &lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    let name = lean_types::init::prelude::Name::from_obj(decl);
    let stx = lean_types::init::prelude::Syntax::cast_ref(stx);
    let inv = !crate::tactic::syntax::is_none(&crate::tactic::syntax::arg(stx, 1));
    let entry = run_meta(c, |m| {
        crate::tactic_meta::meta::tactic::cbv::cbv_eval_ext::mk_cbv_theorem_from_const(m, &name, inv)
    })?;
    scoped_add_core(
        c,
        crate::lean_globals::lean::meta::tactic::cbv::cbv_eval_ext::CBV_EVAL_EXT.get(),
        entry.into_obj(),
        kind,
    );
    Ok(lean_obj::Obj::boxed(0))
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.CbvEvalExt's `cbv_eval` attribute's `erase` (`_lam_2`; a hoisted constant first): the
/// declaration's rules erased from `cbvEvalExt`'s state, or a warning when it has none.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.CbvEvalExt.0.Lean.Meta.Tactic.Cbv.initFn._lam_2._@.Lean.Meta.Tactic.Cbv.CbvEvalExt.2146700013._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn cbv_eval_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: &lean_obj::Obj,
    decl: lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    use lean_types::lean::meta::tactic::cbv::cbv_eval_ext::{CbvEvalEntry, CbvEvalState};
    let name = lean_types::init::prelude::Name::from_obj(decl);
    let ext = crate::tactic_meta::ext::scoped_ext::<CbvEvalEntry, CbvEvalEntry, CbvEvalState>(
        crate::lean_globals::lean::meta::tactic::cbv::cbv_eval_ext::CBV_EVAL_EXT.get(),
    );
    let inst =
        crate::lean_globals::lean::meta::tactic::cbv::cbv_eval_ext::INST_INHABITED_CBV_EVAL_STATE
            .get();
    let env = crate::core::rt::core_m::CoreOps::env(c);
    let s = crate::tactic_meta::ext::scoped_get_state(inst, &ext, env);
    match crate::tactic_meta::meta::tactic::cbv::cbv_eval_ext::cbv_eval_state_erase(&s, &name) {
        Some(s2) => {
            crate::core::rt::core_m::CoreOps::modify_env(c, |env| {
                crate::tactic_meta::ext::scoped_modify_state(&ext, env, vec![s2.into_obj()], |caps, _| {
                    CbvEvalState::from_obj(caps[0].clone())
                })
            });
        }
        None => crate::core::rt::log::log_warning(
            c,
            crate::m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(name, false),
                "` does not have the `[cbv_eval]` attribute"
            ),
        )?,
    }
    Ok(lean_obj::Obj::boxed(0))
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.CbvEvalExt's `builtin_initialize registerBuiltinAttribute { ref := `cbvEvalAttr, name :=
/// `cbv_eval, … }` (after compilation): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.CbvEvalExt.0.Lean.Meta.Tactic.Cbv.initFn._@.Lean.Meta.Tactic.Cbv.CbvEvalExt.2146700013._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_cbv_eval_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_builtin_attribute(
        crate::core::rt::names::name(&["cbvEvalAttr"]),
        crate::core::rt::names::name(&["cbv_eval"]),
        "Register a theorem as a rewrite rule for `cbv` evaluation of a given definition.",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        cbv_eval_attr_add_pap(lean_obj::Obj::boxed(1)),
        cbv_eval_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new({
                use lean_types::lean::meta::tactic::cbv::cbv_eval_ext::{
                    CbvEvalState, CbvEvalStateApi as _,
                };
                CbvEvalState::mk(lean_obj::Obj::boxed(1), lean_obj::Obj::boxed(1))
            })
            .into_inner(),
        )),
    )
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
lean_obj::import! {
    pap fn cbv_opaque_attr_add_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Cbv_Opaque_0__Lean_Meta_Tactic_Cbv_initFn___lam__0_00___x40_Lean_Meta_Tactic_Cbv_Opaque_2610012288____hygCtx___hyg_2____boxed" / 6;
    pap fn cbv_opaque_attr_erase_pap(x0: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Cbv_Opaque_0__Lean_Meta_Tactic_Cbv_initFn___lam__2_00___x40_Lean_Meta_Tactic_Cbv_Opaque_2610012288____hygCtx___hyg_2____boxed" / 5;
    pap fn cbv_eval_attr_add_pap(x0: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Cbv_CbvEvalExt_0__Lean_Meta_Tactic_Cbv_initFn___lam__0_00___x40_Lean_Meta_Tactic_Cbv_CbvEvalExt_2146700013____hygCtx___hyg_2____boxed" / 7;
    pap fn cbv_eval_attr_erase_pap(x0: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Cbv_CbvEvalExt_0__Lean_Meta_Tactic_Cbv_initFn___lam__2_00___x40_Lean_Meta_Tactic_Cbv_CbvEvalExt_2146700013____hygCtx___hyg_2____boxed" / 5;
}
}

// ---- Cbv.CbvSimproc (its refs and extensions are global: built `Shared`, Rust closures) ----

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.CbvSimproc's `builtin_initialize builtinCbvSimprocDeclsRef : IO.Ref BuiltinCbvSimprocs ←
/// IO.mkRef {}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.CbvSimproc.0.Lean.Meta.Tactic.Cbv.initFn._@.Lean.Meta.Tactic.Cbv.CbvSimproc.404265556._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_cbv_simproc_decls_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use slean_rt::containers::HashMapExt as _;
    use lean_types::lean::meta::tactic::cbv::cbv_simproc::{
        BuiltinCbvSimprocs, BuiltinCbvSimprocsApi as _,
    };
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    let v = BuiltinCbvSimprocs::mk(HashMap::empty(), HashMap::empty());
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Value::into_obj(
            lean_obj::Shared::new(v).into_inner(),
        ))
        .as_obj()
        .clone(),
    )
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.CbvSimproc's `builtin_initialize builtinCbvSimprocsRef : IO.Ref CbvSimprocs ← IO.mkRef {}`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.CbvSimproc.0.Lean.Meta.Tactic.Cbv.initFn._@.Lean.Meta.Tactic.Cbv.CbvSimproc.1269018163._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_cbv_simprocs_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Value::into_obj(
            lean_obj::Shared::new(empty_cbv_simprocs()).into_inner(),
        ))
        .as_obj()
        .clone(),
    )
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// `{}` of `CbvSimprocs`: three empty discrimination trees and two empty name sets.
fn empty_cbv_simprocs() -> lean_types::lean::meta::tactic::cbv::cbv_simproc::CbvSimprocs {
    use slean_rt::containers::PersistentHashSetExt as _;
    use lean_types::lean::meta::tactic::cbv::cbv_simproc::{CbvSimprocs, CbvSimprocsApi as _};
    let tree = || {
        lean_obj::Value::from_obj(lean_obj::Value::into_obj(
            crate::meta::discr_tree::basic::empty(),
        ))
    };
    let set = || {
        lean_obj::Value::into_obj(
            lean_types::lean::data::persistent_hash_set::PersistentHashSet::<
                lean_types::init::prelude::Name,
            >::empty(),
        )
    };
    CbvSimprocs::mk(tree(), tree(), tree(), set(), set())
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// `{ builtin := (← builtinCbvSimprocDeclsRef.get).keys }` (`newEntries := {}`).
fn cbv_simproc_decl_ext_initial() -> lean_obj::Obj {
    use lean_types::lean::meta::tactic::cbv::cbv_simproc::{
        BuiltinCbvSimprocs, BuiltinCbvSimprocsApi as _, CbvSimprocDeclExtState,
        CbvSimprocDeclExtStateApi as _,
    };
    let r = lean_obj::monad::LeanRef::<BuiltinCbvSimprocs>::new(
        crate::lean_globals::lean::meta::tactic::cbv::cbv_simproc::BUILTIN_CBV_SIMPROC_DECLS_REF
            .get()
            .clone(),
    )
    .expect("an IO.Ref");
    lean_obj::Value::into_obj(CbvSimprocDeclExtState::mk(
        r.get().keys().clone(),
        empty_phash_map(),
    ))
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.CbvSimproc's `builtin_initialize cbvSimprocDeclExt : PersistentEnvExtension CbvSimprocDecl
/// CbvSimprocDecl CbvSimprocDeclExtState ← registerPersistentEnvExtension { mkInitial,
/// addImportedFn, addEntryFn, exportEntriesFn }`: its `initFn`. The initial and imported states
/// take the builtin keys from `builtinCbvSimprocDeclsRef`; a module exports its new entries sorted
/// by `CbvSimprocDecl.lt` (`Name.quickLt`), the same at every level.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.CbvSimproc.0.Lean.Meta.Tactic.Cbv.initFn._@.Lean.Meta.Tactic.Cbv.CbvSimproc.2237200659._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_cbv_simproc_decl_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use slean_rt::containers::PersistentHashMapExt as _;
    use lean_obj::closure::{Closure, est_out};
    use lean_obj::{LArray, Value as _};
    use lean_types::init::prelude::InhabitedApi as _;
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, OLeanEntries, OLeanEntriesApi as _,
        PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi as _,
        PersistentEnvExtensionDescrCoreApi as _,
    };
    use lean_types::lean::meta::discr_tree::types::Key;
    use lean_types::lean::meta::tactic::cbv::cbv_simproc::{
        CbvSimprocDecl, CbvSimprocDeclApi as _, CbvSimprocDeclExtState,
        CbvSimprocDeclExtStateApi as _,
    };
    type Entries = PersistentHashMap<lean_types::init::prelude::Name, LArray<Key>>;
    // `exportEntriesFn`: `s.newEntries.foldl (init := #[]) (·.push { declName, keys })`, then
    // `qsort CbvSimprocDecl.lt` (the names are distinct, so any sort gives the same array).
    fn export_entries(s: &lean_obj::Obj) -> LArray<lean_obj::Obj> {
        let s = CbvSimprocDeclExtState::cast_ref(s);
        let entries = Entries::from_obj(s.new_entries().clone());
        let mut decls: Vec<CbvSimprocDecl> = entries.foldl(Vec::new(), |mut v, n, keys| {
            v.push(CbvSimprocDecl::mk(n.clone(), keys.clone()));
            v
        });
        decls.sort_by(|a, b| slean_rt::containers::name::quick_cmp(a.decl_name(), b.decl_name()));
        LArray::from_vec(decls.into_iter().map(|d| d.into_obj()).collect())
    }
    let mk_initial = Closure::from_fn(1, |_| est_out(Ok(cbv_simproc_decl_ext_initial())));
    let add_imported = Closure::from_fn(3, |_| est_out(Ok(cbv_simproc_decl_ext_initial())));
    let add_entry = Closure::from_fn(2, |mut args| {
        let d = args.pop().expect("two arguments");
        let s = CbvSimprocDeclExtState::from_obj(args.pop().expect("two arguments"));
        let d = CbvSimprocDecl::cast_ref(&d);
        let entries = Entries::from_obj(s.new_entries().clone())
            .insert(d.decl_name().clone(), d.keys().clone());
        s.with_new_entries(entries.into_obj()).into_obj()
    });
    let export_ex = Closure::from_fn(2, |mut args| {
        let s = args.pop().expect("two arguments");
        let es = export_entries(&s);
        OLeanEntries::<LArray<lean_obj::Obj>>::mk(es.clone(), es.clone(), es).into_obj()
    });
    let stats = Closure::from_fn(1, |_| {
        use lean_types::init::data::format::basic::{Format, FormatApi as _};
        Format::nil().into_obj()
    });
    let core = lean_types::compat::persistent_env_ext_descr_core_mk::<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_obj::Obj,
    >(
        crate::core::rt::names::name(&["Lean", "Meta", "Tactic", "Cbv", "cbvSimprocDeclExt"]),
        mk_initial.into_obj(),
        add_imported.into_obj(),
        add_entry.into_obj(),
        export_ex.into_obj(),
        stats.into_obj(),
        AsyncMode::main_only(),
        <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::none(),
        false,
        false,
    );
    let export = Closure::from_fn(1, |mut args| {
        export_entries(&args.pop().expect("one argument")).into_obj()
    });
    let descr = PersistentEnvExtensionDescr::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::mk(
        core,
        export.into_obj(),
    );
    let default = {
        use slean_rt::containers::HashMapExt as _;
        CbvSimprocDeclExtState::mk(
            lean_types::lean_std::data::hash_map::basic::HashMap::empty(),
            empty_phash_map(),
        )
        .into_obj()
    };
    crate::env::environment::register_persistent_env_extension_unsafe(
        &lean_types::init::prelude::Inhabited::mk(lean_obj::Shared::new(default).into_inner()),
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.CbvSimproc's `builtin_initialize cbvSimprocExtension : CbvSimprocExtension ←
/// registerScopedEnvExtension { name := `cbvSimprocExt, mkInitial := builtinCbvSimprocsRef.get,
/// ofOLeanEntry := fun _ => toCbvSimprocEntry, toOLeanEntry := (·.toCbvSimprocOLeanEntry),
/// addEntry := fun s e => s.addCore e.keys e.declName e.phase e.proc }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.CbvSimproc.0.Lean.Meta.Tactic.Cbv.initFn._@.Lean.Meta.Tactic.Cbv.CbvSimproc.1354732816._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_cbv_simproc_extension()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_obj::closure::{Closure, est_out};
    use lean_types::lean::meta::tactic::cbv::cbv_simproc::{
        CbvSimprocEntry, CbvSimprocEntryApi as _, CbvSimprocOLeanEntry,
        CbvSimprocOLeanEntryApi as _, CbvSimprocs,
    };

    let mk_initial = Closure::from_fn(1, |_| {
        let r = lean_obj::monad::LeanRef::<lean_obj::Obj>::new(
            crate::lean_globals::lean::meta::tactic::cbv::cbv_simproc::BUILTIN_CBV_SIMPROCS_REF
                .get()
                .clone(),
        )
        .expect("an IO.Ref");
        est_out(Ok(r.get()))
    });
    // `ofOLeanEntry := fun _ => toCbvSimprocEntry` (`ImportM`: the state, the entry, the
    // context, the world).
    let of_olean = Closure::from_fn(4, |args| {
        let mut it = args.into_iter();
        let _s = it.next();
        let e = CbvSimprocOLeanEntry::from_obj(it.next().expect("the entry"));
        let ctx = lean_types::lean::environment::Context::from_obj(it.next().expect("the context"));
        est_out(
            crate::tactic_meta::meta::tactic::cbv::cbv_simproc::exports::to_cbv_simproc_entry(e, &ctx)
                .map(lean_obj::Value::into_obj)
                .map_err(lean_obj::Value::into_obj),
        )
    });
    let to_olean = Closure::from_fn(1, |mut args| {
        CbvSimprocEntry::from_obj(args.pop().expect("one argument"))
            .to_cbv_simproc_o_lean_entry()
            .clone()
            .into_obj()
    });
    let add_entry = Closure::from_fn(2, |mut args| {
        let e = CbvSimprocEntry::from_obj(args.pop().expect("two arguments"));
        let s = CbvSimprocs::from_obj(args.pop().expect("two arguments"));
        let o = e.to_cbv_simproc_o_lean_entry();
        crate::tactic_meta::meta::tactic::cbv::cbv_simproc::cbv_simprocs_add_core(
            s,
            o.keys().clone(),
            o.decl_name().clone(),
            o.phase(),
            e.proc().clone(),
        )
        .into_obj()
    });
    let finalize = Closure::from_fn(1, |mut args| args.pop().expect("one argument"));
    let export = Closure::from_fn(2, |mut args| {
        let a = args.pop().expect("two arguments");
        export_uniform(lean_obj::Obj::boxed(0), a)
    });
    let descr =
        lean_types::compat::scoped_env_ext_descr_mk::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>(
            crate::core::rt::names::name(&["cbvSimprocExt"]),
            mk_initial.into_obj(),
            of_olean.into_obj(),
            to_olean.into_obj(),
            add_entry.into_obj(),
            finalize.into_obj(),
            export.into_obj(),
            false,
            false,
            <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::none(),
        );
    crate::env::scoped_env_extension::register_scoped_env_extension_unsafe(lean_obj::retype(
        lean_obj::Shared::new(descr).into_inner(),
    ))
    .map(lean_obj::Value::into_obj)
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.CbvSimproc's `builtin_initialize registerBuiltinAttribute { name := `cbvSimprocAttr, add :=
/// addCbvSimprocAttr, erase := eraseCbvSimprocAttr, … }` (after compilation): its `initFn`. Both
/// closures are the ported functions' symbols (the lambdas eta-reduce).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.CbvSimproc.0.Lean.Meta.Tactic.Cbv.initFn._@.Lean.Meta.Tactic.Cbv.CbvSimproc.735115364._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_cbv_simproc_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "Cbv", "CbvSimproc"],
        &["Lean", "Meta", "Tactic", "Cbv", "initFn"],
        735115364,
        2,
    );
    register_builtin_attribute(
        r,
        crate::core::rt::names::name(&["cbvSimprocAttr"]),
        "Cbv simplification procedure",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        add_cbv_simproc_attr_pap(),
        erase_cbv_simproc_attr_pap(),
    )
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.CbvSimproc's `addBuiltinCbvSimproc declName stx` (`go.run' {}`): an initializer
/// `declName ++ declare` (fresh) declared as a builtin running `addCbvSimprocBuiltinAttr declName
/// phase declName`, the phase from `stx[1]`.
fn add_builtin_cbv_simproc(
    c: &mut lean_types::monad::CoreM<'_>,
    decl: lean_types::init::prelude::Name,
    stx: &lean_types::init::prelude::Syntax,
) -> CoreR<()> {
    use lean_types::init::prelude::{Name, NameApi as _};
    use crate::core::rt::views::*;
    let phase = crate::tactic_meta::meta::tactic::cbv::cbv_simproc::parse_cbv_simproc_phase(
        &crate::tactic::syntax::arg(stx, 1),
    );
    let f = lean_types::lean::expr::Expr::r#const(
        crate::core::rt::names::name(&["Lean", "Meta", "Tactic", "Cbv", "addCbvSimprocBuiltinAttr"]),
        lean_types::List::nil(),
    );
    let val = [
        crate::data::vocab::to_expr::name_to_expr_aux(decl.clone()),
        crate::tactic_meta::meta::tactic::cbv::cbv_simproc::cbv_simproc_phase_to_expr(phase),
        lean_types::lean::expr::Expr::r#const(decl.clone(), lean_types::List::nil()),
    ]
    .into_iter()
    .fold(f, lean_types::lean::expr::Expr::app);
    run_meta(c, |m| {
        let init_decl_name = crate::env::core_m_ops::mk_fresh_user_name(
            m.inner_mut(),
            Name::str(decl.clone(), lean_obj::LString::new("declare")),
        )?;
        crate::compiler_ir::compiler::init_attr::declare_builtin(m.inner_mut(), init_decl_name, val)
            .map(|_| ())
    })
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.CbvSimproc's `cbvSimprocBuiltinAttr`'s `add` (`_lam_0`): `addBuiltinCbvSimproc declName
/// stx`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.CbvSimproc.0.Lean.Meta.Tactic.Cbv.initFn._lam_0._@.Lean.Meta.Tactic.Cbv.CbvSimproc.3124561870._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn cbv_simproc_builtin_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    decl: lean_obj::Obj,
    stx: &lean_obj::Obj,
    _kind: u8,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    add_builtin_cbv_simproc(
        c,
        lean_types::init::prelude::Name::from_obj(decl),
        lean_types::init::prelude::Syntax::cast_ref(stx),
    )?;
    Ok(lean_obj::Obj::boxed(0))
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.CbvSimproc's `cbvSimprocBuiltinAttr`'s `erase` (`_lam_1`): `throwError "Not implemented
/// yet, [-builtin_cbv_simproc]"`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.CbvSimproc.0.Lean.Meta.Tactic.Cbv.initFn._lam_1._@.Lean.Meta.Tactic.Cbv.CbvSimproc.3124561870._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn cbv_simproc_builtin_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    use lean_types::lean::exception::ExceptionApi as _;
    use crate::core::rt::trace::TraceM as _;
    let r = crate::core::rt::core_m::CoreOps::ref_(c);
    let msg = c.add_message_context(crate::m!(
        "Not implemented yet, [-builtin_cbv_simproc]"
    ))?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// Cbv.CbvSimproc's `builtin_initialize registerBuiltinAttribute { name :=
/// `cbvSimprocBuiltinAttr, … }` (after compilation): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.CbvSimproc.0.Lean.Meta.Tactic.Cbv.initFn._@.Lean.Meta.Tactic.Cbv.CbvSimproc.3124561870._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_cbv_simproc_builtin_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "Cbv", "CbvSimproc"],
        &["Lean", "Meta", "Tactic", "Cbv", "initFn"],
        3124561870,
        2,
    );
    register_builtin_attribute(
        r,
        crate::core::rt::names::name(&["cbvSimprocBuiltinAttr"]),
        "Builtin cbv simplification procedure",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        cbv_simproc_builtin_attr_add_pap(),
        cbv_simproc_builtin_attr_erase_pap(),
    )
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
lean_obj::import! {
    pap fn add_cbv_simproc_attr_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_Cbv_addCbvSimprocAttr___boxed" / 6;
    pap fn erase_cbv_simproc_attr_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_Cbv_eraseCbvSimprocAttr___boxed" / 4;
    pap fn cbv_simproc_builtin_attr_add_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Cbv_CbvSimproc_0__Lean_Meta_Tactic_Cbv_initFn___lam__0_00___x40_Lean_Meta_Tactic_Cbv_CbvSimproc_3124561870____hygCtx___hyg_2____boxed" / 6;
    pap fn cbv_simproc_builtin_attr_erase_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Cbv_CbvSimproc_0__Lean_Meta_Tactic_Cbv_initFn___lam__1_00___x40_Lean_Meta_Tactic_Cbv_CbvSimproc_3124561870____hygCtx___hyg_2____boxed" / 4;
}
}

// spec 036 FR4: Cbv is held on <= v4.34 and >= v4.37 (ports-compat.txt).
if_cbv_ver! {
/// `addBuiltinCbvSimproc declName stx` (Cbv.CbvSimproc's private function) as an entry.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.CbvSimproc.0.Lean.Meta.Tactic.Cbv.addBuiltinCbvSimproc",
    boxed,
    types(ret = "()")
)]
pub fn add_builtin_cbv_simproc_entry(
    c: &mut lean_types::monad::CoreM<'_>,
    decl: lean_types::init::prelude::Name,
    stx: &lean_types::init::prelude::Syntax,
) -> CoreR<lean_obj::Obj> {
    add_builtin_cbv_simproc(c, decl, stx)?;
    Ok(lean_obj::Obj::boxed(0))
}
}
