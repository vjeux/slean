//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.FunInd

#[allow(unused_imports)]
use slean_meta::startup::*;
slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "FunInd"];
    namespace [];
    init_fn_meta_fun_ind = 922168289: "Meta.FunInd", false;
}

// ---- Extensions (their descriptors and initial states are global, so built `Shared`) ----

/// `builtin_initialize auxLemmasExt : EnvExtension AuxLemmas ← registerEnvExtension (pure {})
/// (asyncMode := .local)` (Lean.Meta.Tactic.AuxLemma): its `initFn`.
pub fn init_fn_aux_lemmas_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    register_pure_env_extension(
        empty_phash_map(),
        slean_core::rt::names::name(&["Lean", "Meta", "auxLemmasExt"]),
        AsyncMode::local(),
        false,
    )
}

/// `builtin_initialize cbvTheoremsLookup : EnvExtension CbvTheoremsLookupState ←
/// registerEnvExtension (pure {}) (asyncMode := .local)` (Lean.Meta.Tactic.Cbv.TheoremsLookup, a
/// private declaration): its `initFn`.
pub fn init_fn_cbv_theorems_lookup()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    use lean_types::lean::meta::tactic::cbv::theorems_lookup::{
        CbvTheoremsLookupState, CbvTheoremsLookupStateApi as _,
    };
    let initial =
        CbvTheoremsLookupState::mk(empty_phash_map(), empty_phash_map(), empty_phash_map());
    register_pure_env_extension(
        lean_obj::Value::into_obj(initial),
        private_name(
            &["Lean", "Meta", "Tactic", "Cbv", "TheoremsLookup"],
            &["Lean", "Meta", "Tactic", "Cbv", "cbvTheoremsLookup"],
        ),
        AsyncMode::local(),
        false,
    )
}

/// `builtin_initialize extExtension : SimpleScopedEnvExtension ExtTheorem ExtTheorems ←
/// registerSimpleScopedEnvExtension { addEntry := fun { tree, erased } thm => { tree :=
/// tree.insertKeyValue thm.keys thm, erased := erased.erase thm.declName }, initial := {} }`
/// (Lean.Meta.Tactic.Ext): its `initFn`.
pub fn init_fn_ext_extension() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_containers::PersistentHashSetExt as _;
    use lean_obj::Value as _;
    use lean_types::lean::meta::tactic::ext::{
        ExtTheorem, ExtTheoremApi as _, ExtTheorems, ExtTheoremsApi as _,
    };
    let initial = ExtTheorems::mk(
        lean_obj::Value::from_obj(slean_meta::discr_tree::basic::empty().into_obj()),
        lean_obj::Value::from_obj(
            lean_types::lean::data::persistent_hash_set::PersistentHashSet::<
                lean_types::init::prelude::Name,
            >::empty()
            .into_obj(),
        ),
    );
    register_simple_scoped_env_extension(
        slean_core::rt::names::name(&["Lean", "Meta", "Ext", "extExtension"]),
        |s, thm| {
            let s = ExtTheorems::from_obj(s);
            let t = ExtTheorem::cast_ref(&thm).clone();
            let beq = lean_calls::lean::meta::tactic::ext::INST_B_EQ_EXT_THEOREM
                .get()
                .clone();
            let tree = slean_meta::discr_tree::basic::insert_key_value(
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

/// `builtin_initialize cbvOpaqueExt : CbvOpaqueExtension ← registerSimpleScopedEnvExtension {
/// name := `cbvOpaqueExt, initial := {}, addEntry := fun s n => s.insert n }`
/// (Lean.Meta.Tactic.Cbv.Opaque; a `Std.HashSet Name`): its `initFn`.
pub fn init_fn_cbv_opaque_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    use lean_containers::HashSetExt as _;
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    register_simple_scoped_env_extension(
        slean_core::rt::names::name(&["cbvOpaqueExt"]),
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

/// `builtin_initialize cbvEvalExt : CbvEvalExtension ← registerSimpleScopedEnvExtension { name :=
/// `cbvEvalExt, initial := {}, addEntry := CbvEvalState.addEntry, exportEntry? := … }`
/// (Lean.Meta.Tactic.Cbv.CbvEvalExt): its `initFn`. An entry exports at every level, a private
/// theorem's privately only, a theorem with no declaration at none.
pub fn init_fn_cbv_eval_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    use lean_types::lean::meta::tactic::cbv::cbv_eval_ext::{
        CbvEvalEntry, CbvEvalEntryApi as _, CbvEvalState, CbvEvalStateApi as _,
    };
    let initial = CbvEvalState::mk(lean_obj::Obj::boxed(1), lean_obj::Obj::boxed(1));
    register_simple_scoped_env_extension(
        slean_core::rt::names::name(&["cbvEvalExt"]),
        |s, e| {
            crate::meta::tactic::cbv::cbv_eval_ext::cbv_eval_state_add_entry(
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
            match crate::meta::tactic::cbv::cbv_eval_ext::theorem_decl_name(entry.thm()) {
                None => OLeanEntries::<lean_obj::Obj>::mk(none.clone(), none.clone(), none),
                Some(n) if lean_calls::lean::private_name::is_private_name(&n) => {
                    OLeanEntries::<lean_obj::Obj>::mk(none.clone(), none, some)
                }
                Some(_) => OLeanEntries::<lean_obj::Obj>::mk(some.clone(), some.clone(), some),
            }
            .into_obj()
        },
    )
}

// ---- Reserved-name actions: they live in a global ref (outside the environment), so they are
// Rust closures, built `Shared`.

/// FunInd's `builtin_initialize` of `registerReservedNamePredicate isFunInductName`,
/// `registerReservedNamePredicate isFunCasesName` (both entries) and the action deriving the
/// `induct`/`fun_cases` principles of a safe definition: its `initFn`.
pub fn init_fn_fun_ind_reserved_names()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_predicate(is_fun_induct_name_pap())?;
    register_reserved_name_predicate(is_fun_cases_name_pap())?;
    register_reserved_name_action(|c, name| {
        use lean_types::init::prelude::NameView;
        let env = slean_core::rt::core_m::CoreOps::env(c);
        let induct = crate::meta::tactic::fun_ind::is_fun_induct_name(&env, &name);
        let cases = !induct && crate::meta::tactic::fun_ind::is_fun_cases_name(&env, &name);
        if !induct && !cases {
            return Ok(false);
        }
        let NameView::Str { pre: p, str: s } = name.view() else {
            return Ok(false);
        };
        let (p, s) = (p.clone(), s.as_str().to_string());
        if !lean_calls::lean::environment::is_safe_definition(env, p.clone()) {
            return Ok(false);
        }
        if induct {
            let unfolding = s.ends_with("_unfolding");
            run_meta(c, |m| {
                crate::meta::tactic::fun_ind::derive_induction(m, unfolding, &p)
            })?;
        } else {
            let unfolding = s == "fun_cases_unfolding";
            run_meta(c, |m| {
                crate::meta::tactic::fun_ind::derive_cases(m, unfolding, &p)
            })?;
        }
        Ok(true)
    })
}

lean_obj::import! {
    pap fn is_fun_induct_name_pap() -> lean_obj::closure::Closure = "l_Lean_Tactic_FunInd_isFunInductName___boxed" / 2;
    pap fn is_fun_cases_name_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_FunInd_0__Lean_Tactic_FunInd_isFunCasesName___boxed" / 2;
}

/// `ext.add b kind` at `CoreM` (`ScopedEnvExtension.add`: the entry at the current namespace).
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
    slean_core::rt::core_m::CoreOps::modify_env(c, |env| {
        slean_env::scoped_env_extension::add_core(env, ext, b, kind, ns)
    });
}

/// Cbv.Opaque's `cbv_opaque` attribute's `add` (`_lam_0`): a reducible declaration refused, else
/// `cbvOpaqueExt.add declName kind`.
pub fn cbv_opaque_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    decl: lean_obj::Obj,
    _stx: &lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    use lean_types::lean::exception::ExceptionApi as _;
    use slean_core::rt::trace::TraceM as _;
    let name = lean_types::init::prelude::Name::from_obj(decl.clone());
    let env = slean_core::rt::core_m::CoreOps::env(c);
    if matches!(
        slean_env::reducibility_attrs::get_reducibility_status_core(&env, &name),
        lean_types::lean::reducibility_attrs::ReducibilityStatus::Reducible
    ) {
        let msg = slean_core::m!(
            "`@[cbv_opaque]` cannot be applied to a `@[reducible]` declaration: `",
            lean_calls::lean::message::of_const_name(name, false),
            "` is reducible, so it is unfolded before `cbv` runs"
        );
        let r = slean_core::rt::core_m::CoreOps::ref_(c);
        let msg = c.add_message_context(msg)?;
        return Err(lean_types::lean::exception::Exception::error(r, msg));
    }
    scoped_add_core(
        c,
        lean_calls::lean::meta::tactic::cbv::opaque::CBV_OPAQUE_EXT.get(),
        decl,
        kind,
    );
    Ok(lean_obj::Obj::boxed(0))
}

/// Cbv.Opaque's `cbv_opaque` attribute's `erase` (`_lam_2`; a hoisted constant first): the
/// declaration erased from `cbvOpaqueExt`'s state.
pub fn cbv_opaque_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: &lean_obj::Obj,
    decl: lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    use lean_containers::HashSetExt as _;
    use lean_types::lean_std::data::hash_set::basic::HashSet;
    type S = HashSet<lean_types::init::prelude::Name>;
    let ext = crate::ext::scoped_ext::<
        lean_types::init::prelude::Name,
        lean_types::init::prelude::Name,
        S,
    >(lean_calls::lean::meta::tactic::cbv::opaque::CBV_OPAQUE_EXT.get());
    let inst = {
        use lean_types::init::prelude::InhabitedApi as _;
        lean_types::init::prelude::Inhabited::mk(S::empty())
    };
    let env = slean_core::rt::core_m::CoreOps::env(c);
    let s = crate::ext::scoped_get_state(&inst, &ext, env);
    let s = s.erase(&lean_types::init::prelude::Name::from_obj(decl));
    slean_core::rt::core_m::CoreOps::modify_env(c, |env| {
        crate::ext::scoped_modify_state(&ext, env, vec![s.into_obj()], |caps, _| {
            S::from_obj(caps[0].clone())
        })
    });
    Ok(lean_obj::Obj::boxed(0))
}

/// Cbv.Opaque's `builtin_initialize registerBuiltinAttribute { ref := `cbvOpaqueAttr, name :=
/// `cbv_opaque, … }` (after compilation): its `initFn`.
pub fn init_fn_cbv_opaque_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    register_builtin_attribute(
        slean_core::rt::names::name(&["cbvOpaqueAttr"]),
        slean_core::rt::names::name(&["cbv_opaque"]),
        "Mark declarations that should not be unfolded by the `cbv` tactic",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        cbv_opaque_attr_add_pap(),
        cbv_opaque_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new({
                use lean_containers::HashSetExt as _;
                lean_types::lean_std::data::hash_set::basic::HashSet::<
                    lean_types::init::prelude::Name,
                >::empty()
            })
            .into_inner(),
        )),
    )
}

/// Cbv.CbvEvalExt's `cbv_eval` attribute's `add` (`_lam_0`; a hoisted constant first): the
/// theorem's `cbv` rule (`inv` when `stx[1]` is present) built at `MetaM.run`, then
/// `cbvEvalExt.add entry kind`.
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
    let inv = !slean_tactic::syntax::is_none(&slean_tactic::syntax::arg(stx, 1));
    let entry = run_meta(c, |m| {
        crate::meta::tactic::cbv::cbv_eval_ext::mk_cbv_theorem_from_const(m, &name, inv)
    })?;
    scoped_add_core(
        c,
        lean_calls::lean::meta::tactic::cbv::cbv_eval_ext::CBV_EVAL_EXT.get(),
        entry.into_obj(),
        kind,
    );
    Ok(lean_obj::Obj::boxed(0))
}

/// Cbv.CbvEvalExt's `cbv_eval` attribute's `erase` (`_lam_2`; a hoisted constant first): the
/// declaration's rules erased from `cbvEvalExt`'s state, or a warning when it has none.
pub fn cbv_eval_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: &lean_obj::Obj,
    decl: lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    use lean_types::lean::meta::tactic::cbv::cbv_eval_ext::{CbvEvalEntry, CbvEvalState};
    let name = lean_types::init::prelude::Name::from_obj(decl);
    let ext = crate::ext::scoped_ext::<CbvEvalEntry, CbvEvalEntry, CbvEvalState>(
        lean_calls::lean::meta::tactic::cbv::cbv_eval_ext::CBV_EVAL_EXT.get(),
    );
    let inst =
        lean_calls::lean::meta::tactic::cbv::cbv_eval_ext::INST_INHABITED_CBV_EVAL_STATE.get();
    let env = slean_core::rt::core_m::CoreOps::env(c);
    let s = crate::ext::scoped_get_state(inst, &ext, env);
    match crate::meta::tactic::cbv::cbv_eval_ext::cbv_eval_state_erase(&s, &name) {
        Some(s2) => {
            slean_core::rt::core_m::CoreOps::modify_env(c, |env| {
                crate::ext::scoped_modify_state(&ext, env, vec![s2.into_obj()], |caps, _| {
                    CbvEvalState::from_obj(caps[0].clone())
                })
            });
        }
        None => slean_core::rt::log::log_warning(
            c,
            slean_core::m!(
                "`",
                lean_calls::lean::message::of_const_name(name, false),
                "` does not have the `[cbv_eval]` attribute"
            ),
        )?,
    }
    Ok(lean_obj::Obj::boxed(0))
}

/// Cbv.CbvEvalExt's `builtin_initialize registerBuiltinAttribute { ref := `cbvEvalAttr, name :=
/// `cbv_eval, … }` (after compilation): its `initFn`.
pub fn init_fn_cbv_eval_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_builtin_attribute(
        slean_core::rt::names::name(&["cbvEvalAttr"]),
        slean_core::rt::names::name(&["cbv_eval"]),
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

lean_obj::import! {
    pap fn cbv_opaque_attr_add_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Cbv_Opaque_0__Lean_Meta_Tactic_Cbv_initFn___lam__0_00___x40_Lean_Meta_Tactic_Cbv_Opaque_2610012288____hygCtx___hyg_2____boxed" / 6;
    pap fn cbv_opaque_attr_erase_pap(x0: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Cbv_Opaque_0__Lean_Meta_Tactic_Cbv_initFn___lam__2_00___x40_Lean_Meta_Tactic_Cbv_Opaque_2610012288____hygCtx___hyg_2____boxed" / 5;
    pap fn cbv_eval_attr_add_pap(x0: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Cbv_CbvEvalExt_0__Lean_Meta_Tactic_Cbv_initFn___lam__0_00___x40_Lean_Meta_Tactic_Cbv_CbvEvalExt_2146700013____hygCtx___hyg_2____boxed" / 7;
    pap fn cbv_eval_attr_erase_pap(x0: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Cbv_CbvEvalExt_0__Lean_Meta_Tactic_Cbv_initFn___lam__2_00___x40_Lean_Meta_Tactic_Cbv_CbvEvalExt_2146700013____hygCtx___hyg_2____boxed" / 5;
}
