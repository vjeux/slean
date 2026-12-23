//! `Lean.Elab.Tactic.Do.Attr`'s startup code (`Lean/Elab/Tactic/Do/Attr.lean`): its six
//! `builtin_initialize` blocks' `initFn`s, ported from the source by compiler-ir's recipe (the
//! Space note slean/startup-code-recipe.md). What they store in global tables goes through
//! `Shared` (the originals register persistent closed terms).

use crate::core::rt::names::{name as name_of, name_fresh};
use lean_obj::{LString, Obj, Shared, Value as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;

const MODULE: &[&str] = &["Lean", "Elab", "Tactic", "Do", "Attr"];

fn shared_name(parts: &[&str]) -> Name {
    Shared::new(name_fresh(parts)).into_inner()
}

fn shared_string(s: &str) -> LString {
    Shared::new(LString::new(s)).into_inner()
}

/// `builtin_initialize registerTraceClass `Elab.Tactic.Do.specAttr` (Attr.lean:25), `ref :=
/// decl_name%` (the `initFn`'s own name).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.Do.SpecAttr.initFn._@.Lean.Elab.Tactic.Do.Attr.1315642830._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_spec_attr() -> Result<Obj, IoError> {
    let r = crate::core::rt::names::hygienic_private_name(
        MODULE,
        &["Lean", "Elab", "Tactic", "Do", "SpecAttr", "initFn"],
        1315642830,
        2,
    );
    crate::data::util::trace::register_trace_class(
        shared_name(&["Elab", "Tactic", "Do", "specAttr"]),
        false,
        Shared::new(r).into_inner(),
    )
}

/// `builtin_initialize mvcgenSimpExt : Meta.SimpExtension ← Meta.registerSimpAttr `mvcgen_simp
/// "simp theorems internally used by `mvcgen`"` (Attr.lean:31), `ref := decl_name%` (the
/// extension's constant).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.Do.SpecAttr.initFn._@.Lean.Elab.Tactic.Do.Attr.3373485604._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_mvcgen_simp_ext() -> Result<Obj, IoError> {
    crate::simp::attr::exports::register_simp_attr(
        shared_name(&["mvcgen_simp"]),
        shared_string("simp theorems internally used by `mvcgen`"),
        shared_name(&["Lean", "Elab", "Tactic", "Do", "SpecAttr", "mvcgenSimpExt"]),
    )
}

/// `builtin_initialize specAttr : SpecExtension ← registerSimpleScopedEnvExtension mkSpecExt`
/// of `Lean.Elab.Tactic.Do.SpecAttr` (Attr.lean:231; `mkSpecExt` is the `specMap` descriptor).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.Do.SpecAttr.initFn._@.Lean.Elab.Tactic.Do.Attr.1654486625._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_do_spec_ext() -> Result<Obj, IoError> {
    use lean_types::lean::elab::tactic::r#do::attr::{
        DoSpecAttrSpecTheorem, DoSpecAttrSpecTheorems, DoSpecAttrSpecTheoremsApi as _,
    };
    // `mkSpecExt`: `{ name := `specMap, initial := {}, addEntry := fun d e => d.insert e }`.
    crate::meta::startup::register_simple_scoped_env_extension(
        name_of(&["specMap"]),
        |d, e| {
            crate::tactic_do::do_::attr::do_spec_theorems_insert(
                DoSpecAttrSpecTheorems::from_obj(d),
                DoSpecAttrSpecTheorem::from_obj(e),
            )
            .into_obj()
        },
        DoSpecAttrSpecTheorems::mk(empty_tree(), empty_set()).into_obj(),
        |s| s,
        crate::meta::startup::export_uniform,
    )
}

/// `DiscrTree.empty`.
fn empty_tree<T: lean_obj::Value>() -> lean_types::lean::meta::discr_tree::types::DiscrTree<T> {
    lean_obj::Value::from_obj(lean_obj::Value::into_obj(
        crate::meta::discr_tree::basic::empty(),
    ))
}

/// `{}` of a `PHashSet`.
fn empty_set() -> Obj {
    use slean_rt::containers::PersistentHashSetExt as _;
    lean_types::lean::data::persistent_hash_set::PersistentHashSet::<Name>::empty().into_obj()
}

/// `builtin_initialize specAttr : SpecExtension ← registerSimpleScopedEnvExtension mkSpecExt`
/// of `Lean.Elab.Tactic.Do.Internal.SpecAttr` (Attr.lean:675; the `internalSpecMap` descriptor).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.Do.Internal.SpecAttr.initFn._@.Lean.Elab.Tactic.Do.Attr.1654486626._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_vcgen_spec_ext() -> Result<Obj, IoError> {
    use lean_types::lean::elab::tactic::r#do::attr::{
        InternalSpecAttrSpecTheorem, InternalSpecAttrSpecTheorems,
        InternalSpecAttrSpecTheoremsApi as _,
    };
    // VCGen's `mkSpecExt`: `{ name := `internalSpecMap, initial := {}, addEntry := fun d e =>
    // d.insert e }`.
    crate::meta::startup::register_simple_scoped_env_extension(
        name_of(&["internalSpecMap"]),
        |d, e| {
            crate::tactic_do::do_::attr::spec_theorems_insert(
                InternalSpecAttrSpecTheorems::from_obj(d),
                InternalSpecAttrSpecTheorem::from_obj(e),
            )
            .into_obj()
        },
        InternalSpecAttrSpecTheorems::mk(empty_tree(), empty_set()).into_obj(),
        |s| s,
        crate::meta::startup::export_uniform,
    )
}

/// `builtin_initialize registerBuiltinAttribute mkSpecAttr` (Attr.lean:720): the `spec`
/// attribute.

/// `builtin_initialize specInvariantAttr : TagAttribute ← registerTagAttribute
/// `spec_invariant_type "marks a type as an invariant type for the `mvcgen` tactic"`
/// (Attr.lean:727), the defaults spelled out: `validate := fun _ => pure ()` (its `_lam_0`),
/// `ref := decl_name%`, `applicationTime := .afterTypeChecking`, `asyncMode := .mainOnly`,
/// `logWrites := false`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.Do.SpecAttr.initFn._@.Lean.Elab.Tactic.Do.Attr.545748732._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_spec_invariant_attr() -> Result<Obj, IoError> {
    use lean_types::lean::environment::AsyncModeApi as _;
    crate::core::rt::compat::register_tag_attribute(
        shared_name(&["spec_invariant_type"]),
        shared_string("marks a type as an invariant type for the `mvcgen` tactic"),
        Shared::new(imports::spec_invariant_validate().into_obj()).into_inner(),
        shared_name(&[
            "Lean",
            "Elab",
            "Tactic",
            "Do",
            "SpecAttr",
            "specInvariantAttr",
        ]),
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking as u8,
        lean_types::lean::environment::AsyncMode::main_only(),
    )
    .map(|a| a.into_obj())
}

/// `specInvariantAttr`'s `validate` (`fun _ => pure ()`, its `initFn._lam_0`, at `AttrM`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.Do.SpecAttr.initFn._lam_0._@.Lean.Elab.Tactic.Do.Attr.545748732._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_spec_invariant_validate(
    _m: &mut lean_types::monad::CoreM<'_>,
    _decl_name: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    Ok(Obj::boxed(0))
}

mod imports {
    lean_obj::import! {
        pub pap fn spec_attr_add(leaf: lean_obj::Obj, throw: lean_obj::Obj, elab: lean_obj::Obj, tactic: lean_obj::Obj, r#do: lean_obj::Obj, lean: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_mkSpecAttr___lam__1___boxed" / 12;
        pub pap fn spec_attr_throw() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_mkSpecAttr___lam__0___boxed" / 6;
        pub pap fn spec_attr_erase(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_mkSpecAttr___lam__2___boxed" / 5;
        /// `specInvariantAttr`'s `validate`: a pap of its `_lam_0`, which ports.txt provides.
        pub pap fn spec_invariant_validate() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Do_Attr_0__Lean_Elab_Tactic_Do_SpecAttr_initFn___lam__0_00___x40_Lean_Elab_Tactic_Do_Attr_545748732____hygCtx___hyg_2____boxed" / 4;
    }
}

/// `mkSpecAttr`'s `add` (`_lam_1`; six hoisted values first: the empty `NameMap`, the
/// `throwError` closure and the strings of the trace class and syntax kind), at `go.run {} {}`:
/// the declaration must exist; its priority from `stx[1]`; then, each failure trying the next,
/// a legacy `Std.Do.Triple` spec (Do's `specAttr`), a new-metatheory spec (VCGen's), and an
/// equality spec (the `mvcgen_simp` attribute's `add` on `` `(attr| mvcgen_simp) `` with the
/// priority, then VCGen's simp specs), the last failure traced and reported.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.SpecAttr.mkSpecAttr._lam_1",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn spec_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _leaf: Obj,
    _throw: Obj,
    _elab: Obj,
    _tactic: Obj,
    _do: Obj,
    _lean: Obj,
    decl: Obj,
    stx: &Obj,
    kind: u8,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_obj::except::try_catch;
    use lean_types::ListApi as _;
    use lean_types::init::prelude::{Syntax, SyntaxApi as _};
    use lean_types::lean::attributes::{AttributeImplApi as _, AttributeKind};
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::exception::{Exception, ExceptionApi as _};
    let decl = Name::from_obj(decl);
    let stx = Syntax::cast_ref(stx).clone();
    let attr_kind = AttributeKind::from_repr(kind);
    crate::meta::startup::run_meta(c, |m| {
        crate::core::rt::monad_env::get_async_const_info(m, decl.clone(), false)?;
        let prio_stx =
            slean_init::core_data::init::prelude::syntax_get_arg(&stx, &lean_obj::Nat::small(1));
        let prio =
            crate::env::attributes::get_attr_param_opt_prio(m.inner_mut(), prio_stx.clone())?;
        let do_ext = crate::lean_globals::lean::elab::tactic::r#do::attr::SPEC_ATTR_SPEC_ATTR.get();
        let vcgen_ext =
            crate::lean_globals::lean::elab::tactic::r#do::attr::SPEC_ATTR_SPEC_ATTR_.get();
        try_catch(
            m,
            |m| {
                crate::tactic_do::do_::attr::do_add_spec_theorem_from_const(
                    m, do_ext, &decl, &prio, attr_kind,
                )
            },
            |m, _| {
                try_catch(
                    m,
                    |m| {
                        crate::tactic_do::do_::attr::add_spec_theorem_from_const(
                            m, vcgen_ext, &decl, &prio, attr_kind,
                        )
                    },
                    |m, _| {
                        let imp =
                            match crate::env::attributes::get_builtin_attribute_impl(name_of(&[
                                "mvcgen_simp",
                            ])) {
                                Ok(imp) => imp,
                                Err(e) => {
                                    let r = crate::core::rt::core_m::CoreOps::ref_(m.inner());
                                    let text =
                                        slean_init::system::init::system::io_error::to_string(e);
                                    return Err(Exception::error(
                                        r,
                                        crate::core::rt::message::of_text_string(text),
                                    ));
                                }
                            };
                        try_catch(
                            m,
                            |m| {
                                // `` `(attr| mvcgen_simp) ``: `Lean.Parser.Attr.simple` over the
                                // macro-scoped identifier and an empty null node, positioned at
                                // the reference; `setArg 3` (out of range) keeps it.
                                let (main, scope, r) = {
                                    let ctx = m.inner().ctx();
                                    let cold = ctx.to_cold();
                                    (
                                        cold.quot_context().clone(),
                                        cold.curr_macro_scope().clone(),
                                        crate::core::rt::core_m::CoreOps::ref_(m.inner()),
                                    )
                                };
                                let info =
                                    slean_init::core_data::init::prelude::source_info_from_ref(
                                        &r, false,
                                    );
                                let ident = Syntax::ident(
                                    info.clone(),
                                    slean_init::core_data::init::prelude::string_to_raw_substring_prime(
                                        LString::new("mvcgen_simp"),
                                    ),
                                    slean_init::core_data::init::prelude::add_macro_scope(
                                        main,
                                        name_of(&["mvcgen_simp"]),
                                        scope,
                                    ),
                                    lean_types::List::nil(),
                                );
                                let null = Syntax::node(
                                    info.clone(),
                                    name_of(&["null"]),
                                    lean_obj::LArray::new(),
                                );
                                let new_stx = slean_init::core_data::init::prelude::syntax_node2(
                                    info,
                                    name_of(&["Lean", "Parser", "Attr", "simple"]),
                                    ident,
                                    null,
                                );
                                let new_stx = slean_init::core_data::init::syntax::syntax_set_arg(
                                    new_stx,
                                    &lean_obj::Nat::small(3),
                                    prio_stx.clone(),
                                );
                                lean_obj::closure::Closure::from_obj(imp.add().clone())
                                    .into_call(
                                        m.inner_mut(),
                                        vec![
                                            decl.clone().into_obj(),
                                            new_stx.into_obj(),
                                            Obj::boxed(kind as usize),
                                        ],
                                    )
                                    .map_err(Exception::from_obj)?;
                                crate::tactic_do::do_::attr::add_simp_spec_theorems_from_const(
                                    m, vcgen_ext, &decl, &prio, attr_kind,
                                )
                            },
                            |m, e| {
                                let cls = name_of(&["Elab", "Tactic", "Do", "specAttr"]);
                                if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), &cls) {
                                    let msg = crate::m!(
                                        "Reason for failure to apply spec attribute: ",
                                        crate::env::exception::to_message_data(e)
                                    );
                                    crate::core::rt::trace::add_trace(m, &cls, msg)?;
                                }
                                crate::meta::imports::throw_error_meta(
                                    m,
                                    crate::m!(
                                        "Invalid 'spec': target was neither a Hoare triple specification nor a 'simp' lemma"
                                    ),
                                )
                            },
                        )
                    },
                )
            },
        )
    })?;
    Ok(Obj::boxed(0))
}

/// `mkSpecAttr`'s `erase` (`_lam_2`; the attribute's name captured): the default.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.SpecAttr.mkSpecAttr._lam_2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn spec_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    _decl: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::meta::startup::attr_cannot_be_erased(c, &attr)
}

/// `builtin_initialize registerBuiltinAttribute mkSpecAttr` (after compilation, ref
/// `Lean.Elab.Tactic.Do.SpecAttr.mkSpecAttr`): its `initFn`, the implementation's closures paps
/// of the exported lambdas with the compiled closed term's values (spec 002 FR26).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.Do.SpecAttr.initFn._@.Lean.Elab.Tactic.Do.Attr.3903886647._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_spec_attr() -> Result<Obj, IoError> {
    let lean = Shared::new(LString::new("Lean")).into_inner().into_obj();
    let elab = Shared::new(LString::new("Elab")).into_inner().into_obj();
    let tactic = Shared::new(LString::new("Tactic")).into_inner().into_obj();
    let do_ = Shared::new(LString::new("Do")).into_inner().into_obj();
    crate::meta::startup::register_builtin_attribute(
        name_of(&["Lean", "Elab", "Tactic", "Do", "SpecAttr", "mkSpecAttr"]),
        name_of(&["spec"]),
        "Marks Hoare triple specifications and simp theorems for use with `mvcgen` tactics",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        imports::spec_attr_add(
            Obj::boxed(1),
            imports::spec_attr_throw().into_obj(),
            elab,
            tactic,
            do_,
            lean,
        ),
        imports::spec_attr_erase(Shared::new(name_of(&["spec"])).into_inner().into_obj()),
    )
}

/// `mkSpecAttr.add`'s last resort (`_lam_0`, the `MetaM` action the compiled `add` captures and
/// the generated `mkSpecAttr` constant references): `throwError "Invalid 'spec': target was
/// neither a Hoare triple specification nor a 'simp' lemma"`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.SpecAttr.mkSpecAttr._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn spec_attr_invalid(
    m: &mut lean_types::monad::MetaM<'_>,
    _unit: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::core::rt::monad_env::throw_error(
        m,
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "Invalid 'spec': target was neither a Hoare triple specification nor a 'simp' lemma",
        )),
    )
}

/// The empty `PersistentHashMap` (its layout does not depend on the key and value types).
fn empty_phash_map() -> Obj {
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Obj>::empty().into_obj()
}

/// `PersistentHashMap.empty` specialized at `Do.SpecAttr.instInhabitedSpecTheorems.default`
/// (`spec_0`, over the erased value type).
#[lean_obj::lean_export(
    "Lean.PersistentHashMap.empty._at_.Lean.Elab.Tactic.Do.SpecAttr.instInhabitedSpecTheorems.default.spec_0",
    erased = [0]
)]
pub fn spec_theorems_erased_empty() -> Obj {
    empty_phash_map()
}

/// `PersistentHashMap.empty` specialized at
/// `Do.Internal.SpecAttr.instInhabitedSpecTheorems.default` (`spec_0`, over the erased value type).
#[lean_obj::lean_export(
    "Lean.PersistentHashMap.empty._at_.Lean.Elab.Tactic.Do.Internal.SpecAttr.instInhabitedSpecTheorems.default.spec_0",
    erased = [0]
)]
pub fn internal_spec_theorems_erased_empty() -> Obj {
    empty_phash_map()
}
