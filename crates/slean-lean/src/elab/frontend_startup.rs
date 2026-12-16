//! frontend's remaining startup code (spec 002 FR24): `initFn`s of `builtin_initialize`s in
//! `src/Lean/Elab/Term.lean` (`builtin_incremental`), `src/Lean/Elab/App.lean` (`elab_as_elim`)
//! and `src/Lean/Elab/DeprecatedArg.lean` (`linter.deprecated.arg`), with the lambdas their
//! attributes run. An attribute's closures are paps of the lambdas' exported symbols (their ports
//! here): the environment's attribute map holds them, and snapshots compact it.

use crate::core::rt::names::name;
use lean_obj::{LString, Obj};
use lean_types::containers::ListApi as _;
use lean_types::init::prelude::{Name, NameApi as _, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::AttributeApplicationTime;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::ExprApi as _;
use lean_types::monad::CoreM;

type CoreResult<T> = Result<T, Exception>;

// ---------------------------------------------------------------------------------------------
// src/Lean/Elab/Term.lean: `@[inherit_doc incrementalAttr, builtin_doc] builtin_initialize
// registerBuiltinAttribute { name := `builtin_incremental, … }`

/// The `initFn`'s own name (the attribute's `ref`, the builtin docstring's declaration).
fn builtin_incremental_init_fn_name() -> Name {
    crate::core::rt::names::hygienic_private_name(
        &["Lean", "Elab", "Term"],
        &["Lean", "Elab", "initFn"],
        2114473129,
        2,
    )
}

lean_obj::import! {
    pap fn builtin_incremental_add_pap(c0: lean_obj::Obj, c1: lean_obj::Obj, c2: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Term_0__Lean_Elab_initFn___lam__0_00___x40_Lean_Elab_Term_2114473129____hygCtx___hyg_2____boxed" / 9;
    pap fn builtin_incremental_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Term_0__Lean_Elab_initFn___lam__1_00___x40_Lean_Elab_Term_2114473129____hygCtx___hyg_2____boxed" / 5;
}

/// `registerBuiltinAttribute { name := `builtin_incremental, descr := s!"(builtin)
/// {incrementalAttr.attr.descr}", applicationTime := .afterCompilation, add }`: its `initFn`.
pub fn init_fn_builtin_incremental() -> Result<Obj, IoError> {
    use lean_types::lean::attributes::{
        AttributeImplApi as _, AttributeImplCoreApi as _, TagAttributeApi as _,
    };
    let incremental = crate::lean_globals::lean::elab::term::INCREMENTAL_ATTR.get();
    let descr = format!(
        "(builtin) {}",
        incremental.attr().to_attribute_impl_core().descr().as_str()
    );
    let attr = name(&["builtin_incremental"]);
    // The compiled closure's captures (its closed terms); the port reads none of them.
    let add = builtin_incremental_add_pap(Obj::boxed(0), Obj::boxed(0), Obj::boxed(0));
    let erase = builtin_incremental_erase_pap(attr.clone().into_obj());
    crate::meta::startup::register_builtin_attribute(
        builtin_incremental_init_fn_name(),
        attr,
        &descr,
        AttributeApplicationTime::AfterCompilation,
        add,
        erase,
    )
}

/// `builtin_incremental`'s `add decl stx kind` (the `initFn`'s `_lam_0`; its three leading
/// arguments are the compiled closure's closed terms): no arguments, a global attribute, and
/// `addBuiltinIncrementalElab decl` declared to run at initialization.
pub fn builtin_incremental_add(
    m: &mut CoreM<'_>,
    _c0: Obj,
    _c1: Obj,
    _c2: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> CoreResult<Obj> {
    let decl = Name::from_obj(decl);
    crate::env::attributes::ensure_no_args(m, Syntax::from_obj(stx))?;
    if kind != 0 {
        return crate::env::attributes::throw_attr_must_be_global(
            m,
            &name(&["builtin_incremental"]),
            kind,
        );
    }
    let f = lean_types::lean::expr::Expr::app(
        crate::data::vocab::expr::mk_const(
            name(&["Lean", "Elab", "addBuiltinIncrementalElab"]),
            lean_types::List::nil(),
        ),
        crate::data::vocab::to_expr::name_to_expr_aux(decl.clone()),
    );
    crate::compiler_ir::compiler::init_attr::declare_builtin(m, decl, f).map(|()| Obj::boxed(0))
}

/// `builtin_incremental`'s default `erase` (the `initFn`'s `_lam_1`).
pub fn builtin_incremental_erase(m: &mut CoreM<'_>, attr: Obj, _decl: &Obj) -> CoreResult<Obj> {
    crate::meta::startup::attr_cannot_be_erased(m, &attr)
}

/// `@[builtin_doc]`'s registration of the `initFn`'s docstring (`incrementalAttr`'s, inherited).
pub fn init_fn_builtin_incremental_doc_string() -> Result<Obj, IoError> {
    crate::parser::safe::doc_extension::rest::add_builtin_doc_string(
        builtin_incremental_init_fn_name(),
        LString::new(
            "Marks an elaborator (tactic or command, currently) as supporting incremental elaboration.\n\nFor unmarked elaborators, the corresponding snapshot bundle field in the elaboration context is\nunset so as to prevent accidental, incorrect reuse.",
        ),
    )
    .map(|()| Obj::boxed(0))
}

// ---------------------------------------------------------------------------------------------
// src/Lean/Elab/DeprecatedArg.lean

crate::builtin_options! {
    namespace "Lean.Elab";
    init_fn_linter_deprecated_arg = "linter.deprecated.arg": Bool = true,
        "if true, generate deprecation warnings and errors for deprecated parameters";
}

// ---------------------------------------------------------------------------------------------
// src/Lean/Elab/App.lean: `@[builtin_doc] builtin_initialize elabAsElim : TagAttribute ←
// registerTagAttribute `elab_as_elim "…" (applicationTime := .afterCompilation) validate`

lean_obj::import! {
    pap fn elab_as_elim_validate_pap(c0: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_App_0__Lean_Elab_Term_initFn___lam__1_00___x40_Lean_Elab_App_3092713055____hygCtx___hyg_2____boxed" / 5;
}

/// Instructs the elaborator that applications of this function should be elaborated like an eliminator.
///
/// An eliminator is a function that returns an application of a "motive." A motive is a parameter `p`
/// whose type is of the form `(x₁ : _) → … → (xₙ : _) → Sort _`, i.e., a function that takes in some
/// number of arguments (referred to as "major premises") and returns a type. The arguments `x₁`
/// through `xₙ` of the motive can be arbitrary expressions. When elaborating an eliminator application,
/// Lean first solves for `p` by matching `p x₁ … xₙ` against the expected type, then replacing `xₙ`
/// through `x₁` (in that order) with variables to obtain the body of `p`. The elaborator will throw an
/// error if this process fails (i.e., the resulting motive is not type-correct) or if the expected type
/// cannot be determined.
///
/// Eliminator elaboration can be compared to the `induction` tactic: The expected type is used as the
/// return value of the motive, with occurrences of the major premises replaced with the arguments.
/// When more arguments are specified than necessary, the remaining arguments are reverted into the
/// expected type.
///
/// The automatically-generated `rec` and `casesOn` functions of inductive types are always elaborated
/// as eliminators. Any other functions must be tagged with this attribute in order to be elaborated in
/// this fashion.
///
/// Examples:
/// ```lean example
/// @[elab_as_elim]
/// def evenOddRec {motive : Nat → Sort u}
///     (even : ∀ n, motive (n * 2)) (odd : ∀ n, motive (n * 2 + 1))
///     (n : Nat) : motive n := sorry
///
/// -- simple usage
/// example (a : Nat) : (a * a) % 2 = a % 2 :=
///   evenOddRec _ _ a
///   /-
///   1. basic motive is `fun n => (a + 2) % 2 = a % 2`
///   2. major premise `a` substituted: `fun n => (n + 2) % 2 = n % 2`
///   3. now elaborate the other parameters as usual:
///     "even" (first hole): expected type `∀ n, ((n * 2) * (n * 2)) % 2 = (n * 2) % 2`,
///     "odd" (second hole): expected type `∀ n, ((n * 2 + 1) * (n * 2 + 1)) % 2 = (n * 2 + 1) % 2`
///   -/
///
/// -- complex substitution
/// example (a : Nat) (f : Nat → Nat) : (f a + 1) % 2 ≠ f a :=
///   evenOddRec _ _ (f a)
///   /-
///   Similar to before, except `f a` is substituted: `motive := fun n => (n + 1) % 2 ≠ n`.
///   Now the first hole has expected type `∀ n, (n * 2 + 1) % 2 ≠ n * 2`.
///   Now the second hole has expected type `∀ n, (n * 2 + 1 + 1) % 2 ≠ n * 2 + 1`.
///
///   Note that while this might appear to work even if the `elab_as_elim` attribute is omitted from
///   `evenOddRec`, the inferred motive if one does so (`fun n => (f a + 1) % 2 ≠ n`) is, in fact,
///   insufficiently general: the first hole, for example, ends up with expected type
///   `∀ (n : Nat), (f a + 1) % 2 ≠ n * 2`, leaving the first `f a` unsubstituted.
///   -/
///
/// -- more parameters
/// example (a : Nat) (h : a % 2 = 1) : (a + 1) % 2 = 0 :=
///   evenOddRec _ _ a h
///   /-
///   Before substitution, `a % 2 = 1` is reverted: `motive := fun n => a % 2 = 0 → (a + 1) % 2 = 0`.
///   Substitution: `motive := fun n => n % 2 = 1 → (n + 1) % 2 = 0`
///   Now the first hole has expected type `∀ n, n * 2 % 2 = 1 → (n * 2) % 2 = 0`.
///   Now the second hole has expected type `∀ n, (n * 2 + 1) % 2 = 1 → (n * 2 + 1) % 2 = 0`.
///   -/
/// ```
///
/// See also `@[induction_eliminator]` and `@[cases_eliminator]` for registering default eliminators.
#[lean_obj::builtin_doc(
    decl = "Lean.Elab.Term.elabAsElim",
    lean_src = "Lean/Elab/App.lean:1056",
    doc,
    range = "1056:0-1138:19",
    selection = "1123:19-1123:29"
)]
pub fn init_fn_elab_as_elim() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let shared = |o: Obj| lean_obj::Shared::new(o).into_inner();
    // The compiled closure's capture (a closed term); the port reads none of it.
    let validate = elab_as_elim_validate_pap(Obj::boxed(0));
    crate::env::attributes::register_tag_attribute(
        lean_obj::Shared::new(name(&["elab_as_elim"])).into_inner(),
        lean_obj::Shared::new(LString::new(
            "instructs elaborator that the arguments of the function application should be elaborated as were an eliminator",
        ))
        .into_inner(),
        shared(validate.into_obj()),
        lean_obj::Shared::new(name(&["Lean", "Elab", "Term", "elabAsElim"])).into_inner(),
        lean_types::lean::attributes::AttributeApplicationTime::from_repr(1),
        AsyncMode::main_only(),
        false,
    )
    .map(lean_obj::Value::into_obj)
}

/// `elab_as_elim`'s `validate declName` (the `initFn`'s `_lam_1`, its leading argument a closed
/// term): in `MetaM` from the default context and state, no optional or auto parameters, and an
/// eliminator `getElabElimInfo` accepts.
pub fn elab_as_elim_validate(m: &mut CoreM<'_>, _c0: Obj, decl: Obj) -> CoreResult<Obj> {
    let decl = Name::from_obj(decl);
    crate::meta::startup::run_meta(m, |meta| {
        let info = crate::core::rt::monad_env::get_const_info(meta, decl.clone())?;
        let ty = crate::data::vocab::declaration::ci_type(&info);
        if crate::elab::app::has_opt_auto_params(meta, ty)? {
            return crate::core::rt::monad_env::throw_error(
                meta,
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "`[elab_as_elim]` attribute cannot be used in declarations containing optional and auto parameters",
                )),
            );
        }
        crate::elab::app::get_elab_elim_info(meta, decl)?;
        Ok(Obj::boxed(0))
    })
}

/// `deprecated_arg`'s `initFn` name (the attribute's `ref`).
fn deprecated_arg_init_fn_name() -> Name {
    crate::core::rt::names::hygienic_private_name(
        &["Lean", "Elab", "DeprecatedArg"],
        &["Lean", "Elab", "initFn"],
        3307094584,
        2,
    )
}

slean_version::if_ge_4_36! {
    lean_obj::import! {
        pap fn deprecated_arg_add_pap(c0: lean_obj::Obj, c1: lean_obj::Obj, c2: lean_obj::Obj, c3: lean_obj::Obj, c4: lean_obj::Obj, c5: lean_obj::Obj, c6: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_DeprecatedArg_0__Lean_Elab_initFn___lam__2_00___x40_Lean_Elab_DeprecatedArg_3307094584____hygCtx___hyg_2____boxed" / 13;
        pap fn deprecated_arg_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_DeprecatedArg_0__Lean_Elab_initFn___lam__3_00___x40_Lean_Elab_DeprecatedArg_3307094584____hygCtx___hyg_2____boxed" / 5;
    }
}
slean_version::if_lt_4_36! {
    lean_obj::import! {
        pap fn deprecated_arg_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_DeprecatedArg_0__Lean_Elab_initFn___lam__2_00___x40_Lean_Elab_DeprecatedArg_3249530483____hygCtx___hyg_2____boxed" / 5;
    }
    // Unused: v4.33-v4.35 run Lean's own `initFn` (see `init_fn_deprecated_arg_attr`).
    #[allow(dead_code)]
    fn deprecated_arg_add_pap(
        c0: lean_obj::Obj,
        c1: lean_obj::Obj,
        c2: lean_obj::Obj,
        c3: lean_obj::Obj,
        c4: lean_obj::Obj,
        c5: lean_obj::Obj,
        c6: lean_obj::Obj,
    ) -> lean_obj::closure::Closure {
        let _ = (c0, c1, c2, c3, c4, c5, c6);
        lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(3, |m, args| {
            let mut it = args.into_iter();
            let decl = it.next().expect("decl");
            let stx = it.next().expect("stx");
            let kind = it.next().expect("kind").unbox().unwrap_or(0) as u8;
            let z = Obj::boxed(0);
            deprecated_arg_add(
                m,
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                &z,
                decl,
                stx,
                kind,
            )
            .map_err(|e| e.into_obj())
        })
    }
}

slean_version::if_lt_4_36! {
    lean_obj::import! {
            /// v4.33-v4.35's own `initFn` of `deprecated_arg` (spec 036 FR4): it registers the
            /// attribute with Lean's `add` and `erase`, closures of compiled code, so that an
            /// environment holding the attribute can be compacted (`--incr-header-save`), which the
            /// port's Rust closure (Rust state) prevents; Lean's `add` captures objects of its module.
            fn deprecated_arg_init_fn_v435() -> Result<Obj, IoError> = "slean_lean_l___private_Lean_Elab_DeprecatedArg_0__Lean_Elab_initFn_00___x40_Lean_Elab_DeprecatedArg_3249530483____hygCtx___hyg_2_";
    }
}

/// `builtin_initialize registerBuiltinAttribute { name := `deprecated_arg, descr := "mark a
/// parameter as deprecated", add }`: its `initFn`.
pub fn init_fn_deprecated_arg_attr() -> Result<Obj, IoError> {
    slean_version::if_lt_4_36! {
        return deprecated_arg_init_fn_v435();
    }
    #[allow(unreachable_code)]
    let attr = name(&["deprecated_arg"]);
    // The compiled closure's captures (its closed terms); the port reads none of them.
    let add = deprecated_arg_add_pap(
        Obj::boxed(0),
        Obj::boxed(0),
        Obj::boxed(0),
        Obj::boxed(0),
        Obj::boxed(0),
        Obj::boxed(0),
        Obj::boxed(0),
    );
    let erase = deprecated_arg_erase_pap(attr.clone().into_obj());
    crate::meta::startup::register_builtin_attribute(
        deprecated_arg_init_fn_name(),
        attr,
        "mark a parameter as deprecated",
        AttributeApplicationTime::AfterTypeChecking,
        add,
        erase,
    )
}

/// `deprecated_arg`'s default `erase` (the `initFn`'s `_lam_3`).
pub fn deprecated_arg_erase(m: &mut CoreM<'_>, attr: Obj, _decl: &Obj) -> CoreResult<Obj> {
    crate::meta::startup::attr_cannot_be_erased(m, &attr)
}

/// `deprecated_arg`'s `add declName stx kind` (the `initFn`'s `_lam_2`; its seven leading
/// arguments are the compiled closure's closed terms): `deprecated_arg old new? text? (since :=
/// s)?`, where `new` must be a parameter of the declaration and `old` must not be one any more; a
/// missing `since` is a warning with a hint; the entry goes to `deprecatedArgExt`.
#[allow(clippy::too_many_arguments)]
pub fn deprecated_arg_add(
    m: &mut CoreM<'_>,
    _c0: Obj,
    _c1: Obj,
    _c2: Obj,
    _c3: Obj,
    _c4: Obj,
    _c5: Obj,
    _c6: &Obj,
    decl: Obj,
    stx: Obj,
    _kind: u8,
) -> CoreResult<Obj> {
    use lean_types::OptionApi as _;
    use lean_types::init::prelude::TSyntax;
    use lean_types::lean::elab::deprecated_arg::{DeprecatedArgEntry, DeprecatedArgEntryApi as _};
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let decl = Name::from_obj(decl);
    let stx = Syntax::from_obj(stx);
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let syntax_error = |m: &mut CoreM<'_>| -> CoreResult<Obj> {
        crate::core::rt::monad_env::throw_error(
            m,
            text("Invalid `[deprecated_arg]` attribute syntax"),
        )
    };
    let arg = |s: &Syntax, i: u64| {
        slean_init::core_data::init::prelude::syntax_get_arg(s, &lean_obj::Nat::from_u64(i))
    };
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &name(&["Lean", "deprecated_arg"]),
    ) {
        return syntax_error(m);
    }
    let old_id = arg(&stx, 1);
    // An optional group: none, or its `i`th of `n` arguments.
    let optional = |g: Syntax, n: u64, i: u64| -> Result<Option<Syntax>, ()> {
        if slean_init::core_data::init::meta::defs::syntax_is_none(&g) {
            Ok(None)
        } else if !slean_init::core_data::init::prelude::syntax_matches_null(
            g.clone(),
            &lean_obj::Nat::from_u64(n),
        ) {
            Err(())
        } else {
            Ok(Some(arg(&g, i)))
        }
    };
    let (Ok(new_id), Ok(text_stx), Ok(since_stx)) = (
        optional(arg(&stx, 2), 1, 0),
        optional(arg(&stx, 3), 1, 0),
        optional(arg(&stx, 4), 5, 3),
    ) else {
        return syntax_error(m);
    };
    let tsyntax = |s: Syntax| TSyntax::from_obj(s.into_obj());
    let old_arg = slean_init::core_data::init::meta::defs::tsyntax_get_id(&tsyntax(old_id));
    let new_arg =
        new_id.map(|s| slean_init::core_data::init::meta::defs::tsyntax_get_id(&tsyntax(s)));
    let text_q = text_stx
        .map(|s| slean_init::core_data::init::meta::defs::tsyntax_get_string(&tsyntax(s)))
        .filter(|s| !s.as_str().is_empty());
    let since_q =
        since_stx.map(|s| slean_init::core_data::init::meta::defs::tsyntax_get_string(&tsyntax(s)));
    let info = crate::core::rt::monad_env::get_const_info(m, decl.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    let params: Vec<Name> = crate::meta::startup::run_meta(m, |meta| {
        use crate::meta::basic::MetaOps as _;
        meta.forall_telescope_reducing(ty, false, false, |meta, xs, _| {
            let mut v = Vec::with_capacity(xs.len());
            for x in xs {
                let d = crate::meta::meta_basic::exports::fvar_id_get_decl(
                    meta,
                    crate::data::vocab::expr::fvar_id_bang(x),
                )?;
                v.push(crate::data::vocab::local_context::user_name(&d));
            }
            Ok(v)
        })
    })?;
    let is_param = |n: &Name| params.iter().any(|p| p == n);
    let tick = || text("`");
    let of_name = |n: &Name| crate::data::vocab::message::message_of_name(n.clone());
    let compose_all = |parts: Vec<MessageData>| {
        parts
            .into_iter()
            .reduce(MessageData::compose)
            .expect("nonempty")
    };
    if let Some(new) = &new_arg {
        if !is_param(new) {
            let msg = compose_all(vec![
                tick(),
                of_name(new),
                text("` is not a parameter of `"),
                of_name(&decl),
                tick(),
            ]);
            return crate::core::rt::monad_env::throw_error(m, msg);
        }
        if is_param(&old_arg) {
            let msg = compose_all(vec![
                tick(),
                of_name(&old_arg),
                text("` is still a parameter of `"),
                of_name(&decl),
                text("`; rename it to `"),
                of_name(new),
                text("` before adding `@[deprecated_arg]`"),
            ]);
            return crate::core::rt::monad_env::throw_error(m, msg);
        }
    } else if is_param(&old_arg) {
        let msg = compose_all(vec![
            tick(),
            of_name(&old_arg),
            text("` is still a parameter of `"),
            of_name(&decl),
            text("`; remove it before adding `@[deprecated_arg]`"),
        ]);
        return crate::core::rt::monad_env::throw_error(m, msg);
    }
    if since_q.is_none() {
        let hint = crate::core::rt::compat::mk_since_hint(m, stx.clone())?;
        let msg = MessageData::compose(
            text(
                "`[deprecated_arg]` attribute should specify the date or library version at which the deprecation was introduced, using `(since := \"...\")`",
            ),
            hint,
        );
        crate::core::rt::log::log_warning(m, msg)?;
    }
    let entry = DeprecatedArgEntry::mk(
        decl,
        old_arg,
        lean_types::Option::from_option(new_arg),
        lean_types::Option::from_option(text_q),
        lean_types::Option::from_option(since_q),
    );
    crate::core::rt::CoreOps::modify_env(m, |env| {
        use lean_types::lean::environment::{
            EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
        };
        let ext: PersistentEnvExtension<DeprecatedArgEntry, DeprecatedArgEntry, Obj> =
            lean_obj::Value::from_obj(
                crate::lean_globals::lean::elab::deprecated_arg::DEPRECATED_ARG_EXT
                    .get()
                    .clone(),
            );
        let mode = ext.to_env_extension().async_mode().clone();
        crate::core::rt::compat::persistent_ext_add_entry(
            ext,
            env,
            entry,
            &mode,
            Name::anonymous(),
            lean_types::compat::write_log_missing(),
        )
    });
    Ok(Obj::boxed(0))
}
