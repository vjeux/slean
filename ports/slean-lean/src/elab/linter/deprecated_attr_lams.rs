//! The `deprecated` attribute's lambdas (src/Lean/Linter/Deprecated.lean, `builtin_initialize
//! deprecatedAttr : ParametricAttribute DeprecationEntry ← …`'s `initFn._lam_N`), which
//! deprecated_startup.rs's registration takes as closures. Ported by compiler-ir (kernel-perf's
//! link-check slice).

use lean_obj::{LString, Obj};

/// `initFn._lam_0`: the `+typeChanged` hint's `toCodeActionTitle?`, `fun _ => "Try this:
/// +typeChanged"`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Deprecated.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.Deprecated.251821608._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_0(_x: &Obj) -> LString {
    LString::new("Try this: +typeChanged")
}

/// `initFn._lam_1`: the attribute's `afterSet`, `ParametricAttributeImpl`'s default `fun _ _ =>
/// pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Deprecated.0.Lean.Linter.initFn._lam_1._@.Lean.Linter.Deprecated.251821608._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_lam_1(
    _m: &mut lean_types::monad::CoreM<'_>,
    _decl: &Obj,
    _entry: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    Ok(Obj::boxed(0))
}

/// `initFn._lam_2 b env declName _`: the extension's `filterExport`, `env.contains declName`
/// (`skipRealize := b`).
#[lean_obj::lean_export(
    "_private.Lean.Linter.Deprecated.0.Lean.Linter.initFn._lam_2._@.Lean.Linter.Deprecated.251821608._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_2(b: u8, env: Obj, decl_name: Obj, _entry: &Obj) -> u8 {
    u8::from(crate::env::environment::contains(
        lean_types::lean::environment::LeanEnvironment::from_obj(env),
        lean_types::init::prelude::Name::from_obj(decl_name),
        b != 0,
    ))
}

type R<T> = Result<T, lean_types::lean::exception::Exception>;

/// `stringToMessageData s` (an `m!` literal's piece).
fn m(s: &str) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

/// A plain string as a message (`MessageData.ofFormat (.text s)`, a string literal's coercion).
fn t(s: &str) -> lean_types::lean::message::MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    crate::data::vocab::message::message_of_format(Format::text(LString::new(s)))
}

/// The messages composed left to right (`m!` interpolation, `++`).
fn cat(
    parts: Vec<lean_types::lean::message::MessageData>,
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| m(""));
    it.fold(first, MessageData::compose)
}

/// `.ofConstName n true`.
fn cn(n: &lean_types::init::prelude::Name) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::of_const_name_port(n.clone(), true)
}

/// An optional argument of the attribute's syntax: `none` for an empty node, its single argument
/// for a null node of one argument (`n` for the `(since := …)` group, whose string is its fourth
/// argument), else the syntax is invalid.
pub(crate) fn opt_arg(
    stx: &lean_types::init::prelude::Syntax,
    i: usize,
    n: usize,
    j: usize,
) -> Option<Option<lean_types::init::prelude::Syntax>> {
    let a = crate::elab::quot::arg(stx, i);
    if crate::elab::quot::is_none(&a) {
        Some(None)
    } else if crate::elab::quot::matches_null(&a, n) {
        Some(Some(crate::elab::quot::arg(&a, j)))
    } else {
        None
    }
}

/// `initFn._lam_3`: the attribute's `getParam declName stx`, parsing `@[deprecated newName?
/// "text"? +typeChanged? (since := "…")?]` into a `DeprecationEntry`, with the warnings Lean's
/// gives: a replacement that is itself deprecated (`linter.deprecated.deprecatedTarget`), a type
/// change without `+typeChanged` (or the marker without one), no new name and no text, no
/// `since`. Its captures are `"Lean"`, `"deprecated"` (the attribute syntax's kind), `_lam_0`
/// (the `+typeChanged` hint's title), `false`, `{}`, the default entry and the extension.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Linter.Deprecated.0.Lean.Linter.initFn._lam_3._@.Lean.Linter.Deprecated.251821608._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_lam_3(
    c: &mut crate::core::rt::core_m::CoreM<'_>,
    lean: Obj,
    deprecated: Obj,
    lam_0: Obj,
    b: u8,
    _empty: Obj,
    default_entry: Obj,
    ext: &Obj,
    decl_name: Obj,
    stx: Obj,
) -> R<Obj> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_obj::Value as _;
    use lean_types::init::prelude::{InhabitedApi as _, Name, NameApi as _, Syntax, TSyntax};
    use lean_types::lean::linter::deprecated::{DeprecationEntry, DeprecationEntryApi as _};
    use lean_types::lean::syntax::{Range, RangeApi as _};
    use lean_types::{Option as LOption, OptionApi as _};
    let b = b != 0;
    let decl_name = Name::from_obj(decl_name);
    let stx = Syntax::from_obj(stx);
    let kind = Name::str(
        Name::str(Name::anonymous(), LString::from_obj(lean)),
        LString::from_obj(deprecated),
    );
    let invalid = || m("Invalid `[deprecated]` attribute syntax");
    if !crate::elab::quot::is_of_kind(&stx, &kind) {
        return crate::core::rt::monad_env::throw_error(c, invalid());
    }
    let Some(id_q) = opt_arg(&stx, 1, 1, 0) else {
        return crate::core::rt::monad_env::throw_error(c, invalid());
    };
    let Some(text_q) = opt_arg(&stx, 2, 1, 0) else {
        return crate::core::rt::monad_env::throw_error(c, invalid());
    };
    let Some(type_changed_q) = opt_arg(&stx, 3, 1, 0) else {
        return crate::core::rt::monad_env::throw_error(c, invalid());
    };
    let Some(since_q) = opt_arg(&stx, 4, 5, 3) else {
        return crate::core::rt::monad_env::throw_error(c, invalid());
    };
    let new_name_q = match &id_q {
        Some(id) => Some(
            crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                c,
                id.clone(),
                LOption::none(),
            )?,
        ),
        None => None,
    };
    if new_name_q.as_ref() == Some(&decl_name) {
        return crate::core::rt::monad_env::throw_error(
            c,
            cat(vec![
                m("Invalid `[deprecated]` attribute: `"),
                cn(&decl_name),
                m("` cannot be deprecated in favor of itself"),
            ]),
        );
    }
    if let Some(new_name) = &new_name_q {
        crate::env::extra_mod_uses::record_extra_mod_use_from_decl(c, new_name, b)?;
        let lo = crate::core::rt::log::get_linter_options(c);
        if crate::elab::linter::init::get_linter_value(
            crate::lean_globals::lean::linter::deprecated::DEPRECATED.get(),
            &lo,
        ) {
            let env = c.env();
            let target = names(&["linter", "deprecated", "deprecatedTarget"]);
            let opts = crate::env::core_m_ops::checked_options(c.ctx());
            if crate::data::data::options::get(
                &opts,
                crate::lean_globals::lean::linter::deprecated::LINTER_DEPRECATED_DEPRECATED_TARGET
                    .get(),
            ) {
                let disable_note = crate::data::vocab::message::message_note(cat(vec![
                    m("This warning can be disabled with `set_option "),
                    crate::data::vocab::message::message_of_name(target.clone()),
                    m(" false`"),
                ]));
                let ext = lean_types::lean::environment::PersistentEnvExtension::cast_ref(ext);
                let entry = crate::env::attributes::get_param_from_ext_q(
                    lean_types::init::prelude::Inhabited::mk(default_entry.clone()),
                    ext,
                    b,
                    env.clone(),
                    new_name.clone(),
                );
                if let Some(entry) = entry.get() {
                    let entry = DeprecationEntry::cast_ref(entry);
                    match entry.new_name_q().get() {
                        None => {
                            crate::core::rt::log::log_warning(
                                c,
                                cat(vec![
                                    m("`"),
                                    cn(new_name),
                                    m(
                                        "` is itself deprecated, but without an explicit replacement; `",
                                    ),
                                    cn(&decl_name),
                                    m("` is being deprecated in favor of a deprecated declaration"),
                                    disable_note,
                                ]),
                            )?;
                        }
                        Some(next) if next != new_name => {
                            let next_msg = cn(next);
                            let mut msg = cat(vec![
                                m("`"),
                                cn(new_name),
                                m("` is itself deprecated in favor of `"),
                                next_msg.clone(),
                                m("`; consider deprecating `"),
                                cn(&decl_name),
                                m("` in favor of `"),
                                next_msg.clone(),
                                m("` instead"),
                                disable_note,
                            ]);
                            if let Some(id) = &id_q
                                && crate::data::vocab::syntax::get_range_q(id, true)
                                    .get()
                                    .is_some()
                            {
                                let next = next.clone();
                                let replacement = run_meta_defaults(c, |mm| {
                                    crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals_q(
                                        mm, &next, b,
                                    )
                                })?;
                                if let Some(replacement) = replacement.as_ref() {
                                    let sugg = crate::elab::linter::deprecated::hint_suggestion(
                                        slean_init::core_data::init::data::to_string::name::name_to_string(
                                            replacement.clone(),
                                            true,
                                        ),
                                        None,
                                        None,
                                        None,
                                        lean_types::lean::meta::hint::DiffGranularity::Auto,
                                    );
                                    let hint = crate::meta::hint::message_data_hint(
                                        c,
                                        cat(vec![
                                            m("Deprecate in favor of `"),
                                            next_msg,
                                            m("` instead:"),
                                        ]),
                                        &lean_obj::LArray::from_vec(vec![sugg]),
                                        Some(id.clone()),
                                        LOption::none(),
                                        b,
                                    )?;
                                    msg = cat(vec![msg, hint]);
                                }
                            }
                            crate::core::rt::log::log_warning(c, msg)?;
                        }
                        Some(_) => {}
                    }
                }
            }
            let old = crate::env::environment::find_const_val_q(env.clone(), decl_name.clone(), b);
            let new = crate::env::environment::find_const_val_q(env, new_name.clone(), b);
            if let (Some(old_decl), Some(new_decl)) = (old.get().cloned(), new.get().cloned()) {
                let same = run_meta_defaults(c, |mm| {
                    crate::elab::linter::deprecated::are_types_reducibly_def_eq(
                        mm, &old_decl, &new_decl,
                    )
                })?;
                if same {
                    if type_changed_q.is_some() {
                        crate::core::rt::log::log_warning(
                            c,
                            t(
                                "The `+typeChanged` marker is not needed because the updated constant has the same type.",
                            ),
                        )?;
                    }
                } else if type_changed_q.is_none() {
                    let tail = |s: &Option<Syntax>| {
                        s.as_ref().and_then(|s| {
                            slean_init::core_data::init::prelude::syntax_get_tail_pos_q(s, true)
                                .get()
                                .cloned()
                        })
                    };
                    let hint = match tail(&text_q).or_else(|| tail(&id_q)) {
                        Some(pos) => {
                            let span = crate::data::vocab::syntax::of_range(
                                Range::mk(pos.clone(), pos),
                                true,
                            );
                            let sugg = crate::elab::linter::deprecated::hint_suggestion(
                                LString::new(" +typeChanged"),
                                Some(t("+typeChanged")),
                                Some(lam_0.clone()),
                                Some(span),
                                lean_types::lean::meta::hint::DiffGranularity::None,
                            );
                            crate::meta::hint::message_data_hint(
                                c,
                                t("Add `+typeChanged`:"),
                                &lean_obj::LArray::from_vec(vec![sugg]),
                                None,
                                LOption::none(),
                                b,
                            )?
                        }
                        None => crate::data::vocab::message::message_hint_prime(t(
                            "Add `+typeChanged` to silence this warning.",
                        )),
                    };
                    crate::core::rt::log::log_warning(
                        c,
                        cat(vec![
                            m("The updated constant has a different type:"),
                            crate::data::vocab::message_format::indent_expr_port(
                                lean_types::lean::declaration::ConstantValApi::r#type(&new_decl)
                                    .clone(),
                            ),
                            m("\ninstead of"),
                            crate::data::vocab::message_format::indent_expr_port(
                                lean_types::lean::declaration::ConstantValApi::r#type(&old_decl)
                                    .clone(),
                            ),
                            m(
                                "\n\nThis suggests that addressing the deprecation might be more involved than simply replacing the old name with the new name. This is often expected, but sometimes it indicates that the deprecation is in favor of the wrong declaration, or that there is a mistake in one of the statements.\n\nIf the type difference is intentional, use `+typeChanged` to silence this warning.",
                            ),
                            hint,
                        ]),
                    )?;
                }
            }
        }
    }
    let get_string = |s: &Option<Syntax>| {
        s.as_ref().map(|s| {
            slean_init::core_data::init::meta::defs::tsyntax_get_string(TSyntax::cast_ref(
                s.as_obj(),
            ))
        })
    };
    let text_s = get_string(&text_q);
    let since_s = get_string(&since_q);
    if id_q.is_none() && text_s.is_none() {
        crate::core::rt::log::log_warning(
            c,
            t("`[deprecated]` attribute should specify either a new name or a deprecation message"),
        )?;
    }
    if since_s.is_none() {
        let hint = crate::elab::linter::deprecated::mk_since_hint(c, stx.clone())?;
        crate::core::rt::log::log_warning(
            c,
            cat(vec![
                m(
                    "`[deprecated]` attribute should specify the date or library version at which the deprecation was introduced, using `(since := \"...\")`",
                ),
                hint,
            ]),
        )?;
    }
    let opt = |o: Option<LString>| match o {
        Some(s) => LOption::some(s),
        None => LOption::none(),
    };
    let new_name_q = match new_name_q {
        Some(n) => LOption::some(n),
        None => LOption::none(),
    };
    Ok(DeprecationEntry::mk(new_name_q, opt(text_s), opt(since_s)).into_obj())
}

pub(crate) fn names(parts: &[&str]) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::{Name, NameApi as _};
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `MetaM.run' x` with `{}`'s context and state (the structure defaults, as the compiled code
/// builds them; not `Inhabited`'s).
fn run_meta_defaults<T>(
    c: &mut crate::core::rt::core_m::CoreM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> R<T>,
) -> R<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::core::rt::defaults::meta_context();
    let st = crate::core::rt::defaults::meta_state();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, c.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}
