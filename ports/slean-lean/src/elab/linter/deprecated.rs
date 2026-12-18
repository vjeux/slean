//! Port of part of Lean v4.35.0's `src/Lean/Linter/Deprecated.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on lean-obj's safe API: the deprecation queries, the warning every
//! reference to a deprecated constant gets (`checkDeprecated`, which every constant reference
//! runs), `areTypesReduciblyDefEq` and `mkDeprecationHint?`. The `deprecated` attribute's lambdas
//! are in deprecated_attr_lams.rs, its `initFn` in deprecated_startup.rs.

#![forbid(unsafe_code)]

use crate::core::rt::log::log_warning;
use crate::core::rt::names::name;
use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

/// `deprecatedAttr.getParam? env declName`, the environment borrowed (slean-env's
/// [`crate::env::attributes::get_param_ref`]: no reference count of the shared environment
/// written, once per imported constant in `exact?`'s tree building).
fn get_param(
    env: &lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
) -> Option<lean_types::lean::linter::deprecated::DeprecationEntry> {
    crate::env::attributes::get_param_ref(
        crate::lean_globals::lean::linter::deprecated::DEPRECATED_ATTR.get(),
        env,
        decl_name,
    )
}

/// `isDeprecated env declName`.
pub fn is_deprecated(
    env: &lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
) -> bool {
    get_param(env, decl_name).is_some()
}

/// `getDeprecatedNewName env declName`.
pub fn get_deprecated_new_name(
    env: &lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
) -> Option<Name> {
    use lean_types::lean::linter::deprecated::DeprecationEntryApi;
    get_param(env, decl_name).and_then(|e| e.new_name_q().get().cloned())
}

/// `MessageData.isDeprecationWarning msg`: tagged with `Lean.Linter.deprecatedAttr`.
pub fn is_deprecation_warning(msg: &MessageData) -> bool {
    let tag = name(&["Lean", "Linter", "deprecatedAttr"]);
    crate::elab::linter::unused_variables::message_has_tag(msg, &|n| *n == tag)
}

/// `toMessageData s` for a string (`stringToMessageData`).
fn s(text: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(text))
}

fn cat(parts: Vec<MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| s(""));
    it.fold(first, MessageData::compose)
}

fn of_const_name(n: &Name, full: bool) -> MessageData {
    crate::data::vocab::message_format::of_const_name_port(n.clone(), full)
}

fn note(msg: MessageData) -> MessageData {
    crate::data::vocab::message::message_note(msg)
}

/// `checkDeprecated declName` (v4.34.1): the deprecation warning for a reference to a
/// deprecated constant (with its replacement, how its type, namespace or visibility differs),
/// unless `linter.deprecated` is off.
pub fn check_deprecated(m: &mut MetaM<'_>, decl_name: Name) -> R<()> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::linter::deprecated::DeprecationEntryApi;
    let lo = crate::core::rt::log::get_linter_options(m);
    if !crate::elab::linter::init::get_linter_value(&name(&["linter", "deprecated"]), true, &lo) {
        return Ok(());
    }
    let env = m.inner().with_state(|s| {
        use lean_types::lean::core_m::StateApi as _;
        s.env().clone()
    });
    let Some(attr) = get_param(&env, &decl_name) else {
        return Ok(());
    };
    let extra = match (
        attr.text_q().get().cloned(),
        attr.new_name_q().get().cloned(),
    ) {
        (Some(text), _) => cat(vec![s(": "), s(text.as_str())]),
        (None, None) => s(""),
        (None, Some(new_name)) => {
            let mut msg = cat(vec![
                s(": Use `"),
                of_const_name(&new_name, true),
                s("` instead"),
            ]);
            'build: {
                let env = m.inner().with_state(|s| {
                    use lean_types::lean::core_m::StateApi as _;
                    s.env().clone()
                });
                let old_pfx = crate::data::data::name::get_prefix(&decl_name);
                let new_pfx = crate::data::data::name::get_prefix(&new_name);
                let found_old =
                    crate::env::environment::find_q(env.clone(), decl_name.clone(), false);
                let Some(old_decl) = found_old.get().cloned() else {
                    break 'build;
                };
                let found_new =
                    crate::env::environment::find_q(env.clone(), new_name.clone(), false);
                let Some(new_decl) = found_new.get().cloned() else {
                    break 'build;
                };
                let old_ty = crate::data::vocab::declaration::ci_type(&old_decl);
                let new_ty = crate::data::vocab::declaration::ci_type(&new_decl);
                let defeq = m.with_reducible(|m| {
                    crate::meta::meta_basic::is_expr_def_eq_guarded(
                        m,
                        old_ty.clone(),
                        new_ty.clone(),
                    )
                })?;
                if !defeq {
                    msg = MessageData::compose(
                        msg,
                        note(cat(vec![
                            s("The updated constant has a different type:"),
                            crate::data::vocab::message_format::indent_expr_port(new_ty),
                            s("\ninstead of"),
                            crate::data::vocab::message_format::indent_expr_port(old_ty),
                        ])),
                    );
                }
                if !crate::data::data::name::is_anonymous(&old_pfx) {
                    if old_pfx != new_pfx {
                        let change_ex = match decl_name.view() {
                            NameView::Str { str: old_root, .. } => cat(vec![
                                s(" (e.g., from `x."),
                                s(old_root.as_str()),
                                s("` to `"),
                                of_const_name(&new_name, false),
                                s(" x`)"),
                            ]),
                            _ => crate::lean_globals::lean::message::NIL.get().clone(),
                        };
                        msg = MessageData::compose(
                            msg,
                            note(cat(vec![
                                s(
                                    "The updated constant is in a different namespace. Dot notation may need to be changed",
                                ),
                                change_ex,
                                s("."),
                            ])),
                        );
                    } else if !crate::core::modifiers::is_protected(env.clone(), decl_name.clone())
                        && crate::core::modifiers::is_protected(env.clone(), new_name.clone())
                    {
                        let comps: Vec<Name> =
                            crate::data::data::name::components_rev(new_pfx.clone())
                                .iter()
                                .cloned()
                                .collect();
                        let pfx_comp_str = if comps.len() > 1 {
                            cat(vec![
                                s("at least the last component `"),
                                crate::data::vocab::message::message_of_name(comps[0].clone()),
                                s("` of "),
                            ])
                        } else {
                            s("")
                        };
                        msg = MessageData::compose(
                            msg,
                            note(cat(vec![
                                s("`"),
                                of_const_name(&new_name, true),
                                s("` is protected. References to this constant must include "),
                                pfx_comp_str,
                                s("its prefix `"),
                                crate::data::vocab::message::message_of_name(new_pfx.clone()),
                                s("` even when inside its namespace."),
                            ])),
                        );
                    }
                }
            }
            msg
        }
    };
    let body = MessageData::compose(
        cat(vec![
            s("`"),
            of_const_name(&decl_name, true),
            s("` has been deprecated"),
        ]),
        extra,
    );
    let tagged = MessageData::tagged(name(&["Lean", "Linter", "deprecatedAttr"]), body);
    log_warning(m, tagged)
}

/// Port entries of the deprecation linter.
pub mod entries {
    use super::*;

    /// `isDeprecated`.
    #[lean_obj::lean_export("Lean.Linter.isDeprecated", boxed)]
    pub fn is_deprecated(
        env: lean_types::lean::environment::LeanEnvironment,
        decl_name: Name,
    ) -> bool {
        super::is_deprecated(&env, &decl_name)
    }
    /// `getDeprecatedNewName`.
    #[lean_obj::lean_export("Lean.Linter.getDeprecatedNewName")]
    pub fn get_deprecated_new_name(
        env: lean_types::lean::environment::LeanEnvironment,
        decl_name: Name,
    ) -> lean_types::Option<Name> {
        match super::get_deprecated_new_name(&env, &decl_name) {
            Some(n) => lean_types::Option::some(n),
            None => lean_types::Option::none(),
        }
    }
    /// `MessageData.isDeprecationWarning`.
    #[lean_obj::lean_export("Lean.MessageData.isDeprecationWarning", boxed)]
    pub fn is_deprecation_warning(msg: MessageData) -> bool {
        super::is_deprecation_warning(&msg)
    }
    /// `checkDeprecated`.
    #[lean_obj::lean_export("Lean.Linter.checkDeprecated", boxed)]
    pub fn check_deprecated(m: &mut MetaM<'_>, decl_name: Name) -> R<()> {
        super::check_deprecated(m, decl_name)
    }
}

#[allow(dead_code)]
fn _nat(n: usize) -> Nat {
    Nat::small(n)
}
