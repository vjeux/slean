//! Port of part of Lean v4.36.0's `src/Lean/Linter/Deprecated.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on lean-obj's safe API: the deprecation queries and the warning every
//! reference to a deprecated constant gets (`checkDeprecated`, which every constant reference
//! runs). The `deprecated` attribute's parser (a lambda), `mkSinceHint`, `areTypesReduciblyDefEq`
//! and `mkDeprecationHint?` stay compiled.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat, Obj};
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    /// `getLinterOptions` at `MetaM`, as compiled code specializes it for `checkDeprecated`.
    fn get_linter_options(m: &mut MetaM<'_>) -> Result<LinterOptions, Exception> =
        "l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0"(m..4);
    /// `logWarning` at `MetaM`, the specialization compiled `checkDeprecated` calls.
    fn log_warning(m: &mut MetaM<'_>, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_182370376____hygCtx___hyg_2__spec__5_spec__11_spec__20_spec__26_spec__32_spec__38"(msg, m..4);
}

/// `deprecatedAttr.getParam? env declName`.
fn get_param(
    env: &lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
) -> Option<lean_types::lean::linter::deprecated::DeprecationEntry> {
    use lean_calls::lean::linter::deprecated as d;
    lean_calls::lean::attributes::get_param_q(
        d::INST_INHABITED_DEPRECATION_ENTRY.get().clone(),
        d::DEPRECATED_ATTR.get(),
        env.clone(),
        decl_name.clone(),
    )
    .get()
    .cloned()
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
    crate::unused_variables::message_has_tag(msg, &|n| *n == tag)
}

/// `toMessageData s` for a string (`stringToMessageData`).
fn s(text: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(text))
}

fn cat(parts: Vec<MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| s(""));
    it.fold(first, MessageData::compose)
}

fn of_const_name(n: &Name, full: bool) -> MessageData {
    lean_calls::lean::message::of_const_name(n.clone(), full)
}

fn note(msg: MessageData) -> MessageData {
    lean_calls::lean::message::note(msg)
}

/// `checkDeprecated declName allowSuggestion`: the deprecation warning for a reference to a
/// deprecated constant (with its replacement, how its type, namespace or visibility differs, and a
/// replacement hint), unless `linter.deprecated` is off.
pub fn check_deprecated(m: &mut MetaM<'_>, decl_name: Name, allow_suggestion: bool) -> R<()> {
    use lean_types::lean::linter::deprecated::DeprecationEntryApi;
    let lo = get_linter_options(m)?;
    if !crate::init::get_linter_value(&name(&["linter", "deprecated"]), true, &lo) {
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
                let old_pfx = lean_calls::lean::data::name::get_prefix(&decl_name);
                let new_pfx = lean_calls::lean::data::name::get_prefix(&new_name);
                let found_old = lean_calls::lean::environment::environment_find_q_(
                    env.clone(),
                    decl_name.clone(),
                    false,
                );
                let Some(old_decl) = found_old.get().cloned() else {
                    break 'build;
                };
                let found_new = lean_calls::lean::environment::environment_find_q_(
                    env.clone(),
                    new_name.clone(),
                    false,
                );
                let Some(new_decl) = found_new.get().cloned() else {
                    break 'build;
                };
                let defeq = lean_calls::lean::linter::deprecated::are_types_reducibly_def_eq(
                    m, &old_decl, &new_decl,
                )?;
                if !defeq {
                    let new_ty = lean_calls::lean::declaration::r_type(&new_decl);
                    let old_ty = lean_calls::lean::declaration::r_type(&old_decl);
                    msg = MessageData::compose(
                        msg,
                        note(cat(vec![
                            s("The updated constant has a different type:"),
                            lean_calls::lean::message::indent_expr(new_ty),
                            s("\ninstead of"),
                            lean_calls::lean::message::indent_expr(old_ty),
                        ])),
                    );
                }
                if !lean_calls::lean::data::name::is_anonymous(&old_pfx) {
                    if old_pfx != new_pfx {
                        let change_ex = match decl_name.view() {
                            NameView::Str { str: old_root, .. } => cat(vec![
                                s(" (e.g., from `x."),
                                s(old_root.as_str()),
                                s("` to `"),
                                of_const_name(&new_name, false),
                                s("` x)"),
                            ]),
                            _ => lean_calls::lean::message::NIL.get().clone(),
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
                    } else if !lean_calls::lean::modifiers::is_protected(
                        env.clone(),
                        decl_name.clone(),
                    ) && lean_calls::lean::modifiers::is_protected(
                        env.clone(),
                        new_name.clone(),
                    ) {
                        let comps: Vec<Name> =
                            lean_calls::lean::data::name::components_rev(new_pfx.clone())
                                .iter()
                                .cloned()
                                .collect();
                        let pfx_comp_str = if comps.len() > 1 {
                            cat(vec![
                                s("at least the last component `"),
                                lean_calls::lean::message::of_name(comps[0].clone()),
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
                                lean_calls::lean::message::of_name(new_pfx.clone()),
                                s("` even when inside its namespace."),
                            ])),
                        );
                    }
                }
                if allow_suggestion && defeq {
                    let hint = lean_calls::lean::linter::deprecated::mk_deprecation_hint_q(
                        m,
                        decl_name.clone(),
                        new_name.clone(),
                    )?;
                    if let Some(h) = hint.get() {
                        msg = MessageData::compose(msg, h.clone());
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
    log_warning(m, tagged).map(|_| ())
}

/// Port entries of the deprecation linter.
pub mod entries {
    use super::*;

    /// `isDeprecated`.
    pub fn is_deprecated(
        env: lean_types::lean::environment::LeanEnvironment,
        decl_name: Name,
    ) -> bool {
        super::is_deprecated(&env, &decl_name)
    }
    /// `getDeprecatedNewName`.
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
    pub fn is_deprecation_warning(msg: MessageData) -> bool {
        super::is_deprecation_warning(&msg)
    }
    /// `checkDeprecated`.
    pub fn check_deprecated(m: &mut MetaM<'_>, decl_name: Name, allow_suggestion: bool) -> R<()> {
        super::check_deprecated(m, decl_name, allow_suggestion)
    }
}

#[allow(dead_code)]
fn _nat(n: usize) -> Nat {
    Nat::small(n)
}
