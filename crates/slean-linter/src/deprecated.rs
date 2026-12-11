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
                let defeq = are_types_reducibly_def_eq(m, &old_decl, &new_decl)?;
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
                                s(" x`)"),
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
                    if let Some(h) = mk_deprecation_hint_q(m, &decl_name, &new_name)? {
                        msg = MessageData::compose(msg, h);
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

// ----- `currentDate`, `mkSinceHint`, `areTypesReduciblyDefEq` and `mkDeprecationHint?`.

use lean_types::init::prelude::Syntax;

type IoError = lean_types::init::system::io_error::Error;
type PlainDate = lean_types::lean_std::time::date::plain_date::PlainDate;

lean_obj::import! {
    /// `Std.Time.PlainDate.now`: today in the local time zone.
    fn plain_date_now() -> Result<PlainDate, IoError> = "l_Std_Time_PlainDate_now";
    /// `Std.Time.Timestamp.now`.
    fn timestamp_now() -> Result<lean_types::lean_std::time::date_time::timestamp::Timestamp, IoError> =
        "lean_get_current_time";
    /// `Std.Time.DateTime.ofTimestamp tm rules`.
    fn date_time_of_timestamp(
        tm: lean_types::lean_std::time::date_time::timestamp::Timestamp,
        rules: lean_types::lean_std::time::zoned::zone_rules::ZoneRules,
    ) -> lean_types::lean_std::time::date_time::DateTime = "l_Std_Time_DateTime_ofTimestamp"(tm, rules);
    /// `Std.Time.DateTime.toPlainDate dt`.
    fn date_time_to_plain_date(dt: &lean_types::lean_std::time::date_time::DateTime) -> PlainDate =
        "l_Std_Time_DateTime_toPlainDate"(dt);
    /// `mkSinceHint._lam_0 since _`: the code action's title, `"Try this: " ++ since`.
    pap fn try_this_title_pap(since: LString) -> lean_obj::closure::Closure =
        "l_Lean_Linter_mkSinceHint___lam__0___boxed" / 2;
    /// `resolveGlobalName id enableLog` at `MetaM`, as this module's compiled code specializes it.
    fn resolve_global_name_m(
        m: &mut MetaM<'_>,
        id: Name,
        enable_log: bool,
    ) -> Result<lean_types::List<lean_types::Prod<Name, lean_types::List<LString>>>, Exception> =
        "l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalName_loop___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_182370376____hygCtx___hyg_2__spec__5_spec__11_spec__20_spec__26"(id, enable_log, m..4);
    /// `unresolveNameGlobalAvoidingLocals? n fullNames` at `MetaM`, as this module's compiled code
    /// specializes it.
    fn unresolve_name_global_avoiding_locals_q(
        m: &mut MetaM<'_>,
        n: Name,
        full_names: bool,
    ) -> Result<lean_types::Option<Name>, Exception> =
        "l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_182370376____hygCtx___hyg_2__spec__5"(n, full_names, m..4);
}

lean_obj::global! {
    /// `Std.Time.TimeZone.ZoneRules.UTC`.
    pub static ZONE_RULES_UTC: lean_types::lean_std::time::zoned::zone_rules::ZoneRules =
        "l_Std_Time_TimeZone_ZoneRules_UTC";
}

/// `currentDate` (private): today in the local time zone, in UTC when the zone is unavailable.
pub fn current_date() -> Result<PlainDate, IoError> {
    match plain_date_now() {
        Ok(d) => Ok(d),
        Err(_) => {
            let tm = timestamp_now()?;
            let dt = date_time_of_timestamp(tm, ZONE_RULES_UTC.get().clone());
            Ok(date_time_to_plain_date(&dt))
        }
    }
}

/// `MonadLift IO CoreM`: an IO error becomes `Exception.error ref (toString e)`.
fn lift_io<T>(c: &mut slean_core::rt::core_m::CoreM<'_>, r: Result<T, IoError>) -> R<T> {
    use slean_core::rt::core_m::CoreOps;
    r.map_err(|e| {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        let msg = lean_calls::lean::message::of_format(Format::text(
            lean_calls::init::system::io_error::to_string(e),
        ));
        Exception::error(c.ref_(), msg)
    })
}

/// A `MessageData.hint` suggestion: the text, its message, the code action's title, at `span`.
fn hint_suggestion(
    text: LString,
    message: Option<MessageData>,
    title: Option<Obj>,
    span: Option<Syntax>,
    diff_granularity: lean_types::lean::meta::hint::DiffGranularity,
) -> lean_types::lean::meta::hint::Suggestion {
    use lean_types::lean::meta::hint::{Suggestion, SuggestionApi};
    use lean_types::lean::meta::try_this::{SuggestionApi as _, SuggestionText, SuggestionTextApi};
    fn opt<T: lean_obj::Value>(o: Option<T>) -> lean_types::Option<T> {
        match o {
            Some(v) => lean_types::Option::some(v),
            None => lean_types::Option::none(),
        }
    }
    let try_this = lean_types::lean::meta::try_this::Suggestion::mk(
        SuggestionText::string(text),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        opt(message),
        opt(title),
    );
    Suggestion::mk(
        try_this,
        opt(span),
        lean_types::Option::none(),
        diff_granularity,
    )
}

/// `mkSinceHint stx`: a hint offering to append `(since := "<today>")` at the end of `stx`, or
/// nothing when `stx` has no position.
pub fn mk_since_hint(c: &mut slean_core::rt::core_m::CoreM<'_>, stx: Syntax) -> R<MessageData> {
    use lean_types::lean::syntax::{Range, RangeApi};
    let Some(insert_pos) = lean_calls::init::prelude::syntax_get_tail_pos_q(&stx, true)
        .get()
        .cloned()
    else {
        return Ok(lean_calls::lean::message::NIL.get().clone());
    };
    let date = lift_io(c, current_date())?;
    let since = format!(
        "(since := \"{}\")",
        lean_calls::lean_std::time::format::to_lean_date_string(date).as_str()
    );
    let since = LString::new(&since);
    let title = try_this_title_pap(since.clone());
    let msg = {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        lean_calls::lean::message::of_format(Format::text(since.clone()))
    };
    let span = slean_data::vocab::syntax::of_range(Range::mk(insert_pos.clone(), insert_pos), true);
    let sugg = hint_suggestion(
        LString::new(&format!(" {}", since.as_str())),
        Some(msg),
        Some(lean_obj::Value::into_obj(title)),
        Some(span),
        lean_types::lean::meta::hint::DiffGranularity::None,
    );
    slean_meta::hint::message_data_hint(
        c,
        s("Add the current date:"),
        &lean_obj::LArray::from_vec(vec![sugg]),
        Some(stx),
        lean_types::Option::none(),
        false,
    )
}

/// `areTypesReduciblyDefEq decl₁ decl₂` (private): the two types, over the same fresh universe
/// parameters, reducibly definitionally equal.
pub fn are_types_reducibly_def_eq(
    m: &mut MetaM<'_>,
    d1: &lean_types::lean::declaration::ConstantInfo,
    d2: &lean_types::lean::declaration::ConstantInfo,
) -> R<bool> {
    use slean_meta::basic::MetaOps;
    if lean_calls::lean::declaration::num_level_params(d1)
        != lean_calls::lean::declaration::num_level_params(d2)
    {
        return Ok(false);
    }
    let base = name(&["_deprecated"]);
    let levels: Vec<lean_types::lean::level::Level> =
        lean_calls::lean::declaration::level_params(d1)
            .iter()
            .enumerate()
            .map(|(i, _)| {
                lean_types::lean::level::Level::param(Name::num(base.clone(), Nat::small(i)))
            })
            .collect();
    let levels: lean_types::List<lean_types::lean::level::Level> =
        lean_types::ListApi::from_vec(levels);
    let t1 = slean_env::environment::instantiate_type_level_params(d1, levels.clone());
    let t2 = slean_env::environment::instantiate_type_level_params(d2, levels);
    m.with_reducible(|m| slean_meta::meta_basic::is_expr_def_eq_guarded(m, t1, t2))
}

/// `mkDeprecationHint? declName newName` (private): a hint replacing the reference (an identifier
/// written as `declName` and resolving to it alone) by `newName` as it can be written here.
pub fn mk_deprecation_hint_q(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    new_name: &Name,
) -> R<Option<MessageData>> {
    use lean_types::init::prelude::SyntaxView;
    use slean_core::rt::core_m::CoreOps;
    let r = m.inner_mut().ref_();
    let SyntaxView::Ident { val: written, .. } = r.view() else {
        return Ok(None);
    };
    let written = written.clone();
    if lean_calls::init::prelude::has_macro_scopes(&written) {
        return Ok(None);
    }
    if slean_data::vocab::syntax::get_range_q(&r, true)
        .get()
        .is_none()
    {
        return Ok(None);
    }
    let res = resolve_global_name_m(m, written, true)?;
    let only = res.iter().count() == 1
        && res
            .iter()
            .next()
            .is_some_and(|p| *p.fst() == *decl_name && p.snd().iter().next().is_none());
    if !only {
        return Ok(None);
    }
    let Some(replacement) = unresolve_name_global_avoiding_locals_q(m, new_name.clone(), false)?
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let text = lean_calls::init::data::to_string::name::to_string(replacement, true);
    let sugg = hint_suggestion(
        text,
        None,
        None,
        None,
        lean_types::lean::meta::hint::DiffGranularity::Auto,
    );
    let hint = slean_meta::hint::message_data_hint(
        m.inner_mut(),
        s("Replace the deprecated name:"),
        &lean_obj::LArray::from_vec(vec![sugg]),
        Some(r),
        lean_types::Option::none(),
        false,
    )?;
    Ok(Some(hint))
}

/// Port entries of `currentDate`, `mkSinceHint`, `areTypesReduciblyDefEq` and `mkDeprecationHint?`.
pub mod hint_entries {
    use super::*;

    /// `currentDate`.
    pub fn current_date() -> Result<PlainDate, IoError> {
        super::current_date()
    }
    /// `mkSinceHint._lam_0 since _`: `"Try this: " ++ since`.
    pub fn mk_since_hint_lam_0(since: &Obj, _x: &Obj) -> LString {
        let since: LString = lean_obj::Value::from_obj(since.clone());
        LString::new(&format!("Try this: {}", since.as_str()))
    }
    /// `mkSinceHint stx`.
    pub fn mk_since_hint(c: &mut slean_core::rt::core_m::CoreM<'_>, stx: Syntax) -> R<MessageData> {
        super::mk_since_hint(c, stx)
    }
    /// `areTypesReduciblyDefEq decl₁ decl₂`.
    pub fn are_types_reducibly_def_eq(
        m: &mut MetaM<'_>,
        d1: &lean_types::lean::declaration::ConstantInfo,
        d2: &lean_types::lean::declaration::ConstantInfo,
    ) -> R<bool> {
        super::are_types_reducibly_def_eq(m, d1, d2)
    }
    /// `mkDeprecationHint? declName newName`.
    pub fn mk_deprecation_hint_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
        new_name: Name,
    ) -> R<lean_types::Option<MessageData>> {
        Ok(
            match super::mk_deprecation_hint_q(m, &decl_name, &new_name)? {
                Some(h) => lean_types::Option::some(h),
                None => lean_types::Option::none(),
            },
        )
    }
}
