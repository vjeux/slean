//! Port of part of Lean v4.37.0's `src/Lean/Linter/Deprecated.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on lean-obj's safe API: the deprecation queries, the warning a
//! reference to a deprecated constant gets (`checkDeprecated`, `checkDeprecatedAt`, with the
//! replacement hints `mkReplacementHint` and `mkIdentHint`), `currentDate`, `mkSinceHint`,
//! `areTypesReduciblyDefEq`, and `Core.checkDeprecatedAtRef`'s setter. The `deprecated`
//! attribute's registration is in `deprecated_startup`, its lambdas in `deprecated_attr_lams`.

#![forbid(unsafe_code)]

use crate::core::rt::log::log_warning;
use crate::core::rt::names::name;
use crate::elab::print::cat;
use lean_obj::{LString, Nat, Obj};
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::deprecated::{DeprecationHint, DeprecationHintView};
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

fn of_const_name(n: &Name, full: bool) -> MessageData {
    crate::data::vocab::message_format::of_const_name_port(n.clone(), full)
}

fn note(msg: MessageData) -> MessageData {
    crate::data::vocab::message::message_note(msg)
}

/// `checkDeprecated declName hint`: the deprecation warning for a reference to a deprecated
/// constant at the current ref (with its replacement, how its type, namespace or visibility
/// differs, and the hint `hint` makes when the types agree), unless `linter.deprecated` is off.
/// Callers usually go through [`check_deprecated_at`], which respects `checkDeprecated`.
pub fn check_deprecated(m: &mut MetaM<'_>, decl_name: Name, hint: DeprecationHint) -> R<()> {
    use lean_types::lean::declaration::ConstantValApi;
    use lean_types::lean::linter::deprecated::DeprecationEntryApi;
    let lo = crate::core::rt::log::get_linter_options(m);
    if !crate::elab::linter::init::get_linter_value(
        crate::lean_globals::lean::linter::deprecated::DEPRECATED.get(),
        &lo,
    ) {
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
                let found_old = crate::env::environment::find_const_val_q(
                    env.clone(),
                    decl_name.clone(),
                    false,
                );
                let Some(old_decl) = found_old.get().cloned() else {
                    break 'build;
                };
                let found_new =
                    crate::env::environment::find_const_val_q(env.clone(), new_name.clone(), false);
                let Some(new_decl) = found_new.get().cloned() else {
                    break 'build;
                };
                let defeq = are_types_reducibly_def_eq(m, &old_decl, &new_decl)?;
                if !defeq {
                    msg = MessageData::compose(
                        msg,
                        note(cat(vec![
                            s("The updated constant has a different type:"),
                            crate::data::vocab::message_format::indent_expr_port(
                                new_decl.r#type().clone(),
                            ),
                            s("\ninstead of"),
                            crate::data::vocab::message_format::indent_expr_port(
                                old_decl.r#type().clone(),
                            ),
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
                if defeq {
                    match hint.view() {
                        DeprecationHintView::None => {}
                        DeprecationHintView::Ident => {
                            let h = mk_ident_hint(m, &decl_name, &new_name)?;
                            msg = MessageData::compose(msg, h);
                        }
                        DeprecationHintView::Custom { mk_ } => {
                            let h = <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(mk_)
                                .call(m, vec![lean_obj::Value::into_obj(new_name.clone())])
                                .map_err(Exception::from_obj)?;
                            msg = MessageData::compose(msg, MessageData::from_obj(h));
                        }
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
    pub fn check_deprecated(m: &mut MetaM<'_>, decl_name: Name, hint: DeprecationHint) -> R<()> {
        super::check_deprecated(m, decl_name, hint)
    }
    /// `checkDeprecatedAt`.
    #[lean_obj::lean_export("Lean.Linter.checkDeprecatedAt", boxed)]
    pub fn check_deprecated_at(
        m: &mut MetaM<'_>,
        r: &lean_types::init::prelude::Syntax,
        decl_name: Name,
        hint: DeprecationHint,
    ) -> R<()> {
        super::check_deprecated_at(m, r, &decl_name, hint)
    }
}

/// `withRef ref x` in `MetaM`.
fn with_ref_meta<T>(
    m: &mut MetaM<'_>,
    r: &lean_types::init::prelude::Syntax,
    f: impl FnOnce(&mut MetaM<'_>) -> T,
) -> T {
    use lean_types::lean::core_m::ContextApi as _;
    let core_ctx = m.inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|core| core.rebind(&core_ctx), f)
}

/// `checkDeprecatedAt ref declName hint`: [`check_deprecated`] at `ref`, unless deprecation checks
/// are off there (`Core.shouldCheckDeprecated`).
pub fn check_deprecated_at(
    m: &mut MetaM<'_>,
    r: &lean_types::init::prelude::Syntax,
    decl_name: &Name,
    hint: DeprecationHint,
) -> R<()> {
    with_ref_meta(m, r, |m| {
        if crate::env::core_m_ops::should_check_deprecated(m.inner(), r) {
            check_deprecated(m, decl_name.clone(), hint)
        } else {
            Ok(())
        }
    })
}

#[allow(dead_code)]
fn _nat(n: usize) -> Nat {
    Nat::small(n)
}

// ----- `mkListRemovalSuggestion`, `ownerType?` and `checkDeprecatedAutomationAttr`.

/// `mkListRemovalSuggestion whole elems i`: a suggestion that removes `elems[i]` from the list
/// `elems` in the source of `whole`, with the separator after it (before it, for the last
/// element); for the only element, one that removes `whole`. `none` when any of the syntax has no
/// position in the current file.
pub fn mk_list_removal_suggestion(
    c: &mut lean_types::monad::CoreM<'_>,
    whole: &Syntax,
    elems: &lean_obj::LArray<Syntax>,
    i: &Nat,
) -> R<Option<lean_types::lean::meta::hint::Suggestion>> {
    use lean_types::init::prelude::PosRawApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    let source = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        use lean_types::lean::data::position::FileMapApi as _;
        c.ctx().to_cold().file_map().source().clone()
    };
    // Syntax that a metaprogram parsed from a string has positions in that string, not in the file
    let same_source =
        match slean_init::core_data::init::meta::defs::syntax_get_substring_q(whole, true, true)
            .get()
        {
            Some(ss) => {
                use lean_types::init::prelude::SubstringRawApi as _;
                ss.str().as_str() == source.as_str()
            }
            None => false,
        };
    if !same_source {
        return Ok(None);
    }
    let Some(range) = crate::data::vocab::syntax::get_range_q(whole, true)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let mut ranges = Vec::with_capacity(elems.len());
    for e in elems.iter() {
        match crate::data::vocab::syntax::get_range_q(e, true).get() {
            Some(r) => ranges.push(r.clone()),
            None => return Ok(None),
        }
    }
    let Some(i) = i.to_u64().and_then(|i| usize::try_from(i).ok()) else {
        return Ok(None);
    };
    let Some(elem) = ranges.get(i) else {
        return Ok(None);
    };
    let suggestion = |text: LString| {
        hint_suggestion(
            text,
            None,
            None,
            Some(whole.clone()),
            lean_types::lean::meta::hint::DiffGranularity::Auto,
        )
    };
    if ranges.len() == 1 {
        return Ok(Some(suggestion(LString::new(""))));
    }
    let (cut_start, cut_stop) = match ranges.get(i + 1) {
        Some(next) => (elem.start().clone(), next.start().clone()),
        None => (ranges[i - 1].stop().clone(), elem.stop().clone()),
    };
    let before =
        slean_rt::string::utf8_extract(&source, range.start().byte_idx(), cut_start.byte_idx());
    let after =
        slean_rt::string::utf8_extract(&source, cut_stop.byte_idx(), range.stop().byte_idx());
    let text = LString::new(&format!("{}{}", before.as_str(), after.as_str()));
    Ok(Some(suggestion(text)))
}

/// `ownerType? env declName` (private): the inductive type `declName` is a constructor,
/// projection or parent projection of, if any.
pub fn owner_type_q(
    env: &lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
) -> Option<Name> {
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
    use lean_types::lean::environment::{AsyncConstantInfoApi as _, ConstantKind};
    use lean_types::lean::proj_fns::ProjectionFunctionInfoApi as _;
    use lean_types::lean::structure::{StructureInfoApi as _, StructureParentInfoApi as _};
    let ctor_name = crate::core::proj_fns::get_projection_fn_info_q(env.clone(), decl_name.clone())
        .get()
        .map(|info| info.ctor_name().clone())
        .unwrap_or_else(|| decl_name.clone());
    // `find?` would wait for the body of a definition that is still being elaborated
    if let Some(c) = crate::env::environment::find_async_q(env.clone(), ctor_name, false)
        .get()
        .cloned()
        && matches!(c.kind(), ConstantKind::Ctor)
        && let ConstantInfoView::CtorInfo { val } =
            crate::env::environment::aci_to_constant_info(c).view()
    {
        return Some(val.induct().clone());
    }
    let struct_name = crate::data::data::name::get_prefix(decl_name);
    let info = crate::env::structure::get_structure_info_q(env.clone(), struct_name.clone())
        .get()
        .cloned()?;
    if !info
        .parent_info()
        .iter()
        .any(|parent| parent.proj_fn() == decl_name)
    {
        return None;
    }
    Some(struct_name)
}

/// `checkDeprecatedAutomationAttr ref declName attrName removal?`: the warning that `declName` is
/// deprecated but tagged with the automation attribute `attrName` at `ref` (automation uses it
/// without a deprecation warning), with `removal?` offered as the hint, unless automation only
/// uses it on terms that mention a deprecated declaration.
pub fn check_deprecated_automation_attr(
    m: &mut MetaM<'_>,
    r: &Syntax,
    decl_name: &Name,
    attr_name: &Name,
    removal_q: Option<lean_types::lean::meta::hint::Suggestion>,
) -> R<()> {
    use lean_types::init::prelude::SourceInfoView;
    with_ref_meta(m, r, |m| {
        let lo = crate::core::rt::log::get_linter_options(m);
        let options = &crate::lean_globals::lean::linter::deprecated::DEPRECATED;
        if !crate::elab::linter::init::get_linter_value(options.get(), &lo) {
            return Ok(());
        }
        let automation_attr =
            &crate::lean_globals::lean::linter::deprecated::LINTER_DEPRECATED_AUTOMATION_ATTR;
        let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
        if !crate::data::data::options::get(&opts, automation_attr.get()) {
            return Ok(());
        }
        // Not `Core.shouldCheckDeprecated`, which is disabled in the declaration being deprecated
        if !matches!(
            slean_init::core_data::init::prelude::syntax_get_head_info(r).view(),
            SourceInfoView::Original { .. }
        ) {
            return Ok(());
        }
        let env = m.inner().with_state(|s| {
            use lean_types::lean::core_m::StateApi as _;
            s.env().clone()
        });
        if !is_deprecated(&env, decl_name) {
            return Ok(());
        }
        // If automation only uses `declName` on terms that mention a deprecated declaration, those
        // uses go away when that declaration is removed. This holds even for instances, whose use
        // is not reported, and for the constructors and projections of a deprecated type.
        let p = lean_obj::closure::Closure::from_fn_with(
            vec![lean_obj::Value::into_obj(env.clone())],
            1,
            |caps, args| {
                let env =
                    <lean_types::lean::environment::LeanEnvironment as lean_obj::Value>::cast_ref(
                        &caps[0],
                    );
                let n = Name::from_obj(args.into_iter().next().expect("a name"));
                let r = is_deprecated(env, &n)
                    || owner_type_q(env, &n).is_some_and(|t| is_deprecated(env, &t));
                Obj::boxed(usize::from(r))
            },
        );
        let is_guarded = lean_obj::except::try_catch(
            m,
            |m| {
                crate::env::attributes::is_automation_attr_guarded_by(
                    m.inner_mut(),
                    attr_name,
                    lean_obj::Value::into_obj(p),
                    decl_name.clone(),
                    r.clone(),
                )
            },
            |_, _| Ok(false),
        )?;
        if is_guarded {
            return Ok(());
        }
        let hint = match removal_q {
            Some(removal) => crate::meta::hint::message_data_hint(
                m.inner_mut(),
                s("Remove the attribute:"),
                &lean_obj::LArray::from_vec(vec![removal]),
                None,
                lean_types::Option::none(),
                false,
            )?,
            None => crate::lean_globals::lean::message::NIL.get().clone(),
        };
        let msg = MessageData::compose(
            MessageData::compose(
                cat(vec![
                    s("`"),
                    of_const_name(decl_name, true),
                    s("` is deprecated, but the `["),
                    crate::data::vocab::message::message_of_name(attr_name.clone()),
                    s("]` attribute lets automation use it without a deprecation warning"),
                ]),
                hint,
            ),
            note(cat(vec![
                s(
                    "Removing the attribute may break proofs that rely on it. If it needs to be kept for now, this warning can be disabled with `set_option ",
                ),
                crate::data::vocab::message::message_of_name(automation_attr.get().name().clone()),
                s(" false in`"),
            ])),
        );
        log_warning(m, msg)
    })
}

/// Port entries of the automation-attribute check.
pub mod automation_entries {
    use super::*;

    /// `mkListRemovalSuggestion whole elems i`.
    #[lean_obj::lean_export(
        "Lean.Linter.mkListRemovalSuggestion",
        boxed,
        red_arg(x0, x1, x2 borrowed, x3 borrowed, void),
        red_arg_boxed
    )]
    pub fn mk_list_removal_suggestion(
        c: &mut lean_types::monad::CoreM<'_>,
        whole: Syntax,
        elems: lean_obj::LArray<Syntax>,
        i: &Nat,
    ) -> R<lean_types::Option<lean_types::lean::meta::hint::Suggestion>> {
        super::mk_list_removal_suggestion(c, &whole, &elems, i).map(lean_types::Option::from_option)
    }
    /// `ownerType? env declName` (private).
    #[lean_obj::lean_export("_private.Lean.Linter.Deprecated.0.Lean.Linter.ownerType?")]
    pub fn owner_type_q(
        env: lean_types::lean::environment::LeanEnvironment,
        decl_name: Name,
    ) -> lean_types::Option<Name> {
        lean_types::Option::from_option(super::owner_type_q(&env, &decl_name))
    }
    /// `checkDeprecatedAutomationAttr ref declName attrName removal?`.
    #[lean_obj::lean_export("Lean.Linter.checkDeprecatedAutomationAttr", boxed)]
    pub fn check_deprecated_automation_attr(
        m: &mut MetaM<'_>,
        r: Syntax,
        decl_name: Name,
        attr_name: Name,
        removal_q: lean_types::Option<lean_types::lean::meta::hint::Suggestion>,
    ) -> R<()> {
        super::check_deprecated_automation_attr(
            m,
            &r,
            &decl_name,
            &attr_name,
            removal_q.get().cloned(),
        )
    }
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
}

/// `mkSinceHint._lam_0 since _`: the code action's title, `"Try this: " ++ since`.
fn try_this_title_pap(since: LString) -> lean_obj::closure::Closure {
    {
        lean_obj::import! {
            pap fn p(since: LString) -> lean_obj::closure::Closure =
                "l_Lean_Linter_mkSinceHint___lam__0___boxed" / 2;
        }
        p(since)
    }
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
fn lift_io<T>(c: &mut crate::core::rt::core_m::CoreM<'_>, r: Result<T, IoError>) -> R<T> {
    use crate::core::rt::core_m::CoreOps;
    r.map_err(|e| {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        let msg = crate::data::vocab::message::message_of_format(Format::text(
            slean_init::system::init::system::io_error::to_string(e),
        ));
        Exception::error(c.ref_(), msg)
    })
}

/// A `MessageData.hint` suggestion: the text, its message, the code action's title, at `span`.
pub(crate) fn hint_suggestion(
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
pub fn mk_since_hint(c: &mut crate::core::rt::core_m::CoreM<'_>, stx: Syntax) -> R<MessageData> {
    use lean_types::lean::syntax::{Range, RangeApi};
    let Some(insert_pos) = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(&stx, true)
        .get()
        .cloned()
    else {
        return Ok(crate::lean_globals::lean::message::NIL.get().clone());
    };
    let date = lift_io(c, current_date())?;
    let since = format!(
        "(since := \"{}\")",
        slean_init::system::lean_std::time::format::to_lean_date_string(date).as_str()
    );
    let since = LString::new(&since);
    let title = try_this_title_pap(since.clone());
    let msg = {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        crate::data::vocab::message::message_of_format(Format::text(since.clone()))
    };
    let span =
        crate::data::vocab::syntax::of_range(Range::mk(insert_pos.clone(), insert_pos), true);
    let sugg = hint_suggestion(
        LString::new(&format!(" {}", since.as_str())),
        Some(msg),
        Some(lean_obj::Value::into_obj(title)),
        Some(span),
        lean_types::lean::meta::hint::DiffGranularity::None,
    );
    crate::meta::hint::message_data_hint(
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
    d1: &lean_types::lean::declaration::ConstantVal,
    d2: &lean_types::lean::declaration::ConstantVal,
) -> R<bool> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::declaration::ConstantValApi;
    if d1.level_params().iter().count() != d2.level_params().iter().count() {
        return Ok(false);
    }
    let base = name(&["_deprecated"]);
    let levels: Vec<lean_types::lean::level::Level> = d1
        .level_params()
        .iter()
        .enumerate()
        .map(|(i, _)| lean_types::lean::level::Level::param(Name::num(base.clone(), Nat::small(i))))
        .collect();
    let levels: lean_types::List<lean_types::lean::level::Level> =
        lean_types::ListApi::from_vec(levels);
    let t1 = crate::env::environment::instantiate_val_type(d1, &levels);
    let t2 = crate::env::environment::instantiate_val_type(d2, &levels);
    m.with_reducible(|m| crate::meta::meta_basic::is_expr_def_eq_guarded(m, t1, t2))
}

/// `mkReplacementHint ref replacement`: a hint offering to replace `ref` by `replacement`, or
/// nothing when `ref` has no source position.
pub fn mk_replacement_hint(m: &mut MetaM<'_>, r: &Syntax, replacement: LString) -> R<MessageData> {
    if crate::data::vocab::syntax::get_range_q(r, true)
        .get()
        .is_none()
    {
        return Ok(crate::lean_globals::lean::message::NIL.get().clone());
    }
    let sugg = hint_suggestion(
        replacement,
        None,
        None,
        None,
        lean_types::lean::meta::hint::DiffGranularity::Auto,
    );
    crate::meta::hint::message_data_hint(
        m.inner_mut(),
        crate::core::rt::message::of_str("Replace the deprecated name:"),
        &lean_obj::LArray::from_vec(vec![sugg]),
        Some(r.clone()),
        lean_types::Option::none(),
        false,
    )
}

/// The `.custom` hint maker of a reference `r` to `const_name` by its last component
/// (`checkDeprecatedField`'s, `ConfigItem.addConstInfo`'s, `normalizeField`'s and
/// `checkDeprecatedInNamespace`'s lambdas): given the replacement's name, a hint replacing `r` by
/// `pfx` and the replacement's last component when it is in the same namespace, else nothing.
pub fn same_namespace_field_hint(
    r: &Syntax,
    const_name: &Name,
    pfx: &str,
) -> lean_obj::closure::Closure {
    let caps = vec![
        lean_obj::Value::into_obj(const_name.clone()),
        lean_obj::Value::into_obj(r.clone()),
        lean_obj::Value::into_obj(LString::new(pfx)),
    ];
    lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        1,
        |m, caps, args| {
            let const_name = <Name as lean_obj::Value>::cast_ref(&caps[0]);
            let r = <Syntax as lean_obj::Value>::cast_ref(&caps[1]);
            let pfx = <LString as lean_obj::Value>::cast_ref(&caps[2]);
            let new_name = Name::from_obj(args[0].clone());
            let msg = if crate::data::data::name::get_prefix(&new_name)
                == crate::data::data::name::get_prefix(const_name)
            {
                let last = crate::data::data::name::get_string_bang(&new_name);
                mk_replacement_hint(
                    m,
                    r,
                    LString::new(&format!("{}{}", pfx.as_str(), last.as_str())),
                )
            } else {
                Ok(crate::lean_globals::lean::message::NIL.get().clone())
            };
            msg.map(lean_obj::Value::into_obj)
                .map_err(lean_obj::Value::into_obj)
        },
    )
}

/// `mkIdentHint declName newName`: `DeprecationHint.ident`'s hint, offering to replace the current
/// ref, an identifier written as a name that resolves to `declName` alone, by the shortest name
/// that resolves to `newName`; nothing otherwise.
pub fn mk_ident_hint(m: &mut MetaM<'_>, decl_name: &Name, new_name: &Name) -> R<MessageData> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::init::prelude::SyntaxView;
    let nil = || crate::lean_globals::lean::message::NIL.get().clone();
    let r = m.inner_mut().ref_();
    let SyntaxView::Ident { val: written, .. } = r.view() else {
        return Ok(nil());
    };
    let written = written.clone();
    if slean_init::core_data::init::prelude::name_has_macro_scopes(&written) {
        return Ok(nil());
    }
    let res = crate::env::resolve_name::direct::resolve_global_name(m, &written, true)?;
    let only = res.iter().count() == 1
        && res
            .iter()
            .next()
            .is_some_and(|p| *p.fst() == *decl_name && p.snd().iter().next().is_none());
    if !only {
        return Ok(nil());
    }
    let Some(replacement) =
        crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals_q(
            m, new_name, false,
        )?
    else {
        return Ok(nil());
    };
    let text =
        slean_init::core_data::init::data::to_string::name::name_to_string(replacement, true);
    mk_replacement_hint(m, &r, text)
}

/// Port entries of `currentDate`, `mkSinceHint`, `areTypesReduciblyDefEq`, `mkReplacementHint`
/// and `mkIdentHint`.
pub mod hint_entries {
    use super::*;

    /// `currentDate`.
    #[lean_obj::lean_export("_private.Lean.Linter.Deprecated.0.Lean.Linter.currentDate", io, boxed)]
    pub fn current_date() -> Result<PlainDate, IoError> {
        super::current_date()
    }
    /// `mkSinceHint._lam_0 since _`: `"Try this: " ++ since`.
    #[lean_obj::lean_export("Lean.Linter.mkSinceHint._lam_0", boxed)]
    pub fn mk_since_hint_lam_0(since: &Obj, _x: &Obj) -> LString {
        let since: LString = lean_obj::Value::from_obj(since.clone());
        LString::new(&format!("Try this: {}", since.as_str()))
    }
    /// `mkSinceHint stx`.
    #[lean_obj::lean_export("Lean.Linter.mkSinceHint", boxed)]
    pub fn mk_since_hint(
        c: &mut crate::core::rt::core_m::CoreM<'_>,
        stx: Syntax,
    ) -> R<MessageData> {
        super::mk_since_hint(c, stx)
    }
    /// `areTypesReduciblyDefEq decl₁ decl₂`.
    #[lean_obj::lean_export(
        "_private.Lean.Linter.Deprecated.0.Lean.Linter.areTypesReduciblyDefEq",
        boxed
    )]
    pub fn are_types_reducibly_def_eq(
        m: &mut MetaM<'_>,
        d1: &lean_types::lean::declaration::ConstantVal,
        d2: &lean_types::lean::declaration::ConstantVal,
    ) -> R<bool> {
        super::are_types_reducibly_def_eq(m, d1, d2)
    }
    /// `mkReplacementHint ref replacement`.
    #[lean_obj::lean_export("Lean.Linter.mkReplacementHint", boxed, red_arg(x0, x1, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn mk_replacement_hint(
        m: &mut MetaM<'_>,
        r: Syntax,
        replacement: LString,
    ) -> R<MessageData> {
        super::mk_replacement_hint(m, &r, replacement)
    }
    /// `mkIdentHint declName newName`.
    #[lean_obj::lean_export("Lean.Linter.mkIdentHint", boxed)]
    pub fn mk_ident_hint(m: &mut MetaM<'_>, decl_name: Name, new_name: Name) -> R<MessageData> {
        super::mk_ident_hint(m, &decl_name, &new_name)
    }
}

/// `builtin_initialize Core.checkDeprecatedAtRef.set fun ref declName => (checkDeprecatedAt ref
/// declName).run'`: its `initFn`, the ref set to `initFn._lam_0`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Deprecated.0.Lean.Linter.initFn._@.Lean.Linter.Deprecated.3091180067._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_set_check_deprecated_at_ref() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    lean_obj::import! {
        pap fn lam_0_pap(empty: Obj) -> lean_obj::closure::Closure =
            "l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed" / 6;
    }
    let r = lean_obj::monad::LeanRef::<Obj>::new(
        crate::env::core_m_startup::CHECK_DEPRECATED_AT_REF
            .get()
            .clone(),
    )
    .expect("checkDeprecatedAtRef: an IO.Ref");
    // The compiled closure captures the empty name set its `MetaM.run'` context starts from.
    r.set(lean_obj::Shared::new(lam_0_pap(Obj::boxed(1)).into_obj()).into_inner());
    Ok(Obj::boxed(0))
}

/// `Core.checkDeprecatedAtRef`'s value (`initFn._lam_0`): `(checkDeprecatedAt ref declName).run'`,
/// with the default hint, from `MetaM`'s default context and state.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Deprecated.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.Deprecated.3091180067._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_check_deprecated_at_ref_value(
    c: &mut crate::core::rt::core_m::CoreM<'_>,
    _empty: Obj,
    r: &Syntax,
    decl_name: Name,
) -> R<()> {
    crate::elab_decl::util::run_meta_default(c, |m| {
        check_deprecated_at(m, r, &decl_name, DeprecationHint::ident())
    })
}
