//! Port of Lean v4.34.1's `src/Lean/Linter/Deprecated.lean` (`deprecatedAttr`'s `getParam`
//! callback).

use lean_obj::{LString, Obj};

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
/// for a null node of `n` arguments (taking child `j`), else invalid syntax.
fn opt_arg(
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

/// `deprecatedAttr`'s `getParam declName stx` (v4.34.1 `Lean/Linter/Deprecated.lean:34-48`).
pub fn deprecated_get_param(
    c: &mut crate::core::rt::core_m::CoreM<'_>,
    decl_name: Obj,
    stx: Obj,
) -> R<Obj> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Name, NameApi as _, Syntax, TSyntax};
    use lean_types::lean::linter::deprecated::{DeprecationEntry, DeprecationEntryApi as _};
    use lean_types::{Option as LOption, OptionApi as _};
    let decl_name = Name::from_obj(decl_name);
    let stx = Syntax::from_obj(stx);
    let kind = Name::str(
        Name::str(Name::anonymous(), LString::new("Lean")),
        LString::new("deprecated"),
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
    let Some(_type_changed_q) = opt_arg(&stx, 3, 1, 0) else {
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
        crate::env::extra_mod_uses::record_extra_mod_use_from_decl(c, new_name, false)?;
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
        crate::core::rt::log::log_warning(
            c,
            t(
                "`[deprecated]` attribute should specify the date or library version at which the deprecation was introduced, using `(since := \"...\")`",
            ),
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
