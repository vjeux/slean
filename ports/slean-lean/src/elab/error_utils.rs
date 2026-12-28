//! Port of Lean v4.35.0's `src/Lean/Elab/ErrorUtils.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): English ordinals (`Nat.toOrdinal`), Oxford-comma lists (`List.toOxford`) and
//! plurals (`Nat.plural`) for error messages. Safe Rust over lean-types (SAFETY.md tier 3). The instances (`HasOxfordStrings`,
//! `HasPluralDefaults`) are the module's constants, built by its initializer from Lean's code.

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Append;
use lean_types::lean::elab::error_utils::{
    HasOxfordStrings, HasOxfordStringsApi, HasPluralDefaults,
};
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;

/// `Nat.toOrdinal : Nat -> String`
#[lean_obj::lean_export("_private.Lean.Elab.ErrorUtils.0.Nat.toOrdinal")]
pub fn to_ordinal(n: Nat) -> LString {
    let n = &n;
    const NAMES: [&str; 11] = [
        "zeroth", "first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth",
        "ninth", "tenth",
    ];
    if let Some(k) = n.to_u64().filter(|k| *k <= 10) {
        return LString::new(NAMES[k as usize]);
    }
    let m100 = n.modulo(&Nat::small(100)).to_u64().unwrap_or_default();
    let m10 = n.modulo(&Nat::small(10)).to_u64().unwrap_or_default();
    let suffix = if m100 > 10 && m100 < 20 {
        "th"
    } else if m10 == 2 {
        "nd"
    } else if m10 == 3 {
        "rd"
    } else {
        "th"
    };
    LString::new(&format!("{n}{suffix}"))
}

/// `List.toOxford [Append α] [HasOxfordStrings α] : List α -> α`, with `Append α`'s single
/// field, its `append` function, standing for the instance.
pub fn to_oxford<T: Value>(append: &Closure, strs: &HasOxfordStrings<T>, xs: &List<T>) -> T {
    let app = |a: T, b: T| T::from_obj(append.apply(vec![a.into_obj(), b.into_obj()]));
    let items: Vec<&T> = xs.iter().collect();
    match items.as_slice() {
        [] => strs.emp().clone(),
        [a] => (*a).clone(),
        [a, b] => app(app((*a).clone(), strs.and().clone()), (*b).clone()),
        [a, b, c] => app(
            app(
                app(app((*a).clone(), strs.comma().clone()), (*b).clone()),
                strs.comma_and().clone(),
            ),
            (*c).clone(),
        ),
        [a, ..] => {
            let lean_types::containers::ListView::Cons { tail: rest, .. } = xs.view() else {
                unreachable!("a non-empty list")
            };
            app(
                app((*a).clone(), strs.comma().clone()),
                to_oxford(append, strs, rest),
            )
        }
    }
}

/// `instance : HasPluralDefaults String`'s `plural`: `(· ++ "s")`.
pub fn plural_string(x: &LString) -> LString {
    LString::new(&format!("{}s", x.as_str()))
}

/// `"s"` as a message (the lambda's closed term).
static S_MESSAGE: lean_obj::LeanLazy<MessageData> = lean_obj::LeanLazy::new(|| {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new("s"))
});

/// `instance : HasPluralDefaults MessageData`'s `plural`: `m!"{·}s"`.
pub fn plural_message_data(x: MessageData) -> MessageData {
    MessageData::compose(x, S_MESSAGE.get().clone())
}

/// `count.plural` in a message, `one` whether `count` is 1: nothing, or an `s`.
pub fn plural_in_message(one: bool) -> MessageData {
    let singular = crate::lean_globals::lean::message::NIL.get().clone();
    match one {
        true => singular,
        false => plural_message_data(singular),
    }
}

/// `instance : HasOxfordStrings String`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.ErrorUtils.0.Lean.instHasOxfordStringsString",
    module = "Lean.Elab.ErrorUtils"
)]
pub fn inst_has_oxford_strings_string() -> HasOxfordStrings<LString> {
    use lean_types::lean::elab::error_utils::HasOxfordStringsApi;
    HasOxfordStrings::mk(
        LString::new(""),
        LString::new(" and "),
        LString::new(", "),
        LString::new(", and "),
    )
}

/// `instance : HasOxfordStrings MessageData`: each string as `MessageData.ofFormat (.text s)`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.ErrorUtils.0.Lean.instHasOxfordStringsMessageData",
    module = "Lean.Elab.ErrorUtils"
)]
pub fn inst_has_oxford_strings_message_data() -> HasOxfordStrings<MessageData> {
    use lean_types::lean::elab::error_utils::HasOxfordStringsApi;
    let m = |s: &str| {
        crate::data::vocab::message::of_format(lean_types::init::data::format::basic::Format::text(
            LString::new(s),
        ))
    };
    HasOxfordStrings::mk(m(""), m(" and "), m(", "), m(", and "))
}

/// `instance : HasPluralDefaults String`: `singular := ""`, `plural := (· ++ "s")`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.ErrorUtils.0.Lean.instHasPluralDefaultsString",
    module = "Lean.Elab.ErrorUtils"
)]
pub fn inst_has_plural_defaults_string() -> HasPluralDefaults<LString> {
    use lean_types::lean::elab::error_utils::HasPluralDefaultsApi;
    let plural = Closure::from_fn(1, |mut args| {
        plural_string(LString::cast_ref(&args.pop().expect("one argument"))).into_obj()
    });
    HasPluralDefaults::mk(LString::new(""), plural.into_obj())
}

/// `instance : HasPluralDefaults MessageData`: `singular := .nil`, `plural := m!"{·}s"`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.ErrorUtils.0.Lean.instHasPluralDefaultsMessageData",
    module = "Lean.Elab.ErrorUtils"
)]
pub fn inst_has_plural_defaults_message_data() -> HasPluralDefaults<MessageData> {
    use lean_types::lean::elab::error_utils::HasPluralDefaultsApi;
    let plural = Closure::from_fn(1, |mut args| {
        plural_message_data(MessageData::from_obj(args.pop().expect("one argument"))).into_obj()
    });
    HasPluralDefaults::mk(
        crate::lean_globals::lean::message::NIL.get().clone(),
        plural.into_obj(),
    )
}

/// `List.toOxford`'s entry: `Append α` is a structure of its one function.
#[lean_obj::lean_export("_private.Lean.Elab.ErrorUtils.0.List.toOxford", erased = [0], red_arg(x1, x2, x3))]
pub fn to_oxford_entry(append: Append<Obj>, strs: HasOxfordStrings<Obj>, xs: List<Obj>) -> Obj {
    to_oxford(Closure::cast_ref(append.view()), &strs, &xs)
}

/// `Nat.plural`'s entry (the instance is only for the defaults, which the caller applied).
#[lean_obj::lean_export("_private.Lean.Elab.ErrorUtils.0.Nat.plural", erased = [0], boxed, red_arg(x2 borrowed, x3 borrowed, x4 borrowed), red_arg_boxed)]
pub fn plural_entry(
    _inst: &HasPluralDefaults<Obj>,
    count: &Nat,
    singular: &Obj,
    plural_: &Obj,
) -> Obj {
    plural(count, singular, plural_)
}

/// `Nat.plural [HasPluralDefaults α] (count : Nat) (singular : α := ...) (plural : α := ...) : α`
/// (its `_redArg` form: the defaults are applied by the caller).
pub fn plural<T: Value>(count: &Nat, singular: &T, plural: &T) -> T {
    if count.to_u64() == Some(1) {
        singular.clone()
    } else {
        plural.clone()
    }
}
