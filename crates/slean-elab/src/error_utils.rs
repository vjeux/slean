//! Port of Lean v4.36.0's `src/Lean/Elab/ErrorUtils.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): English ordinals (`Nat.toOrdinal`), Oxford-comma lists (`List.toOxford`) and
//! plurals (`Nat.plural`) for error messages. Safe Rust over lean-types (SAFETY.md tier 3); calls
//! into compiled Lean go through lean-calls. The instances (`HasOxfordStrings`,
//! `HasPluralDefaults`) are the module's constants, built by its initializer from Lean's code.

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Append;
use lean_types::lean::elab::error_utils::{HasOxfordStrings, HasPluralDefaults};
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;

/// `Nat.toOrdinal : Nat -> String`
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

/// `instance : HasPluralDefaults MessageData`'s `plural`: `m!"{·}s"`.
pub fn plural_message_data(x: MessageData) -> MessageData {
    MessageData::compose(
        x,
        lean_calls::lean::message::string_to_message_data(LString::new("s")),
    )
}

/// `List.toOxford`'s entry: `Append α` is a structure of its one function.
pub fn to_oxford_entry(append: Append<Obj>, strs: HasOxfordStrings<Obj>, xs: List<Obj>) -> Obj {
    to_oxford(Closure::cast_ref(append.view()), &strs, &xs)
}

/// `Nat.plural`'s entry (the instance is only for the defaults, which the caller applied).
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
