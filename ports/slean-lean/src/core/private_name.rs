//! Port of Lean v4.37.0's `src/Lean/PrivateName.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): private names. A declaration `n` marked private in module `M` is named
//! `_private.M.0 ++ n`; `_private.M.0` is its private prefix.

use lean_obj::{LString, LeanLazy, Nat};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, NameView};
use lean_types::prelude::*;

static PRIVATE_HEADER: LeanLazy<Name> =
    LeanLazy::new(|| Name::str(Name::anonymous(), LString::new("_private")));

/// `privateHeader : Name := `_private`
#[lean_obj::lean_export("Lean.privateHeader", module = "Lean.PrivateName")]
pub fn private_header() -> Name {
    PRIVATE_HEADER.get().clone()
}

/// `mkPrivateNameCore mainModule n := Name.num (privateHeader.appendCore mainModule) 0 |>.appendCore n`
/// (no macro-scope handling).
#[lean_obj::lean_export("Lean.mkPrivateNameCore")]
pub fn mk_private_name_core(main_module: Name, n: Name) -> Name {
    use slean_init::core_data::init::prelude::name_append_core;
    name_append_core(
        &Name::num(
            name_append_core(&private_header(), main_module),
            Nat::small(0),
        ),
        n,
    )
}

/// Whether `n` is a one-component name `_private`, read off the view: `privateHeader`'s only
/// component, so `n == privateHeader` without a `Name.beq` call.
fn is_header(pre: &Name, s: &LString) -> bool {
    matches!(pre.view(), NameView::Anonymous) && s.as_bytes() == b"_private"
}

/// `isPrivateName n`: some `num` component of `n` closes a private prefix (`isPrivatePrefix`:
/// `_private`, then `str` components, then `0`), so `n` is `mkPrivateNameCore mainModule userName`
/// for a `mainModule` without number components.
#[lean_obj::lean_export("Lean.isPrivateName", boxed)]
pub fn is_private_name(n: &Name) -> bool {
    let mut n = n;
    loop {
        match n.view() {
            NameView::Str { pre, .. } => n = pre,
            NameView::Num { pre, .. } => {
                if is_private_prefix(n) {
                    return true;
                }
                n = pre;
            }
            _ => return false,
        }
    }
}

/// `isPrivatePrefix n`: whether `n` is of the form `_private.<module_name>.0`.
#[lean_obj::lean_export("Lean.isPrivatePrefix", boxed)]
pub fn is_private_prefix(n: &Name) -> bool {
    match n.view() {
        NameView::Num { pre, i } if i.is_zero() => is_private_prefix_go(pre),
        _ => false,
    }
}

/// `isPrivatePrefix.go`: `n` is `privateHeader` followed by `str` components only.
#[lean_obj::lean_export("_private.Lean.PrivateName.0.Lean.isPrivatePrefix.go", boxed)]
pub fn is_private_prefix_go(n: &Name) -> bool {
    let mut n = n;
    loop {
        match n.view() {
            NameView::Str { pre, str } => {
                if is_header(pre, str) {
                    return true;
                }
                n = pre;
            }
            _ => return false,
        }
    }
}

/// `privateToUserNameAux n h` (private in Lean; `h`, v4.37's proof that `n` is private, erased).
#[lean_obj::lean_export(
    "_private.Lean.PrivateName.0.Lean.privateToUserNameAux",
    erased = [1],
    red_arg(x0)
)]
pub fn private_to_user_name_aux(n: Name) -> Name {
    match n.view() {
        NameView::Str { pre, str } => Name::str(private_to_user_name_aux(pre.clone()), str.clone()),
        NameView::Num { pre, i } => {
            if is_private_prefix(&n) {
                Name::anonymous()
            } else {
                Name::num(private_to_user_name_aux(pre.clone()), i.clone())
            }
        }
        _ => Name::anonymous(),
    }
}

/// `privateToUserName? n`
#[lean_obj::lean_export("Lean.privateToUserName?")]
pub fn private_to_user_name_q(n: Name) -> LOption<Name> {
    if is_private_name(&n) {
        LOption::some(private_to_user_name_aux(n))
    } else {
        LOption::none()
    }
}

/// `privateToUserName n`
#[lean_obj::lean_export("Lean.privateToUserName")]
pub fn private_to_user_name(n: Name) -> Name {
    if is_private_name(&n) {
        private_to_user_name_aux(n)
    } else {
        n
    }
}

/// `privatePrefix? n`: the first private prefix met walking up from `n`, so that
/// `pfx.appendCore (privateToUserName n) = n`.
#[lean_obj::lean_export("Lean.privatePrefix?", types(x0 = "lean_types::init::prelude::Name"))]
pub fn private_prefix_q(n: impl std::borrow::Borrow<Name>) -> LOption<Name> {
    let mut m = n.borrow();
    loop {
        match m.view() {
            NameView::Str { pre, .. } => m = pre,
            NameView::Num { pre, .. } => {
                if is_private_prefix(m) {
                    return LOption::some(m.clone());
                }
                m = pre;
            }
            _ => return LOption::none(),
        }
    }
}
