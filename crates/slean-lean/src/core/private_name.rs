//! Port of Lean v4.36.0's `src/Lean/PrivateName.lean` (Copyright Microsoft Corporation, Apache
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

/// `mkPrivateNameCore mainModule n := Name.mkNum (privateHeader ++ mainModule) 0 ++ n`; from v4.37
/// `Name.num (privateHeader.appendCore mainModule) 0 |>.appendCore n` (no macro-scope handling).
#[lean_obj::lean_export("Lean.mkPrivateNameCore")]
pub fn mk_private_name_core(main_module: Name, n: Name) -> Name {
    if slean_version::TARGET.minor() >= 37 {
        return append_core(
            Name::num(append_core(private_header(), &main_module), Nat::small(0)),
            &n,
        );
    }
    slean_init::core_data::init::prelude::name_append(
        Name::num(
            slean_init::core_data::init::prelude::name_append(private_header(), main_module),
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

/// `isPrivateName : Name → Bool`: some `str` prefix of `n` is `privateHeader`, a one-component
/// name, which holds exactly when `n`'s root component is the string `_private`. One walk to the
/// root decides it, instead of a `Name.beq` against `privateHeader` at every component (global
/// name resolution asks this of every name it looks up).
#[lean_obj::lean_export("Lean.isPrivateName", boxed)]
pub fn is_private_name(n: &Name) -> bool {
    if slean_version::TARGET.minor() >= 37 {
        return is_private_name_v4_37(n);
    }
    let mut n = n;
    loop {
        match n.view() {
            NameView::Str { pre, str } => {
                if is_header(pre, str) {
                    return true;
                }
                n = pre;
            }
            NameView::Num { pre, .. } => n = pre,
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

/// `privateToUserNameAux` (private in Lean).
#[lean_obj::lean_export("_private.Lean.PrivateName.0.Lean.privateToUserNameAux")]
pub fn private_to_user_name_aux(n: Name) -> Name {
    // version-diff 4.36..4.37 (V4_37): v4.37 only threads an erased `isPrivateName` proof through
    // the same computation (its C ABI changed, so ports-compat holds the export there).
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
    // version-diff 4.36..4.37 (V4_37): v4.37 only threads an erased `isPrivateName` proof through
    // the same computation (its C ABI changed, so ports-compat holds the export there).
    if is_private_name(&n) {
        LOption::some(private_to_user_name_aux(n))
    } else {
        LOption::none()
    }
}

/// `privateToUserName n`
#[lean_obj::lean_export("Lean.privateToUserName")]
pub fn private_to_user_name(n: Name) -> Name {
    // version-diff 4.36..4.37 (V4_37): v4.37 only threads an erased `isPrivateName` proof through
    // the same computation (its C ABI changed, so ports-compat holds the export there).
    if is_private_name(&n) {
        private_to_user_name_aux(n)
    } else {
        n
    }
}

/// `privatePrefixAux` (private in Lean).
#[lean_obj::lean_export("_private.Lean.PrivateName.0.Lean.privatePrefixAux", boxed)]
pub fn private_prefix_aux(n: &Name) -> Name {
    match n.view() {
        NameView::Str { pre, .. } => private_prefix_aux(pre),
        _ => n.clone(),
    }
}

/// `privatePrefix? n`; from v4.37 the first private prefix met walking up from `n`.
#[lean_obj::lean_export("Lean.privatePrefix?", boxed)]
pub fn private_prefix_q(n: &Name) -> LOption<Name> {
    if slean_version::TARGET.minor() >= 37 {
        let mut m = n;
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
    if is_private_name(n) {
        LOption::some(private_prefix_aux(n))
    } else {
        LOption::none()
    }
}

/// v4.37's `isPrivateName n`: some `num` component of `n` closes a private prefix
/// (`isPrivatePrefix`: `_private` then `str` components, then `0`), so `n` is
/// `mkPrivateNameCore mainModule userName` for a `mainModule` without number components.
fn is_private_name_v4_37(n: &Name) -> bool {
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

/// `Name.appendCore n m`: `m`'s components after `n`'s, macro scopes not handled.
fn append_core(n: Name, m: &Name) -> Name {
    match m.view() {
        NameView::Str { pre, str } => Name::str(append_core(n, pre), str.clone()),
        NameView::Num { pre, i } => Name::num(append_core(n, pre), i.clone()),
        _ => n,
    }
}
