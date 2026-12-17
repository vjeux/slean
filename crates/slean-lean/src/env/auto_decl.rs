//! Lean/AutoDecl.lean: `isAutoDeclOrPrivate_Internal`, and Lean/AddDecl.lean's private name-prefix
//! registration (`isNamespaceName`, `registerNamePrefixes`).

use crate::env::environment::{find_q, is_constructor};
use crate::env::namespace::register_namespace;
use crate::env::resolve_name::is_reserved_name;
use crate::env::structure::is_subobject_field_q;
use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

fn str_name(p: &Name, s: &str) -> Name {
    Name::str(p.clone(), LString::new(s))
}
fn is_induct(env: &LeanEnvironment, n: &Name) -> bool {
    matches!(
        find_q(env.clone(), n.clone(), false)
            .get()
            .map(|c| matches!(c.view(), ConstantInfoView::InductInfo { .. })),
        Some(true)
    )
}
fn is_auto(env: &LeanEnvironment, decl: &Name) -> bool {
    if slean_init::core_data::init::prelude::name_has_macro_scopes(decl)
        || crate::data::data::name::is_internal(decl)
    {
        return true;
    }
    if is_reserved_name(env.clone(), decl.clone()) {
        return true;
    }
    let NameView::Str { pre: n, str: s } = decl.view() else {
        return false;
    };
    if is_auto(env, n) {
        return true;
    }
    let s = s.as_str();
    if ["proof_", "match_", "unsafe_", "grind_"]
        .iter()
        .any(|p| s.starts_with(p))
    {
        return true;
    }
    if is_constructor(env.clone(), n.clone())
        && ["injEq", "inj", "sizeOf_spec", "elim", "noConfusion"].contains(&s)
    {
        return true;
    }
    if is_induct(env, n) {
        if s.starts_with("brecOn_") || s.starts_with("below_") {
            return true;
        }
        const SUFFIXES: [&str; 13] = [
            "casesOn",
            "recOn",
            "brecOn",
            "below",
            "ndrec",
            "ndrecOn",
            "noConfusionType",
            "noConfusion",
            "ofNat",
            "toCtorIdx",
            "ctorIdx",
            "ctorElim",
            "ctorElimType",
        ];
        if SUFFIXES.contains(&s) {
            return true;
        }
        if is_subobject_field_q(env.clone(), n.clone(), str_name(&Name::anonymous(), s))
            .get()
            .is_some()
        {
            return true;
        }
    }
    // Coinductive/inductive lattice-theoretic predicates.
    let functor = str_name(n, "_functor");
    if is_induct(env, &functor) {
        if s == "functor_unfold" || s == "casesOn" || s == "mutual" {
            return true;
        }
        if is_constructor(env.clone(), str_name(&functor, s)) {
            return true;
        }
    }
    false
}
/// `isAutoDeclOrPrivate_Internal decl`: a name the elaborator generates (hygienic, internal,
/// reserved, or an auxiliary of a constructor, inductive or lattice-theoretic predicate).
#[lean_obj::lean_export("Lean.isAutoDeclOrPrivate_Internal", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn is_auto_decl_or_private_internal(m: &mut CoreM<'_>, decl: Name) -> Result<bool, Exception> {
    let env = m.with_state(|s| s.env().clone());
    Ok(is_auto(&env, &decl))
}

/// `isNamespaceName n`: a string name on string components only.
#[lean_obj::lean_export("_private.Lean.AddDecl.0.Lean.isNamespaceName", boxed)]
pub fn is_namespace_name(n: &Name) -> bool {
    match n.view() {
        NameView::Str { pre, .. } => match pre.view() {
            NameView::Anonymous => true,
            _ => is_namespace_name(pre),
        },
        _ => false,
    }
}
/// `registerNamePrefixes env name`: each string prefix of the user-facing name registered as a
/// namespace, unless the last component starts with `_`.
#[lean_obj::lean_export("_private.Lean.AddDecl.0.Lean.registerNamePrefixes")]
pub fn register_name_prefixes(env: LeanEnvironment, name: Name) -> LeanEnvironment {
    let name = crate::core::private_name::private_to_user_name(name);
    let NameView::Str { str: s, .. } = name.view() else {
        return env;
    };
    if s.as_str().starts_with('_') {
        return env;
    }
    let mut env = env;
    let mut cur = name.clone();
    loop {
        let NameView::Str { pre: p, .. } = cur.view() else {
            return env;
        };
        if !is_namespace_name(p) {
            return env;
        }
        let p = p.clone();
        env = register_namespace(env, p.clone());
        cur = p;
    }
}

/// `List.elem s l` at `isAutoDeclOrPrivate_Internal` (its `String` specialization, Init's
/// `List.elem` with `String.decEq`): whether `l` contains `s`.
#[lean_obj::lean_export("List.elem._at_.Lean.isAutoDeclOrPrivate_Internal.spec_0", boxed)]
pub fn list_elem_string(s: &lean_obj::Obj, l: &lean_obj::Obj) -> u8 {
    use lean_obj::Value as _;
    use lean_types::ListApi as _;
    let s = LString::cast_ref(s).as_str();
    let l = <lean_types::List<LString> as lean_obj::Value>::cast_ref(l);
    u8::from(l.iter().any(|t| t.as_str() == s))
}
