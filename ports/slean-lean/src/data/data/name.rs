//! Lean/Data/Name.lean: operations on hierarchical names (lean-types' `Name` view).

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::data::ord::basic::Ordering as LOrdering;
use lean_types::init::prelude::{Inhabited, Name, NameApi, NameView};
use lean_types::prelude::*;
use slean_rt::containers::name;
use std::cmp::Ordering;

fn lean_ordering(o: Ordering) -> LOrdering {
    match o {
        Ordering::Less => LOrdering::Lt,
        Ordering::Equal => LOrdering::Eq,
        Ordering::Greater => LOrdering::Gt,
    }
}

/// `Name.beq`.
fn name_eq(a: &Name, b: &Name) -> bool {
    use slean_rt::containers::key::Key;
    a.key_eq(b)
}

/// `Name.hash` (anonymous hashes to 1723).
fn hash(n: &Name) -> u64 {
    match n.as_obj().unbox() {
        Some(_) => 1723,
        None => n.hash(),
    }
}

/// `hashEx n` (`lean_name_hash_exported`): `Name.hash`.
pub fn hash_ex(n: Name) -> u64 {
    hash(&n)
}

#[lean_obj::lean_export("Lean.Name.hashEx", symbol = "lean_name_hash_exported", boxed)]
pub fn hash_ex_export(n: &Name) -> u64 {
    hash(n)
}
/// `getPrefix n`.
#[lean_obj::lean_export("Lean.Name.getPrefix", boxed)]
pub fn get_prefix(n: &Name) -> Name {
    match n.view() {
        NameView::Anonymous => Name::anonymous(),
        NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre.clone(),
    }
}
/// `getString! n`.
#[lean_obj::lean_export("Lean.Name.getString!", boxed)]
pub fn get_string_bang(n: &Name) -> LString {
    match n.view() {
        NameView::Str { str, .. } => str.clone(),
        _ => lean_types::externs::init::prelude::panic_core(
            &Inhabited::mk(LString::new("")),
            LString::new(
                "PANIC at Lean.Name.getString! Lean.Data.Name:31:15: unreachable code has been reached",
            ),
        ),
    }
}
/// `getNumParts n`.
#[lean_obj::lean_export("Lean.Name.getNumParts", boxed)]
pub fn get_num_parts(n: &Name) -> Nat {
    let mut k = 0u64;
    let mut cur = n;
    loop {
        match cur.view() {
            NameView::Anonymous => return Nat::from_u64(k),
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => {
                k += 1;
                cur = pre;
            }
        }
    }
}
/// `updatePrefix n newP`.
#[lean_obj::lean_export("Lean.Name.updatePrefix")]
pub fn update_prefix(n: Name, new_p: Name) -> Name {
    match n.view() {
        NameView::Anonymous => Name::anonymous(),
        NameView::Str { str, .. } => Name::str(new_p, str.clone()),
        NameView::Num { i, .. } => Name::num(new_p, i.clone()),
    }
}
/// The components from the last one, each as an atomic name.
fn components_rev_vec(n: &Name) -> Vec<Name> {
    let mut out = Vec::new();
    let mut cur = n;
    loop {
        match cur.view() {
            NameView::Anonymous => return out,
            NameView::Str { pre, str } => {
                out.push(Name::str(Name::anonymous(), str.clone()));
                cur = pre;
            }
            NameView::Num { pre, i } => {
                out.push(Name::num(Name::anonymous(), i.clone()));
                cur = pre;
            }
        }
    }
}
/// `componentsRev n`.
#[lean_obj::lean_export("Lean.Name.componentsRev")]
pub fn components_rev(n: Name) -> List<Name> {
    List::from_vec(components_rev_vec(&n))
}
/// `components n`.
#[lean_obj::lean_export("Lean.Name.components")]
pub fn components(n: Name) -> List<Name> {
    let mut v = components_rev_vec(&n);
    v.reverse();
    List::from_vec(v)
}
/// `eqStr n s`: `n` is the atomic name `s`.
#[lean_obj::lean_export("Lean.Name.eqStr", boxed)]
pub fn eq_str(n: &Name, s: &LString) -> bool {
    match n.view() {
        NameView::Str { pre, str } => pre.as_obj().unbox().is_some() && str.as_str() == s.as_str(),
        _ => false,
    }
}
/// `isPrefixOf p n`.
#[lean_obj::lean_export("Lean.Name.isPrefixOf", boxed)]
pub fn is_prefix_of(p: &Name, n: &Name) -> bool {
    let mut cur = n;
    loop {
        if name_eq(p, cur) {
            return true;
        }
        match cur.view() {
            NameView::Anonymous => return false,
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => cur = pre,
        }
    }
}
/// `isSuffixOf n₁ n₂`.
#[lean_obj::lean_export("Lean.Name.isSuffixOf", boxed)]
pub fn is_suffix_of(a: &Name, b: &Name) -> bool {
    match (a.view(), b.view()) {
        (NameView::Anonymous, _) => true,
        (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 }) => {
            s1.as_str() == s2.as_str() && is_suffix_of(p1, p2)
        }
        (NameView::Num { pre: p1, i: i1 }, NameView::Num { pre: p2, i: i2 }) => {
            i1 == i2 && is_suffix_of(p1, p2)
        }
        _ => false,
    }
}
/// `cmp a b`.
#[lean_obj::lean_export("Lean.Name.cmp", boxed, ret_repr = u8)]
pub fn cmp(a: &Name, b: &Name) -> LOrdering {
    lean_ordering(name::cmp(a, b))
}
/// `lt x y`.
#[lean_obj::lean_export("Lean.Name.lt", boxed)]
pub fn lt(x: &Name, y: &Name) -> bool {
    name::cmp(x, y) == Ordering::Less
}
/// `quickCmpAux a b`.
#[lean_obj::lean_export("Lean.Name.quickCmpAux", boxed, ret_repr = u8)]
pub fn quick_cmp_aux(a: &Name, b: &Name) -> LOrdering {
    lean_ordering(name::quick_cmp_aux(a, b))
}
/// `quickLt n₁ n₂`.
#[lean_obj::lean_export("Lean.Name.quickLt", boxed)]
pub fn quick_lt(n1: &Name, n2: &Name) -> bool {
    name::quick_cmp(n1, n2) == Ordering::Less
}
/// The first character of a string is `_` (`String.front`, whose default is not `_`).
fn starts_underscore(s: &LString) -> bool {
    s.as_str().starts_with('_')
}
/// `isInternal n`.
#[lean_obj::lean_export("Lean.Name.isInternal", boxed)]
pub fn is_internal(n: &Name) -> bool {
    let mut cur = n;
    loop {
        match cur.view() {
            NameView::Str { pre, str } => {
                if starts_underscore(str) {
                    return true;
                }
                cur = pre;
            }
            NameView::Num { pre, .. } => cur = pre,
            NameView::Anonymous => return false,
        }
    }
}
/// `isInternalOrNum n`.
#[lean_obj::lean_export("Lean.Name.isInternalOrNum", boxed)]
pub fn is_internal_or_num(n: &Name) -> bool {
    let mut cur = n;
    loop {
        match cur.view() {
            NameView::Str { pre, str } => {
                if starts_underscore(str) {
                    return true;
                }
                cur = pre;
            }
            NameView::Num { .. } => return true,
            NameView::Anonymous => return false,
        }
    }
}
/// `isInternalDetail.matchPrefix s pre`: `s` starts with `pre`, then only digits and `_`.
fn match_prefix(s: &str, pre: &str) -> bool {
    s.strip_prefix(pre)
        .is_some_and(|rest| rest.chars().all(|c| c.is_ascii_digit() || c == '_'))
}
/// `isInternalDetail n`.
#[lean_obj::lean_export("Lean.Name.isInternalDetail", boxed)]
pub fn is_internal_detail(n: Name) -> bool {
    match n.view() {
        NameView::Str { pre, str } => {
            let s = str.as_str();
            s.starts_with('_')
                || match_prefix(s, "eq_")
                || match_prefix(s, "match_")
                || match_prefix(s, "proof_")
                || match_prefix(s, "omega_")
                || is_internal_or_num(pre)
        }
        NameView::Num { .. } => true,
        NameView::Anonymous => is_internal_or_num(&n),
    }
}
/// `isImplementationDetail n`.
#[lean_obj::lean_export("Lean.Name.isImplementationDetail", boxed)]
pub fn is_implementation_detail(n: &Name) -> bool {
    let mut cur = n;
    loop {
        match cur.view() {
            NameView::Str { pre, str } if pre.as_obj().unbox().is_some() => {
                return str.as_str().starts_with("__");
            }
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => cur = pre,
            NameView::Anonymous => return false,
        }
    }
}
/// `isAtomic n`.
#[lean_obj::lean_export("Lean.Name.isAtomic", boxed)]
pub fn is_atomic(n: &Name) -> bool {
    match n.view() {
        NameView::Anonymous => true,
        NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre.as_obj().unbox().is_some(),
    }
}
/// `isAnonymous n`.
#[lean_obj::lean_export("Lean.Name.isAnonymous", boxed)]
pub fn is_anonymous(n: &Name) -> bool {
    n.as_obj().unbox().is_some()
}
/// `isStr n`.
#[lean_obj::lean_export("Lean.Name.isStr", boxed)]
pub fn is_str(n: &Name) -> bool {
    matches!(n.view(), NameView::Str { .. })
}
/// `isNum n`.
#[lean_obj::lean_export("Lean.Name.isNum", boxed)]
pub fn is_num(n: &Name) -> bool {
    matches!(n.view(), NameView::Num { .. })
}
/// `anyS n f`: from the last string part.
#[lean_obj::lean_export("Lean.Name.anyS", boxed)]
pub fn any_s(n: Name, f: Obj) -> bool {
    let f = Closure::from_obj(f);
    let mut cur = &n;
    loop {
        match cur.view() {
            NameView::Str { pre, str } => {
                if f.apply1(str.clone().into_obj()).unbox() == Some(1) {
                    return true;
                }
                cur = pre;
            }
            NameView::Num { pre, .. } => cur = pre,
            NameView::Anonymous => return false,
        }
    }
}
/// `isMetaprogramming n`: the first component is `Lean`, or some component is `Tactic`,
/// `Linter`, `Simproc` or `Meta`.
#[lean_obj::lean_export("Lean.Name.isMetaprogramming", boxed)]
pub fn is_metaprogramming(n: Name) -> bool {
    let mut cs = components_rev_vec(&n);
    cs.reverse();
    let atom = |c: &Name, s: &str| match c.view() {
        NameView::Str { pre, str } => pre.as_obj().unbox().is_some() && str.as_str() == s,
        _ => false,
    };
    cs.first().is_some_and(|c| atom(c, "Lean"))
        || cs.iter().any(|c| {
            ["Tactic", "Linter", "Simproc", "Meta"]
                .iter()
                .any(|s| atom(c, s))
        })
}

/// `quickCmpImpl n₁ n₂` (private, `quickCmp`'s `@[implemented_by]`): pointer equality first,
/// then the hashes, then `quickCmpAux`.
#[lean_obj::lean_export("_private.Lean.Data.Name.0.Lean.Name.quickCmpImpl", boxed, ret_repr = u8)]
pub fn quick_cmp_impl(n1: &Name, n2: &Name) -> LOrdering {
    lean_ordering(name::quick_cmp(n1, n2))
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Name.instInhabitedRevComponentIterator", module = "Lean.Data.Name")] pub c_l_lean_name_instinhabitedrevcomponentiterator "Lean.Name.instInhabitedRevComponentIterator" = {
        let x_1 = boxed(0);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Name.instInhabitedRevComponentIterator.default", module = "Lean.Data.Name")] pub c_l_lean_name_instinhabitedrevcomponentiterator_default "Lean.Name.instInhabitedRevComponentIterator.default" = {
        let x_1 = boxed(0);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Name.instInhabitedComponentIterator", module = "Lean.Data.Name")] pub c_l_lean_name_instinhabitedcomponentiterator "Lean.Name.instInhabitedComponentIterator" = {
        let x_1 = c_l_lean_name_instinhabitedcomponentiterator_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_name_instinhabitedcomponentiterator_closed_0 "Lean.Name.instInhabitedComponentIterator._closed_0" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_name_instinhabitedcomponentiterator_closed_1 "Lean.Name.instInhabitedComponentIterator._closed_1" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_name_instinhabitedcomponentiterator_closed_0();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
}
