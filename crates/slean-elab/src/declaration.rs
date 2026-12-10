//! Port of Lean v4.36.0's `src/Lean/Elab/Declaration.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the syntax queries on declaration commands and `findCommonPrefix`. The command
//! elaborators and the quotation-built macros stay compiled for now.

use crate::options::name_of;
use lean_calls::init::prelude::get_arg;
use lean_obj::{HashEq, LArray, LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod};

fn arg(stx: &Syntax, i: u64) -> Syntax {
    get_arg(stx, &Nat::from_u64(i))
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

fn kind(stx: &Syntax) -> Name {
    lean_calls::init::prelude::get_kind(stx.clone())
}

fn cmd(s: &str) -> Name {
    name_of(&["Lean", "Parser", "Command", s])
}

static DECLARATION: LeanLazy<Name> = LeanLazy::new(|| cmd("declaration"));
static NAMED_DECL_KINDS: LeanLazy<LArray<Name>> = LeanLazy::new(|| {
    LArray::from_vec(
        [
            "abbrev",
            "definition",
            "theorem",
            "opaque",
            "axiom",
            "inductive",
            "classInductive",
            "structure",
        ]
        .iter()
        .map(|s| cmd(s))
        .collect(),
    )
});
static INSTANCE: LeanLazy<Name> = LeanLazy::new(|| cmd("instance"));
static PREAMBLE_KINDS: LeanLazy<LArray<Name>> = LeanLazy::new(|| {
    LArray::from_vec(
        ["variable", "universe", "check", "set_option", "open"]
            .iter()
            .map(|s| cmd(s))
            .collect(),
    )
});

/// `isNamedDecl stx`: a declaration that always has a name.
pub fn is_named_decl(stx: Syntax) -> bool {
    is_named_decl_ref(&stx)
}

fn is_named_decl_ref(stx: &Syntax) -> bool {
    if !lean_calls::init::prelude::is_of_kind(stx.clone(), DECLARATION.get()) {
        return false;
    }
    let k = kind(&arg(stx, 1));
    NAMED_DECL_KINDS.get().iter().any(|n| name_beq(&k, n))
}

/// `isInstanceDecl stx`: an `instance` declaration.
pub fn is_instance_decl(stx: Syntax) -> bool {
    is_instance_decl_ref(&stx)
}

fn is_instance_decl_ref(stx: &Syntax) -> bool {
    lean_calls::init::prelude::is_of_kind(stx.clone(), DECLARATION.get())
        && name_beq(&kind(&arg(stx, 1)), INSTANCE.get())
}

/// `getDeclName? stx`: the declared name, if the declaration has one.
pub fn get_decl_name_q(stx: Syntax) -> LOption<Name> {
    let stx = &stx;
    if is_named_decl_ref(stx) {
        let r = crate::decl_modifiers::expand_decl_id_core(&arg(&arg(stx, 1), 1));
        LOption::some(r.fst().clone())
    } else if is_instance_decl_ref(stx) {
        let opt_decl_id = arg(&arg(stx, 1), 3);
        if lean_calls::init::meta::defs::is_none(&opt_decl_id) {
            LOption::none()
        } else {
            let r = crate::decl_modifiers::expand_decl_id_core(&arg(&opt_decl_id, 0));
            LOption::some(r.fst().clone())
        }
    } else {
        LOption::none()
    }
}

/// `isMutualDefLike stx`: every element of the `mutual` block is definition-like.
pub fn is_mutual_def_like(stx: &Syntax) -> bool {
    lean_calls::init::prelude::get_args(&arg(stx, 1))
        .iter()
        .all(|elem| crate::def_view::is_def_like(arg(elem, 1)))
}

/// `isMutualPreambleCommand stx`: a command allowed before the declarations of a `mutual` block.
pub fn is_mutual_preamble_command(stx: Syntax) -> bool {
    let k = kind(&stx);
    PREAMBLE_KINDS.get().iter().any(|n| name_beq(&k, n))
}

/// `splitMutualPreamble elems`: the preamble commands and the rest, when there are both.
pub fn split_mutual_preamble(
    elems: LArray<Syntax>,
) -> LOption<Prod<LArray<Syntax>, LArray<Syntax>>> {
    split_mutual_preamble_loop(elems, Nat::from_u64(0))
}

/// `splitMutualPreamble.loop elems i`: the split at the first non-preamble command from `i`.
pub fn split_mutual_preamble_loop(
    elems: LArray<Syntax>,
    i: Nat,
) -> LOption<Prod<LArray<Syntax>, LArray<Syntax>>> {
    let v: Vec<Syntax> = elems.iter().cloned().collect();
    // An index past `usize` is past the array's end.
    let Some(mut i) = i.to_u64().and_then(|i| usize::try_from(i).ok()) else {
        return LOption::none();
    };
    while i < v.len() {
        if is_mutual_preamble_command(v[i].clone()) {
            i += 1;
        } else if i == 0 {
            return LOption::none();
        } else {
            return LOption::some(Prod::new(
                LArray::from_vec(v[..i].to_vec()),
                LArray::from_vec(v[i..].to_vec()),
            ));
        }
    }
    LOption::none()
}

/// `findCommonPrefix.findCommon as bs`: the common leading components, appended.
pub fn find_common_prefix_find_common(r#as: List<Name>, bs: &List<Name>) -> Name {
    let a: Vec<Name> = r#as.iter().cloned().collect();
    let b: Vec<Name> = bs.iter().cloned().collect();
    find_common(&a, &b)
}

fn find_common(a: &[Name], b: &[Name]) -> Name {
    match (a.split_first(), b.split_first()) {
        (Some((x, xs)), Some((y, ys))) if name_beq(x, y) => {
            lean_calls::init::prelude::name_append(x.clone(), find_common(xs, ys))
        }
        _ => Name::anonymous(),
    }
}

fn components(n: &Name) -> Vec<Name> {
    lean_calls::lean::data::name::components(n.clone())
        .iter()
        .cloned()
        .collect()
}

fn is_anonymous(n: &Name) -> bool {
    n.as_obj().unbox().is_some()
}

/// `findCommonPrefix.go n ns`: the common prefix of `n` and every name of `ns`.
pub fn find_common_prefix_go(n: Name, ns: List<Name>) -> Name {
    let mut n = n;
    for n2 in ns.iter() {
        if is_anonymous(&n) {
            return Name::anonymous();
        }
        n = find_common(&components(&n), &components(n2));
    }
    n
}

/// `findCommonPrefix ns`: the common namespace of the names.
pub fn find_common_prefix(ns: List<Name>) -> Name {
    let v: Vec<Name> = ns.iter().cloned().collect();
    match v.split_first() {
        None => Name::anonymous(),
        Some((first, rest)) => find_common_prefix_go(first.clone(), List::from_vec(rest.to_vec())),
    }
}

/// The `assert!` failure of `setDeclIdName`/`setDeclName`: Lean's panic message (printed) and the
/// default syntax as the result.
fn assertion_panic(decl: &str, line: u64, col: u64, msg: &str) -> Syntax {
    let msg = lean_calls::init::util::mk_panic_message_with_decl(
        &lean_obj::LString::new("Lean.Elab.Declaration"),
        &lean_obj::LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &lean_obj::LString::new(msg),
    );
    lean_calls::lean::elab::declaration::panic_at_set_decl_id_name(msg)
}

/// `setDeclIdName declId nameNew`: the declaration identifier with its name replaced (keeping the
/// head position and any universe parameters).
pub fn set_decl_id_name(decl_id: Syntax, name_new: Name) -> Syntax {
    use lean_types::ProdApi;
    let id = crate::decl_modifiers::expand_decl_id_core(&decl_id)
        .fst()
        .clone();
    if lean_calls::lean::data::name::is_prefix_of(&name_of(&["_root_"]), &id) {
        return assertion_panic(
            "_private.Lean.Elab.Declaration.0.Lean.Elab.Command.setDeclIdName",
            30,
            2,
            "assertion violation: !(`_root_).isPrefixOf id\n  ",
        );
    }
    let ident = Syntax::from_obj(lean_calls::init::meta::defs::lean_mk_ident(name_new).into_obj());
    let id_stx = lean_calls::init::meta::defs::set_info(
        lean_calls::init::prelude::get_head_info(&decl_id),
        ident,
    );
    if lean_calls::init::prelude::is_ident(&decl_id) {
        id_stx
    } else {
        lean_calls::init::syntax::set_arg(decl_id, &Nat::from_u64(0), id_stx)
    }
}

/// `setDeclName stx name`: the declaration with its name replaced (nameless instances unchanged).
pub fn set_decl_name(stx: Syntax, name: Name) -> Syntax {
    use lean_calls::init::syntax::set_arg;
    let n = |i: u64| Nat::from_u64(i);
    if is_named_decl(stx.clone()) {
        let s1 = get_arg(&stx, &n(1));
        let id = set_decl_id_name(get_arg(&s1, &n(1)), name);
        set_arg(stx, &n(1), set_arg(s1, &n(1), id))
    } else if is_instance_decl(stx.clone()) {
        let s1 = get_arg(&stx, &n(1));
        let s13 = get_arg(&s1, &n(3));
        if lean_calls::init::meta::defs::is_none(&s13) {
            return assertion_panic(
                "_private.Lean.Elab.Declaration.0.Lean.Elab.Command.setDeclName",
                81,
                4,
                "assertion violation: !stx[1][3].isNone\n    ",
            );
        }
        let id = set_decl_id_name(get_arg(&s13, &n(0)), name);
        set_arg(stx, &n(1), set_arg(s1, &n(3), set_arg(s13, &n(0), id)))
    } else {
        stx
    }
}
