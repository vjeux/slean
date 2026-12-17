//! Port of Lake's `Lake.Util.Name` (`src/lake/Lake/Util/Name.lean`): name helpers, the empty name
//! maps, and `Name.quoteFrom`. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::List;
use lean_types::containers::{ListApi, OptionApi};
use lean_types::init::prelude::{Name, NameApi, NameView, SourceInfo, Syntax, TSyntax};

/// `Lake.Name.eraseHead`: the name without its first component.
#[lean_obj::lean_export("Lake.Name.eraseHead")]
pub fn erase_head(n: Name) -> Name {
    let rest = match n.view() {
        NameView::Anonymous => return n,
        NameView::Str { pre, str } => {
            if matches!(pre.view(), NameView::Anonymous) {
                return Name::anonymous();
            }
            (pre.clone(), Ok(str.clone()))
        }
        NameView::Num { pre, i } => {
            if matches!(pre.view(), NameView::Anonymous) {
                return Name::anonymous();
            }
            (pre.clone(), Err(i.clone()))
        }
    };
    let (pre, last) = rest;
    let pre = erase_head(pre);
    // not a Lean exception: a string component (`Ok`) or a numeric one.
    match last {
        Ok(s) => Name::str(pre, s),
        Err(i) => Name::num(pre, i),
    }
}

/// An empty `Std.TreeMap` (`.leaf`).
fn empty_tree() -> Obj {
    Obj::boxed(1)
}

/// `Lake.NameMap.empty`.
#[lean_obj::lean_export("Lake.NameMap.empty", erased = [0])]
pub fn name_map_empty() -> Obj {
    empty_tree()
}

/// `Lake.DNameMap.empty`.
#[lean_obj::lean_export("Lake.DNameMap.empty", erased = [0])]
pub fn dname_map_empty() -> Obj {
    empty_tree()
}

/// `RBArray.empty`: an empty tree map and an empty array.
fn rb_array_empty() -> Obj {
    Obj::new_ctor(0, [empty_tree(), LArray::<Obj>::new().into_obj()], 0).finish()
}

/// `Lake.stringToLegalOrSimpleName s`: `s.toName`, or `Name.mkSimple s` when that is anonymous.
#[lean_obj::lean_export("Lake.stringToLegalOrSimpleName")]
pub fn string_to_legal_or_simple_name(s: LString) -> Name {
    let n = slean_init::core_data::init::meta::defs::string_to_name(s.clone());
    if matches!(n.view(), NameView::Anonymous) {
        Name::str(Name::anonymous(), s)
    } else {
        n
    }
}

/// `Lake.Name.quoteFrom ref n canonical`: `quote n` with the head and tail info of `ref`, whose
/// head info is made from `ref` with `canonical`. `quote n` (Init/Meta/Defs.lean's `Quote Name`)
/// is a name literal when every part can be escaped, else `quoteNameMk n`.
#[lean_obj::lean_export("Lake.Name.quoteFrom", boxed)]
pub fn quote_from(r: Syntax, n: Name, canonical: bool) -> TSyntax {
    let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, canonical);
    let r = slean_init::core_data::init::meta::defs::syntax_set_head_info(r, info);
    let parts =
        slean_init::core_data::init::meta::defs::get_escaped_name_parts_q(List::nil(), n.clone());
    let q: Syntax = match parts.get() {
        None => {
            Syntax::from_obj(slean_init::core_data::init::meta::defs::quote_name_mk(n).into_obj())
        }
        Some(ss) => {
            let joined: Vec<&str> = ss.iter().map(|s| s.as_str()).collect();
            let lit = slean_init::core_data::init::meta::defs::syntax_mk_name_lit(
                LString::new(&format!("`{}", joined.join("."))),
                SourceInfo::from_obj(Obj::boxed(2)),
            );
            let kind = ["Lean", "Parser", "Term", "quotedName"]
                .iter()
                .fold(Name::anonymous(), |p, c| Name::str(p, LString::new(c)));
            let args = LArray::<Obj>::new().push(lit.into_obj());
            // `Syntax.node SourceInfo.none kind #[lit]`.
            Syntax::from_obj(
                Obj::new_ctor(1, [Obj::boxed(2), kind.into_obj(), args.into_obj()], 0).finish(),
            )
        }
    };
    TSyntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_copy_head_tail_info_from(q, &r).into_obj(),
    )
}

/// `Lake.OrdNameMap.empty`.
#[lean_obj::lean_export("Lake.OrdNameMap.empty", erased = [0])]
pub fn ord_name_map_empty() -> Obj {
    rb_array_empty()
}

/// `Lake.mkOrdNameMap`.
#[lean_obj::lean_export("Lake.mkOrdNameMap", erased = [0])]
pub fn mk_ord_name_map() -> Obj {
    rb_array_empty()
}

/// `Lake.NameMap.empty._redArg`: [`name_map_empty`] without the erased type.
#[lean_obj::lean_export("Lake.NameMap.empty._redArg", world, boxed)]
pub fn name_map_empty_red_arg() -> Obj {
    name_map_empty()
}

/// `Lake.DNameMap.empty._redArg`: [`dname_map_empty`] without the erased type.
#[lean_obj::lean_export("Lake.DNameMap.empty._redArg", world, boxed)]
pub fn dname_map_empty_red_arg() -> Obj {
    dname_map_empty()
}

/// `Lake.OrdNameMap.empty._redArg`: [`ord_name_map_empty`] without the erased type.
#[lean_obj::lean_export("Lake.OrdNameMap.empty._redArg", world, boxed)]
pub fn ord_name_map_empty_red_arg() -> Obj {
    ord_name_map_empty()
}

/// `Lake.mkOrdNameMap._redArg`: [`mk_ord_name_map`] without the erased type.
#[lean_obj::lean_export("Lake.mkOrdNameMap._redArg", world, boxed)]
pub fn mk_ord_name_map_red_arg() -> Obj {
    mk_ord_name_map()
}
