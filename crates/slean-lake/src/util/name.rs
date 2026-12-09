//! Port of Lake's `Lake.Util.Name` (`src/lake/Lake/Util/Name.lean`): `Name.eraseHead` and the
//! empty name maps. `stringToLegalOrSimpleName` (`String.toName`) and `Name.quoteFrom` (syntax
//! quotation) are the original's (export!'s forwarders) until lean-calls offers `String.toName`
//! and the syntax functions. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView};

/// `Lake.Name.eraseHead`: the name without its first component.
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
pub fn name_map_empty() -> Obj {
    empty_tree()
}

/// `Lake.DNameMap.empty`.
pub fn dname_map_empty() -> Obj {
    empty_tree()
}

/// `RBArray.empty`: an empty tree map and an empty array.
fn rb_array_empty() -> Obj {
    Obj::new_ctor(0, [empty_tree(), LArray::<Obj>::new().into_obj()], 0).finish()
}

/// `Lake.OrdNameMap.empty`.
pub fn ord_name_map_empty() -> Obj {
    rb_array_empty()
}

/// `Lake.mkOrdNameMap`.
pub fn mk_ord_name_map() -> Obj {
    rb_array_empty()
}
