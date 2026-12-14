//! v4.37: the compiled originals of the ports that v4.37 changed (port-drift) and that live Rust in
//! this crate still calls directly (`cargo xtask port-drift --callers --crate slean-grind`). Their
//! ports are held there (ports-compat.txt); the Rust functions dispatch here on v4.37 (spec 036
//! FR4).

#![forbid(unsafe_code)]

use lean_obj::Obj;
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::expr::Expr;

lean_obj::import! {
    fn solvers_mk_action_core_c() -> core::result::Result<Obj, IoError> = "l_Lean_Meta_Grind_Solvers_mkActionCore";
    fn is_morally_iff_c(e0: &Expr) -> bool = "l_Lean_Meta_Grind_isMorallyIff";
    fn mk_grind_attr_c(attr_name0: Name, min_indexable1: bool, show_info2: bool, ext3: Obj, ref4: Name) -> core::result::Result<Obj, IoError> = "l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr";
}

/// `Solvers.mkActionCore`.
pub fn solvers_mk_action_core() -> core::result::Result<Obj, IoError> {
    solvers_mk_action_core_c()
}

/// `isMorallyIff e`.
pub fn is_morally_iff(e: &Expr) -> bool {
    is_morally_iff_c(e)
}

/// `mkGrindAttr attrName minIndexable showInfo ext ref` (private).
pub fn mk_grind_attr(
    attr_name: Name,
    min_indexable: bool,
    show_info: bool,
    ext: Obj,
    r#ref: Name,
) -> core::result::Result<(), IoError> {
    mk_grind_attr_c(attr_name, min_indexable, show_info, ext, r#ref).map(drop)
}
