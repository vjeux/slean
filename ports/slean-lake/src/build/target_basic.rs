//! Port of Lake's `Lake.Build.Target.Basic` (`src/lake/Lake/Build/Target/Basic.lean`, Copyright
//! (c) 2025 Mac Malone, Apache 2.0): `Target.repr`, which derived `Repr`s holding targets call
//! (a `Target` is its `PartialBuildKey`, the structure's only field).

#![forbid(unsafe_code)]

use lean_obj::{Int, LString, Nat, Obj};
use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi};

lean_obj::import! {
    /// `Lake.instReprBuildKey.repr` (the key, the precedence).
    fn build_key_repr(key: Obj, prec: &Nat) -> Format = "l_Lake_instReprBuildKey_repr";
}

/// `Target.repr x prec`: `Repr.addAppParen (.group (.nest indent ("Lake.Target.mk" ++ .line ++
/// reprArg x.key))) prec`, `indent` 1 at `max_prec` and above, else 2.
#[lean_obj::lean_export("Lake.Target.repr", erased = [0], boxed)]
pub fn target_repr(x: Obj, prec: &Nat) -> Format {
    let max_prec = Nat::small(1024);
    let indent = if *prec >= max_prec { 1 } else { 2 };
    let ctor = Format::append(
        Format::append(Format::text(LString::new("Lake.Target.mk")), Format::line()),
        build_key_repr(x, &max_prec),
    );
    let f = Format::group(
        Format::nest(Int::from_i64(indent), ctor),
        FlattenBehavior::AllOrNone,
    );
    slean_init::core_data::init::data::repr::repr_add_app_paren(f, prec)
}

/// `Lake.Target.repr._redArg` (raw objects): `Target.repr`.
#[lean_obj::lean_export("Lake.Target.repr._redArg", boxed)]
pub fn target_repr_red_arg(x: Obj, prec: &Obj) -> Obj {
    use lean_obj::Value as _;
    target_repr(x, Nat::cast_ref(prec)).into_obj()
}
