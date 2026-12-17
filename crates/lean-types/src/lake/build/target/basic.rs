//! Lean module `Lake.Build.Target.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

use crate::derive::{
    Repr, ReprRt, add_app_paren, app, bracket_fill, comma_line, group, join_sep, nest, text,
};
use crate::init::data::format::basic::{Format, FormatApi as _};
use crate::lake::build::key::BuildKey;

/// `Lake.TargetArray α`'s `Repr` (Lake/Build/Target/Basic.lean: an `Array (Target α)`, each shown
/// by `Target.repr`). A target is its one field `key : PartialBuildKey`, a `BuildKey` object.
/// Other types' fields reach it through this wrapper (lean-derive's `via`).
pub struct TargetArrayRepr<'a>(pub &'a lean_obj::Obj);

impl Repr for TargetArrayRepr<'_> {
    fn repr_prec<R: ReprRt>(&self, _: u64) -> Format {
        let xs = <lean_obj::LArray<BuildKey> as lean_obj::Value>::cast_ref(self.0);
        if xs.is_empty() {
            return text("#[]");
        }
        let fs: Vec<Format> = xs.iter().map(|k| target_repr::<R>(k, 0)).collect();
        bracket_fill("#[", join_sep(fs, &comma_line()), "]")
    }
}

/// `Target.repr x prec`: `Repr.addAppParen (.group (.nest indent ("Lake.Target.mk" ++ .line ++
/// reprArg x.key))) prec`, `indent` 1 at `max_prec` and 2 below.
fn target_repr<R: ReprRt>(key: &BuildKey, prec: u64) -> Format {
    let indent = if prec >= crate::derive::MAX_PREC {
        1
    } else {
        2
    };
    let ctor = app(
        app(text("Lake.Target.mk"), Format::line()),
        key.repr_prec::<R>(crate::derive::MAX_PREC),
    );
    add_app_paren(group(nest(indent, ctor)), prec)
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
