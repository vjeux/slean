//! Port of Lean v4.36.0's `src/Lean/Elab/InfoTree/InlayHints.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): inlay hints stored in the info tree as custom infos, and their deferred
//! resolution, in safe Rust over lean-types (SAFETY.md tier 3).
//!
//! Stays compiled: the derived `TypeName InlayHint` instance, constructor eliminators.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::Option as LOption;
use lean_types::Prod;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::info_tree::inlay_hints::{InlayHint, InlayHintInfo, InlayHintTextEdit};
use lean_types::lean::elab::info_tree::types::CustomInfo;
use lean_types::lean::exception::Exception;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

/// The derived `BEq InlayHintTextEdit`: equal ranges (`Syntax.Range`'s derived `BEq`), then equal
/// texts.
pub fn inst_beq_inlay_hint_text_edit_beq(a: &InlayHintTextEdit, b: &InlayHintTextEdit) -> bool {
    ::lean_types::lean::syntax::lean_syntax_inst_beq_range_beq::<crate::data::derive_rt::Rt>(
        a.range(),
        b.range(),
    ) && a.new_text().as_str() == b.new_text().as_str()
}

/// `InlayHint`'s `TypeName`: the type's name.
fn type_name() -> &'static Obj {
    crate::lean_globals::lean::elab::info_tree::inlay_hints::INST_TYPE_NAME_INLAY_HINT
        .get()
        .data()
}

/// `InlayHint.toCustomInfo i := { stx := .missing, value := .mk i }` (`Dynamic.mk` is the pair of
/// the type's name and the value).
pub fn to_custom_info(i: InlayHint) -> CustomInfo {
    let value = Prod::<Obj, Obj>::new(type_name().clone(), i.into_obj());
    CustomInfo::mk(Syntax::missing(), value.into_obj())
}

/// `InlayHint.ofCustomInfo? c := c.value.get? InlayHint`: the value when the dynamic's type name is
/// `InlayHint`'s (`Dynamic.get?`'s implementation compares the names with `Name.beq`).
pub fn of_custom_info_q(c: &CustomInfo) -> LOption<InlayHint> {
    let dynamic = Prod::<Name, Obj>::cast_ref(c.value());
    if dynamic.fst() == Name::cast_ref(type_name()) {
        LOption::some(InlayHint::from_obj(dynamic.snd().clone()))
    } else {
        LOption::none()
    }
}

/// `InlayHint.resolveDeferred i`: the hint's info replaced by its `deferredResolution`'s.
pub fn resolve_deferred(m: &mut MetaM<'_>, i: InlayHint) -> Result<InlayHint, Exception> {
    let info = i.to_inlay_hint_info().clone();
    let resolve = Closure::cast_ref(i.deferred_resolution()).clone();
    let info = resolve
        .call(m, vec![info.into_obj()])
        .map_err(Exception::from_obj)?;
    Ok(i.with_to_inlay_hint_info(InlayHintInfo::from_obj(info)))
}
