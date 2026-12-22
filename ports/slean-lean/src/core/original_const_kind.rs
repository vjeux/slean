//! Port of Lean v4.36.0's `src/Lean/OriginalConstKind.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the kind of a declaration as originally declared, not as exported.

use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::environment::{AsyncMode, ConstantKind, LeanEnvironment};
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption};

/// `OLeanLevel.exported`, `MapDeclarationExtension.find?`'s default level.
const EXPORTED: u8 = 0;

/// `getOriginalConstKind? env declName`: `privateConstKindsExt.find? (asyncMode := .local) env
/// declName <|> (env.setExporting false |>.findAsync? declName).map (·.kind)`.
#[lean_obj::lean_export("Lean.getOriginalConstKind?")]
pub fn get_original_const_kind_q(
    env: LeanEnvironment,
    decl_name: Name,
) -> LOption<Boxed<ConstantKind>> {
    let found = crate::core::ext_calls::find_q(
        Inhabited::mk(Boxed::new(ConstantKind::Defn)),
        crate::lean_globals::lean::original_const_kind::PRIVATE_CONST_KINDS_EXT.get(),
        env.clone(),
        decl_name.clone(),
        &AsyncMode::local(),
        EXPORTED,
    );
    if found.get().is_some() {
        return found;
    }
    match crate::env::environment::find_async_q(
        crate::env::environment::set_exporting(env, false),
        decl_name,
        false,
    )
    .get()
    {
        Some(c) => LOption::some(Boxed::new(c.kind())),
        None => LOption::none(),
    }
}

/// `wasOriginallyDefn env declName`: `getOriginalConstKind? env declName |>.map (· matches
/// .defn) |>.getD false`.
#[lean_obj::lean_export("Lean.wasOriginallyDefn", boxed)]
pub fn was_originally_defn(env: LeanEnvironment, decl_name: Name) -> bool {
    get_original_const_kind_q(env, decl_name)
        .get()
        .is_some_and(|k| k.get() == ConstantKind::Defn)
}

/// `wasOriginallyTheorem env declName`: as [`was_originally_defn`], for `.thm`.
#[lean_obj::lean_export("Lean.wasOriginallyTheorem", boxed)]
pub fn was_originally_theorem(env: LeanEnvironment, decl_name: Name) -> bool {
    get_original_const_kind_q(env, decl_name)
        .get()
        .is_some_and(|k| k.get() == ConstantKind::Thm)
}
