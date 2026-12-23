//! Port of Lean v4.36.0's `src/Lean/AuxRecursor.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the auxiliary recursors (`casesOn`, `recOn`, `brecOn`, `below`), sparse `casesOn`s and
//! `noConfusion` declarations, as tag and map extensions.

use lean_obj::{LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Inhabited, Name, NameView};
use lean_types::lean::aux_recursor::{NoConfusionInfo, NoConfusionInfoView};
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::environment::{AsyncMode, LeanEnvironment, PersistentEnvExtension};
use lean_types::prelude::*;

/// `OLeanLevel.exported`, `MapDeclarationExtension.find?`'s default level.
const EXPORTED: u8 = 0;

/// `casesOnSuffix := "casesOn"`
#[lean_obj::lean_export("Lean.casesOnSuffix", module = "Lean.AuxRecursor")]
pub fn cases_on_suffix() -> LString {
    LString::new("casesOn")
}

/// `recOnSuffix := "recOn"`
#[lean_obj::lean_export("Lean.recOnSuffix", module = "Lean.AuxRecursor")]
pub fn rec_on_suffix() -> LString {
    LString::new("recOn")
}

/// `brecOnSuffix := "brecOn"`
#[lean_obj::lean_export("Lean.brecOnSuffix", module = "Lean.AuxRecursor")]
pub fn brec_on_suffix() -> LString {
    LString::new("brecOn")
}

/// `belowSuffix := "below"`
#[lean_obj::lean_export("Lean.belowSuffix", module = "Lean.AuxRecursor")]
pub fn below_suffix() -> LString {
    LString::new("below")
}

/// `mkCasesOnName indDeclName := Name.mkStr indDeclName casesOnSuffix`
#[lean_obj::lean_export("Lean.mkCasesOnName")]
pub fn mk_cases_on_name(ind_decl_name: Name) -> Name {
    Name::str(
        ind_decl_name,
        crate::lean_globals::lean::aux_recursor::CASES_ON_SUFFIX
            .get()
            .clone(),
    )
}

/// `mkRecOnName indDeclName := Name.mkStr indDeclName recOnSuffix`
#[lean_obj::lean_export("Lean.mkRecOnName")]
pub fn mk_rec_on_name(ind_decl_name: Name) -> Name {
    Name::str(
        ind_decl_name,
        crate::lean_globals::lean::aux_recursor::REC_ON_SUFFIX
            .get()
            .clone(),
    )
}

/// `mkBRecOnName indDeclName := Name.mkStr indDeclName brecOnSuffix`
#[lean_obj::lean_export("Lean.mkBRecOnName")]
pub fn mk_b_rec_on_name(ind_decl_name: Name) -> Name {
    Name::str(
        ind_decl_name,
        crate::lean_globals::lean::aux_recursor::BREC_ON_SUFFIX
            .get()
            .clone(),
    )
}

/// `mkBelowName indDeclName := Name.mkStr indDeclName belowSuffix`
#[lean_obj::lean_export("Lean.mkBelowName")]
pub fn mk_below_name(ind_decl_name: Name) -> Name {
    Name::str(
        ind_decl_name,
        crate::lean_globals::lean::aux_recursor::BELOW_SUFFIX
            .get()
            .clone(),
    )
}

/// `ext.toEnvExtension.asyncMode` of a tag extension (a `PersistentEnvExtension`).
fn tag_async_mode(ext: &'static Obj) -> &'static AsyncMode {
    PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
        .to_env_extension()
        .async_mode()
}

/// `markAuxRecursor env declName := auxRecExt.tag env declName`
#[lean_obj::lean_export("Lean.markAuxRecursor")]
pub fn mark_aux_recursor(env: LeanEnvironment, decl_name: Name) -> LeanEnvironment {
    crate::env::env_extension::tag(
        crate::lean_globals::lean::aux_recursor::AUX_REC_EXT
            .get()
            .clone(),
        env,
        decl_name,
    )
}

fn eq_name(s: &str) -> Name {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Eq")),
        LString::new(s),
    )
}

static EQ_NDREC: LeanLazy<Name> = LeanLazy::new(|| eq_name("ndrec"));
static EQ_NDREC_SYMM: LeanLazy<Name> = LeanLazy::new(|| eq_name("ndrec_symm"));
static EQ_NDREC_ON: LeanLazy<Name> = LeanLazy::new(|| eq_name("ndrecOn"));

/// `isAuxRecursor env declName`: tagged, or ``Eq.ndrec``, ``Eq.ndrec_symm``, ``Eq.ndrecOn``.
#[lean_obj::lean_export("Lean.isAuxRecursor", boxed)]
pub fn is_aux_recursor(env: LeanEnvironment, decl_name: Name) -> bool {
    let ext = crate::lean_globals::lean::aux_recursor::AUX_REC_EXT.get();
    crate::env::env_extension::is_tagged(ext, env, decl_name.clone(), tag_async_mode(ext))
        || decl_name == *EQ_NDREC.get()
        || decl_name == *EQ_NDREC_SYMM.get()
        || decl_name == *EQ_NDREC_ON.get()
}

/// `isAuxRecursorWithSuffix env declName suffix`: a string name ending in `suffix` or
/// `suffix_…`, and an auxiliary recursor.
#[lean_obj::lean_export("Lean.isAuxRecursorWithSuffix", boxed)]
pub fn is_aux_recursor_with_suffix(env: LeanEnvironment, decl_name: Name, suffix: LString) -> bool {
    let matches = match decl_name.view() {
        NameView::Str { str: s, .. } => {
            s.as_bytes() == suffix.as_bytes()
                || s.as_str().starts_with(&format!("{}_", suffix.as_str()))
        }
        _ => return false,
    };
    matches && is_aux_recursor(env, decl_name)
}

/// `isCasesOnRecursor env declName := isAuxRecursorWithSuffix env declName casesOnSuffix`
#[lean_obj::lean_export("Lean.isCasesOnRecursor", boxed)]
pub fn is_cases_on_recursor(env: LeanEnvironment, decl_name: Name) -> bool {
    is_aux_recursor_with_suffix(
        env,
        decl_name,
        crate::lean_globals::lean::aux_recursor::CASES_ON_SUFFIX
            .get()
            .clone(),
    )
}

/// `isRecOnRecursor env declName := isAuxRecursorWithSuffix env declName recOnSuffix`
#[lean_obj::lean_export("Lean.isRecOnRecursor", boxed)]
pub fn is_rec_on_recursor(env: LeanEnvironment, decl_name: Name) -> bool {
    is_aux_recursor_with_suffix(
        env,
        decl_name,
        crate::lean_globals::lean::aux_recursor::REC_ON_SUFFIX
            .get()
            .clone(),
    )
}

/// `isBRecOnRecursor env declName := isAuxRecursorWithSuffix env declName brecOnSuffix`
#[lean_obj::lean_export("Lean.isBRecOnRecursor", boxed)]
pub fn is_b_rec_on_recursor(env: LeanEnvironment, decl_name: Name) -> bool {
    is_aux_recursor_with_suffix(
        env,
        decl_name,
        crate::lean_globals::lean::aux_recursor::BREC_ON_SUFFIX
            .get()
            .clone(),
    )
}

/// `markSparseCasesOn env declName := sparseCasesOnExt.tag env declName`
#[lean_obj::lean_export("Lean.markSparseCasesOn")]
pub fn mark_sparse_cases_on(env: LeanEnvironment, decl_name: Name) -> LeanEnvironment {
    crate::env::env_extension::tag(
        crate::lean_globals::lean::aux_recursor::SPARSE_CASES_ON_EXT
            .get()
            .clone(),
        env,
        decl_name,
    )
}

/// `isSparseCasesOn env declName := sparseCasesOnExt.isTagged env declName`
#[lean_obj::lean_export("Lean.isSparseCasesOn", boxed)]
pub fn is_sparse_cases_on(env: LeanEnvironment, decl_name: Name) -> bool {
    let ext = crate::lean_globals::lean::aux_recursor::SPARSE_CASES_ON_EXT.get();
    crate::env::env_extension::is_tagged(ext, env, decl_name, tag_async_mode(ext))
}

/// `isCasesOnLike env declName := isCasesOnRecursor env declName || isSparseCasesOn env declName`
#[lean_obj::lean_export("Lean.isCasesOnLike", boxed)]
pub fn is_cases_on_like(env: LeanEnvironment, decl_name: Name) -> bool {
    is_cases_on_recursor(env.clone(), decl_name.clone()) || is_sparse_cases_on(env, decl_name)
}

/// `NoConfusionInfo.arity`
#[lean_obj::lean_export("Lean.NoConfusionInfo.arity", boxed)]
pub fn arity(info: &NoConfusionInfo) -> Nat {
    match info.view() {
        NoConfusionInfoView::Regular { arity, .. } | NoConfusionInfoView::PerCtor { arity, .. } => {
            arity.clone()
        }
    }
}

/// `noConfusionExt.toEnvExtension.asyncMode`
fn no_confusion_async_mode(ext: &MapDeclarationExtension<NoConfusionInfo>) -> &AsyncMode {
    ext.to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
}

/// `markNoConfusion env n info := noConfusionExt.insert env n info`
#[lean_obj::lean_export("Lean.markNoConfusion")]
pub fn mark_no_confusion(env: LeanEnvironment, n: Name, info: NoConfusionInfo) -> LeanEnvironment {
    crate::core::rt::compat::map_ext_insert(
        crate::lean_globals::lean::aux_recursor::NO_CONFUSION_EXT
            .get()
            .clone(),
        env,
        n,
        info,
        false,
    )
}

/// `isNoConfusion env n := noConfusionExt.contains env n`
#[lean_obj::lean_export("Lean.isNoConfusion", boxed)]
pub fn is_no_confusion(env: LeanEnvironment, n: Name) -> bool {
    let ext = crate::lean_globals::lean::aux_recursor::NO_CONFUSION_EXT.get();
    crate::core::rt::compat::map_ext_contains(
        Inhabited::mk(
            crate::lean_globals::lean::aux_recursor::DEFAULT
                .get()
                .clone(),
        ),
        ext,
        env,
        n,
        no_confusion_async_mode(ext),
    )
}

/// `getNoConfusionInfo env n := (noConfusionExt.find? env n).get!`
#[lean_obj::lean_export("Lean.getNoConfusionInfo")]
pub fn get_no_confusion_info(env: LeanEnvironment, n: Name) -> NoConfusionInfo {
    let ext = crate::lean_globals::lean::aux_recursor::NO_CONFUSION_EXT.get();
    let inhabited = Inhabited::mk(
        crate::lean_globals::lean::aux_recursor::DEFAULT
            .get()
            .clone(),
    );
    let found = crate::core::ext_calls::find_q(
        inhabited.clone(),
        ext,
        env,
        n,
        no_confusion_async_mode(ext),
        EXPORTED,
    );
    match found.get() {
        Some(info) => info.clone(),
        None => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Init.Data.Option.BasicAux"),
                &LString::new("Option.get!"),
                Nat::from_u64(22),
                Nat::from_u64(14),
                &LString::new("value is none"),
            );
            lean_types::externs::init::prelude::panic_core(&inhabited, msg)
        }
    }
}
