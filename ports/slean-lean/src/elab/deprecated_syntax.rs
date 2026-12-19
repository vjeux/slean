//! Port of Lean v4.36.0's `src/Lean/Elab/DeprecatedSyntax.lean` (Copyright (c) 2026 Lean FRO,
//! LLC, Apache 2.0): the extension recording the syntax kinds marked `deprecated_syntax`, with its
//! startup code (the `linter.deprecated.syntax` option and the extension's registration),
//! `isDeprecatedSyntax`, and `checkDeprecatedSyntax`'s decision (which message, at which syntax),
//! over the caller's `Linter.logLintIf`.
//!
//! The generic `checkDeprecatedSyntax` (its dictionaries) has no caller outside this module's
//! compiled code: the elaborators each specialize it, and their Rust calls
//! [`check_deprecated_syntax_with`] with their monad's `logLintIf`.

use crate::m;
use lean_obj::{LArray, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Inhabited, InhabitedApi as _, Name, SourceInfoView, Syntax};
use lean_types::lean::elab::deprecated_syntax::{
    SyntaxDeprecationEntry, SyntaxDeprecationEntryApi as _,
};
use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi as _};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;

crate::builtin_options! {
    namespace "Lean.Linter";
    #[lean_obj::lean_export("_private.Lean.Elab.DeprecatedSyntax.0.Lean.Linter.initFn._@.Lean.Elab.DeprecatedSyntax.3204438947._hygCtx._hyg.4", io, boxed)] init_fn_linter_deprecated_syntax = "linter.deprecated.syntax": Bool = true,
        "if true, generate warnings when deprecated syntax is used";
}

/// `a == b` (`Name.beq`).
fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `{}`: the empty `NameMap SyntaxDeprecationEntry` (the tree map's leaf).
fn empty() -> Obj {
    Obj::boxed(1)
}

/// The extension's `addEntryFn`: `fun m e => m.insert e.kind e`.
pub fn add_entry(m: Obj, e: SyntaxDeprecationEntry) -> Obj {
    let kind = e.kind().clone();
    crate::data::data::name_map::basic::name_map_insert(m, kind, e.into_obj()).into_obj()
}

/// The extension's `addImportedFn`: `mkStateFromImportedEntries addEntryFn {}`, every module's
/// entries added in order.
pub fn add_imported(init: Obj, entries: &LArray<LArray<Obj>>) -> Obj {
    entries.iter().fold(init, |s, es| {
        es.iter().fold(s, |s, e| {
            add_entry(s, SyntaxDeprecationEntry::from_obj(e.clone()))
        })
    })
}

/// The extension's `toArrayFn` (the default `fun es => es.toArray`).
fn to_array(es: Obj) -> Obj {
    LArray::from_vec(List::<Obj>::from_obj(es).iter().cloned().collect()).into_obj()
}

/// `builtin_initialize deprecatedSyntaxExt : SimplePersistentEnvExtension SyntaxDeprecationEntry
/// (NameMap SyntaxDeprecationEntry) ← registerSimplePersistentEnvExtension { addImportedFn :=
/// mkStateFromImportedEntries (fun m e => m.insert e.kind e) {}, addEntryFn := fun m e => m.insert
/// e.kind e }`: its `initFn`. The descriptor's functions are Rust closures; the descriptor goes
/// through `lean_obj::Shared`, as everything an initFn stores in a global table.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeprecatedSyntax.0.Lean.Elab.initFn._@.Lean.Elab.DeprecatedSyntax.2404873452._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_deprecated_syntax_ext() -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::closure::Closure;
    use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let add_entry_fn = Closure::from_fn(2, |mut args| {
        let e = args.pop().expect("two arguments");
        let m = args.pop().expect("two arguments");
        add_entry(m, SyntaxDeprecationEntry::from_obj(e))
    });
    let add_imported_fn = Closure::from_fn(1, |mut args| {
        let entries = args.pop().expect("one argument");
        add_imported(empty(), LArray::<LArray<Obj>>::cast_ref(&entries))
    });
    let to_array_fn = Closure::from_fn(1, |mut args| to_array(args.pop().expect("one argument")));
    let descr = lean_types::compat::simple_persistent_env_ext_descr_mk::<Obj, Obj>(
        crate::data::data::options::name("Lean.Elab.deprecatedSyntaxExt"),
        add_entry_fn.into_obj(),
        add_imported_fn.into_obj(),
        to_array_fn.into_obj(),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
    );
    let ext = crate::env::env_extension::register_simple_persistent_env_extension(
        &Inhabited::mk(empty()),
        lean_obj::Shared::new(descr).into_inner(),
    )?;
    Ok(ext.into_obj())
}

/// `deprecatedSyntaxExt.getState env` (the extension's own async mode).
fn state(env: LeanEnvironment) -> Obj {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let ext = crate::lean_globals::lean::elab::deprecated_syntax::DEPRECATED_SYNTAX_EXT.get();
    let mode = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
        .to_env_extension()
        .async_mode()
        .clone();
    crate::env::env_extension::simple_get_state(
        Inhabited::mk(empty()),
        ext,
        env,
        &mode,
        Name::anonymous(),
    )
}

/// `isDeprecatedSyntax env kind`: whether `kind` is marked by `deprecated_syntax`.
pub fn is_deprecated_syntax(env: LeanEnvironment, kind: &Name) -> bool {
    crate::data::data::name_map::basic::name_map_contains(&state(env), kind)
}

/// `(deprecatedSyntaxExt.getState env).find? kind`.
pub fn deprecation_entry(env: LeanEnvironment, kind: &Name) -> Option<SyntaxDeprecationEntry> {
    let st = state(env);
    // Fast path: empty `NameMap` is scalar `1` (`TreeMap.leaf`).
    if st.unbox() == Some(1) {
        return None;
    }
    crate::data::data::name_map::basic::name_map_find_q(&st, kind)
        .get()
        .cloned()
        .map(SyntaxDeprecationEntry::from_obj)
}

/// `checkDeprecatedSyntax stx macroStack` with a precomputed syntax `kind`.
pub fn check_deprecated_syntax_with_kind<E>(
    env: LeanEnvironment,
    stx: &Syntax,
    kind: &Name,
    macro_stack: &List<MacroStackElem>,
    log_lint_if: impl FnOnce(&Syntax, MessageData) -> Result<(), E>,
) -> Result<(), E> {
    match deprecated_syntax_warning_with_kind(env, stx, kind, macro_stack) {
        Some((r, msg)) => log_lint_if(&r, msg),
        None => Ok(()),
    }
}

/// `checkDeprecatedSyntax stx macroStack` over the monad's `Linter.logLintIf
/// linter.deprecated.syntax` (`log_lint_if ref msg`): see [`deprecated_syntax_warning`].
pub fn check_deprecated_syntax_with<E>(
    env: LeanEnvironment,
    stx: &Syntax,
    macro_stack: &List<MacroStackElem>,
    log_lint_if: impl FnOnce(&Syntax, MessageData) -> Result<(), E>,
) -> Result<(), E> {
    match deprecated_syntax_warning(env, stx, macro_stack) {
        Some((r, msg)) => log_lint_if(&r, msg),
        None => Ok(()),
    }
}

/// `checkDeprecatedSyntax stx macroStack`'s decision: none unless `stx`'s kind is deprecated, else
/// the syntax to blame and the warning. Syntax the user wrote (its head token's source info
/// original) is blamed itself, macro-generated syntax the macro call that produced it (naming the
/// macro that called that one, when its kind differs).
pub fn deprecated_syntax_warning(
    env: LeanEnvironment,
    stx: &Syntax,
    macro_stack: &List<MacroStackElem>,
) -> Option<(Syntax, MessageData)> {
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    deprecated_syntax_warning_with_kind(env, stx, &kind, macro_stack)
}

fn deprecated_syntax_warning_with_kind(
    env: LeanEnvironment,
    stx: &Syntax,
    kind: &Name,
    macro_stack: &List<MacroStackElem>,
) -> Option<(Syntax, MessageData)> {
    let entry = deprecation_entry(env, kind)?;
    let extra = || match entry.text_q().get() {
        Some(text) => m!(": ", text.as_str()),
        None => m!(""),
    };
    if matches!(
        slean_init::core_data::init::prelude::syntax_get_head_info(stx).view(),
        SourceInfoView::Original { .. }
    ) {
        return Some((
            stx.clone(),
            m!("syntax '", kind.clone(), "' has been deprecated", extra()),
        ));
    }
    let elems: Vec<MacroStackElem> = macro_stack.iter().take(2).cloned().collect();
    match elems.as_slice() {
        [first, second] => {
            let macro_stx = first.before().clone();
            let caller_stx = second.before();
            let macro_kind =
                slean_init::core_data::init::prelude::syntax_get_kind(macro_stx.clone());
            let caller_kind =
                slean_init::core_data::init::prelude::syntax_get_kind(caller_stx.clone());
            let expanded_from = if name_beq(&caller_kind, &macro_kind) {
                m!("")
            } else {
                m!(" (expanded from '", caller_kind, "')")
            };
            Some((
                macro_stx.clone(),
                m!(
                    "macro '",
                    macro_kind,
                    "'",
                    expanded_from,
                    " produces deprecated syntax '",
                    kind,
                    "'",
                    extra()
                ),
            ))
        }
        [first] => {
            let macro_stx = first.before().clone();
            let macro_kind =
                slean_init::core_data::init::prelude::syntax_get_kind(macro_stx.clone());
            Some((
                macro_stx.clone(),
                m!(
                    "macro '",
                    macro_kind,
                    "' produces deprecated syntax '",
                    kind,
                    "'",
                    extra()
                ),
            ))
        }
        _ => Some((
            stx.clone(),
            m!("syntax '", kind, "' has been deprecated", extra()),
        )),
    }
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    /// `isDeprecatedSyntax env kind`.
    #[lean_obj::lean_export("Lean.Elab.isDeprecatedSyntax", boxed)]
    pub fn is_deprecated_syntax(env: LeanEnvironment, kind: &Name) -> bool {
        super::is_deprecated_syntax(env, kind)
    }
}
