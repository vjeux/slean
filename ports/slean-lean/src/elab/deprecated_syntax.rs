//! Port of Lean v4.37.0's `src/Lean/Elab/DeprecatedSyntax/Basic.lean` (Copyright (c) 2026 Lean
//! FRO, LLC, Apache 2.0): the extensions recording the syntax kinds marked `deprecated_syntax` and
//! the replacement macro of each, with their startup code (the `linter.deprecated.syntax` option
//! and the extensions' registration), `isDeprecatedSyntax`, and the warnings deprecated syntax
//! gets (`checkDeprecatedSyntax`, `checkDeprecatedQuotedSyntax`), with the hint offering the
//! replacement's output. `Lean.Elab.DeprecatedSyntax` itself only imports this module and
//! [`format_replacement`].

#![forbid(unsafe_code)]

pub mod format_replacement;

use crate::m;
use lean_obj::{LArray, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Inhabited, InhabitedApi as _, Name, SourceInfoView, Syntax};
use lean_types::lean::elab::deprecated_syntax::basic::{
    SyntaxDeprecationEntry, SyntaxDeprecationEntryApi as _,
};
use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi as _};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_rt::containers::TreeMapExt as _;

type R<T> = Result<T, Exception>;
type IoError = lean_types::init::system::io_error::Error;
type NameMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj>;

crate::builtin_options! {
    namespace "Lean.Linter";
    #[lean_obj::lean_export("_private.Lean.Elab.DeprecatedSyntax.Basic.0.Lean.Linter.initFn._@.Lean.Elab.DeprecatedSyntax.Basic.3204438947._hygCtx._hyg.4", io, boxed)] init_fn_linter_deprecated_syntax = "linter.deprecated.syntax": Bool = true,
        "if true, generate warnings when deprecated syntax is used";
}

lean_obj::global! {
    /// `deprecatedSyntaxReplacementExt`.
    pub static DEPRECATED_SYNTAX_REPLACEMENT_EXT: Obj = "l_Lean_Elab_deprecatedSyntaxReplacementExt";
}

/// `{}`: the empty `NameMap` (the tree map's leaf).
fn empty() -> Obj {
    Obj::boxed(1)
}

/// `deprecatedSyntaxExt`'s `addEntryFn`: `fun m e => m.insert e.kind e`.
pub fn add_entry(m: Obj, e: SyntaxDeprecationEntry) -> Obj {
    let kind = e.kind().clone();
    crate::data::data::name_map::basic::name_map_insert(m, kind, e.into_obj()).into_obj()
}

/// `mkStateFromImportedEntries add {}`: every module's entries added in order.
fn add_imported(entries: &LArray<LArray<Obj>>, add: impl Fn(Obj, Obj) -> Obj) -> Obj {
    entries
        .iter()
        .fold(empty(), |s, es| es.iter().fold(s, |s, e| add(s, e.clone())))
}

/// An extension's `toArrayFn` (the default `fun es => es.toArray`).
fn to_array(es: Obj) -> Obj {
    LArray::from_vec(List::<Obj>::from_obj(es).iter().cloned().collect()).into_obj()
}

/// `registerSimplePersistentEnvExtension { name, addImportedFn := mkStateFromImportedEntries add
/// {}, addEntryFn := add }` (the defaults: `asyncMode := .mainOnly`, no export or replay functions).
/// The descriptor's functions are Rust closures; it goes through `lean_obj::Shared`, as everything
/// an initFn stores in a global table.
fn register_ext(name: &str, add: fn(Obj, Obj) -> Obj) -> Result<Obj, IoError> {
    use lean_obj::closure::Closure;
<<<<<<< branch
    use lean_types::lean::env_extension::{
        SimplePersistentEnvExtensionDescr, SimplePersistentEnvExtensionDescrApi as _,
    };
||||||| base
    use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;
=======
>>>>>>> main
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let add_entry_fn = Closure::from_fn(2, move |mut args| {
        let e = args.pop().expect("two arguments");
        let m = args.pop().expect("two arguments");
        add(m, e)
    });
    let add_imported_fn = Closure::from_fn(1, move |mut args| {
        let entries = args.pop().expect("one argument");
        add_imported(LArray::<LArray<Obj>>::cast_ref(&entries), add)
    });
    let to_array_fn = Closure::from_fn(1, |mut args| to_array(args.pop().expect("one argument")));
    let descr = SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        crate::data::data::options::name(name),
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

/// `builtin_initialize deprecatedSyntaxExt : SimplePersistentEnvExtension SyntaxDeprecationEntry
/// (NameMap SyntaxDeprecationEntry) ← registerSimplePersistentEnvExtension { addImportedFn :=
/// mkStateFromImportedEntries (fun m e => m.insert e.kind e) {}, addEntryFn := fun m e => m.insert
/// e.kind e }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeprecatedSyntax.Basic.0.Lean.Elab.initFn._@.Lean.Elab.DeprecatedSyntax.Basic.2404873452._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_deprecated_syntax_ext() -> Result<Obj, IoError> {
    register_ext("Lean.Elab.deprecatedSyntaxExt", |m, e| {
        add_entry(m, SyntaxDeprecationEntry::from_obj(e))
    })
}

/// `insertReplacement m (kind, declName?)` (private): `kind`'s replacement macro recorded, or
/// erased when the latest `deprecated_syntax` command for it has none.
pub fn insert_replacement(m: Obj, entry: lean_types::Prod<Name, lean_types::Option<Name>>) -> Obj {
    let kind = entry.fst().clone();
    match entry.snd().get() {
        Some(decl_name) => crate::data::data::name_map::basic::name_map_insert(
            m,
            kind,
            decl_name.clone().into_obj(),
        )
        .into_obj(),
        None => NameMap::from_obj(m)
            .erase(slean_rt::containers::name::quick_cmp, &kind)
            .into_obj(),
    }
}

/// The export of `insertReplacement`.
#[lean_obj::lean_export("_private.Lean.Elab.DeprecatedSyntax.Basic.0.Lean.Elab.insertReplacement")]
pub fn entry_insert_replacement(
    m: Obj,
    entry: lean_types::Prod<Name, lean_types::Option<Name>>,
) -> Obj {
    insert_replacement(m, entry)
}

/// `builtin_initialize deprecatedSyntaxReplacementExt : SimplePersistentEnvExtension
/// (SyntaxNodeKind × Option Name) (NameMap Name) ← registerSimplePersistentEnvExtension {
/// addImportedFn := mkStateFromImportedEntries insertReplacement {}, addEntryFn :=
/// insertReplacement }`: its `initFn`. The map takes each deprecated syntax kind to the `Macro`
/// declaration generated from the alternatives of the latest `deprecated_syntax` command for it.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeprecatedSyntax.Basic.0.Lean.Elab.initFn._@.Lean.Elab.DeprecatedSyntax.Basic.1994602318._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_deprecated_syntax_replacement_ext() -> Result<Obj, IoError> {
    register_ext("Lean.Elab.deprecatedSyntaxReplacementExt", |m, e| {
        insert_replacement(m, lean_types::Prod::from_obj(e))
    })
}

/// `ext.getState env` for a simple persistent extension whose state is a `NameMap` (its own async
/// mode).
fn ext_state(ext: &Obj, env: LeanEnvironment) -> Obj {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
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

/// `deprecatedSyntaxExt.getState env`.
fn state(env: LeanEnvironment) -> Obj {
    ext_state(
        crate::lean_globals::lean::elab::deprecated_syntax::DEPRECATED_SYNTAX_EXT.get(),
        env,
    )
}

/// `deprecatedSyntaxReplacementExt.addEntry env (kind, replacement?)`.
pub fn add_replacement_entry(
    env: LeanEnvironment,
    kind: Name,
    replacement_q: lean_types::Option<Name>,
) -> LeanEnvironment {
    add_ext_entry(
        DEPRECATED_SYNTAX_REPLACEMENT_EXT.get(),
        env,
        lean_types::Prod::new(kind, replacement_q).into_obj(),
    )
}

/// `deprecatedSyntaxExt.addEntry env entry`.
pub fn add_deprecation_entry(
    env: LeanEnvironment,
    entry: SyntaxDeprecationEntry,
) -> LeanEnvironment {
    add_ext_entry(
        crate::lean_globals::lean::elab::deprecated_syntax::DEPRECATED_SYNTAX_EXT.get(),
        env,
        entry.into_obj(),
    )
}

/// `ext.addEntry env b` for a simple persistent extension (its own async mode).
fn add_ext_entry(ext: &Obj, env: LeanEnvironment, b: Obj) -> LeanEnvironment {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext).clone();
    let mode = ext.to_env_extension().async_mode().clone();
    crate::env::environment::add_entry(
        ext,
        env,
        b,
        &mode,
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::missing(),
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

<<<<<<< branch
/// `evalReplacementUnsafe declName` (private, `evalReplacement`'s implementation):
/// `evalConstCheck Macro ``Macro declName`.
pub fn eval_replacement(c: &mut CoreM<'_>, decl_name: Name) -> R<Obj> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::init::prelude::{Except, ExceptView};
    let env = c.env();
    let opts = crate::env::core_m_ops::checked_options(c.ctx());
    let r = Except::<lean_obj::LString, Obj>::from_obj(crate::env::environment::eval_const_check(
        env,
        &opts,
        crate::data::data::options::name("Lean.Macro"),
        decl_name,
    ));
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        // `ofExcept`: `throwError (toMessageData e)`
        ExceptView::Error { a0 } => crate::core::rt::monad_env::throw_error(
            c,
            crate::data::vocab::message_format::string_to_message_data_port(a0.clone()),
        ),
||||||| base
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
=======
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
>>>>>>> main
    }
}

/// The export of `evalReplacementUnsafe`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeprecatedSyntax.Basic.0.Lean.Elab.evalReplacementUnsafe",
    boxed
)]
pub fn entry_eval_replacement_unsafe(
    c: &mut CoreM<'_>,
    decl_name: Name,
) -> R<lean_obj::closure::Closure> {
    eval_replacement(c, decl_name).map(lean_obj::closure::Closure::from_obj)
}

/// `stx.find? p`: the first syntax in pre-order satisfying `p`.
fn syntax_find(stx: &Syntax, p: &impl Fn(&Syntax) -> bool) -> Option<Syntax> {
    use lean_types::init::prelude::SyntaxView;
    if p(stx) {
        return Some(stx.clone());
    }
    match stx.view() {
        SyntaxView::Node { args, .. } => args.iter().find_map(|a| syntax_find(a, p)),
        _ => None,
    }
}

/// `mkReplacementHint stx` (private): a hint offering to replace the source of `stx` by the output
/// of the replacement registered for its kind; nothing when there is none, when its category is
/// ambiguous, when `stx` is not the source text of the file (no position, parsed from another
/// string, or with tokens an elaborator rewrote), or when the replacement fails (even exceeding a
/// resource limit).
pub fn mk_replacement_hint(c: &mut CoreM<'_>, stx: &Syntax) -> R<MessageData> {
    use crate::core::rt::core_m::CoreOps as _;
    let nil = || crate::lean_globals::lean::message::NIL.get().clone();
    let env = c.env();
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
<<<<<<< branch
    let replacements = ext_state(DEPRECATED_SYNTAX_REPLACEMENT_EXT.get(), env.clone());
    let Some(decl_name) = crate::data::data::name_map::basic::name_map_find_q(&replacements, &kind)
        .get()
        .cloned()
        .map(Name::from_obj)
    else {
        return Ok(nil());
    };
    // Printing the replacement requires its category, so it must be unambiguous
    let cats = crate::parser::safe::extension::get_syntax_node_kind_categories(&env, &kind);
    let [cat] = cats.as_slice() else {
        return Ok(nil());
    };
    let cat = cat.clone();
    let Some(range) = crate::data::vocab::syntax::get_range_q(stx, true)
        .get()
        .cloned()
    else {
        return Ok(nil());
    };
    // Syntax that a metaprogram parsed from a string has positions in that string, not in the file
    let source = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        use lean_types::lean::data::position::FileMapApi as _;
        c.ctx().to_cold().file_map().source().clone()
    };
    let same_source = match slean_init::core_data::init::meta::defs::syntax_get_substring_q(
        stx, true, true,
    )
    .get()
    {
        Some(ss) => {
            use lean_types::init::prelude::SubstringRawApi as _;
            ss.str().as_str() == source.as_str()
        }
        None => false,
    };
    if !same_source {
        return Ok(nil());
    }
    // Elaborators may rewrite syntax before elaborating it, e.g. by lifting nested actions out of a
    // `do` element, and the replacement of such syntax does not reflect the source
    let is_rewritten = |s: &Syntax| {
        (slean_init::core_data::init::meta::defs::syntax_is_atom(s)
            || crate::tactic::syntax::is_ident(s))
            && !matches!(
                slean_init::core_data::init::prelude::syntax_get_head_info(s).view(),
                SourceInfoView::Original { .. }
            )
    };
    if syntax_find(stx, &is_rewritten).is_some() {
        return Ok(nil());
    }
    // A failing replacement, even one exceeding a resource limit, must not prevent the warning
    lean_obj::except::try_catch_runtime(
        c,
        |c| {
            let replacement = eval_replacement(c, decl_name.clone())?;
            // The trailing trivia of `stx` is not replaced, so it must not be printed in the
            // replacement
            let unset = slean_init::core_data::init::meta::defs::syntax_unset_trailing(stx.clone());
            let new_stx = c.with_ref(stx.clone(), |c| {
                let x = lean_obj::closure::Closure::from_obj(replacement).apply1(unset.into_obj());
                crate::elab::util::lift_macro_m(c, &x)
            })?;
            let new_stx =
                crate::data::vocab::syntax::erase_quote_macro_scopes(&Syntax::from_obj(new_stx));
            let text = format_replacement::format_replacement(c, &cat, stx, new_stx, &range)?;
            let sugg = crate::elab::linter::deprecated::hint_suggestion(
                text,
                None,
                None,
                None,
                lean_types::lean::meta::hint::DiffGranularity::Auto,
            );
            crate::meta::hint::message_data_hint(
                c,
                crate::core::rt::message::of_text("Replace the deprecated syntax:"),
                &LArray::from_vec(vec![sugg]),
                Some(stx.clone()),
                lean_types::Option::none(),
                false,
            )
        },
        |_, _| Ok(nil()),
    )
}

/// The export of `mkReplacementHint`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeprecatedSyntax.Basic.0.Lean.Elab.mkReplacementHint",
    boxed
)]
pub fn entry_mk_replacement_hint(c: &mut CoreM<'_>, stx: Syntax) -> R<MessageData> {
    mk_replacement_hint(c, &stx)
}

/// `SyntaxDeprecationEntry.textSuffix entry` (private): `: {text}` for the entry's message, if any.
pub fn text_suffix(entry: &SyntaxDeprecationEntry) -> MessageData {
    match entry.text_q().get() {
||||||| base
    let entry = deprecation_entry(env, &kind)?;
    let extra = || match entry.text_q().get() {
=======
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
>>>>>>> main
        Some(text) => m!(": ", text.as_str()),
        None => m!(""),
    }
}

/// The export of `textSuffix`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeprecatedSyntax.Basic.0.Lean.Elab.SyntaxDeprecationEntry.textSuffix"
)]
pub fn entry_text_suffix(entry: SyntaxDeprecationEntry) -> MessageData {
    text_suffix(&entry)
}

/// `Linter.getLinterValue linter.deprecated.syntax (← Linter.getLinterOptions)`.
fn syntax_linter_on(c: &mut CoreM<'_>) -> bool {
    let lo = crate::core::rt::log::get_linter_options(c);
    crate::elab::linter::init::get_linter_value(
        &crate::data::data::options::name("linter.deprecated.syntax"),
        true,
        &lo,
    )
}

/// `Linter.logLint Linter.linter.deprecated.syntax stx msg`.
fn log_lint(c: &mut CoreM<'_>, stx: &Syntax, msg: MessageData) -> R<()> {
    crate::core::rt::log::log_lint(
        c,
        &crate::data::data::options::name("linter.deprecated.syntax"),
        stx,
        msg,
    )
}

/// `checkDeprecatedSyntax stx macroStack`: a warning when `stx`'s kind is deprecated (unless
/// `linter.deprecated.syntax` is off or `Core.shouldCheckDeprecated stx` says otherwise). Syntax
/// the user wrote (its head token's source info original) is blamed itself, even inside a macro
/// expansion, with the replacement hint; macro-generated syntax blames the macro call that
/// produced it (naming the macro that called that one, when its kind differs).
pub fn check_deprecated_syntax(
    c: &mut CoreM<'_>,
    stx: &Syntax,
    macro_stack: &List<MacroStackElem>,
) -> R<()> {
    use crate::core::rt::core_m::CoreOps as _;
    let env = c.env();
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    let Some(entry) = deprecation_entry(env, &kind) else {
        return Ok(());
    };
    if !syntax_linter_on(c) {
        return Ok(());
    }
    if !crate::env::core_m_ops::should_check_deprecated(c, stx) {
        return Ok(());
    }
    let extra = text_suffix(&entry);
    if matches!(
        slean_init::core_data::init::prelude::syntax_get_head_info(stx).view(),
        SourceInfoView::Original { .. }
    ) {
        let hint = mk_replacement_hint(c, stx)?;
        let msg = MessageData::compose(
            m!("syntax '", kind.clone(), "' has been deprecated", extra),
            hint,
        );
        return log_lint(c, stx, msg);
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
            let expanded_from = if caller_kind != macro_kind {
                m!(" (expanded from '", caller_kind, "')")
            } else {
                m!("")
            };
            log_lint(
                c,
                &macro_stx,
                m!(
                    "macro '",
                    macro_kind,
                    "'",
                    expanded_from,
                    " produces deprecated syntax '",
                    kind,
                    "'",
                    extra
                ),
            )
        }
        [first] => {
            let macro_stx = first.before().clone();
            let macro_kind =
                slean_init::core_data::init::prelude::syntax_get_kind(macro_stx.clone());
            log_lint(
                c,
                &macro_stx,
                m!(
                    "macro '",
                    macro_kind,
                    "' produces deprecated syntax '",
                    kind,
                    "'",
                    extra
                ),
            )
        }
        _ => log_lint(c, stx, m!("syntax '", kind, "' has been deprecated", extra)),
    }
}

/// The export of `checkDeprecatedSyntax`.
#[lean_obj::lean_export("Lean.Elab.checkDeprecatedSyntax", boxed)]
pub fn entry_check_deprecated_syntax(
    c: &mut CoreM<'_>,
    stx: Syntax,
    macro_stack: List<MacroStackElem>,
) -> R<()> {
    check_deprecated_syntax(c, &stx, &macro_stack)
}

/// `checkDeprecatedQuotedSyntax stx`: a warning when `stx`, part of a syntax quotation, has a
/// deprecated kind, with the replacement hint. Syntax that expanding macros in the quotation
/// produced (synthetic source info) is not part of the quotation and is not reported.
pub fn check_deprecated_quoted_syntax(c: &mut CoreM<'_>, stx: &Syntax) -> R<()> {
    use crate::core::rt::core_m::CoreOps as _;
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    let Some(entry) = deprecation_entry(c.env(), &kind) else {
        return Ok(());
    };
    if matches!(
        slean_init::core_data::init::prelude::syntax_get_head_info(stx).view(),
        SourceInfoView::Synthetic { .. }
    ) {
        return Ok(());
    }
    if !syntax_linter_on(c) {
        return Ok(());
    }
    if !crate::env::core_m_ops::should_check_deprecated(c, stx) {
        return Ok(());
    }
    let hint = mk_replacement_hint(c, stx)?;
    let msg = MessageData::compose(
        m!(
            "quotation uses deprecated syntax '",
            kind,
            "'",
            text_suffix(&entry)
        ),
        hint,
    );
    log_lint(c, stx, msg)
}

/// The export of `checkDeprecatedQuotedSyntax`.
#[lean_obj::lean_export("Lean.Elab.checkDeprecatedQuotedSyntax", boxed)]
pub fn entry_check_deprecated_quoted_syntax(c: &mut CoreM<'_>, stx: Syntax) -> R<()> {
    check_deprecated_quoted_syntax(c, &stx)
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
