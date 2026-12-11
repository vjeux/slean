//! Port of Lean v4.36.0's `src/Lean/Linter/InternalModule.lean` (Copyright Lean FRO, Apache 2.0)
//! on lean-obj's safe API: which modules and declarations are internal, and the `internalModule`
//! linter (`internalModuleLinter._lam_0`, under the compiled `withSetOptionIn`).

#![forbid(unsafe_code)]

use lean_containers::persistent_array::PersistentArrayExt;
use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    /// `getLinterOptions` at `CommandElabM`, as compiled `internalModuleLinter` specializes it.
    fn get_linter_options(m: &mut CommandM<'_>) -> Result<LinterOptions, Exception> =
        "l_Lean_Linter_getLinterOptions___at___00Lean_Linter_InternalModule_internalModuleLinter_spec__0"(m..2);
    /// `getInfoTrees` at `CommandElabM`, as compiled `internalModuleLinter` specializes it.
    fn get_info_trees(m: &mut CommandM<'_>) -> Result<PersistentArray<InfoTree>, Exception> =
        "l_Lean_Elab_getInfoTrees___at___00Lean_Linter_InternalModule_internalModuleLinter_spec__3"(m..2);
    /// `logLint` at `CommandElabM`, as compiled `internalModuleLinter` specializes it.
    fn log_lint(m: &mut CommandM<'_>, opt: Obj, stx: lean_types::init::prelude::Syntax, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_Linter_logLint___at___00Lean_Linter_InternalModule_internalModuleLinter_spec__1"(opt, stx, msg, m..2);
}

lean_obj::global! {
    /// `linter.coreInternal.internalModule : Lean.Option Bool`.
    pub static LINTER_INTERNAL_MODULE: Obj = "l_Lean_Linter_linter_coreInternal_internalModule";
}

/// `hasInternalNameComponent n`: a component of `n` is `Internal`.
pub fn has_internal_name_component(n: &Name) -> bool {
    match n.view() {
        NameView::Str { pre, str } => {
            str.as_str() == "Internal" || has_internal_name_component(pre)
        }
        NameView::Num { pre, .. } => has_internal_name_component(pre),
        NameView::Anonymous => false,
    }
}

/// `isInternalModule mod`.
pub fn is_internal_module(module: &Name) -> bool {
    let prefixes = [
        name(&["Init", "Omega"]),
        name(&["Init", "Grind"]),
        name(&["Lean"]),
        name(&["Lake"]),
        name(&["IMLinterTest"]),
    ];
    has_internal_name_component(module)
        || prefixes
            .iter()
            .any(|p| lean_calls::lean::data::name::is_prefix_of(p, module))
}

/// `isInternalDecl declName`.
pub fn is_internal_decl(decl_name: &Name) -> bool {
    lean_calls::lean::private_name::is_private_name(decl_name)
        || [name(&["Lean"]), name(&["Lake"])]
            .iter()
            .any(|p| lean_calls::lean::data::name::is_prefix_of(p, decl_name))
        || has_internal_name_component(decl_name)
}

fn s(text: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(text))
}

/// `internalModuleLinter.run`: in an internal module, every new declaration of the command that
/// is not internal itself.
pub fn run(m: &mut CommandM<'_>) -> Result<(), Exception> {
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    if m.with_state(|st| lean_calls::lean::message::has_errors(st.messages())) {
        return Ok(());
    }
    let lo = get_linter_options(m)?;
    if !crate::init::get_linter_value(
        &name(&["linter", "coreInternal", "internalModule"]),
        false,
        &lo,
    ) {
        return Ok(());
    }
    let env = m.with_state(|st| st.env().clone());
    let main_module = lean_calls::lean::environment::main_module(&env);
    if !is_internal_module(&main_module) {
        return Ok(());
    }
    let mut seen: std::collections::HashSet<Name> = std::collections::HashSet::new();
    let trees = get_info_trees(m)?;
    let trees: Vec<InfoTree> = trees.foldl(Vec::new(), |mut v, t| {
        v.push(t.clone());
        v
    });
    for t in &trees {
        for decl_name in crate::util::get_new_decls(t) {
            if !seen.insert(decl_name.clone()) {
                continue;
            }
            if !lean_calls::lean::environment::contains(env.clone(), decl_name.clone(), true) {
                continue;
            }
            if is_internal_decl(&decl_name) {
                continue;
            }
            let msg = [
                s("`"),
                lean_calls::lean::message::of_const_name(decl_name.clone(), false),
                s("` is a non-internal declaration in the internal module `"),
                lean_calls::lean::message::of_name(main_module.clone()),
                s("`; declarations in internal modules should themselves be internal.\n\nMake the declaration private, or put it into an internal namespace, or, if the declaration is supposed to be part of the standard library, move it into a file that is part of the standard library.\n\nFor core-specific helper functions about basic types, recall that after `open Lean`, a declaration like `Lean.List.foo` will be available for generalized field notation on lists."),
            ]
            .into_iter()
            .reduce(MessageData::compose)
            .unwrap();
            let r#ref = m.ctx().r#ref().clone();
            log_lint(m, LINTER_INTERNAL_MODULE.get().clone(), r#ref, msg)?;
        }
    }
    Ok(())
}

/// Port entries of the `internalModule` linter.
pub mod entries {
    use super::*;

    /// `InternalModule.hasInternalNameComponent`.
    pub fn has_internal_name_component(n: &Name) -> bool {
        super::has_internal_name_component(n)
    }
    /// `InternalModule.isInternalModule`.
    pub fn is_internal_module(module: &Name) -> bool {
        super::is_internal_module(module)
    }
    /// `InternalModule.isInternalDecl`.
    pub fn is_internal_decl(decl_name: &Name) -> bool {
        super::is_internal_decl(decl_name)
    }
    /// `internalModuleLinter._lam_0` (`run`'s body under `withSetOptionIn`).
    pub fn lam_0(m: &mut CommandM<'_>, _stx: &Obj) -> Result<Obj, Exception> {
        run(m)?;
        Ok(Obj::boxed(0))
    }
}
