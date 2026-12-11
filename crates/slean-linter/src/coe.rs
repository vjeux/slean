//! Port of Lean v4.36.0's `src/Lean/Linter/Coe.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: the coercion linter's `run` (`coeLinter._lam_0`), which every command runs:
//! uses of deprecated coercions, and of coercions banned in Lean's core library.

#![forbid(unsafe_code)]

use lean_containers::persistent_array::PersistentArrayExt;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::info_tree::types::{InfoTree, InfoView};
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    /// `getMainModule` at `CommandElabM`, as compiled `coeLinter` specializes it.
    fn get_main_module(m: &mut CommandM<'_>) -> Result<Name, Exception> =
        "l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0"(m..2);
    /// `getLinterOptions` at `CommandElabM`, as compiled `coeLinter` specializes it.
    fn get_linter_options(m: &mut CommandM<'_>) -> Result<LinterOptions, Exception> =
        "l_Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1"(m..2);
    /// `getInfoTrees` at `CommandElabM`, as compiled `coeLinter` specializes it.
    fn get_info_trees(m: &mut CommandM<'_>) -> Result<PersistentArray<InfoTree>, Exception> =
        "l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Coe_coeLinter_spec__2"(m..2);
    /// `logWarningAt` at `CommandElabM`, as compiled `coeLinter` specializes it.
    fn log_warning_at(m: &mut CommandM<'_>, r#ref: lean_types::init::prelude::Syntax, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5"(r#ref, msg, m..2);
    /// `logLint` at `CommandElabM`, as compiled `coeLinter` specializes it.
    fn log_lint(m: &mut CommandM<'_>, opt: Obj, stx: lean_types::init::prelude::Syntax, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3"(opt, stx, msg, m..2);
}

lean_obj::global! {
    /// `linter.deprecatedCoercions : Lean.Option Bool`.
    pub static LINTER_DEPRECATED_COERCIONS: Obj = "l_Lean_Linter_Coe_linter_deprecatedCoercions";
    /// `coercionsBannedInCore : Array Name`.
    pub static COERCIONS_BANNED_IN_CORE: Obj = "l_Lean_Linter_Coe_coercionsBannedInCore";
}

fn s(text: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(text))
}

/// `coeLinter.run`: every coercion a term of the command expanded (the `CoeExpansionTrace`s of
/// its info trees) checked against `coercionsBannedInCore` in core modules, and against the
/// `deprecated` attribute when `linter.deprecatedCoercions` is on.
pub fn run(m: &mut CommandM<'_>) -> R<()> {
    use lean_types::lean::elab::info_tree::types::CustomInfoApi as _;
    use lean_types::lean::elab::term::term_elab_m::{CoeExpansionTrace, CoeExpansionTraceApi as _};
    let main_module = get_main_module(m)?;
    let root = lean_calls::init::meta::defs::get_root(&main_module);
    let is_core = main_module == name(&["elab", "linterCoe"])
        || root == name(&["Init"])
        || root == name(&["Std"]);
    let lo = get_linter_options(m)?;
    let should_warn =
        crate::init::get_linter_value(&name(&["linter", "deprecatedCoercions"]), true, &lo);
    let trees = get_info_trees(m)?;
    let trees: Vec<InfoTree> = trees.foldl(Vec::new(), |mut v, t| {
        v.push(t.clone());
        v
    });
    let trace_ty = name(&["Lean", "Elab", "Term", "CoeExpansionTrace"]);
    let banned: Vec<Name> = LArray::<Name>::from_obj(COERCIONS_BANNED_IN_CORE.get().clone())
        .iter()
        .cloned()
        .collect();
    for tree in &trees {
        crate::info_util::visit_m(tree, None, &mut |_, info, _| -> R<bool> {
            if let InfoView::OfCustomInfo { i: ci } = info.view() {
                if let Some(v) = crate::info_util::dynamic_get(ci.value(), &trace_ty) {
                    let trace = CoeExpansionTrace::from_obj(v);
                    let decls: Vec<Name> = trace.expanded_coe_decls().iter().cloned().collect();
                    for coe_decl in decls {
                        if is_core && banned.contains(&coe_decl) {
                            let msg = [
                                s("This term uses the coercion `"),
                                lean_calls::lean::message::of_name(coe_decl.clone()),
                                s("`, which is banned in Lean's core library."),
                            ]
                            .into_iter()
                            .reduce(MessageData::compose)
                            .unwrap();
                            log_warning_at(m, ci.stx().clone(), msg)?;
                        }
                        if should_warn {
                            let env = {
                                use lean_types::lean::elab::command::StateApi as _;
                                m.with_state(|st| st.env().clone())
                            };
                            if !crate::deprecated::is_deprecated(&env, &coe_decl) {
                                continue;
                            }
                            let msg = [
                                s("This term uses the deprecated coercion `"),
                                lean_calls::lean::message::of_const_name(coe_decl.clone(), true),
                                s("`."),
                            ]
                            .into_iter()
                            .reduce(MessageData::compose)
                            .unwrap();
                            let tagged = MessageData::tagged(
                                name(&["Lean", "Linter", "deprecatedAttr"]),
                                msg,
                            );
                            log_lint(
                                m,
                                LINTER_DEPRECATED_COERCIONS.get().clone(),
                                ci.stx().clone(),
                                tagged,
                            )?;
                        }
                    }
                }
            }
            Ok(true)
        })?;
    }
    Ok(())
}

/// Port entries of the coercion linter.
pub mod entries {
    use super::*;

    /// `coeLinter._lam_0` (`run`; its syntax argument is unused).
    pub fn lam_0(m: &mut CommandM<'_>, _stx: &Obj) -> Result<Obj, Exception> {
        run(m)?;
        Ok(Obj::boxed(0))
    }
}

/// `shouldWarnOnDeprecatedCoercions : m Bool` (src/Lean/Linter/Coe.lean): `return (←
/// getOptions).get linter.deprecatedCoercions.name true` (`MonadOptions m`'s instance is its
/// `getOptions` action).
pub fn should_warn_on_deprecated_coercions(
    inst: lean_types::init::prelude::Monad<lean_obj::Obj>,
    get_options: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
) -> lean_obj::Obj {
    let d = slean_data::monad::Dict::new(&inst);
    d.bind_with(
        lean_obj::Value::into_obj(get_options),
        vec![d.inst()],
        |c, opts| {
            let name = ["linter", "deprecatedCoercions"].iter().fold(
                lean_types::init::prelude::Name::anonymous(),
                |p, s| {
                    use lean_types::init::prelude::NameApi as _;
                    lean_types::init::prelude::Name::str(p, lean_obj::LString::new(s))
                },
            );
            let opts = lean_types::lean::data::options::Options::from_obj(opts);
            let b = slean_data::data::options::get_bool(&opts, &name, true);
            slean_data::monad::Dict::of(&c[0]).pure(lean_obj::Obj::boxed(b as usize))
        },
    )
}
