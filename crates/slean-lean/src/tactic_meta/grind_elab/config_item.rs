//! Port of the item evaluator Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Config.lean` gets from
//! `private declare_term_config_elab elabGrindConfigCore Grind.Config (evalConfig : Term →
//! TermElabM Grind.Config) where option config := fun _ item => evalConfig ⟨item.value⟩`
//! (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): `elabGrindConfigCore.evalConfigItem`,
//! the `EvalConfigItem Grind.Config` that `defEvalConfigItem` derives
//! (`src/Lean/Elab/ConfigEval/DeriveEvalConfigItem.lean`), built by slean-elab's config_eval engine
//! from `Grind.Config`'s descriptor (spec 002 FR20) with the `where` clause's `config` handler.

use crate::elab::config_eval::engine::{Handler, View};
use lean_obj::{Obj, Value};
use lean_types::lean::elab::config_eval::types::{ConfigItem, ConfigItemApi as _};

/// `elabGrindConfigCore.evalConfigItem evalConfig` (private): the derived evaluator over
/// `Grind.Config`'s fields, its `config` key given by `option config := fun _ item => evalConfig
/// ⟨item.value⟩`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.elabGrindConfigCore.evalConfigItem"
)]
pub fn eval_config_item(eval_config: Obj) -> Obj {
    let eval_config = lean_obj::Shared::new(eval_config);
    let config_handler = move |m: &mut lean_types::monad::TermM<'_>,
                               _config: Obj,
                               item: &ConfigItem|
          -> Result<Obj, lean_types::lean::exception::Exception> {
        lean_obj::closure::Closure::cast_ref(eval_config.get())
            .call(m, vec![item.value().clone().into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    };
    let view = View {
        omit: Vec::new(),
        handlers: vec![Handler {
            key: "config",
            wildcard: false,
            body: std::sync::Arc::new(config_handler),
        }],
    };
    crate::elab::config_eval::engine::eval_config_item(
        &<lean_types::init::grind::config::Config as lean_types::derive_config::LeanConfigTy>::TY,
        &view,
    )
}
