//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Config` (Lean/Elab/Tactic/Config.lean): the views of
//! a tactic's configuration items.
//!
//! Not ported yet (the compiled originals run): `elabConfig` with `expandField(Name)`, and the
//! `declare_config_elab` macros' `mkConfigElaborator`.

use lean_obj::LArray;
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::tactic::config::{ConfigItemView, ConfigItemViewApi as _};
use slean_tactic::syntax;

slean_sym::name! {
    K_CONFIG_ITEM = "Lean.Parser.Tactic.configItem",
    K_CONFIG = "Lean.Parser.Tactic.config",
    K_VAL_CONFIG_ITEM = "Lean.Parser.Tactic.valConfigItem",
    K_POS_CONFIG_ITEM = "Lean.Parser.Tactic.posConfigItem",
    K_NEG_CONFIG_ITEM = "Lean.Parser.Tactic.negConfigItem",
    K_IDENT = "ident",
    N_CONFIG = "config",
    N_BOOL_TRUE = "Bool.true",
    N_BOOL_FALSE = "Bool.false",
}

fn ts(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

fn view(item: &Syntax, option: Syntax, value: Syntax, bool: bool) -> ConfigItemView {
    ConfigItemView::mk(item.clone(), ts(option), ts(value), bool)
}

/// `mkConfigItemViews c`: each configuration item as its option, value and whether it was
/// written `+opt`/`-opt` (unrecognized items get `missing` for both).
pub fn mk_config_item_views(c: &LArray<TSyntax>) -> LArray<ConfigItemView> {
    use lean_types::init::prelude::TSyntaxApi as _;
    let missing = syntax::missing;
    LArray::from_vec(
        c.iter()
            .map(|item| {
                let item = item.raw();
                if !syntax::is_of_kind(item, K_CONFIG_ITEM.get()) {
                    if !syntax::is_of_kind(item, K_CONFIG.get()) {
                        return view(item, missing(), missing(), false);
                    }
                    // `(config%$tk := $value)`
                    let tk = syntax::arg(item, 1);
                    let option = lean_calls::init::meta::defs::mk_c_ident_from(
                        &tk,
                        N_CONFIG.get().clone(),
                        false,
                    );
                    return view(item, option.raw().clone(), syntax::arg(item, 3), false);
                }
                let inner = syntax::arg(item, 0);
                if syntax::is_of_kind(&inner, K_VAL_CONFIG_ITEM.get()) {
                    // `($option:ident := $value)`
                    let option = syntax::arg(&inner, 1);
                    if !syntax::is_of_kind(&option, K_IDENT.get()) {
                        return view(item, missing(), missing(), false);
                    }
                    return view(item, option, syntax::arg(&inner, 3), false);
                }
                let value = if syntax::is_of_kind(&inner, K_POS_CONFIG_ITEM.get()) {
                    N_BOOL_TRUE.get()
                } else if syntax::is_of_kind(&inner, K_NEG_CONFIG_ITEM.get()) {
                    N_BOOL_FALSE.get()
                } else {
                    return view(item, missing(), missing(), false);
                };
                let value =
                    lean_calls::init::meta::defs::mk_c_ident_from(item, value.clone(), false);
                view(item, syntax::arg(&inner, 1), value.raw().clone(), true)
            })
            .collect(),
    )
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn mk_config_item_views(c: lean_obj::Obj) -> LArray<ConfigItemView> {
        use lean_obj::Value as _;
        super::mk_config_item_views(&LArray::<TSyntax>::from_obj(c))
    }

    #[allow(dead_code)]
    fn _unused(_: Name) {}
}
