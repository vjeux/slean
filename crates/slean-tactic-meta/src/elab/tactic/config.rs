//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Config` (Lean/Elab/Tactic/Config.lean): the views of
//! a tactic's configuration items, and `expandFieldName`/`expandField` (a configuration field
//! resolved through the structure's parents). Not ported yet (the compiled originals run):
//! `elabConfig` (structure-instance quotations around a nested `Unhygienic.run` quotation) and the
//! `declare_config_elab` macros' `mkConfigElaborator`.

use lean_obj::LArray;
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::tactic::config::{ConfigItemView, ConfigItemViewApi as _};
#[allow(unused_imports)]
use lean_types::prelude::*;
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

type Res<T> = Result<T, lean_types::lean::exception::Exception>;

fn throw<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Res<T> {
    slean_meta::synth_instance::throw_error(m, msg)
}

fn of_const_name(n: &Name) -> lean_types::lean::message::MessageData {
    lean_calls::lean::message::of_const_name(n.clone(), false)
}

/// `expandFieldName structName fieldName`: the field's access through the structure's parents
/// (`toB.toA.x`) and the last projection function, for `x` itself.
pub fn expand_field_name(
    m: &mut lean_types::monad::MetaM<'_>,
    struct_name: Name,
    field_name: Name,
) -> Res<lean_types::Prod<Name, Name>> {
    use lean_types::lean::structure::StructureFieldInfoApi as _;
    use slean_core::rt::core_m::CoreOps as _;
    let env = m.inner().env();
    if !lean_calls::lean::structure::is_structure(env.clone(), struct_name.clone()) {
        return throw(
            m,
            slean_core::m!("`", of_const_name(&struct_name), "` is not a structure"),
        );
    }
    let Some(base_struct_name) =
        lean_calls::lean::structure::find_field_q(env.clone(), struct_name.clone(), &field_name)
            .get()
            .cloned()
    else {
        return throw(
            m,
            slean_core::m!(
                "Structure `",
                of_const_name(&struct_name),
                "` does not have a field named `",
                lean_calls::lean::message::of_name(field_name),
                "`"
            ),
        );
    };
    let Some(path) = lean_calls::lean::structure::get_path_to_base_structure_q(
        env.clone(),
        &base_struct_name,
        struct_name,
    )
    .get()
    .cloned() else {
        return throw(
            m,
            slean_core::m!(
                "Internal error: Failed to access field `",
                lean_calls::lean::message::of_name(field_name),
                "` in parent structure"
            ),
        );
    };
    let prefix = path.iter().fold(Name::anonymous(), |acc, s| {
        let simple =
            lean_calls::init::prelude::mk_simple(lean_calls::lean::data::name::get_string_bang(s));
        lean_calls::init::prelude::name_append_core(&acc, simple)
    });
    let field = lean_calls::init::prelude::name_append(prefix, field_name.clone());
    let info = lean_calls::lean::structure::get_field_info_q(env, base_struct_name, field_name);
    let info = info
        .get()
        .cloned()
        .expect("getFieldInfo?: findField? found the field");
    Ok(lean_types::Prod::new(field, info.proj_fn().clone()))
}

/// `expandField structName field`: a hierarchical field name (`a.b.c`) expanded one component
/// at a time, each through the structure its predecessor's projection returns.
pub fn expand_field(
    m: &mut lean_types::monad::MetaM<'_>,
    struct_name: Name,
    field: Name,
) -> Res<lean_types::Prod<Name, Name>> {
    use lean_types::init::prelude::NameView;
    use slean_core::rt::core_m::CoreOps as _;
    match field.view() {
        NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
            let simple = lean_calls::init::prelude::mk_simple(str.clone());
            expand_field_name(m, struct_name, simple)
        }
        NameView::Str { pre, str } => {
            let p = expand_field(m, struct_name.clone(), pre.clone())?;
            let (field1, proj_fn) = (p.fst().clone(), p.snd().clone());
            let not_structure =
                |m: &mut lean_types::monad::MetaM<'_>| -> Res<lean_types::Prod<Name, Name>> {
                    throw(
                        m,
                        slean_core::m!(
                            "Field `",
                            lean_calls::lean::message::of_name(field1.clone()),
                            "` of structure `",
                            of_const_name(&struct_name),
                            "` is not a structure"
                        ),
                    )
                };
            let info =
                lean_calls::lean::elab::tactic::config::get_const_info_at_expand_field(m, proj_fn)?;
            let body = lean_calls::lean::expr::get_forall_body(
                &lean_calls::lean::declaration::r_type(&info),
            );
            let lean_types::lean::expr::ExprView::Const {
                decl_name: struct_name2,
                ..
            } = body.view()
            else {
                return not_structure(m);
            };
            let struct_name2 = struct_name2.clone();
            if !lean_calls::lean::structure::is_structure(m.inner().env(), struct_name2.clone()) {
                return not_structure(m);
            }
            let simple = lean_calls::init::prelude::mk_simple(str.clone());
            let p2 = expand_field_name(m, struct_name2, simple)?;
            Ok(lean_types::Prod::new(
                lean_calls::init::prelude::name_append(field1, p2.fst().clone()),
                p2.snd().clone(),
            ))
        }
        _ => throw(m, slean_core::m!("Invalid configuration field")),
    }
}
