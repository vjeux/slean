//! Port of Lean v4.36.0's `src/Lean/Elab/ConfigEval/Extra.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0) on lean-obj's safe API: setting `Options` from configuration items through the
//! global option declarations.

#![forbid(unsafe_code)]

use super::basic::{check_not_bool, eval_term_or_expr_with_elab, get_curr_option_name, prev_root};
use lean_obj::{LArray, Obj};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::{OptionDeclApi as _, Options};
use lean_types::lean::elab::config_eval::types::{ConfigItem, ConfigItemApi as _};
use lean_types::lean::exception::Exception;
use lean_types::monad::TermM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `Options.set` (its type argument erased): `o.insert k (toDataValue v)`.
    fn options_set(inst: Obj, o: Options, k: Name, v: Obj) -> Options = "l_Lean_Options_set___redArg";
}

/// `throwErrorAt ref msg` at `TermElabM` (`evalSetOptions`'s specialization).
fn throw_error_at(
    m: &mut TermM<'_>,
    r#ref: Syntax,
    msg: lean_types::lean::message::MessageData,
) -> Result<Obj, Exception> {
    crate::elab::term::term_elab_m::with_ref(m, &r#ref, |m| {
        crate::elab::term::term_elab_m::throw_error(m, msg)
    })
}

lean_obj::global! {
    pub static EVAL_TERM_BOOL: Obj = "l_Lean_Elab_ConfigEval_EvalTerm_instBool";
    pub static EVAL_TERM_NAT: Obj = "l_Lean_Elab_ConfigEval_EvalTerm_instNat";
    pub static EVAL_TERM_INT: Obj = "l_Lean_Elab_ConfigEval_EvalTerm_instInt";
    pub static EVAL_TERM_STRING: Obj = "l_Lean_Elab_ConfigEval_EvalTerm_instString";
    pub static EVAL_TERM_NAME: Obj = "l_Lean_Elab_ConfigEval_EvalTerm_instName";
    pub static EVAL_EXPR_BOOL: Obj = "l_Lean_Elab_ConfigEval_EvalExpr_instBool";
    pub static EVAL_EXPR_NAT: Obj = "l_Lean_Elab_ConfigEval_EvalExpr_instNat";
    pub static EVAL_EXPR_INT: Obj = "l_Lean_Elab_ConfigEval_EvalExpr_instInt";
    pub static EVAL_EXPR_STRING: Obj = "l_Lean_Elab_ConfigEval_EvalExpr_instString";
    pub static EVAL_EXPR_NAME: Obj = "l_Lean_Elab_ConfigEval_EvalExpr_instName";
    pub static VALUE_BOOL: Obj = "l_Lean_KVMap_instValueBool";
    pub static VALUE_NAT: Obj = "l_Lean_KVMap_instValueNat";
    pub static VALUE_INT: Obj = "l_Lean_KVMap_instValueInt";
    pub static VALUE_STRING: Obj = "l_Lean_KVMap_instValueString";
    pub static VALUE_NAME: Obj = "l_Lean_KVMap_instValueName";
}

fn md(t: &str) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(t))
}

/// `EvalConfigItem.evalSetOptions optionPrefix opts item`: `opts` with the option
/// `optionPrefix ++ item's name` set to the item's value, typed by the option's declaration.
pub fn eval_set_options(
    m: &mut TermM<'_>,
    option_prefix: &Name,
    opts: Options,
    item: &ConfigItem,
) -> R<Options> {
    use lean_types::lean::elab::info_tree::types::{
        CompletionInfo, CompletionInfoApi as _, Info, InfoApi as _, OptionInfo, OptionInfoApi as _,
    };
    let opt_name = slean_init::core_data::init::prelude::name_append(
        option_prefix.clone(),
        get_curr_option_name(item),
    );
    let comps = slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(
        item.option_comps().iter().cloned().collect(),
    ));
    let prev_root = prev_root(item);
    crate::elab::info_tree::main::add_completion_info(
        m,
        CompletionInfo::option(slean_init::core_data::init::prelude::mk_null_node(
            LArray::from_vec(vec![prev_root, comps]),
        )),
    );
    let env = crate::core::rt::core_m::CoreOps::env(m.inner().inner());
    let decl =
        crate::data::data::options::option_decl(Some(&env), opt_name.clone()).map_err(|e| {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            use lean_types::lean::core_m::ContextApi as _;
            let msg = crate::data::vocab::message::message_of_format(Format::text(
                slean_init::system::init::system::io_error::to_string(e),
            ));
            Exception::error(m.inner().inner().ctx().r#ref().clone(), msg)
        })?;
    crate::elab::info_tree::main::push_info_leaf(
        m,
        Info::of_option_info(OptionInfo::mk(
            item.option().raw().clone(),
            opt_name.clone(),
            decl.decl_name().clone(),
        )),
    );
    let set = |m: &mut TermM<'_>, et: &Obj, ee: &Obj, val: &Obj| -> R<Options> {
        let v = eval_term_or_expr_with_elab(m, et, ee, item.value())?;
        Ok(options_set(val.clone(), opts.clone(), opt_name.clone(), v))
    };
    match decl.def_value().view() {
        DataValueView::OfBool { .. } => set(
            m,
            EVAL_TERM_BOOL.get(),
            EVAL_EXPR_BOOL.get(),
            VALUE_BOOL.get(),
        ),
        DataValueView::OfNat { .. } => {
            check_not_bool(m, item)?;
            set(m, EVAL_TERM_NAT.get(), EVAL_EXPR_NAT.get(), VALUE_NAT.get())
        }
        DataValueView::OfInt { .. } => {
            check_not_bool(m, item)?;
            set(m, EVAL_TERM_INT.get(), EVAL_EXPR_INT.get(), VALUE_INT.get())
        }
        DataValueView::OfString { .. } => {
            check_not_bool(m, item)?;
            set(
                m,
                EVAL_TERM_STRING.get(),
                EVAL_EXPR_STRING.get(),
                VALUE_STRING.get(),
            )
        }
        DataValueView::OfName { .. } => {
            check_not_bool(m, item)?;
            set(
                m,
                EVAL_TERM_NAME.get(),
                EVAL_EXPR_NAME.get(),
                VALUE_NAME.get(),
            )
        }
        _ => {
            let msg = [
                md("Cannot set `Syntax` option `"),
                crate::data::vocab::message::message_of_name(opt_name),
                md("`"),
            ]
            .into_iter()
            .reduce(lean_types::lean::message::MessageData::compose)
            .unwrap();
            throw_error_at(m, item.option().raw().clone(), msg)?;
            unreachable!("throwErrorAt returned")
        }
    }
}

/// Port entry of `evalSetOptions`.
pub mod entries {
    use super::*;

    /// `EvalConfigItem.evalSetOptions`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalConfigItem.evalSetOptions", boxed)]
    pub fn eval_set_options(
        m: &mut TermM<'_>,
        option_prefix: Name,
        opts: Options,
        item: ConfigItem,
    ) -> R<Options> {
        super::eval_set_options(m, &option_prefix, opts, &item)
    }
}
