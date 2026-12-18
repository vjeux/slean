//! Port of Lean v4.36.0's `src/Lean/Elab/ConfigEval/Basic.lean` (Copyright Lean FRO, Apache 2.0)
//! on lean-obj's safe API: configuration items (`ConfigItem`), their interpretation
//! (`foldConfigM` at `TermElabM`) and the `EvalConfigItem` drivers tactics call.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::{LString, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax, SyntaxView};
use lean_types::lean::elab::config_eval::types::{ConfigItem, ConfigItemApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::TermM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn s(text: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(text))
}

fn cat(parts: Vec<MessageData>) -> MessageData {
    parts
        .into_iter()
        .reduce(MessageData::compose)
        .unwrap_or_else(|| s(""))
}

pub(crate) mod imports {
    /// `throwErrorAt ref msg` at `TermElabM` (the compiled `ConfigItem.checkNotBool`'s
    /// specialization): `withRef ref (throwError msg)`.
    pub fn throw_error_at(
        m: &mut lean_types::monad::TermM<'_>,
        r#ref: lean_types::init::prelude::Syntax,
        msg: lean_types::lean::message::MessageData,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        crate::core::rt::monad_env::throw_error_at(m, &r#ref, msg)
    }

    /// `throwError msg` at `MetaM` (the compiled `EvalExpr.withWHNF`'s specialization).
    pub fn throw_error_meta(
        m: &mut lean_types::monad::MetaM<'_>,
        msg: lean_types::lean::message::MessageData,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        crate::core::rt::monad_env::throw_error(m, msg)
    }
}

/// `throwErrorAt ref msg` at `TermElabM`.
pub(crate) fn throw_error_at<T>(m: &mut TermM<'_>, r#ref: Syntax, msg: MessageData) -> R<T> {
    imports::throw_error_at(m, r#ref, msg)?;
    unreachable!("throwErrorAt returned")
}

// ---------------------------------------------------------------------------------------------
// Configuration items (Basic.lean: ConfigItem.isAnonymous … ConfigItem.addCompletionInfo)

/// `ConfigItem.isAnonymous item`: no option components left.
pub fn is_anonymous(item: &ConfigItem) -> bool {
    item.option_comps().iter().next().is_none()
}

/// `ConfigItem.root item`: the first option component, or `.missing`.
pub fn root(item: &ConfigItem) -> Syntax {
    item.option_comps()
        .iter()
        .next()
        .cloned()
        .unwrap_or_else(Syntax::missing)
}

/// `ConfigItem.getRootStr item`: the root's last string component, or `""`.
pub fn get_root_str(item: &ConfigItem) -> LString {
    match slean_init::core_data::init::prelude::syntax_get_id(&root(item)).view() {
        NameView::Str { str, .. } => str.clone(),
        _ => LString::new(""),
    }
}

/// `ConfigItem.prevRoot? item`.
pub fn prev_root_q(item: &ConfigItem) -> Option<Syntax> {
    item.prev_option_comps().iter().next().cloned()
}

/// `ConfigItem.prevRoot item`.
pub fn prev_root(item: &ConfigItem) -> Syntax {
    prev_root_q(item).unwrap_or_else(Syntax::missing)
}

/// `ConfigItem.getCurrOptionName item`: the remaining components' names, appended.
pub fn get_curr_option_name(item: &ConfigItem) -> Name {
    item.option_comps()
        .iter()
        .fold(Name::anonymous(), |acc, c| {
            slean_init::core_data::init::prelude::name_append_core(
                &acc,
                slean_init::core_data::init::prelude::syntax_get_id(c),
            )
        })
}

/// `ConfigItem.shift item`: the first component moved to the front of `prevOptionComps`.
pub fn shift(item: ConfigItem) -> ConfigItem {
    let r = root(&item);
    let tail = match item
        .option_comps()
        .iter()
        .skip(1)
        .cloned()
        .collect::<Vec<_>>()
    {
        v => List::from_vec(v),
    };
    let prev = List::cons(r, item.prev_option_comps().clone());
    item.with_option_comps(tail).with_prev_option_comps(prev)
}

/// `ConfigItem.checkNotBool item`.
pub fn check_not_bool(m: &mut TermM<'_>, item: &ConfigItem) -> R<()> {
    if item.bool_q().get().is_some() {
        let msg = cat(vec![
            s("Option is not boolean-valued, so `("),
            crate::data::vocab::message::message_of_name(item.orig_option_name().clone()),
            s(" := ...)` syntax must be used"),
        ]);
        return throw_error_at(m, item.option().raw().clone(), msg);
    }
    Ok(())
}

/// The ` `name`` and ` for `S`` parts of the invalid-option messages.
fn option_msgs(item: &ConfigItem, struct_name: Option<&Name>) -> (MessageData, MessageData) {
    let n = item.orig_option_name();
    let name_msg = if crate::data::data::name::is_anonymous(n) {
        s("")
    } else {
        cat(vec![
            s(" `"),
            crate::data::vocab::message::message_of_name(n.clone()),
            s("`"),
        ])
    };
    let struct_msg = match struct_name {
        Some(sn) => cat(vec![
            s(" for `"),
            crate::data::vocab::message_format::of_const_name_port(sn.clone(), false),
            s("`"),
        ]),
        None => s(""),
    };
    (name_msg, struct_msg)
}

/// `ConfigItem.throwInvalidOption item structName?`.
pub fn throw_invalid_option<T>(
    m: &mut TermM<'_>,
    item: &ConfigItem,
    struct_name: Option<&Name>,
) -> R<T> {
    let (name_msg, struct_msg) = option_msgs(item, struct_name);
    let msg = cat(vec![
        s("Invalid configuration option"),
        name_msg,
        struct_msg,
        s(""),
    ]);
    throw_error_at(m, item.option().raw().clone(), msg)
}

/// `ConfigItem.throwCannotSetOption item structName?`.
pub fn throw_cannot_set_option<T>(
    m: &mut TermM<'_>,
    item: &ConfigItem,
    struct_name: Option<&Name>,
) -> R<T> {
    let (name_msg, struct_msg) = option_msgs(item, struct_name);
    let msg = cat(vec![
        s("Cannot set option"),
        name_msg,
        struct_msg,
        s(" using configuration syntax."),
    ]);
    throw_error_at(m, item.option().raw().clone(), msg)
}

fn info_enabled(m: &TermM<'_>) -> bool {
    use crate::elab::info_tree::main::InfoTreeM as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    m.get_info_state().enabled()
}

fn env_contains(m: &TermM<'_>, n: &Name) -> bool {
    use lean_types::lean::core_m::StateApi as _;
    let env = m.inner().inner().with_state(|s| s.env().clone());
    crate::env::environment::contains(env, n.clone(), true)
}

/// `ConfigItem.addConstInfo item projFn`: when `projFn` exists, hover information for the root
/// (with info trees on) and `projFn` reported if it is deprecated, the hint offering its
/// replacement's last component when it is in the same namespace.
pub fn add_const_info(m: &mut TermM<'_>, item: &ConfigItem, proj_fn: &Name) -> R<()> {
    {
        // in case we are in Lean prelude
        if env_contains(m, proj_fn) {
            if info_enabled(m) {
                crate::elab::info_tree::main::add_const_info(
                    m.inner_mut().inner_mut(),
                    &root(item),
                    proj_fn,
                    None,
                )?;
            }
            use lean_types::lean::linter::deprecated::{DeprecationHint, DeprecationHintApi as _};
            let r = root(item);
            let mk = crate::elab::linter::deprecated::same_namespace_field_hint(&r, proj_fn, "");
            crate::elab::linter::deprecated::check_deprecated_at(
                m.inner_mut(),
                &r,
                proj_fn,
                DeprecationHint::custom(lean_obj::Value::into_obj(mk)),
            )?;
        }
        Ok(())
    }
}

/// `ConfigItem.addCompletionInfo item structName`: field completion at the root.
pub fn add_completion_info(m: &mut TermM<'_>, item: &ConfigItem, struct_name: &Name) -> R<()> {
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi as _};
    if info_enabled(m) && env_contains(m, struct_name) {
        let r = root(item);
        let id = slean_init::core_data::init::prelude::syntax_get_id(&r);
        let lctx = crate::lean_globals::lean::local_context::EMPTY
            .get()
            .clone();
        let info =
            CompletionInfo::field_id(r, lean_types::Option::some(id), lctx, struct_name.clone());
        crate::elab::info_tree::main::add_completion_info(m, info);
    }
    Ok(())
}

/// `stripParens t` (private): `((t))` unwrapped, as compiled code matches the quotation.
pub fn strip_parens(mut t: Syntax) -> Syntax {
    let is = |s: &Syntax, k: &[&str]| {
        slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), &name(k))
    };
    let arg = |s: &Syntax, i: usize| match s.view() {
        SyntaxView::Node { args, .. } => {
            args.iter().nth(i).cloned().unwrap_or_else(Syntax::missing)
        }
        _ => Syntax::missing(),
    };
    loop {
        if !is(&t, &["Lean", "Parser", "Term", "paren"]) {
            return t;
        }
        let lp = arg(&t, 0);
        if !is(&lp, &["Lean", "Parser", "Term", "hygienicLParen"]) {
            return t;
        }
        let hi = arg(&lp, 1);
        if !is(&hi, &["hygieneInfo"]) {
            return t;
        }
        if !slean_init::core_data::init::prelude::syntax_matches_ident(
            &arg(&hi, 0),
            &Name::anonymous(),
        ) {
            return t;
        }
        t = arg(&t, 1);
    }
}

// ---------------------------------------------------------------------------------------------
// Expression evaluation (Basic.lean: EvalExpr.withWHNF; Types.lean: throwUnsupportedExpr)

lean_obj::global! {
    /// `ConfigEval.unsupportedExprExceptionId`.
    pub static UNSUPPORTED_EXPR_EXCEPTION_ID: lean_types::lean::internal_exception_id::InternalExceptionId =
        "l_Lean_Elab_ConfigEval_unsupportedExprExceptionId";
}

fn unsupported_expr_id() -> usize {
    let id = UNSUPPORTED_EXPR_EXCEPTION_ID.get().clone();
    lean_obj::Nat::from_obj(id.into_obj())
        .to_small()
        .expect("exception id")
}

/// `throwUnsupportedExpr`.
pub fn throw_unsupported_expr<T>() -> R<T> {
    let id = UNSUPPORTED_EXPR_EXCEPTION_ID.get().clone();
    Err(Exception::internal(
        id,
        crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
    ))
}

/// `EvalExpr.withWHNF f e errMsg`: `f e`, else `f (← whnf e)` when `f` throws
/// `throwUnsupportedExpr`, else the could-not-evaluate error.
pub fn with_whnf<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    e: &lean_types::lean::expr::Expr,
    err_msg: MessageData,
    f: impl Fn(&mut lean_types::monad::MetaM<'_>, lean_types::lean::expr::Expr) -> R<T>,
) -> R<T> {
    let id = unsupported_expr_id();
    lean_obj::except::catch_internal_id(
        m,
        id,
        |m| f(m, e.clone()),
        |m, _| {
            lean_obj::except::catch_internal_id(
                m,
                id,
                |m| {
                    let w = crate::meta::whnf::exports::whnf_imp(m, e.clone())?;
                    f(m, w)
                },
                |m, _| {
                    let msg = cat(vec![
                        s("Could not evaluate the expression:"),
                        crate::data::vocab::message_format::indent_expr_port(e.clone()),
                        err_msg,
                    ]);
                    imports::throw_error_meta(m, msg)?;
                    unreachable!("throwError returned")
                },
            )
        },
    )
}

/// `throwUnsupportedExpr` at a monad given by its `MonadExceptOf Exception` instance (Types.lean):
/// the instance's `throw` applied to the internal exception.
pub fn throw_unsupported_expr_inst(
    inst: lean_types::init::prelude::MonadExceptOf<lean_obj::Obj>,
) -> lean_obj::Obj {
    use lean_types::init::prelude::MonadExceptOfApi as _;
    let id = UNSUPPORTED_EXPR_EXCEPTION_ID.get().clone();
    let ex = Exception::internal(
        id,
        crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
    );
    lean_obj::closure::Closure::from_obj(inst.throw().clone())
        .apply2(lean_obj::Obj::boxed(0), ex.into_obj())
}

/// Port entries of the configuration items and evaluation helpers.
pub mod entries {
    use super::*;

    /// `foldConfigM init cfg k onErr` (`[Monad m] [MonadRef m]`).
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.foldConfigM", erased = [0, 1], red_arg(x2, x3, x4, x5, x6, x7))]
    pub fn fold_config_m(
        monad: lean_types::init::prelude::Monad<Obj>,
        mref: lean_types::init::prelude::MonadRef<Obj>,
        init: Obj,
        cfg: Syntax,
        k: Obj,
        on_err: Obj,
    ) -> Obj {
        super::fold_config_m_generic(&monad, &mref, init, &cfg, &k, &on_err)
    }

    /// `foldConfigsM init cfgs k onErr` (`[Monad m] [MonadRef m]`).
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.foldConfigsM", erased = [0, 1], red_arg(x2, x3, x4, x5, x6, x7))]
    pub fn fold_configs_m(
        monad: lean_types::init::prelude::Monad<Obj>,
        mref: lean_types::init::prelude::MonadRef<Obj>,
        init: Obj,
        cfgs: lean_obj::LArray<Syntax>,
        k: Obj,
        on_err: Obj,
    ) -> Obj {
        let cfgs: Vec<Syntax> = cfgs.iter().cloned().collect();
        super::fold_configs_m_generic(&monad, &mref, init, &cfgs, &k, &on_err)
    }
    use lean_obj::Obj;

    /// `ConfigEval.throwUnsupportedExpr`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.throwUnsupportedExpr", erased = [0, 1], red_arg(x2))]
    pub fn throw_unsupported_expr(inst: lean_types::init::prelude::MonadExceptOf<Obj>) -> Obj {
        super::throw_unsupported_expr_inst(inst)
    }
    /// `ConfigItem.isAnonymous`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.ConfigItem.isAnonymous", boxed)]
    pub fn is_anonymous(item: &ConfigItem) -> bool {
        super::is_anonymous(item)
    }
    /// `ConfigItem.root`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.ConfigItem.root", boxed)]
    pub fn root(item: &ConfigItem) -> Syntax {
        super::root(item)
    }
    /// `ConfigItem.getRootStr`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.ConfigItem.getRootStr", boxed)]
    pub fn get_root_str(item: &ConfigItem) -> LString {
        super::get_root_str(item)
    }
    /// `ConfigItem.prevRoot?`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.ConfigItem.prevRoot?", boxed)]
    pub fn prev_root_q(item: &ConfigItem) -> lean_types::Option<Syntax> {
        lean_types::Option::from_option(super::prev_root_q(item))
    }
    /// `ConfigItem.prevRoot`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.ConfigItem.prevRoot", boxed)]
    pub fn prev_root(item: &ConfigItem) -> Syntax {
        super::prev_root(item)
    }
    /// `ConfigItem.getCurrOptionName`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.ConfigItem.getCurrOptionName")]
    pub fn get_curr_option_name(item: ConfigItem) -> Name {
        super::get_curr_option_name(&item)
    }
    /// `ConfigItem.shift`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.ConfigItem.shift")]
    pub fn shift(item: ConfigItem) -> ConfigItem {
        super::shift(item)
    }
    /// `ConfigItem.checkNotBool`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.ConfigItem.checkNotBool", boxed)]
    pub fn check_not_bool(m: &mut TermM<'_>, item: ConfigItem) -> R<()> {
        super::check_not_bool(m, &item)
    }
    /// `ConfigItem.throwInvalidOption`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.ConfigItem.throwInvalidOption", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn throw_invalid_option(
        m: &mut TermM<'_>,
        item: ConfigItem,
        struct_name: lean_types::Option<Name>,
    ) -> R<Obj> {
        super::throw_invalid_option(m, &item, struct_name.get())
    }
    /// `ConfigItem.throwCannotSetOption`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.ConfigItem.throwCannotSetOption", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn throw_cannot_set_option(
        m: &mut TermM<'_>,
        item: ConfigItem,
        struct_name: lean_types::Option<Name>,
    ) -> R<Obj> {
        super::throw_cannot_set_option(m, &item, struct_name.get())
    }
    /// `ConfigItem.addConstInfo`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.ConfigItem.addConstInfo", boxed)]
    pub fn add_const_info(m: &mut TermM<'_>, item: &ConfigItem, proj_fn: Name) -> R<()> {
        super::add_const_info(m, item, &proj_fn)
    }
    /// `ConfigItem.addCompletionInfo`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.ConfigItem.addCompletionInfo", boxed)]
    pub fn add_completion_info(m: &mut TermM<'_>, item: &ConfigItem, struct_name: Name) -> R<()> {
        super::add_completion_info(m, item, &struct_name)
    }
    /// `stripParens` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.Basic.0.Lean.Elab.ConfigEval.stripParens"
    )]
    pub fn strip_parens(
        t: lean_types::init::prelude::TSyntax,
    ) -> lean_types::init::prelude::TSyntax {
        lean_types::init::prelude::TSyntax::from_obj(
            super::strip_parens(Syntax::from_obj(t.into_obj())).into_obj(),
        )
    }
    /// `EvalExpr.withWHNF f e errMsg`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.withWHNF", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_whnf(
        m: &mut lean_types::monad::MetaM<'_>,
        f: Obj,
        e: lean_types::lean::expr::Expr,
        err_msg: MessageData,
    ) -> R<Obj> {
        super::with_whnf(m, &e, err_msg, |m, e| {
            lean_obj::closure::Closure::from_obj(f.clone())
                .call(m, vec![e.into_obj()])
                .map_err(Exception::from_obj)
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Interpretation and the drivers (Basic.lean: foldConfigM at TermElabM, EvalConfigItem.trySet,
// defaultOnErr, setConfig(s), setConfig(s)', evalTermWithRef, evalExprWithElab,
// evalTermOrExprWithElab)

pub(crate) mod drive_imports {
    /// `logException ex` at `TermElabM` (the compiled `EvalConfigItem.trySet`'s specialization).
    pub fn log_exception(
        m: &mut lean_types::monad::TermM<'_>,
        ex: lean_types::lean::exception::Exception,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        crate::elab::term::term_elab_m::log_exception(m, ex).map(|()| lean_obj::Obj::boxed(0))
    }

    lean_obj::import! {
        /// `runConfigElab mx` (CoreM).
        pub fn run_config_elab(m: &mut lean_types::monad::CoreM<'_>, mx: lean_obj::Obj) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
            "l_Lean_Elab_ConfigEval_runConfigElab___redArg"(mx, m..2);
        /// `eval.setConfig init cfg onErr logExceptions`, as a `TermElabM` closure.
        pub pap fn set_config_pap(eval: lean_obj::Obj, init: lean_obj::Obj, cfg: lean_types::init::prelude::Syntax, on_err: lean_obj::Obj, log: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig___redArg___boxed" / 12;
        /// `eval.setConfigs init cfgs onErr logExceptions`, as a `TermElabM` closure.
        pub pap fn set_configs_pap(eval: lean_obj::Obj, init: lean_obj::Obj, cfgs: lean_obj::Obj, on_err: lean_obj::Obj, log: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Elab_ConfigEval_EvalConfigItem_setConfigs___redArg___boxed" / 12;
    }
}

fn call_term(m: &mut TermM<'_>, f: &lean_obj::Obj, args: Vec<lean_obj::Obj>) -> R<lean_obj::Obj> {
    lean_obj::closure::Closure::from_obj(f.clone())
        .call(m, args)
        .map_err(|e| Exception::from_obj(e))
}

/// A configuration item with its defaulted fields (`origOptionName`, `optionComps`,
/// `prevOptionComps`).
fn mk_item(r#ref: Syntax, option: Syntax, value: Syntax, bool_q: Option<bool>) -> ConfigItem {
    let orig = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &slean_init::core_data::init::prelude::syntax_get_id(&option),
    );
    let comps =
        crate::data::vocab::syntax::ident_components(option.clone(), &lean_types::Option::none());
    ConfigItem::mk(
        r#ref,
        lean_types::init::prelude::TSyntax::from_obj(option.into_obj()),
        value,
        lean_types::Option::from_option(bool_q.map(lean_types::Boxed::new)),
        orig,
        comps,
        List::nil(),
    )
}

/// `atomAsIdent si val`: an atom read as an identifier.
fn atom_as_ident(si: &lean_types::init::prelude::SourceInfo, val: &LString) -> Syntax {
    let n = if val.as_str().contains('.') {
        slean_init::core_data::init::meta::defs::string_to_name(val.clone())
    } else {
        Name::str(Name::anonymous(), val.clone())
    };
    Syntax::ident(
        si.clone(),
        slean_init::core_data::init::prelude::string_to_raw_substring(val.clone()),
        n,
        List::nil(),
    )
}

fn get_ident_q(stx: &Syntax) -> Option<Syntax> {
    match stx.view() {
        SyntaxView::Ident { .. } => Some(stx.clone()),
        SyntaxView::Atom { info, val } => Some(atom_as_ident(info, val)),
        _ => None,
    }
}

fn c_ident_from(r#ref: &Syntax, b: bool) -> Syntax {
    let n = name(&["Bool", if b { "true" } else { "false" }]);
    Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_c_ident_from(r#ref, n, false).into_obj(),
    )
}

/// `foldConfigM init cfg k onErr` at `TermElabM`.
pub fn fold_config(
    m: &mut TermM<'_>,
    init: lean_obj::Obj,
    cfg: &Syntax,
    k: &mut dyn FnMut(&mut TermM<'_>, lean_obj::Obj, ConfigItem) -> R<lean_obj::Obj>,
    on_err: &mut dyn FnMut(&mut TermM<'_>, lean_obj::Obj, Syntax) -> R<lean_obj::Obj>,
) -> R<lean_obj::Obj> {
    use crate::elab::quot::{arg, args, is_of_kind, null_kind, num_args};
    let do_fail = |m: &mut TermM<'_>,
                   init: lean_obj::Obj,
                   on_err: &mut dyn FnMut(
        &mut TermM<'_>,
        lean_obj::Obj,
        Syntax,
    ) -> R<lean_obj::Obj>| {
        crate::elab::term::term_elab_m::with_ref(m, cfg, |m| on_err(m, init, cfg.clone()))
    };
    if is_of_kind(cfg, &null_kind()) {
        return fold_configs(m, init, &args(cfg), k, on_err);
    }
    let n = num_args(cfg);
    if n == 1 {
        return fold_config(m, init, &arg(cfg, 0), k, on_err);
    }
    if n >= 1 {
        let a0 = arg(cfg, 0);
        if let SyntaxView::Atom { val, .. } = a0.view() {
            let v = val.as_str();
            let pos_neg = match v {
                "+" => Some(true),
                "-" => Some(false),
                _ => None,
            };
            if let Some(b) = pos_neg {
                if n == 2 {
                    if let Some(ident) = get_ident_q(&arg(cfg, 1)) {
                        let value = c_ident_from(&a0, b);
                        return k(m, init, mk_item(cfg.clone(), ident, value, Some(b)));
                    }
                }
            } else if v == "(" && n <= 5 {
                if let Some(ident) = get_ident_q(&arg(cfg, 1)) {
                    return k(m, init, mk_item(cfg.clone(), ident, arg(cfg, 3), None));
                }
            }
        }
        return do_fail(m, init, on_err);
    }
    if let SyntaxView::Atom { info, val } = cfg.view() {
        let ident = atom_as_ident(info, val);
        let value = c_ident_from(cfg, true);
        return k(m, init, mk_item(cfg.clone(), ident, value, Some(true)));
    }
    do_fail(m, init, on_err)
}

/// `foldConfigM init cfg k onErr` at a generic monad (`[Monad m] [MonadRef m]`): the same
/// interpretation as [`fold_config`], building the action through the dictionaries (`k` and
/// `onErr` are the caller's closures, `onErr` under `withRef cfg`).
pub fn fold_config_m_generic(
    monad: &lean_types::init::prelude::Monad<lean_obj::Obj>,
    mref: &lean_types::init::prelude::MonadRef<lean_obj::Obj>,
    init: lean_obj::Obj,
    cfg: &Syntax,
    k: &lean_obj::Obj,
    on_err: &lean_obj::Obj,
) -> lean_obj::Obj {
    use crate::elab::quot::{arg, args, is_of_kind, null_kind, num_args};
    use lean_obj::closure::Closure;
    let call_k = |init: lean_obj::Obj, item: ConfigItem| {
        Closure::cast_ref(k).apply(vec![init, item.into_obj()])
    };
    let do_fail = |init: lean_obj::Obj| {
        let x = Closure::cast_ref(on_err).apply(vec![init, cfg.clone().into_obj()]);
        slean_init::core_data::init::prelude::with_ref(monad.clone(), mref.clone(), cfg.clone(), x)
    };
    if is_of_kind(cfg, &null_kind()) {
        return fold_configs_m_generic(monad, mref, init, &args(cfg), k, on_err);
    }
    let n = num_args(cfg);
    if n == 1 {
        return fold_config_m_generic(monad, mref, init, &arg(cfg, 0), k, on_err);
    }
    if n >= 1 {
        let a0 = arg(cfg, 0);
        if let SyntaxView::Atom { val, .. } = a0.view() {
            let v = val.as_str();
            let pos_neg = match v {
                "+" => Some(true),
                "-" => Some(false),
                _ => None,
            };
            if let Some(b) = pos_neg {
                if n == 2 {
                    if let Some(ident) = get_ident_q(&arg(cfg, 1)) {
                        let value = c_ident_from(&a0, b);
                        return call_k(init, mk_item(cfg.clone(), ident, value, Some(b)));
                    }
                }
            } else if v == "(" && n <= 5 {
                if let Some(ident) = get_ident_q(&arg(cfg, 1)) {
                    return call_k(init, mk_item(cfg.clone(), ident, arg(cfg, 3), None));
                }
            }
        }
        return do_fail(init);
    }
    if let SyntaxView::Atom { info, val } = cfg.view() {
        let ident = atom_as_ident(info, val);
        let value = c_ident_from(cfg, true);
        return call_k(init, mk_item(cfg.clone(), ident, value, Some(true)));
    }
    do_fail(init)
}

/// `foldConfigsM init cfgs k onErr` at a generic monad: `cfgs.foldlM` (`Array.foldlM`'s loop:
/// each item's action bound to the next, `pure` at the end).
pub fn fold_configs_m_generic(
    monad: &lean_types::init::prelude::Monad<lean_obj::Obj>,
    mref: &lean_types::init::prelude::MonadRef<lean_obj::Obj>,
    init: lean_obj::Obj,
    cfgs: &[Syntax],
    k: &lean_obj::Obj,
    on_err: &lean_obj::Obj,
) -> lean_obj::Obj {
    fold_configs_loop(
        monad,
        mref,
        lean_obj::LArray::from_vec(cfgs.to_vec()),
        0,
        init,
        k,
        on_err,
    )
}

fn fold_configs_loop(
    monad: &lean_types::init::prelude::Monad<lean_obj::Obj>,
    mref: &lean_types::init::prelude::MonadRef<lean_obj::Obj>,
    cfgs: lean_obj::LArray<Syntax>,
    i: usize,
    acc: lean_obj::Obj,
    k: &lean_obj::Obj,
    on_err: &lean_obj::Obj,
) -> lean_obj::Obj {
    let Some(cfg) = cfgs.get(i).cloned() else {
        return crate::meta::generic::monad_pure(monad, acc);
    };
    let x = fold_config_m_generic(monad, mref, acc, &cfg, k, on_err);
    if i + 1 == cfgs.len() {
        return x;
    }
    // The rest runs when `x` produced the next accumulator (its Lean values are captures).
    let rest = lean_obj::closure::Closure::from_fn_with(
        vec![
            monad.clone().into_obj(),
            mref.clone().into_obj(),
            cfgs.into_obj(),
            lean_obj::Obj::boxed(i + 1),
            k.clone(),
            on_err.clone(),
        ],
        1,
        |caps, args| {
            let acc = args.into_iter().next().expect("the accumulator");
            fold_configs_loop(
                lean_types::init::prelude::Monad::cast_ref(&caps[0]),
                lean_types::init::prelude::MonadRef::cast_ref(&caps[1]),
                lean_obj::LArray::<Syntax>::cast_ref(&caps[2]).clone(),
                caps[3].unbox().unwrap_or(0),
                acc,
                &caps[4],
                &caps[5],
            )
        },
    );
    crate::meta::generic::monad_bind(monad, x, rest)
}

/// `foldConfigsM init cfgs k onErr` at `TermElabM`.
pub fn fold_configs(
    m: &mut TermM<'_>,
    init: lean_obj::Obj,
    cfgs: &[Syntax],
    k: &mut dyn FnMut(&mut TermM<'_>, lean_obj::Obj, ConfigItem) -> R<lean_obj::Obj>,
    on_err: &mut dyn FnMut(&mut TermM<'_>, lean_obj::Obj, Syntax) -> R<lean_obj::Obj>,
) -> R<lean_obj::Obj> {
    let mut acc = init;
    for c in cfgs {
        acc = fold_config(m, acc, c, k, on_err)?;
    }
    Ok(acc)
}

/// `EvalConfigItem.trySet eval config item logExceptions`: `eval.set`, its exceptions logged
/// (abort exceptions dropped) when `logExceptions`.
pub fn try_set(
    m: &mut TermM<'_>,
    eval: &lean_obj::Obj,
    config: lean_obj::Obj,
    item: ConfigItem,
    log: bool,
) -> R<lean_obj::Obj> {
    let cfg2 = config.clone();
    lean_obj::except::try_catch(
        m,
        |m| call_term(m, eval, vec![config, item.into_obj()]),
        |m, ex: Exception| {
            if !log {
                return Err(ex);
            }
            if crate::elab::exception::is_abort_term_exception(&ex) {
                return Ok(cfg2);
            }
            drive_imports::log_exception(m, ex)?;
            Ok(cfg2)
        },
    )
}

/// `EvalConfigItem.defaultOnErr cfg cfgItem cfgType?`.
pub fn default_on_err(
    m: &mut TermM<'_>,
    cfg: lean_obj::Obj,
    cfg_item: &Syntax,
    cfg_type: Option<&lean_types::lean::expr::Expr>,
) -> R<lean_obj::Obj> {
    use crate::elab::quot::arg;
    use lean_types::lean::elab::info_tree::types::{
        CompletionInfo, CompletionInfoApi as _, TermInfo, TermInfoApi as _,
    };
    use lean_types::lean::elab::info_tree::types::{ElabInfo, ElabInfoApi as _};
    use lean_types::lean::expr::{Expr, ExprApi as _};
    if let Some(ty) = cfg_type {
        if info_enabled(m) {
            let a0 = arg(cfg_item, 0);
            if matches!(a0.view(), SyntaxView::Atom { .. })
                && matches!(arg(cfg_item, 1).view(), SyntaxView::Missing)
            {
                let one =
                    lean_types::lean::level::Level::succ(lean_types::lean::level::Level::zero());
                let id = Expr::r#const(name(&["id"]), List::from_vec(vec![one]));
                let dummy = Expr::r#const(name(&["_cfg_dummy"]), List::nil());
                let expr = Expr::app(Expr::app(id, ty.clone()), dummy);
                let info = TermInfo::mk(
                    ElabInfo::mk(name(&["ConfigEval"]), a0),
                    crate::lean_globals::lean::local_context::EMPTY
                        .get()
                        .clone(),
                    lean_types::Option::none(),
                    expr,
                    false,
                    false,
                );
                crate::elab::info_tree::main::add_completion_info(
                    m,
                    CompletionInfo::dot(info, lean_types::Option::none()),
                );
            }
        }
    }
    if crate::data::vocab::syntax::has_missing(cfg_item) {
        return Ok(cfg);
    }
    Err(crate::elab::exception::unsupported_syntax_exception())
}

/// `EvalConfigItem.setConfig eval init cfg onErr logExceptions`.
pub fn set_config(
    m: &mut TermM<'_>,
    eval: &lean_obj::Obj,
    init: lean_obj::Obj,
    cfg: &Syntax,
    on_err: &lean_obj::Obj,
    log: bool,
) -> R<lean_obj::Obj> {
    let mut k =
        |m: &mut TermM<'_>, c: lean_obj::Obj, item: ConfigItem| try_set(m, eval, c, item, log);
    let mut e = |m: &mut TermM<'_>, c: lean_obj::Obj, s: Syntax| {
        call_term(m, on_err, vec![c, s.into_obj()])
    };
    fold_config(m, init, cfg, &mut k, &mut e)
}

/// `EvalConfigItem.setConfigs eval init cfgs onErr logExceptions`.
pub fn set_configs(
    m: &mut TermM<'_>,
    eval: &lean_obj::Obj,
    init: lean_obj::Obj,
    cfgs: &[Syntax],
    on_err: &lean_obj::Obj,
    log: bool,
) -> R<lean_obj::Obj> {
    let mut k =
        |m: &mut TermM<'_>, c: lean_obj::Obj, item: ConfigItem| try_set(m, eval, c, item, log);
    let mut e = |m: &mut TermM<'_>, c: lean_obj::Obj, s: Syntax| {
        call_term(m, on_err, vec![c, s.into_obj()])
    };
    fold_configs(m, init, cfgs, &mut k, &mut e)
}

/// `EvalConfigItem.setConfig' eval init cfg onErr logExceptions` (CoreM): `init` for an empty
/// configuration, else `setConfig` in `runConfigElab`.
pub fn set_config_prime(
    m: &mut lean_types::monad::CoreM<'_>,
    eval: lean_obj::Obj,
    init: lean_obj::Obj,
    cfg: Syntax,
    on_err: lean_obj::Obj,
    log: bool,
) -> R<lean_obj::Obj> {
    use crate::elab::quot::{arg, matches_null, num_args};
    if matches_null(&cfg, 0) || (num_args(&cfg) == 1 && matches_null(&arg(&cfg, 0), 0)) {
        return Ok(init);
    }
    let mx =
        drive_imports::set_config_pap(eval, init, cfg, on_err, lean_obj::Obj::boxed(log as usize));
    drive_imports::run_config_elab(m, mx.into_obj())
}

/// `EvalConfigItem.setConfigs' eval init cfgs onErr logExceptions` (CoreM).
pub fn set_configs_prime(
    m: &mut lean_types::monad::CoreM<'_>,
    eval: lean_obj::Obj,
    init: lean_obj::Obj,
    cfgs: lean_obj::LArray<Syntax>,
    on_err: lean_obj::Obj,
    log: bool,
) -> R<lean_obj::Obj> {
    if cfgs.is_empty() {
        return Ok(init);
    }
    let mx = drive_imports::set_configs_pap(
        eval,
        init,
        cfgs.into_obj(),
        on_err,
        lean_obj::Obj::boxed(log as usize),
    );
    drive_imports::run_config_elab(m, mx.into_obj())
}

/// Port entries of the drivers.
pub mod drive_entries {
    use super::*;
    use lean_obj::Obj;
    type Eval = lean_types::lean::elab::config_eval::types::EvalConfigItem<Obj>;

    /// `EvalConfigItem.trySet`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalConfigItem.trySet", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn try_set(
        m: &mut TermM<'_>,
        eval: Eval,
        config: Obj,
        item: ConfigItem,
        log: bool,
    ) -> R<Obj> {
        super::try_set(m, &eval.into_obj(), config, item, log)
    }
    /// `EvalConfigItem.defaultOnErr`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalConfigItem.defaultOnErr", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn default_on_err(
        m: &mut TermM<'_>,
        cfg: Obj,
        cfg_item: &Syntax,
        cfg_type: lean_types::Option<lean_types::lean::expr::Expr>,
    ) -> R<Obj> {
        super::default_on_err(m, cfg, cfg_item, cfg_type.get())
    }
    /// `EvalConfigItem.setConfig`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalConfigItem.setConfig", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn set_config(
        m: &mut TermM<'_>,
        eval: Eval,
        init: Obj,
        cfg: Syntax,
        on_err: Obj,
        log: bool,
    ) -> R<Obj> {
        super::set_config(m, &eval.into_obj(), init, &cfg, &on_err, log)
    }
    /// `EvalConfigItem.setConfigs`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalConfigItem.setConfigs", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn set_configs(
        m: &mut TermM<'_>,
        eval: Eval,
        init: Obj,
        cfgs: &lean_obj::LArray<Syntax>,
        on_err: Obj,
        log: bool,
    ) -> R<Obj> {
        let v: Vec<Syntax> = cfgs.iter().cloned().collect();
        super::set_configs(m, &eval.into_obj(), init, &v, &on_err, log)
    }
    /// `EvalConfigItem.setConfig'`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalConfigItem.setConfig'", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn set_config_prime(
        m: &mut lean_types::monad::CoreM<'_>,
        eval: Eval,
        init: Obj,
        cfg: Syntax,
        on_err: Obj,
        log: bool,
    ) -> R<Obj> {
        super::set_config_prime(m, eval.into_obj(), init, cfg, on_err, log)
    }
    /// `EvalConfigItem.setConfigs'`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalConfigItem.setConfigs'", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn set_configs_prime(
        m: &mut lean_types::monad::CoreM<'_>,
        eval: Eval,
        init: Obj,
        cfgs: lean_obj::LArray<Syntax>,
        on_err: Obj,
        log: bool,
    ) -> R<Obj> {
        super::set_configs_prime(m, eval.into_obj(), init, cfgs, on_err, log)
    }
    #[allow(dead_code)]
    fn _unused(o: Obj) -> Obj {
        o.into_obj()
    }
}

// ---------------------------------------------------------------------------------------------
// The evaluators of a value term (Basic.lean: evalTermWithRef, evalExprWithElab,
// evalTermOrExprWithElab)

fn eval_term_field(inst: &lean_obj::Obj) -> lean_obj::Obj {
    inst.ctor()
        .map(|c| c.field(0).clone())
        .expect("EvalTerm instance")
}

/// `evalTermWithRef stx` (`[EvalTerm α]` given as `inst`): the value of `evalTerm stx` at `stx`.
pub fn eval_term_with_ref(
    m: &mut TermM<'_>,
    inst: &lean_obj::Obj,
    stx: &Syntax,
) -> R<lean_obj::Obj> {
    let f = eval_term_field(inst);
    let r = crate::elab::term::term_elab_m::with_ref(m, stx, |m| {
        call_term(m, &f, vec![stx.clone().into_obj()])
    })?;
    Ok(r.ctor().map(|c| c.field(0).clone()).expect("pair"))
}

/// `evalExprWithElab stx` (`[EvalExpr α]` given as `inst`): `stx` elaborated (with its expected
/// type), checked for `sorry` and unassigned metavariables, then evaluated.
pub fn eval_expr_with_elab(
    m: &mut TermM<'_>,
    inst: &lean_obj::Obj,
    stx: &Syntax,
) -> R<lean_obj::Obj> {
    use lean_types::lean::expr::Expr;
    let c = inst.ctor().expect("EvalExpr instance");
    let eval_expr = c.field(0).clone();
    let ty_q: lean_types::Option<Expr> = lean_types::Option::from_obj(c.field(1).clone());
    crate::elab::term::term_elab_m::with_ref(m, stx, |m| {
        let e = crate::elab::synthetic_m_vars::with_synthesize(
            m,
            |m| {
                crate::elab::term::term_elab_m::elab_term_ensuring_type(
                    m,
                    stx.clone(),
                    ty_q.clone(),
                    true,
                    true,
                    lean_types::Option::none(),
                )
            },
            lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::No as u8,
        )?;
        let e = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
            m, e,
        )?);
        if crate::data::util::sorry::has_sorry(&e) {
            if crate::data::util::sorry::has_synthetic_sorry(&e) {
                return Err(crate::elab::exception::abort_term_exception());
            }
            let msg = cat(vec![
                s("Expression contains `sorry`:"),
                crate::data::vocab::message_format::indent_expr_port(e.clone()),
            ]);
            return throw_error_term(m, msg);
        }
        let mvars = crate::meta::collect_mvars::exports::get_mvars(m.inner_mut(), e.clone())?;
        if crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
            m,
            &mvars,
            lean_types::Option::none(),
        )? {
            return Err(crate::elab::exception::abort_term_exception());
        }
        let id = unsupported_syntax_id();
        let e2 = e.clone();
        let ty2 = ty_q.clone();
        lean_obj::except::catch_internal_id(
            m,
            id,
            |m| {
                lean_obj::closure::Closure::from_obj(eval_expr.clone())
                    .call(m.inner_mut(), vec![e.clone().into_obj()])
                    .map_err(Exception::from_obj)
            },
            |m, _| {
                let extra = match ty2.get() {
                    Some(ty) => cat(vec![
                        s("\nof type `"),
                        crate::data::vocab::message_format::of_expr_port(ty.clone()),
                        s("`"),
                    ]),
                    None => s(""),
                };
                let msg = cat(vec![
                    s("Could not evaluate the expression"),
                    crate::data::vocab::message_format::indent_expr_port(e2),
                    extra,
                ]);
                throw_error_term(m, msg)
            },
        )
    })
}

/// `evalTermOrExprWithElab stx`: `evalTerm`, else (on unsupported syntax) `evalExprWithElab`.
pub fn eval_term_or_expr_with_elab(
    m: &mut TermM<'_>,
    inst_term: &lean_obj::Obj,
    inst_expr: &lean_obj::Obj,
    stx: &Syntax,
) -> R<lean_obj::Obj> {
    let f = eval_term_field(inst_term);
    let id = unsupported_syntax_id();
    crate::elab::term::term_elab_m::with_ref(m, stx, |m| {
        lean_obj::except::catch_internal_id(
            m,
            id,
            |m| {
                let r = call_term(m, &f, vec![stx.clone().into_obj()])?;
                Ok(r.ctor().map(|c| c.field(0).clone()).expect("pair"))
            },
            |m, _| eval_expr_with_elab(m, inst_expr, stx),
        )
    })
}

/// `throwError msg` at `TermElabM`.
fn throw_error_term<T>(m: &mut TermM<'_>, msg: MessageData) -> R<T> {
    crate::elab::term::term_elab_m::throw_error(m, msg)
}

/// Port entries of the value evaluators.
pub mod eval_entries {
    use super::*;
    use lean_obj::Obj;
    type ETerm = lean_types::lean::elab::config_eval::types::EvalTerm<Obj>;
    type EExpr = lean_types::lean::elab::config_eval::types::EvalExpr<Obj>;
    type TS = lean_types::init::prelude::TSyntax;

    /// `evalTermWithRef`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.evalTermWithRef", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn eval_term_with_ref(m: &mut TermM<'_>, inst: ETerm, stx: TS) -> R<Obj> {
        super::eval_term_with_ref(m, &inst.into_obj(), &Syntax::from_obj(stx.into_obj()))
    }
    /// `evalExprWithElab`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.evalExprWithElab", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn eval_expr_with_elab(m: &mut TermM<'_>, inst: EExpr, stx: TS) -> R<Obj> {
        super::eval_expr_with_elab(m, &inst.into_obj(), &Syntax::from_obj(stx.into_obj()))
    }
    /// `evalTermOrExprWithElab`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.evalTermOrExprWithElab", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn eval_term_or_expr_with_elab(
        m: &mut TermM<'_>,
        inst_term: ETerm,
        inst_expr: EExpr,
        stx: TS,
    ) -> R<Obj> {
        super::eval_term_or_expr_with_elab(
            m,
            &inst_term.into_obj(),
            &inst_expr.into_obj(),
            &Syntax::from_obj(stx.into_obj()),
        )
    }
}

fn unsupported_syntax_id() -> usize {
    let id = crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID
        .get()
        .clone();
    lean_obj::Nat::from_obj(id.into_obj())
        .to_small()
        .expect("exception id")
}

/// `withSaveInfoContext x` at `TermElabM` (the compiled `runConfigElab`'s specialization), `x`
/// a `TermElabM` action.
fn with_save_info_context_at(m: &mut TermM<'_>, x: lean_obj::Obj) -> R<lean_obj::Obj> {
    crate::elab::info_tree::main::with_save_info_context_term(m, |m| {
        lean_obj::closure::Closure::cast_ref(&x)
            .call(m, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

/// `runConfigElab mx : CoreM α` (src/Lean/Elab/ConfigEval/Basic.lean): `MetaM.run' <|
/// TermElabM.run' <| withSaveInfoContext mx`, on fresh meta and term contexts and states.
#[lean_obj::lean_export("Lean.Elab.ConfigEval.runConfigElab", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn run_config_elab(
    m: &mut lean_types::monad::CoreM<'_>,
    mx: lean_obj::Obj,
) -> R<lean_obj::Obj> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, m.reborrow(), |m2| {
        let mut mm = m2.reborrow();
        // `mx` is a Lean value: a capture of the closure (spec 003 FR13), not of the Rust fn.
        let inner = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
            vec![mx],
            0,
            |tm, caps, _| with_save_info_context_at(tm, caps[0].clone()).map_err(|e| e.into_obj()),
        );
        let tst = crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
            .get()
            .clone();
        crate::elab::term::term_elab_m::term_elab_m_run_prime(
            &mut mm,
            inner.into_obj(),
            crate::elab::port_util::default_term_context(),
            tst,
        )
    });
    r
}

/// Startup code of `Lean.Elab.ConfigEval.Types`.
pub mod types_startup {
    /// `builtin_initialize unsupportedExprExceptionId : InternalExceptionId ←
    /// registerInternalExceptionId `ConfigEval.unsupportedExpr`: its `initFn`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.Types.0.Lean.Elab.ConfigEval.initFn._@.Lean.Elab.ConfigEval.Types.3111895740._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_unsupported_expr_exception_id() -> Result<
        lean_types::lean::internal_exception_id::InternalExceptionId,
        lean_types::init::system::io_error::Error,
    > {
        // The configuration engine, for the `declare_config_elab` ports below this crate.
        crate::core::config_elab::register(crate::elab::config_eval::engine::elab_config_plain);
        crate::env::internal_exception_id::register_internal_exception_id(
            lean_obj::Shared::new(crate::core::rt::names::name(&[
                "ConfigEval",
                "unsupportedExpr",
            ]))
            .into_inner(),
        )
    }
}
