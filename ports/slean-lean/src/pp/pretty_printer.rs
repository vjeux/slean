//! Port of part of Lean v4.36.0's `src/Lean/PrettyPrinter.lean` (Copyright Sebastian Ullrich,
//! Apache 2.0) on lean-obj's safe API: `noContext`, which strips the message contexts from the
//! errors the pretty-printing functions throw.

#![forbid(unsafe_code)]

use lean_obj::LArray;
use lean_types::lean::message::{MessageData, MessageDataApi, MessageDataView};

/// `noContext msg` (private): `msg` without its `withContext` wrappers, kept below the other
/// structural constructors.
pub fn no_context(msg: &MessageData) -> MessageData {
    match msg.view() {
        MessageDataView::WithContext { a1, .. } => no_context(a1),
        MessageDataView::WithNamingContext { a0, a1 } => {
            MessageData::with_naming_context(a0.clone(), no_context(a1))
        }
        MessageDataView::Nest { a0, a1 } => MessageData::nest(a0.clone(), no_context(a1)),
        MessageDataView::Group { a0 } => MessageData::group(no_context(a0)),
        MessageDataView::Compose { a0, a1 } => MessageData::compose(no_context(a0), no_context(a1)),
        MessageDataView::Tagged { a0, a1 } => MessageData::tagged(a0.clone(), no_context(a1)),
        MessageDataView::Trace {
            data,
            msg: header,
            children,
        } => {
            let cs: Vec<MessageData> = children.iter().map(no_context).collect();
            MessageData::trace(data.clone(), no_context(header), LArray::from_vec(cs))
        }
        _ => msg.clone(),
    }
}

/// Port entries of `Lean.PrettyPrinter`, with abi-gen's signatures.
pub mod entries {
    use super::*;

    /// `noContext` (private).
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.0.Lean.PrettyPrinter.noContext")]
    pub fn no_context(msg: MessageData) -> MessageData {
        super::no_context(&msg)
    }
}

// ---------------------------------------------------------------------------------------------
// `ppCategory` and the category printers

use lean_obj::Obj;
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::{Name, NameApi, Syntax, TSyntax};
use lean_types::lean::hygiene::{NameSanitizerState, NameSanitizerStateApi};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type Exception = lean_types::lean::exception::Exception;

fn cat(parts: &[&str]) -> Name {
    parts.iter().fold(Name::anonymous(), |p, s| {
        Name::str(p, lean_obj::LString::new(s))
    })
}

/// `ppCategory cat stx`: sanitized, parenthesized, formatted.
pub fn pp_category(m: &mut CoreM<'_>, cat_name: Name, stx: Syntax) -> Result<Format, Exception> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use slean_rt::containers::tree_map::raw;
    let opts = m.ctx().to_cold().options().clone();
    let st = NameSanitizerState::mk(opts, raw::empty(), raw::empty());
    let r = crate::env::hygiene::sanitize_syntax(stx, st);
    // `StateM.run'`: the result, the final state dropped
    let stx = Syntax::from_obj(
        lean_types::containers::Prod::<Obj, Obj>::from_obj(r)
            .fst()
            .clone(),
    );
    let stx = crate::pp::parenthesizer::parenthesize_category(m, cat_name.clone(), stx)?;
    crate::pp::formatter::format_category(m, cat_name, stx)
}

/// Port entries of the category printers.
pub mod entries2 {
    use super::*;

    /// `ppCategory`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.ppCategory", boxed)]
    pub fn pp_category(
        m: &mut CoreM<'_>,
        cat_name: Name,
        stx: Syntax,
    ) -> Result<Format, Exception> {
        super::pp_category(m, cat_name, stx)
    }
    /// `ppTerm`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.ppTerm", boxed)]
    pub fn pp_term(m: &mut CoreM<'_>, stx: TSyntax) -> Result<Format, Exception> {
        super::pp_category(m, cat(&["term"]), stx.raw().clone())
    }
    /// `ppTactic`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.ppTactic", boxed)]
    pub fn pp_tactic(m: &mut CoreM<'_>, stx: TSyntax) -> Result<Format, Exception> {
        super::pp_category(m, cat(&["tactic"]), stx.raw().clone())
    }
    /// `ppCommand`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.ppCommand", boxed)]
    pub fn pp_command(m: &mut CoreM<'_>, stx: TSyntax) -> Result<Format, Exception> {
        super::pp_category(m, cat(&["command"]), stx.raw().clone())
    }
}

// ---------------------------------------------------------------------------------------------
// Expressions (PrettyPrinter.lean: ppUsing, ppExpr, ppExprWithInfos, ppConstNameWithInfos,
// ppSignature)

use lean_types::lean::expr::Expr;
use lean_types::lean_std::data::tree_map::basic::TreeMap;

type InfoMap = TreeMap<lean_obj::Nat, lean_types::lean::elab::info_tree::types::Info>;

lean_obj::import! {
    /// `maybePrependExprSizes e f` (private, `pp.exprSizes`): the compiled symbol, which the port
    /// below replaces once switched on.
    fn maybe_prepend_expr_sizes(m: &mut lean_types::monad::MetaM<'_>, e: Expr, f: Format) -> Result<Format, Exception> =
        "l___private_Lean_PrettyPrinter_0__Lean_PrettyPrinter_maybePrependExprSizes"(e, f, m..4);
}

fn checked_options_meta(
    m: &lean_types::monad::MetaM<'_>,
) -> lean_types::lean::data::options::Options {
    crate::env::core_m_ops::checked_options(m.inner().ctx())
}

/// `(← getLCtx).sanitizeNames.run' { options := (← getOptions) }`.
fn sanitized_lctx(
    m: &lean_types::monad::MetaM<'_>,
) -> lean_types::lean::local_context::LocalContext {
    use lean_types::lean::meta::basic::ContextApi as _;
    use slean_rt::containers::tree_map::raw;
    let st = NameSanitizerState::mk(checked_options_meta(m), raw::empty(), raw::empty());
    let r = ::lean_obj::retype(crate::data::vocab::local_context::sanitize_names(
        m.ctx().lctx().clone(),
        st,
    ));
    lean_types::lean::local_context::LocalContext::from_obj(
        lean_types::containers::Prod::<Obj, Obj>::from_obj(r)
            .fst()
            .clone(),
    )
}

/// `Meta.withLCtx' lctx x`: the local context replaced, the local instances kept.
fn with_lctx_prime<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    lctx: lean_types::lean::local_context::LocalContext,
    x: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let ctx = crate::core::rt::core_m::copy_of(m.ctx()).with_lctx(lctx);
    m.with_ctx(&ctx, x)
}

/// `ppUsing e delab`: `delab e`, printed as a term in the sanitized local context.
pub fn pp_using(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
    delab: impl FnOnce(&mut lean_types::monad::MetaM<'_>, Expr) -> Result<TSyntax, Exception>,
) -> Result<Format, Exception> {
    let lctx = sanitized_lctx(m);
    with_lctx_prime(m, lctx, |m| {
        let stx = delab(m, e)?;
        pp_category(m.inner_mut(), cat(&["term"]), stx.raw().clone())
    })
}

/// `ppExpr e`.
pub fn pp_expr(m: &mut lean_types::monad::MetaM<'_>, e: Expr) -> Result<Format, Exception> {
    use slean_rt::containers::TreeMapExt;
    let f = pp_using(m, e.clone(), |m, e| {
        crate::pp::delab_basic::delab_meta(m, e, TreeMap::empty())
    })?;
    maybe_prepend_expr_sizes(m, e, f)
}

/// `ppExprWithInfos e optsPerPos delab`: the format with the info map the delaborator built.
pub fn pp_expr_with_infos(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
    opts_per_pos: TreeMap<lean_obj::Nat, lean_types::lean::data::options::Options>,
    delab: impl FnOnce(&mut lean_types::monad::DelabM<'_>) -> Result<TSyntax, Exception>,
) -> Result<lean_types::lean::util::pp_ext::FormatWithInfos, Exception> {
    use lean_types::lean::util::pp_ext::{FormatWithInfos, FormatWithInfosApi};
    let lctx = sanitized_lctx(m);
    with_lctx_prime(m, lctx, |m| {
        let (stx, infos) = crate::pp::delab_basic::delab_core(m, e.clone(), opts_per_pos, delab)?;
        let fmt = pp_category(m.inner_mut(), cat(&["term"]), stx.raw().clone())?;
        let fmt = maybe_prepend_expr_sizes(m, e, fmt)?;
        Ok(FormatWithInfos::mk(fmt, InfoMap::from_obj(infos)))
    })
}

/// `ppConstNameWithInfos constName`: the constant (tagged), or its sanitized identifier when the
/// environment has no such constant.
pub fn pp_const_name_with_infos(
    m: &mut lean_types::monad::MetaM<'_>,
    const_name: Name,
) -> Result<lean_types::lean::util::pp_ext::FormatWithInfos, Exception> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
    use lean_types::lean::util::pp_ext::{FormatWithInfos, FormatWithInfosApi};
    use slean_rt::containers::TreeMapExt;
    use slean_rt::containers::tree_map::raw;
    let env = m.inner().env();
    // `Environment.find?` (skipRealize := false)
    let found = crate::env::environment::find_q(env, const_name.clone(), false);
    if let Some(info) = found.get() {
        let levels: Vec<lean_types::lean::level::Level> =
            crate::data::vocab::declaration::level_params(info)
                .iter()
                .map(|n| lean_types::lean::level::Level::param(n.clone()))
                .collect();
        let e = Expr::r#const(const_name, lean_types::List::from_vec(levels));
        return pp_expr_with_infos(m, e, TreeMap::empty(), |m| {
            let r = crate::pp::delab_basic::with_option_at_curr_pos(
                m,
                cat(&["pp", "tagAppFns"]),
                DataValue::of_bool(true),
                |m| crate::pp::delab_builtins::delab_const(m).map(|s| s.into_obj()),
            )?;
            Ok(TSyntax::from_obj(r))
        });
    }
    let stx = slean_init::core_data::init::meta::defs::mk_ident(const_name)
        .raw()
        .clone();
    let st = NameSanitizerState::mk(checked_options_meta(m), raw::empty(), raw::empty());
    let r = crate::env::hygiene::sanitize_syntax(stx, st);
    let stx = Syntax::from_obj(
        lean_types::containers::Prod::<Obj, Obj>::from_obj(r)
            .fst()
            .clone(),
    );
    let fmt = crate::pp::formatter::format_category(m.inner_mut(), cat(&["term"]), stx)?;
    Ok(FormatWithInfos::mk(fmt, InfoMap::empty()))
}

/// `ppSignature c`: `c.{u} params : type`, or the raw expressions under `pp.raw`.
pub fn pp_signature(
    m: &mut lean_types::monad::MetaM<'_>,
    c: Name,
) -> Result<lean_types::lean::util::pp_ext::FormatWithInfos, Exception> {
    use lean_types::init::data::format::basic::FormatApi;
    use lean_types::lean::util::pp_ext::{FormatWithInfos, FormatWithInfosApi};
    use slean_rt::containers::TreeMapExt;
    let decl = crate::core::rt::monad_env::get_const_info(m, c.clone())?;
    let levels: Vec<lean_types::lean::level::Level> =
        crate::data::vocab::declaration::level_params(&decl)
            .iter()
            .map(|n| lean_types::lean::level::Level::param(n.clone()))
            .collect();
    let e = Expr::r#const(c, lean_types::List::from_vec(levels));
    let opts = checked_options_meta(m);
    if crate::data::data::options::get(&opts, crate::lean_globals::lean::util::pp_ext::PP_RAW.get())
    {
        let ty = crate::data::vocab::declaration::ci_type(&decl);
        let s = format!(
            "{} : {}",
            slean_leanobj::print::dbg_to_string(&e).as_str(),
            slean_leanobj::print::dbg_to_string(&ty).as_str()
        );
        return Ok(FormatWithInfos::mk(
            Format::text(lean_obj::LString::new(&s)),
            InfoMap::empty(),
        ));
    }
    let (stx, infos) = crate::pp::delab_basic::delab_core(m, e, TreeMap::empty(), |m| {
        crate::pp::delab_builtins::delab_const_with_signature(m, true)
    })?;
    let fmt = pp_category(m.inner_mut(), cat(&["term"]), stx.raw().clone())?;
    Ok(FormatWithInfos::mk(fmt, InfoMap::from_obj(infos)))
}

/// Port entries of the expression printers.
pub mod entries3 {
    use super::*;
    use lean_obj::Value;

    /// `ppUsing` (`delab` a compiled `Expr → MetaM Term` closure).
    #[lean_obj::lean_export("Lean.PrettyPrinter.ppUsing", boxed)]
    pub fn pp_using(
        m: &mut lean_types::monad::MetaM<'_>,
        e: Expr,
        delab: Obj,
    ) -> Result<Format, Exception> {
        super::pp_using(
            m,
            e,
            move |m, e| match lean_obj::closure::Closure::from_obj(delab)
                .into_call(m, vec![e.into_obj()])
            {
                Ok(v) => Ok(TSyntax::from_obj(v)),
                Err(x) => Err(Exception::from_obj(x)),
            },
        )
    }
    /// `ppExpr`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.ppExpr", boxed)]
    pub fn pp_expr(m: &mut lean_types::monad::MetaM<'_>, e: Expr) -> Result<Format, Exception> {
        super::pp_expr(m, e)
    }
    /// `ppExprWithInfos` (`delab` a compiled `Delab` closure).
    #[lean_obj::lean_export("Lean.PrettyPrinter.ppExprWithInfos", boxed)]
    pub fn pp_expr_with_infos(
        m: &mut lean_types::monad::MetaM<'_>,
        e: Expr,
        opts_per_pos: TreeMap<lean_obj::Nat, lean_types::lean::data::options::Options>,
        delab: Obj,
    ) -> Result<lean_types::lean::util::pp_ext::FormatWithInfos, Exception> {
        super::pp_expr_with_infos(m, e, opts_per_pos, move |m| {
            match lean_obj::closure::Closure::from_obj(delab).into_call(m, Vec::new()) {
                Ok(v) => Ok(TSyntax::from_obj(v)),
                Err(x) => Err(Exception::from_obj(x)),
            }
        })
    }
    /// `ppConstNameWithInfos`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.ppConstNameWithInfos", boxed)]
    pub fn pp_const_name_with_infos(
        m: &mut lean_types::monad::MetaM<'_>,
        const_name: Name,
    ) -> Result<lean_types::lean::util::pp_ext::FormatWithInfos, Exception> {
        super::pp_const_name_with_infos(m, const_name)
    }
    /// `ppSignature`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.ppSignature", boxed)]
    pub fn pp_signature(
        m: &mut lean_types::monad::MetaM<'_>,
        c: Name,
    ) -> Result<lean_types::lean::util::pp_ext::FormatWithInfos, Exception> {
        super::pp_signature(m, c)
    }
}

mod level_imports {
    lean_obj::import! {
        /// `PrettyPrinter.delabLevel l prec` (MetaM).
        pub fn delab_level(m: &mut lean_types::monad::MetaM<'_>, l: lean_types::lean::level::Level, prec: &lean_obj::Nat) -> Result<lean_types::init::prelude::Syntax, lean_types::lean::exception::Exception> =
            "l_Lean_PrettyPrinter_delabLevel"(l, prec, m..4);
    }
}

/// `ppLevel l`: the level delaborated at precedence 0, then printed as a `level`.
pub fn pp_level(
    m: &mut lean_types::monad::MetaM<'_>,
    l: lean_types::lean::level::Level,
) -> Result<Format, Exception> {
    let stx = level_imports::delab_level(m, l, &lean_obj::Nat::small(0))?;
    pp_category(
        m.inner_mut(),
        Name::str(Name::anonymous(), lean_obj::LString::new("level")),
        stx,
    )
}

/// Port entry of `ppLevel`.
pub mod entries4 {
    use super::*;

    /// `PrettyPrinter.ppLevel`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.ppLevel", boxed)]
    pub fn pp_level(
        m: &mut lean_types::monad::MetaM<'_>,
        l: lean_types::lean::level::Level,
    ) -> Result<Format, Exception> {
        super::pp_level(m, l)
    }
}

// ---------------------------------------------------------------------------------------------
// PrettyPrinter.lean: maybePrependExprSizes, ppModule, MessageData.ofFormatWithInfosM,
// MessageData.ofConst, MessageData.signature

lean_obj::import! {
    /// `mkPanicMessageWithDecl modName declName line col msg`.
    fn mk_panic_message_with_decl(m: &lean_obj::LString, d: &lean_obj::LString, line: lean_obj::Nat, col: lean_obj::Nat, msg: &lean_obj::LString) -> lean_obj::LString = "l_mkPanicMessageWithDecl";
    /// `Expr.numObjs e` (IO).
    fn expr_num_objs(e: Expr) -> Result<lean_obj::Nat, lean_types::init::system::io_error::Error> = "l_Lean_Expr_numObjs";
    /// `ShareCommon.shareCommon' e`.
    fn share_common_quick(e: Expr) -> Expr = "lean_sharecommon_quick";
    /// `ofFormatWithInfosM`'s lazy body, the format action captured.
    pap fn of_format_with_infos_m_lam_0(fmt: Obj) -> lean_obj::closure::Closure = "l_Lean_MessageData_ofFormatWithInfosM___lam__0___boxed" / 3;
    /// `ofFormatWithInfosM`'s `hasSyntheticSorry`.
    pap fn of_format_with_infos_m_lam_1() -> lean_obj::closure::Closure = "l_Lean_MessageData_ofFormatWithInfosM___lam__1___boxed" / 1;
    /// `ofFormatWithInfosM`'s missing-context rendering.
    pap fn of_format_with_infos_m_lam_2() -> lean_obj::closure::Closure = "l_Lean_MessageData_ofFormatWithInfosM___lam__2___boxed" / 2;
    /// `MessageData.signature`'s lazy body, the constant captured.
    pap fn signature_lam_0(c: Name) -> lean_obj::closure::Closure = "l_Lean_MessageData_signature___lam__0___boxed" / 3;
    /// `withOptionAtCurrPos k v d` as a `Delab`.
    pap fn with_option_at_curr_pos_pap(u: Obj, k: Name, v: lean_types::lean::data::kv_map::DataValue, d: Obj) -> lean_obj::closure::Closure =
        "l_Lean_PrettyPrinter_Delaborator_withOptionAtCurrPos___boxed" / 11;
    /// `delabConst` as a `Delab`.
    pap fn delab_const_pap() -> lean_obj::closure::Closure = "l_Lean_PrettyPrinter_Delaborator_delabConst___boxed" / 7;
    /// `ppExprWithInfos e optsPerPos delab` as a `MetaM FormatWithInfos`.
    pap fn pp_expr_with_infos_pap(e: Expr, opts_per_pos: Obj, delab: Obj) -> lean_obj::closure::Closure =
        "l_Lean_PrettyPrinter_ppExprWithInfos___boxed" / 8;
    /// `Lean.Parser.Module.module.parenthesizer`.
    pap fn module_parenthesizer() -> lean_obj::closure::Closure = "l_Lean_Parser_Module_module_parenthesizer___boxed" / 5;
    /// `Lean.Parser.Module.module.formatter`.
    pap fn module_formatter() -> lean_obj::closure::Closure = "l_Lean_Parser_Module_module_formatter___boxed" / 5;
}

/// `maybePrependExprSizes e f` (private): under `pp.exprSizes`, `f` prefixed with the expression's
/// size without sharing, its object count, and its object count after sharing common subterms.
pub fn maybe_prepend_expr_sizes_native(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
    f: Format,
) -> Result<Format, Exception> {
    use lean_types::init::data::format::basic::FormatApi;
    let opts = checked_options_meta(m);
    if !crate::data::data::options::get(
        &opts,
        crate::lean_globals::lean::pretty_printer::PP_EXPR_SIZES.get(),
    ) {
        return Ok(f);
    }
    let io_err = |m: &lean_types::monad::MetaM<'_>,
                  err: lean_types::init::system::io_error::Error| {
        use lean_types::lean::core_m::ContextApi as _;
        let msg = crate::data::vocab::message_format::string_to_message_data_port(
            slean_init::system::init::system::io_error::to_string(err),
        );
        Exception::error(m.inner().ctx().r#ref().clone(), msg)
    };
    let n1 = expr_num_objs(e.clone()).map_err(|err| io_err(m, err))?;
    let n2 = expr_num_objs(share_common_quick(e.clone())).map_err(|err| io_err(m, err))?;
    let size = crate::data::vocab::expr3::size_without_sharing(&e);
    let t = |s: &str| Format::text(lean_obj::LString::new(s));
    let n = |k: &lean_obj::Nat| {
        Format::text(slean_init::core_data::init::data::repr::nat_repr_fast(
            k.clone(),
        ))
    };
    let out = Format::append(t("[size "), n(&size));
    let out = Format::append(out, t("/"));
    let out = Format::append(out, n(&n1));
    let out = Format::append(out, t("/"));
    let out = Format::append(out, n(&n2));
    let out = Format::append(out, t("] "));
    Ok(Format::append(out, f))
}

/// `ppModule stx`: the module parenthesized, then formatted.
pub fn pp_module(m: &mut CoreM<'_>, stx: TSyntax) -> Result<Format, Exception> {
    let p = lean_obj::Value::into_obj(module_parenthesizer());
    let stx = crate::pp::parenthesizer::parenthesize(m, &p, stx.raw().clone())?;
    let f = lean_obj::Value::into_obj(module_formatter());
    crate::pp::formatter::format(m, &f, stx)
}

/// `MessageData.ofFormatWithInfosM fmt`: a lazy message running `fmt` when rendered.
pub fn of_format_with_infos_m(fmt: Obj) -> MessageData {
    use lean_obj::Value as _;
    crate::data::vocab::message_format::message_lazy(
        of_format_with_infos_m_lam_0(fmt).into_obj(),
        of_format_with_infos_m_lam_1().into_obj(),
        of_format_with_infos_m_lam_2().into_obj(),
    )
}

/// `MessageData.ofConst e`: a constant printed with `delabConst` (function names tagged), or a
/// panic for any other expression.
pub fn of_const(e: Expr) -> MessageData {
    use lean_obj::Value as _;
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
    if !crate::data::vocab::expr::is_const(&e) {
        use lean_types::init::data::format::basic::FormatApi;
        let header = MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new("[Error pretty printing: expression not a constant]"),
            ),
            crate::data::vocab::message::message_of_format(Format::line()),
        );
        let default =
            MessageData::compose(header, crate::data::vocab::message_format::of_expr_port(e));
        let msg = mk_panic_message_with_decl(
            &lean_obj::LString::new("Lean.PrettyPrinter"),
            &lean_obj::LString::new("Lean.MessageData.ofConst"),
            lean_obj::Nat::small(156),
            lean_obj::Nat::small(4),
            &lean_obj::LString::new("not a constant"),
        );
        let inst =
            lean_types::init::prelude::Inhabited::<MessageData>::from_obj(default.into_obj());
        return lean_types::externs::init::prelude::panic_core(&inst, msg);
    }
    let delab = with_option_at_curr_pos_pap(
        Obj::boxed(0),
        cat(&["pp", "tagAppFns"]),
        DataValue::of_bool(true),
        delab_const_pap().into_obj(),
    );
    // `optsPerPos := {}`.
    let action = pp_expr_with_infos_pap(e, Obj::boxed(1), delab.into_obj());
    of_format_with_infos_m(action.into_obj())
}

/// `MessageData.signature c`: a lazy message rendering `ppSignature c`.
pub fn signature(c: Name) -> MessageData {
    use lean_obj::Value as _;
    crate::data::vocab::message_format::message_lazy(
        signature_lam_0(c).into_obj(),
        of_format_with_infos_m_lam_1().into_obj(),
        of_format_with_infos_m_lam_2().into_obj(),
    )
}

/// Port entries of the rest of `Lean.PrettyPrinter`.
pub mod entries5 {
    use super::*;

    /// `maybePrependExprSizes` (private).
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.0.Lean.PrettyPrinter.maybePrependExprSizes", boxed, red_arg(x0, x1, x4 borrowed, void), red_arg_boxed)]
    pub fn maybe_prepend_expr_sizes(
        m: &mut lean_types::monad::MetaM<'_>,
        e: Expr,
        f: Format,
    ) -> Result<Format, Exception> {
        super::maybe_prepend_expr_sizes_native(m, e, f)
    }
    /// `PrettyPrinter.ppModule`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.ppModule", boxed)]
    pub fn pp_module(m: &mut CoreM<'_>, stx: TSyntax) -> Result<Format, Exception> {
        super::pp_module(m, stx)
    }
    /// `MessageData.ofFormatWithInfosM`.
    #[lean_obj::lean_export("Lean.MessageData.ofFormatWithInfosM")]
    pub fn of_format_with_infos_m(fmt: Obj) -> MessageData {
        super::of_format_with_infos_m(fmt)
    }
    /// `MessageData.ofConst`.
    #[lean_obj::lean_export("Lean.MessageData.ofConst")]
    pub fn of_const(e: Expr) -> MessageData {
        super::of_const(e)
    }
    /// `MessageData.signature`.
    #[lean_obj::lean_export("Lean.MessageData.signature")]
    pub fn signature(c: Name) -> MessageData {
        super::signature(c)
    }
}

/// Port entry of `runForNodeKind` (Lean source: src/Lean/PrettyPrinter/Basic.lean; elab-decl: the
/// module whole).
pub mod entries_basic {
    use super::*;
    use lean_types::lean::exception::Exception;

    /// `builtin_initialize backtrackExceptionId : InternalExceptionId ← registerInternalExceptionId
    /// `backtrackFormatter` (src/Lean/PrettyPrinter/Basic.lean): its `initFn`, the identifier the
    /// formatter and parenthesizer throw to backtrack.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Basic.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Basic.613194564._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_backtrack_exception_id() -> Result<
        lean_types::lean::internal_exception_id::InternalExceptionId,
        lean_types::init::system::io_error::Error,
    > {
        crate::env::internal_exception_id::register_internal_exception_id(Name::str(
            Name::anonymous(),
            lean_obj::LString::new("backtrackFormatter"),
        ))
    }

    use crate::core::rt::monad_env::get_const_info;
    use crate::core::rt::monad_env::{eval_const, throw_error};

    /// `runForNodeKind attr k interp`: the attribute's first value for the kind, else the kind's
    /// `ParserDescr`/`TrailingParserDescr` constant evaluated and interpreted (`interp`), else
    /// "no declaration of attribute [...] found for `k`".
    #[lean_obj::lean_export("Lean.PrettyPrinter.runForNodeKind", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn run_for_node_kind(
        m: &mut CoreM<'_>,
        attr: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<Obj>,
        k: Name,
        interp: Obj,
    ) -> Result<Obj, Exception> {
        use crate::core::rt::core_m::CoreOps;
        let env = m.env();
        let vals = crate::env::keyed_decls_attribute::get_values(&attr, env, &k);
        if let Some(p) = vals.iter().next() {
            return Ok(p.clone());
        }
        let info = get_const_info(m, k.clone())?;
        let ty = crate::data::vocab::declaration::ci_type(&info);
        let lean_name = |s: &str| {
            Name::str(
                Name::str(Name::anonymous(), lean_obj::LString::new("Lean")),
                lean_obj::LString::new(s),
            )
        };
        if crate::data::vocab::expr::is_const_of(&ty, &lean_name("ParserDescr"))
            || crate::data::vocab::expr::is_const_of(&ty, &lean_name("TrailingParserDescr"))
        {
            let d = eval_const(m, &k, true)?;
            return <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&interp)
                .call(m, vec![d])
                .map_err(Exception::from_obj);
        }
        // `attr.defn.name`
        let defn = lean_obj::Value::as_obj(&attr)
            .ctor()
            .expect("KeyedDeclsAttribute")
            .field(0)
            .clone();
        let attr_name = Name::from_obj(
            defn.ctor()
                .expect("KeyedDeclsAttribute.Def")
                .field(1)
                .clone(),
        );
        let s = |t: &str| {
            crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
                t,
            ))
        };
        let msg = MessageData::compose(
            MessageData::compose(
                MessageData::compose(
                    MessageData::compose(
                        s("no declaration of attribute ["),
                        crate::data::vocab::message::message_of_name(attr_name),
                    ),
                    s("] found for `"),
                ),
                crate::data::vocab::message::message_of_name(k),
            ),
            s("`"),
        );
        throw_error(m, msg)
    }
}

/// Port entries of the lambdas src/Lean/PrettyPrinter.lean's lazy messages close over
/// (`ofFormatWithInfosM`, `signature`), so their closures are native.
pub mod lazy_lams {
    use lean_obj::{LString, Obj, Value};
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::data::pp_context::PPContext;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    use lean_types::lean::util::pp_ext::FormatWithInfos;

    lean_obj::import! {
        /// `PrettyPrinter.ppSignature c` as a `MetaM` action.
        pap fn pp_signature_pap(c: Obj) -> lean_obj::closure::Closure = "l_Lean_PrettyPrinter_ppSignature___boxed" / 6;
    }

    fn str_msg(s: &str) -> MessageData {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
    }

    /// `toMessageData (ex : IO.Error)`: `MessageData.ofFormat (format ex)`, its `toString` as text.
    fn io_error_msg(e: lean_types::init::system::io_error::Error) -> MessageData {
        crate::data::vocab::message::message_of_format(Format::text(
            slean_init::system::init::system::io_error::to_string(e),
        ))
    }

    /// `ofFormatWithInfosM._lam_0`: `fun ctx => do match (← ctx.runMetaM fmt |>.toBaseIO) with
    /// | .ok fmt => return .ofFormatWithInfos fmt | .error ex => return m!"[Error pretty printing:
    /// {ex}]"`.
    #[lean_obj::lean_export("Lean.MessageData.ofFormatWithInfosM._lam_0", world, boxed)]
    pub fn of_format_with_infos_m_lam_0(fmt: Obj, ctx: &Obj) -> Obj {
        match crate::core::rt::compat::pp_context_run_meta_m::<FormatWithInfos>(
            PPContext::cast_ref(ctx).clone(),
            fmt,
        ) {
            Ok(f) => MessageData::of_format_with_infos(f).into_obj(),
            Err(e) => MessageData::compose(
                MessageData::compose(str_msg("[Error pretty printing: "), io_error_msg(e)),
                str_msg("]"),
            )
            .into_obj(),
        }
    }

    /// `ofFormatWithInfosM._lam_1`: `MessageData.lazy`'s default `hasSyntheticSorry`, `fun _ =>
    /// false`.
    #[lean_obj::lean_export("Lean.MessageData.ofFormatWithInfosM._lam_1", boxed)]
    pub fn of_format_with_infos_m_lam_1(_mctx: &Obj) -> u8 {
        0
    }

    /// `ofFormatWithInfosM._lam_2`: `MessageData.lazy`'s default `onMissingContext`, `fun _ =>
    /// pure (.ofFormat "(invalid MessageData.lazy, missing context)")`.
    #[lean_obj::lean_export("Lean.MessageData.ofFormatWithInfosM._lam_2", world, boxed)]
    pub fn of_format_with_infos_m_lam_2(_x: Obj) -> Obj {
        crate::data::vocab::message::message_of_format(Format::text(LString::new(
            "(invalid MessageData.lazy, missing context)",
        )))
        .into_obj()
    }

    /// `signature._lam_0`: `fun ctx => do match (← ctx.runMetaM (PrettyPrinter.ppSignature c)
    /// |>.toBaseIO) with | .ok fmt => return .ofFormatWithInfos fmt | .error ex => return
    /// m!"[Error pretty printing signature: {ex}]{Format.line}{c}"`.
    #[lean_obj::lean_export("Lean.MessageData.signature._lam_0", world, boxed)]
    pub fn signature_lam_0(c: Obj, ctx: &Obj) -> Obj {
        let x = pp_signature_pap(c.clone());
        match crate::core::rt::compat::pp_context_run_meta_m::<FormatWithInfos>(
            PPContext::cast_ref(ctx).clone(),
            x.into_obj(),
        ) {
            Ok(f) => MessageData::of_format_with_infos(f).into_obj(),
            Err(e) => {
                let comp = MessageData::compose;
                comp(
                    comp(
                        comp(
                            comp(
                                str_msg("[Error pretty printing signature: "),
                                io_error_msg(e),
                            ),
                            str_msg("]"),
                        ),
                        crate::data::vocab::message::message_of_format(Format::line()),
                    ),
                    crate::data::vocab::message::message_of_name(
                        lean_types::init::prelude::Name::from_obj(c),
                    ),
                )
                .into_obj()
            }
        }
    }
}
