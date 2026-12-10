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
    use lean_containers::tree_map::raw;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let opts = m.ctx().to_cold().options().clone();
    let st = NameSanitizerState::mk(opts, raw::empty(), raw::empty());
    let r = lean_calls::lean::hygiene::sanitize_syntax(stx, st);
    // `StateM.run'`: the result, the final state dropped
    let stx = Syntax::from_obj(
        lean_types::containers::Prod::<Obj, Obj>::from_obj(r)
            .fst()
            .clone(),
    );
    let stx = crate::parenthesizer::parenthesize_category(m, cat_name.clone(), stx)?;
    crate::formatter::format_category(m, cat_name, stx)
}

/// Port entries of the category printers.
pub mod entries2 {
    use super::*;

    /// `ppCategory`.
    pub fn pp_category(
        m: &mut CoreM<'_>,
        cat_name: Name,
        stx: Syntax,
    ) -> Result<Format, Exception> {
        super::pp_category(m, cat_name, stx)
    }
    /// `ppTerm`.
    pub fn pp_term(m: &mut CoreM<'_>, stx: TSyntax) -> Result<Format, Exception> {
        super::pp_category(m, cat(&["term"]), stx.raw().clone())
    }
    /// `ppTactic`.
    pub fn pp_tactic(m: &mut CoreM<'_>, stx: TSyntax) -> Result<Format, Exception> {
        super::pp_category(m, cat(&["tactic"]), stx.raw().clone())
    }
    /// `ppCommand`.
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
    /// `maybePrependExprSizes e f` (private, `pp.exprSizes`), compiled.
    fn maybe_prepend_expr_sizes(m: &mut lean_types::monad::MetaM<'_>, e: Expr, f: Format) -> Result<Format, Exception> =
        "l___private_Lean_PrettyPrinter_0__Lean_PrettyPrinter_maybePrependExprSizes"(e, f, m..4);
    /// `getConstInfo c` at `MetaM`, as compiled code specializes it for `ppSignature`.
    fn get_const_info_meta(m: &mut lean_types::monad::MetaM<'_>, c: Name) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> =
        "l_Lean_getConstInfo___at___00Lean_PrettyPrinter_ppSignature_spec__0"(c, m..4);
}

fn checked_options_meta(
    m: &lean_types::monad::MetaM<'_>,
) -> lean_types::lean::data::options::Options {
    lean_calls::lean::core_m::checked_options(m.inner().ctx())
}

/// `(← getLCtx).sanitizeNames.run' { options := (← getOptions) }`.
fn sanitized_lctx(
    m: &lean_types::monad::MetaM<'_>,
) -> lean_types::lean::local_context::LocalContext {
    use lean_containers::tree_map::raw;
    use lean_types::lean::meta::basic::ContextApi as _;
    let st = NameSanitizerState::mk(checked_options_meta(m), raw::empty(), raw::empty());
    let r = lean_calls::lean::local_context::sanitize_names(m.ctx().lctx().clone(), st);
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
    let ctx = slean_core::rt::core_m::copy_of(m.ctx()).with_lctx(lctx);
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
    use lean_containers::TreeMapExt;
    let f = pp_using(m, e.clone(), |m, e| {
        crate::delab_basic::delab_meta(m, e, TreeMap::empty())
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
        let (stx, infos) = crate::delab_basic::delab_core(m, e.clone(), opts_per_pos, delab)?;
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
    use lean_containers::TreeMapExt;
    use lean_containers::tree_map::raw;
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
    use lean_types::lean::util::pp_ext::{FormatWithInfos, FormatWithInfosApi};
    use slean_core::rt::core_m::CoreOps;
    let env = m.inner().env();
    // `Environment.find?` (skipRealize := false)
    let found = lean_calls::lean::environment::environment_find_q_(env, const_name.clone(), false);
    if let Some(info) = found.get() {
        let levels: Vec<lean_types::lean::level::Level> =
            lean_calls::lean::declaration::level_params(info)
                .iter()
                .map(|n| lean_types::lean::level::Level::param(n.clone()))
                .collect();
        let e = Expr::r#const(const_name, lean_types::List::from_vec(levels));
        return pp_expr_with_infos(m, e, TreeMap::empty(), |m| {
            let r = crate::delab_basic::with_option_at_curr_pos(
                m,
                cat(&["pp", "tagAppFns"]),
                DataValue::of_bool(true),
                |m| crate::delab_builtins::delab_const(m).map(|s| s.into_obj()),
            )?;
            Ok(TSyntax::from_obj(r))
        });
    }
    let stx = lean_calls::init::meta::defs::lean_mk_ident(const_name)
        .raw()
        .clone();
    let st = NameSanitizerState::mk(checked_options_meta(m), raw::empty(), raw::empty());
    let r = lean_calls::lean::hygiene::sanitize_syntax(stx, st);
    let stx = Syntax::from_obj(
        lean_types::containers::Prod::<Obj, Obj>::from_obj(r)
            .fst()
            .clone(),
    );
    let fmt = crate::formatter::format_category(m.inner_mut(), cat(&["term"]), stx)?;
    Ok(FormatWithInfos::mk(fmt, InfoMap::empty()))
}

/// `ppSignature c`: `c.{u} params : type`, or the raw expressions under `pp.raw`.
pub fn pp_signature(
    m: &mut lean_types::monad::MetaM<'_>,
    c: Name,
) -> Result<lean_types::lean::util::pp_ext::FormatWithInfos, Exception> {
    use lean_containers::TreeMapExt;
    use lean_types::init::data::format::basic::FormatApi;
    use lean_types::lean::util::pp_ext::{FormatWithInfos, FormatWithInfosApi};
    let decl = get_const_info_meta(m, c.clone())?;
    let levels: Vec<lean_types::lean::level::Level> =
        lean_calls::lean::declaration::level_params(&decl)
            .iter()
            .map(|n| lean_types::lean::level::Level::param(n.clone()))
            .collect();
    let e = Expr::r#const(c, lean_types::List::from_vec(levels));
    let opts = checked_options_meta(m);
    if crate::delab_options::get_bool(&opts, &cat(&["pp", "raw"]), false) {
        let ty = lean_calls::lean::declaration::r_type(&decl);
        let s = format!(
            "{} : {}",
            lean_calls::lean::expr::dbg_to_string(&e).as_str(),
            lean_calls::lean::expr::dbg_to_string(&ty).as_str()
        );
        return Ok(FormatWithInfos::mk(
            Format::text(lean_obj::LString::new(&s)),
            InfoMap::empty(),
        ));
    }
    let (stx, infos) = crate::delab_basic::delab_core(m, e, TreeMap::empty(), |m| {
        crate::delab_builtins::delab_const_with_signature(m, true)
    })?;
    let fmt = pp_category(m.inner_mut(), cat(&["term"]), stx.raw().clone())?;
    Ok(FormatWithInfos::mk(fmt, InfoMap::from_obj(infos)))
}

/// Port entries of the expression printers.
pub mod entries3 {
    use super::*;
    use lean_obj::Value;

    /// `ppUsing` (`delab` a compiled `Expr → MetaM Term` closure).
    pub fn pp_using(
        m: &mut lean_types::monad::MetaM<'_>,
        e: Expr,
        delab: Obj,
    ) -> Result<Format, Exception> {
        super::pp_using(
            m,
            e,
            move |m, e| match lean_obj::closure::Closure::from_obj(delab)
                .call(m, vec![e.into_obj()])
            {
                Ok(v) => Ok(TSyntax::from_obj(v)),
                Err(x) => Err(Exception::from_obj(x)),
            },
        )
    }
    /// `ppExpr`.
    pub fn pp_expr(m: &mut lean_types::monad::MetaM<'_>, e: Expr) -> Result<Format, Exception> {
        super::pp_expr(m, e)
    }
    /// `ppExprWithInfos` (`delab` a compiled `Delab` closure).
    pub fn pp_expr_with_infos(
        m: &mut lean_types::monad::MetaM<'_>,
        e: Expr,
        opts_per_pos: TreeMap<lean_obj::Nat, lean_types::lean::data::options::Options>,
        delab: Obj,
    ) -> Result<lean_types::lean::util::pp_ext::FormatWithInfos, Exception> {
        super::pp_expr_with_infos(m, e, opts_per_pos, move |m| {
            match lean_obj::closure::Closure::from_obj(delab).call(m, Vec::new()) {
                Ok(v) => Ok(TSyntax::from_obj(v)),
                Err(x) => Err(Exception::from_obj(x)),
            }
        })
    }
    /// `ppConstNameWithInfos`.
    pub fn pp_const_name_with_infos(
        m: &mut lean_types::monad::MetaM<'_>,
        const_name: Name,
    ) -> Result<lean_types::lean::util::pp_ext::FormatWithInfos, Exception> {
        super::pp_const_name_with_infos(m, const_name)
    }
    /// `ppSignature`.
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
    pub fn pp_level(
        m: &mut lean_types::monad::MetaM<'_>,
        l: lean_types::lean::level::Level,
    ) -> Result<Format, Exception> {
        super::pp_level(m, l)
    }
}
