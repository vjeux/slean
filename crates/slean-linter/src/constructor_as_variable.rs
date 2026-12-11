//! Port of Lean v4.36.0's `src/Lean/Linter/ConstructorAsVariable.lean` (Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: the linter, which every command runs, warning about a bound
//! variable named like a nullary constructor of its type (`constructorNameAsVariable._lam_0`).

#![forbid(unsafe_code)]

use lean_containers::persistent_array::PersistentArrayExt;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView, SourceInfoView, Syntax};
use lean_types::lean::elab::info_tree::types::{InfoTree, InfoView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;
type IoError = lean_types::init::system::io_error::Error;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    /// `getLinterOptions` at `CommandElabM`, as compiled `constructorNameAsVariable` specializes it.
    fn get_linter_options(m: &mut CommandM<'_>) -> Result<LinterOptions, Exception> =
        "l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0"(m..2);
    /// `Options.toLinterOptions` at `CommandElabM`, as compiled `constructorNameAsVariable`
    /// specializes it.
    fn to_linter_options(m: &mut CommandM<'_>, o: lean_types::lean::data::options::Options) -> Result<LinterOptions, Exception> =
        "l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2"(o, m..2);
    /// `logLint` at `CommandElabM`, as compiled `constructorNameAsVariable` specializes it.
    fn log_lint(m: &mut CommandM<'_>, opt: Obj, stx: Syntax, msg: MessageData) -> Result<Obj, Exception> =
        "l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8"(opt, stx, msg, m..2);
    /// `ti.runMetaM ci x`.
    fn run_meta_m(info: lean_types::lean::elab::info_tree::types::TermInfo, ctx: lean_types::lean::elab::info_tree::types::ContextInfo, x: Obj) -> Result<Obj, IoError> =
        "l_Lean_Elab_TermInfo_runMetaM___redArg";
    /// `Meta.inferType e`, as a `MetaM` closure.
    pap fn infer_type_m(e: Expr) -> lean_obj::closure::Closure = "l_Lean_Meta_inferType___boxed" / 6;
    /// `instantiateMVars ty >>= Meta.whnf`, as compiled `constructorNameAsVariable` builds it.
    pap fn instantiate_whnf_m(ty: Expr) -> lean_obj::closure::Closure =
        "l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__1___boxed" / 6;
}

lean_obj::global! {
    /// `linter.constructorNameAsVariable : Lean.Option Bool`.
    pub static LINTER_CTOR_NAME_AS_VARIABLE: Obj = "l_Lean_Linter_linter_constructorNameAsVariable";
}

fn s(text: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(text))
}

fn cat(parts: Vec<MessageData>) -> MessageData {
    parts
        .into_iter()
        .reduce(MessageData::compose)
        .unwrap_or_else(|| s(""))
}

/// `info.range?`: the canonical range of the info's syntax, as byte positions.
fn info_range(stx: &Syntax) -> Option<(usize, usize)> {
    use lean_types::init::prelude::PosRawApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    let r = lean_calls::lean::syntax::syntax_get_range_q(stx, true);
    let r = r.get()?;
    Some((
        r.start().byte_idx().to_small()?,
        r.stop().byte_idx().to_small()?,
    ))
}

fn is_original_head(stx: &Syntax) -> bool {
    let info = lean_calls::init::prelude::get_head_info(stx);
    matches!(info.view(), SourceInfoView::Original { .. })
}

/// `liftIO`: an I/O error becomes an error at the command's reference.
fn lift_io<T>(m: &CommandM<'_>, r: Result<T, IoError>) -> R<T> {
    use lean_types::lean::elab::command::ContextApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    r.map_err(|e| {
        // `↑(toString e) : MessageData` is `ofFormat (format _)`
        let msg = {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            lean_calls::lean::message::of_format(Format::text(
                lean_calls::init::system::io_error::to_string(e),
            ))
        };
        Exception::error(m.ctx().r#ref().clone(), msg)
    })
}

/// `constructorNameAsVariable.run cmdStx`.
pub fn run(m: &mut CommandM<'_>, cmd_stx: &Syntax) -> R<()> {
    use lean_types::lean::declaration::ConstantInfoView;
    use lean_types::lean::declaration::{ConstructorValApi as _, InductiveValApi as _};
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfoApi as _, ContextInfoApi as _, ElabInfoApi as _, InfoStateApi as _,
        TermInfoApi as _,
    };
    let lo = get_linter_options(m)?;
    let opt_name = name(&["linter", "constructorNameAsVariable"]);
    if !crate::init::get_linter_value(&opt_name, true, &lo) {
        return Ok(());
    }
    let Some((cmd_start, cmd_stop)) = info_range_any(cmd_stx) else {
        return Ok(());
    };
    let trees: Vec<InfoTree> = m.with_state(|st| {
        st.info_state().trees().foldl(Vec::new(), |mut v, t| {
            v.push(t.clone());
            v
        })
    });
    // `warnings` in insertion order (a range at most once), `constRanges` as a set.
    let mut warnings: Vec<((usize, usize), Syntax, Name, Name)> = Vec::new();
    let mut warned: std::collections::HashSet<(usize, usize)> = std::collections::HashSet::new();
    let mut const_ranges: std::collections::HashSet<(usize, usize)> =
        std::collections::HashSet::new();
    for tree in &trees {
        crate::info_util::visit_m_post(tree, None, &mut |ci, info, _| -> R<()> {
            let InfoView::OfTermInfo { i: ti } = info.view() else {
                return Ok(());
            };
            let stx = ti.to_elab_info().stx().clone();
            match ti.expr().view() {
                ExprView::Fvar { fvar_id } => {
                    let Some(range) = info_range(&stx) else {
                        return Ok(());
                    };
                    if warned.contains(&range) {
                        return Ok(());
                    }
                    if !is_original_head(&stx) {
                        return Ok(());
                    }
                    if !ti.is_binder() {
                        return Ok(());
                    }
                    let found =
                        lean_calls::lean::local_context::find_q(ti.lctx().clone(), fvar_id.clone());
                    let Some(ldecl) = found.get().cloned() else {
                        return Ok(());
                    };
                    let contains = cmd_start <= range.0 && range.0 < cmd_stop;
                    if !contains
                        || lean_calls::init::prelude::has_macro_scopes(local_decl_user_name(&ldecl))
                    {
                        return Ok(());
                    }
                    let opts =
                        to_linter_options(m, ci.to_command_context_info().options().clone())?;
                    if !crate::init::get_linter_value(&opt_name, true, &opts) {
                        return Ok(());
                    }
                    let n = lean_calls::init::prelude::get_id(&stx);
                    let NameView::Str { pre, str: sname } = n.view() else {
                        return Ok(());
                    };
                    if !lean_calls::lean::data::name::is_anonymous(pre) {
                        return Ok(());
                    }
                    let sname = sname.as_str().to_string();
                    let ty = match ti.expected_type_q().get() {
                        Some(t) => t.clone(),
                        None => {
                            let r = run_meta_m(
                                ti.clone(),
                                ci.clone(),
                                infer_type_m(ti.expr().clone()).into_obj(),
                            );
                            Expr::from_obj(lift_io(m, r)?)
                        }
                    };
                    let r = run_meta_m(ti.clone(), ci.clone(), instantiate_whnf_m(ty).into_obj());
                    let ty = Expr::from_obj(lift_io(m, r)?);
                    let head = lean_calls::lean::expr::get_app_fn_prime(&ty);
                    let ExprView::Const { decl_name: tn, .. } = head.view() else {
                        return Ok(());
                    };
                    let env = m.with_state(|st| st.env().clone());
                    let found = lean_calls::lean::environment::environment_find_q_(
                        env.clone(),
                        tn.clone(),
                        false,
                    );
                    let Some(ConstantInfoView::InductInfo { val: ind }) =
                        found.get().map(|i| i.view())
                    else {
                        return Ok(());
                    };
                    let ctors: Vec<Name> = ind.ctors().iter().cloned().collect();
                    for c in ctors {
                        let found = lean_calls::lean::environment::environment_find_q_(
                            env.clone(),
                            c.clone(),
                            false,
                        );
                        if let Some(ConstantInfoView::CtorInfo { val: cv }) =
                            found.get().map(|i| i.view())
                        {
                            if cv.num_fields().to_small().map_or(true, |k| k > 0) {
                                continue;
                            }
                        }
                        if let NameView::Str { str: cn, .. } = c.view() {
                            if cn.as_str() == sname {
                                // `warnings.modify (·.insert range (info.stx, n, c))`
                                if let Some(w) = warnings.iter_mut().find(|w| w.0 == range) {
                                    *w = (range, stx.clone(), n.clone(), c.clone());
                                } else {
                                    warnings.push((range, stx.clone(), n.clone(), c.clone()));
                                    warned.insert(range);
                                }
                            }
                        }
                    }
                    Ok(())
                }
                ExprView::Const { .. } => {
                    let Some(range) = info_range(&stx) else {
                        return Ok(());
                    };
                    if !is_original_head(&stx) {
                        return Ok(());
                    }
                    if ti.is_binder() {
                        const_ranges.insert(range);
                    }
                    Ok(())
                }
                _ => Ok(()),
            }
        })?;
    }
    // `toArray.qsort (·.1.start < ·.1.start)`: the ranges are distinct identifier ranges, whose
    // starts are distinct.
    warnings.sort_by_key(|w| w.0.0);
    for (range, decl_stx, user_name, ctor_name) in warnings {
        if const_ranges.contains(&range) {
            continue;
        }
        let msg = MessageData::compose(
            cat(vec![
                s("Local variable '"),
                lean_calls::lean::message::of_name(user_name.clone()),
                s("' resembles constructor '"),
                lean_calls::lean::message::of_name(ctor_name.clone()),
                s("' - "),
            ]),
            cat(vec![
                s("write '."),
                lean_calls::lean::message::of_name(user_name),
                s("' (with a dot) or '"),
                lean_calls::lean::message::of_name(ctor_name),
                s("' to use the constructor."),
            ]),
        );
        log_lint(m, LINTER_CTOR_NAME_AS_VARIABLE.get().clone(), decl_stx, msg)?;
    }
    Ok(())
}

/// `cmdStx.getRange?` (not canonical-only), as byte positions.
fn info_range_any(stx: &Syntax) -> Option<(usize, usize)> {
    use lean_types::init::prelude::PosRawApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    let r = lean_calls::lean::syntax::syntax_get_range_q(stx, false);
    let r = r.get()?;
    Some((
        r.start().byte_idx().to_small()?,
        r.stop().byte_idx().to_small()?,
    ))
}

/// Port entries of the `constructorNameAsVariable` linter.
pub mod entries {
    use super::*;

    /// `constructorNameAsVariable._lam_0` (`run`).
    pub fn lam_0(m: &mut CommandM<'_>, cmd_stx: &Obj) -> Result<Obj, Exception> {
        run(m, &Syntax::from_obj(cmd_stx.clone()))?;
        Ok(Obj::boxed(0))
    }
}

/// `ldecl.userName`.
fn local_decl_user_name(d: &lean_types::lean::local_context::LocalDecl) -> &Name {
    use lean_types::lean::local_context::LocalDeclView;
    match d.view() {
        LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
            user_name
        }
    }
}
