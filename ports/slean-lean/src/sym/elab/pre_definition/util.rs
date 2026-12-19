//! Helpers shared by the `PreDefinition` ports: Lean's `MetaM` idioms on the safe API.

use crate::core::rt::message::{MessageData, indent_d, of_expr, of_str};
use lean_obj::{LString, Nat};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfoView, InductiveVal};
use lean_types::lean::exception::{Exception, ExceptionApi, ExceptionView};
use lean_types::lean::expr::Expr;
use lean_types::lean::local_context::LocalDecl;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

pub(crate) type Res<T> = Result<T, Exception>;

/// `Nat` indices as machine words.
pub(crate) trait NatExt {
    fn to_usize(&self) -> Option<usize>;
}

impl NatExt for Nat {
    fn to_usize(&self) -> Option<usize> {
        self.to_u64().and_then(|v| usize::try_from(v).ok())
    }
}

/// `a ++ b` on messages.
pub(crate) fn c(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

/// `toMessageData n` for a number (`ofFormat (format n)`).
pub(crate) fn nat_msg(n: &Nat) -> MessageData {
    crate::core::rt::message::of_text(&n.to_string())
}

/// `toMessageData xs` for a list or array (`MessageData.ofList`).
pub(crate) fn list_msg(xs: Vec<MessageData>) -> MessageData {
    let l = xs
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, x| lean_types::List::cons(x, l));
    crate::data::vocab::message::message_of_list(l)
}

/// `toMessageData xs` for expressions.
pub(crate) fn exprs_msg(xs: &[Expr]) -> MessageData {
    list_msg(xs.iter().map(of_expr).collect())
}

/// `default : Expr`.
pub(crate) fn expr_default() -> Expr {
    crate::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .default()
        .clone()
}

/// `xs[i]!` on expressions: the panic and `default` out of bounds.
pub(crate) fn get_bang(xs: &[Expr], i: usize) -> Expr {
    match xs.get(i) {
        Some(x) => x.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            expr_default()
        }
    }
}

/// Whether a `try … catch` handler sees `ex` (`Core.tryCatch` rethrows interrupts and runtime
/// exceptions).
pub(crate) fn caught(ex: &Exception) -> bool {
    use lean_obj::except::LeanException;
    !(ex.is_interrupt() || ex.is_runtime())
}

/// `throwError msg` in `MetaM`.
pub(crate) fn throw<T>(m: &mut MetaM<'_>, msg: MessageData) -> Res<T> {
    crate::meta::imports::throw_error_meta(m, msg)
}

/// `prependError msg x`'s handler (`mapError`): an error's message becomes
/// `m!"{msg}{indentD e}"`; internal, interrupt and runtime exceptions pass through.
pub(crate) fn prepend_error(ex: Exception, msg: MessageData) -> Exception {
    if !caught(&ex) {
        return ex;
    }
    match ex.view() {
        ExceptionView::Error { r#ref, msg: e } => {
            Exception::error(r#ref.clone(), c(msg, indent_d(e.clone())))
        }
        _ => ex,
    }
}

/// `getConstInfoInduct n`.
pub(crate) fn get_const_info_induct(m: &mut MetaM<'_>, n: &Name) -> Res<InductiveVal> {
    let ci = crate::core::rt::monad_env::get_const_info(m, n.clone())?;
    match ci.view() {
        ConstantInfoView::InductInfo { val } => Ok(val.clone()),
        _ => {
            let msg = c(
                c(
                    of_str("`"),
                    crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                ),
                of_str("` is not an inductive type"),
            );
            throw(m, msg)
        }
    }
}

/// `getFVarLocalDecl x` (`x.fvarId!.getDecl`).
pub(crate) fn get_fvar_local_decl(m: &mut MetaM<'_>, x: &Expr) -> Res<LocalDecl> {
    let id = crate::data::vocab::expr::fvar_id_bang(x);
    crate::meta::imports::fvar_id_get_decl(m, id)
}

/// `Array.repr` over the elements' formats: `#[a, b]` with fill breaks.
pub(crate) fn array_repr(reprs: Vec<Format>) -> Format {
    if reprs.is_empty() {
        return Format::text(LString::new("#[]"));
    }
    let sep = Format::append(Format::text(LString::new(",")), Format::line());
    let mut it = reprs.into_iter();
    let first = it.next().expect("non-empty");
    let joined = it.fold(first, |acc, f| {
        Format::append(Format::append(acc, sep.clone()), f)
    });
    slean_init::core_data::init::data::format::basic::bracket_fill(
        LString::new("#["),
        joined,
        LString::new("]"),
    )
}

/// `withoutModifyingEnv x` in `MetaM` (`withEnv (← getEnv).unlockAsync x`): `x` on the unlocked
/// environment, the saved one restored afterwards, also on error. MetaM's `setEnv` resets the
/// `MetaM` cache too.
pub(crate) fn without_modifying_env<R>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> Res<R>,
) -> Res<R> {
    use crate::core::rt::core_m::CoreOps;
    let saved = m.inner().env();
    let unlocked = crate::env::environment::unlock_async(saved.clone());
    crate::meta::imports::meta_modify_env(m, |_| unlocked);
    let r = x(m);
    crate::meta::imports::meta_modify_env(m, |_| saved);
    r
}

/// `mkFreshFVarId` in `CoreM` (`{ name := ← mkFreshId }`: the name generator's current name,
/// the generator advanced).
pub(crate) fn core_mk_fresh_fvar_id(
    m: &mut lean_types::monad::CoreM<'_>,
) -> lean_types::lean::expr::FVarId {
    let mut out = None;
    m.state().update(|s| {
        let mut o = s.into_obj();
        {
            let mut sm = o.make_mut().expect("Core.State: a constructor");
            let g = lean_types::init::meta_types::NameGenerator::from_obj(sm.take(2));
            let idx = g.idx().clone();
            out = Some(Name::num(g.name_prefix().clone(), idx.clone()));
            let next = Nat::small(idx.to_small().expect("fresh name index") + 1);
            sm.set(2, g.with_idx(next).into_obj());
        }
        lean_types::lean::core_m::State::from_obj(o)
    });
    lean_types::lean::expr::FVarId::mk(out.expect("set by the update"))
}

/// `s.fvarSet.contains fvarId` for a `CollectFVars.State` (its `fvarIds` hold the same set).
pub(crate) fn fvar_state_contains(
    s: &lean_types::lean::util::collect_f_vars::State,
    id: &lean_types::lean::expr::FVarId,
) -> bool {
    use lean_types::lean::util::collect_f_vars::StateApi;
    s.fvar_ids()
        .iter()
        .any(|x| lean_types::externs::init::prelude::name_beq(x.name(), id.name()))
}

/// A `FVarId → Bool` closure: whether the variable is one of `ids` (negated when `negate`), the
/// ids captured as a Lean array (spec 003 FR13).
pub(crate) fn fvar_set_pred(
    ids: Vec<lean_types::lean::expr::FVarId>,
    negate: bool,
) -> lean_obj::closure::Closure {
    use lean_obj::Value;
    use lean_types::lean::expr::{FVarId, FVarIdApi};
    lean_obj::closure::Closure::from_fn_with(
        vec![lean_obj::LArray::from_vec(ids).into_obj()],
        1,
        move |caps, args| {
            let ids = lean_obj::LArray::<FVarId>::cast_ref(&caps[0]);
            let id = FVarId::cast_ref(&args[0]);
            let hit = ids
                .iter()
                .any(|f| lean_types::externs::init::prelude::name_beq(f.name(), id.name()));
            lean_types::Boxed::new(hit != negate).into_obj()
        },
    )
}

/// `getConstInfoDefn n` in `MetaM`.
pub(crate) fn get_const_info_defn(
    m: &mut MetaM<'_>,
    n: &Name,
) -> Res<lean_types::lean::declaration::DefinitionVal> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::declaration::ConstantInfoView;
    let env = m.inner().env();
    match crate::env::environment::find_q(env, n.clone(), false)
        .get()
        .cloned()
    {
        None => crate::core::rt::monad_env::throw_unknown_constant(m, n.clone()),
        Some(info) => match info.view() {
            ConstantInfoView::DefnInfo { val } => Ok(val.clone()),
            _ => throw(
                m,
                c(
                    c(
                        crate::core::rt::message::of_str("`"),
                        crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                    ),
                    crate::core::rt::message::of_str("` is not a definition"),
                ),
            ),
        },
    }
}
