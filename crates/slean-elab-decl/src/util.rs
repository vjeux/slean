//! Helpers shared by the ports: `Lean.Syntax` accessors (`Init/Prelude.lean`, `Init/Meta/Defs.lean`),
//! names built once per process (spec 002 FR16), messages and `throwError` as Lean's
//! `MonadError` instances compose them, traces, and `unreachable!` panics as Lean reports them.

use lean_obj::{HashEq, LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, SourceInfo, SourceInfoView, Syntax, SyntaxView};
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;
use slean_core::rt::CoreOps;
use slean_core::rt::trace::TraceM;

pub(crate) type R<T> = core::result::Result<T, Exception>;

/// The name with these string components, built from a dotted literal.
pub(crate) fn name_of(dotted: &str) -> Name {
    dotted
        .split('.')
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

/// `static_names! { X = "a.b"; }`: names built once on first use (`LeanLazy`), as Lean's closed
/// terms are.
macro_rules! static_names {
    ($($id:ident = $s:literal;)*) => {$(
        pub(crate) static $id: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
            lean_obj::LeanLazy::new(|| $crate::util::name_of($s));
    )*};
}
pub(crate) use static_names;

static_names! {
    NULL_KIND = "null";
    IDENT_KIND = "ident";
    MISSING_KIND = "missing";
}

/// `Name` equality (`BEq Name`).
pub(crate) fn name_eq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// A small natural number.
pub(crate) fn nat(n: usize) -> Nat {
    Nat::from_u64(n as u64)
}

/// A `Nat` that fits a `usize` (indices and sizes); larger ones saturate.
pub(crate) fn nat_usize(n: &Nat) -> usize {
    n.to_u64().map(|v| v as usize).unwrap_or(usize::MAX)
}

/// `stx[i]` (`getArg`): `missing` out of range or on a leaf.
pub(crate) fn arg(stx: &Syntax, i: usize) -> Syntax {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.get(i).cloned().unwrap_or_else(Syntax::missing),
        _ => Syntax::missing(),
    }
}

/// `stx.getArgs`.
pub(crate) fn args(stx: &Syntax) -> LArray<Syntax> {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.clone(),
        _ => LArray::new(),
    }
}

/// `stx.getNumArgs`.
pub(crate) fn num_args(stx: &Syntax) -> usize {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.len(),
        _ => 0,
    }
}

/// `stx.getKind`: a node's kind, or the pseudo-kinds `missing`, the atom's text and `ident`.
pub(crate) fn kind(stx: &Syntax) -> Name {
    match stx.view() {
        SyntaxView::Node { kind, .. } => kind.clone(),
        SyntaxView::Missing => MISSING_KIND.get().clone(),
        SyntaxView::Atom { val, .. } => Name::str(Name::anonymous(), val.clone()),
        SyntaxView::Ident { .. } => IDENT_KIND.get().clone(),
        _ => unreachable!(),
    }
}

/// `stx.isOfKind k`.
pub(crate) fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    match stx.view() {
        SyntaxView::Node { kind, .. } => name_eq(kind, k),
        _ => name_eq(&self::kind(stx), k),
    }
}

/// `stx.isNone`: an empty null node, or `missing`.
pub(crate) fn is_none(stx: &Syntax) -> bool {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => name_eq(kind, NULL_KIND.get()) && args.is_empty(),
        SyntaxView::Missing => true,
        _ => false,
    }
}

/// `stx.getOptional?`: the one argument of a null node with one argument.
pub(crate) fn get_optional(stx: &Syntax) -> Option<Syntax> {
    match stx.view() {
        SyntaxView::Node { kind, args, .. }
            if name_eq(kind, NULL_KIND.get()) && args.len() == 1 =>
        {
            args.get(0).cloned()
        }
        _ => None,
    }
}

/// `stx.isIdent`.
pub(crate) fn is_ident(stx: &Syntax) -> bool {
    matches!(stx.view(), SyntaxView::Ident { .. })
}

/// `stx.isMissing`.
pub(crate) fn is_missing(stx: &Syntax) -> bool {
    matches!(stx.view(), SyntaxView::Missing)
}

/// `stx.getId`: an identifier's name, anonymous otherwise.
pub(crate) fn get_id(stx: &Syntax) -> Name {
    match stx.view() {
        SyntaxView::Ident { val, .. } => val.clone(),
        _ => Name::anonymous(),
    }
}

/// `stx.isToken tk`: an atom whose text, trimmed, is `tk`.
pub(crate) fn is_token(stx: &Syntax, tk: &str) -> bool {
    match stx.view() {
        SyntaxView::Atom { val, .. } => val.as_str().trim() == tk,
        _ => false,
    }
}

/// `stx.getSepArgs`: the arguments at even positions (separators dropped).
pub(crate) fn sep_args(stx: &Syntax) -> LArray<Syntax> {
    LArray::from_vec(args(stx).iter().step_by(2).cloned().collect())
}

/// `stx.getHeadInfo?`.
pub(crate) fn head_info_q(stx: &Syntax) -> Option<SourceInfo> {
    match stx.view() {
        SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => Some(info.clone()),
        SyntaxView::Node { info, args, .. } => {
            if matches!(info.view(), SourceInfoView::None) {
                args.iter().find_map(head_info_q)
            } else {
                Some(info.clone())
            }
        }
        _ => None,
    }
}

/// `stx.getHeadInfo`.
pub(crate) fn head_info(stx: &Syntax) -> SourceInfo {
    head_info_q(stx).unwrap_or_else(SourceInfo::none)
}

/// Whether the source info is `.original ..`.
pub(crate) fn is_original(info: &SourceInfo) -> bool {
    matches!(info.view(), SourceInfoView::Original { .. })
}

/// `mkNullNode args`.
pub(crate) fn mk_null_node(args: LArray<Syntax>) -> Syntax {
    Syntax::node(SourceInfo::none(), NULL_KIND.get().clone(), args)
}

/// `mkNode k args`.
pub(crate) fn mk_node(k: &Name, args: LArray<Syntax>) -> Syntax {
    Syntax::node(SourceInfo::none(), k.clone(), args)
}

/// `toMessageData (s : String)`: `stringToMessageData`.
pub(crate) fn text(s: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(s))
}

/// `m₁ ++ m₂` (`MessageData.compose`).
pub(crate) fn cat(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

/// `replaceRef ref oldRef`: `ref` when it has a position, `oldRef` otherwise.
pub(crate) fn replace_ref(r: &Syntax, old: &Syntax) -> Syntax {
    lean_calls::init::prelude::replace_ref(r, old)
}

/// `throwError msg` in a monad at or above `MetaM` (its `MonadError` instance:
/// `throw (.error (← getRef) (← addMessageContext msg))`).
pub(crate) fn throw_error<'a, M: TraceM<'a>, T>(m: &mut M, msg: MessageData) -> R<T> {
    let r = m.trace_core().ref_();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `throwErrorAt ref msg` (`withRef ref (throwError msg)`).
pub(crate) fn throw_error_at<'a, M: TraceM<'a>, T>(
    m: &mut M,
    r: &Syntax,
    msg: MessageData,
) -> R<T> {
    let r = replace_ref(r, &m.trace_core().ref_());
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `trace[cls] msg`: `msg` built only when the class is enabled.
pub(crate) fn trace<'a, M: TraceM<'a>>(
    m: &mut M,
    cls: &Name,
    msg: impl FnOnce() -> MessageData,
) -> R<()> {
    slean_core::rt::trace::trace(m, cls, msg)
}

/// `trace[cls] msg` whose message needs the monad (interpolations with `← ...`): built only when
/// the class is enabled.
pub(crate) fn trace_m<'a, M: TraceM<'a>>(
    m: &mut M,
    cls: &Name,
    msg: impl FnOnce(&mut M) -> R<MessageData>,
) -> R<()> {
    if slean_core::rt::trace::is_tracing_enabled_for(m.trace_core(), cls) {
        let msg = msg(m)?;
        slean_core::rt::trace::add_trace(m, cls, msg)?;
    }
    Ok(())
}

/// The message of `unreachable!` (`panic! "unreachable code has been reached"`) at a position of a
/// declaration, as `mkPanicMessageWithDecl` formats it.
pub(crate) fn unreachable_msg(module: &str, decl: &str, line: u64, col: u64) -> LString {
    lean_calls::init::util::mk_panic_message_with_decl(
        &LString::new(module),
        &LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new("unreachable code has been reached"),
    )
}

/// `panic! msg` with the default `d` (`panicCore`): the message is reported as Lean reports it and
/// `d` is the result.
pub(crate) fn panic_with<T: Value>(msg: LString, d: T) -> T {
    lean_calls::init::prelude::panic_core(&lean_types::init::prelude::Inhabited::mk(d), msg)
}

/// `xs[i]!` on an array: the element, or Lean's out-of-bounds panic with the default `d`.
pub(crate) fn get_bang<T: Value + Clone>(xs: &LArray<T>, i: usize, d: impl FnOnce() -> T) -> T {
    match xs.get(i) {
        Some(x) => x.clone(),
        None => panic_with(LString::new("Error: index out of bounds"), d()),
    }
}

/// An `Obj` holding a Lean `Unit` (`()`).
pub(crate) fn unit() -> Obj {
    Obj::boxed(0)
}

/// `stx.isNodeOf nullKind n` (`Syntax.matchesNull stx n`).
pub(crate) fn is_node_of_null(stx: &Syntax, n: usize) -> bool {
    is_of_kind(stx, &name_of("null")) && num_args(stx) == n
}

/// A closure's Lean captures packed into one (`Closure::from_fn_with` takes at most 15 captures
/// and arguments together, context arguments included).
pub(crate) fn pack_captures(objs: Vec<lean_obj::Obj>) -> Vec<lean_obj::Obj> {
    use lean_obj::Value;
    vec![lean_obj::LArray::from_vec(objs).into_obj()]
}

/// The `i`th of the captures [`pack_captures`] packed.
pub(crate) fn captured<T: lean_obj::Value>(caps: &[lean_obj::Obj], i: usize) -> T {
    let packed = lean_obj::LArray::<lean_obj::Obj>::cast_ref(&caps[0]);
    T::from_obj(packed.get(i).expect("a packed capture").clone())
}

/// `getConstInfoCtor`/`getConstInfoInduct`/`getConstInfoDefn c` in a monad at or above `CoreM`:
/// the constant when it is of the kind (`isCtor?` and the like, on `Environment.find?`), else
/// `throwError "`c` is not <what>"` (Lean source: src/Lean/MonadEnv.lean).
fn const_info_of<'a, M: TraceM<'a>, T>(
    m: &mut M,
    c: Name,
    what: &str,
    pick: impl Fn(&lean_types::lean::declaration::ConstantInfo) -> Option<T>,
) -> R<T> {
    let env = m.trace_core().env();
    let found = lean_calls::lean::environment::environment_find_q_(env, c.clone(), false);
    if let Some(v) = found.get().and_then(&pick) {
        return Ok(v);
    }
    let msg = slean_core::m!(
        "`",
        lean_calls::lean::message::of_const_name(c, false),
        what
    );
    throw_error(m, msg)
}

/// `getConstInfoCtor c`.
pub(crate) fn get_const_info_ctor<'a, M: TraceM<'a>>(
    m: &mut M,
    c: Name,
) -> R<lean_types::lean::declaration::ConstructorVal> {
    use lean_types::lean::declaration::ConstantInfoView;
    const_info_of(m, c, "` is not a constructor", |i| match i.view() {
        ConstantInfoView::CtorInfo { val } => Some(val.clone()),
        _ => None,
    })
}

/// `getConstInfoInduct c`.
pub(crate) fn get_const_info_induct<'a, M: TraceM<'a>>(
    m: &mut M,
    c: Name,
) -> R<lean_types::lean::declaration::InductiveVal> {
    use lean_types::lean::declaration::ConstantInfoView;
    const_info_of(m, c, "` is not an inductive type", |i| match i.view() {
        ConstantInfoView::InductInfo { val } => Some(val.clone()),
        _ => None,
    })
}

/// `getConstInfoDefn c`.
pub(crate) fn get_const_info_defn<'a, M: TraceM<'a>>(
    m: &mut M,
    c: Name,
) -> R<lean_types::lean::declaration::DefinitionVal> {
    use lean_types::lean::declaration::ConstantInfoView;
    const_info_of(m, c, "` is not a definition", |i| match i.view() {
        ConstantInfoView::DefnInfo { val } => Some(val.clone()),
        _ => None,
    })
}

/// `mkConstWithLevelParams c` at `MetaM` (or the `MetaM` under `TermElabM`): `getConstVal c`
/// (`Environment.findConstVal?`, else `throwUnknownConstant`), the constant at its level
/// parameters (Lean source: src/Lean/MonadEnv.lean).
pub(crate) fn mk_const_with_level_params(
    m: &mut lean_types::monad::MetaM<'_>,
    c: Name,
) -> R<lean_types::lean::expr::Expr> {
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::level::{Level, LevelApi as _};
    let env = m.inner().env();
    let val = match lean_calls::lean::environment::find_const_val_q(env, c.clone(), false).get() {
        Some(v) => v.clone(),
        None => return slean_core::rt::monad_env::throw_unknown_constant(m, c),
    };
    let levels: Vec<Level> = val
        .level_params()
        .iter()
        .map(|p| Level::param(p.clone()))
        .collect();
    Ok(lean_types::lean::expr::Expr::r#const(
        c,
        lean_types::List::from_vec(levels),
    ))
}

/// `setReducibilityStatus declName s` (`modifyEnv fun env => setReducibilityStatusCore env
/// declName s .global .anonymous`, `MetaM`'s `modifyEnv`: Core's and Meta's caches reset; Lean source:
/// src/Lean/ReducibilityAttrs.lean).
pub(crate) fn set_reducibility_status(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    status: u8,
) {
    slean_meta::imports::meta_modify_env(m, |env| {
        lean_calls::lean::reducibility_attrs::set_reducibility_status_core(
            env,
            decl_name,
            status,
            lean_types::lean::attributes::AttributeKind::Global as u8,
            Name::anonymous(),
        )
    });
}

/// `MetaM`'s `Monad` and `MonadEnv`, for generic declarations run at `MetaM` (or the `MetaM` under
/// `TermElabM`) through `slean_meta::dicts::run_meta`.
pub(crate) fn meta_monad_env() -> (
    lean_types::init::prelude::Monad<Obj>,
    lean_types::lean::environment::MonadEnv<Obj>,
) {
    (
        lean_calls::lean::meta::basic::INST_MONAD_META_M
            .get()
            .clone(),
        lean_calls::lean::meta::basic::INST_MONAD_ENV_META_M
            .get()
            .clone(),
    )
}

/// `panic! msg` in a monad at or above `MetaM`, with Lean's formatted message
/// (`mkPanicMessageWithDecl`): reported as Lean reports it (`panicCore`), then the monad's default
/// action, which throws the default exception (as slean-meta's `panic_meta`).
pub(crate) fn panic_meta_msg<T>(msg: LString) -> R<T> {
    let _: Nat = lean_calls::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
        msg,
    );
    Err(Exception::error(
        Syntax::missing(),
        slean_core::rt::message::of_format(lean_types::init::data::format::basic::Format::nil()),
    ))
}

/// `MetaM.run' x` from `CoreM`, on the Meta context and state `{}` (the derived `Inhabited`
/// defaults, as slean-meta's ports run it).
pub(crate) fn run_meta_default<T>(
    core: &mut lean_types::monad::CoreM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> R<T>,
) -> R<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = lean_calls::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = lean_calls::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `logLintIf linterOption stx msg` at `MetaM` (the generic declaration on `MetaM`'s dictionaries;
/// Lean source: src/Lean/Linter/Init.lean).
pub(crate) fn log_lint_if(
    m: &mut lean_types::monad::MetaM<'_>,
    linter_option: lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    stx: Syntax,
    msg: MessageData,
) -> R<()> {
    let action = lean_calls::lean::linter::init::log_lint_if::<Obj>(
        lean_calls::lean::meta::basic::INST_MONAD_META_M
            .get()
            .clone(),
        slean_meta::dicts::meta_monad_log(),
        lean_calls::lean::meta::basic::INST_ADD_MESSAGE_CONTEXT_META_M
            .get()
            .clone(),
        slean_meta::dicts::meta_monad_options(),
        lean_calls::lean::meta::basic::INST_MONAD_ENV_META_M
            .get()
            .clone(),
        linter_option,
        stx,
        msg,
    );
    slean_meta::dicts::run_meta(m, action).map(|_| ())
}
