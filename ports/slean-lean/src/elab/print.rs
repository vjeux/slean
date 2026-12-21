//! Port of Lean v4.36.0's `src/Lean/Elab/Print.lean` (Copyright (c) 2020 Microsoft Corporation,
//! Leonardo de Moura, Apache 2.0): `#print`, `#print sig`, `#print axioms` and `#print eqns`,
//! and the messages they log (headers with attributes, modifiers and universe parameters;
//! definitions, inductives, recursors, structures, equations).
//!
//! The messages are composed as Lean's `m!` interpolation composes them. Safe code over
//! lean-types handles; its C entries are generated (by its `#[lean_export]` attributes).

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::data::format::basic::{Format, FormatApi as _};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, DefinitionSafety, RecursorRule, RecursorVal,
};
use lean_types::lean::elab::command::scope::ScopeApi as _;
use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::{MessageData, MessageDataApi as _};
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn s(text: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(text))
}

/// `MessageData.ofFormat (.text t)`.
fn text(t: &str) -> MessageData {
    crate::data::vocab::message::message_of_format(Format::text(LString::new(t)))
}

/// `Format.line` as a message.
fn line() -> MessageData {
    crate::data::vocab::message::message_of_format(Format::line())
}

pub(crate) fn cat(parts: Vec<MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| s(""));
    it.fold(first, MessageData::compose)
}

fn of_name(n: &Name) -> MessageData {
    crate::data::vocab::message::message_of_name(n.clone())
}

fn of_expr(e: &Expr) -> MessageData {
    crate::data::vocab::message_format::of_expr_port(e.clone())
}

fn indent_d(m: MessageData) -> MessageData {
    crate::data::vocab::message::indent_d(m)
}

/// `logInfo msg` in `CommandElabM`.
fn log_info(m: &mut CommandM<'_>, msg: MessageData) -> R<()> {
    crate::core::rt::log::log_info(m, msg)
}

/// `logInfoAt ref msg` in `CommandElabM`.
fn log_info_at(m: &mut CommandM<'_>, r: &Syntax, msg: MessageData) -> R<()> {
    crate::core::rt::log::log_info_at(m, r, msg)
}

/// `getConstInfo n` in `CommandElabM`: the environment's constant, or `throwUnknownConstant n`
/// (was `printInduct`'s compiled specialization).
fn get_const_info(m: &mut CommandM<'_>, n: Name) -> Result<ConstantInfo, Exception> {
    use lean_types::lean::elab::command::StateApi as _;
    let env = m.with_state(|s| s.env().clone());
    match crate::env::environment::find_q(env, n.clone(), false)
        .get()
        .cloned()
    {
        Some(info) => Ok(info),
        None => crate::elab::log::throw_unknown_constant(m, &n),
    }
}

/// `throwError msg` in `CommandElabM` (was `throwUnknownId`'s compiled specialization).
fn throw_error_obj(m: &mut CommandM<'_>, msg: MessageData) -> Result<Obj, Exception> {
    crate::elab::log::throw_error(m, msg)
}

/// The environment of a `CommandElabM` computation.
fn env(m: &mut CommandM<'_>) -> LeanEnvironment {
    m.with_state(|st| st.env().clone())
}

/// `getOptions` in `CommandElabM`: the innermost scope's options.
fn options(m: &mut CommandM<'_>) -> R<lean_types::lean::data::options::Options> {
    Ok(crate::elab::command::get_scope(m)?.opts().clone())
}

/// `withRef ref x` in `CommandElabM`.
fn with_ref<T>(
    m: &mut CommandM<'_>,
    r: &Syntax,
    f: impl FnOnce(&mut CommandM<'_>) -> R<T>,
) -> R<T> {
    let ctx = m.ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, ctx.r#ref());
    let ctx = ctx.with_ref(new_ref);
    m.with_ctx(&ctx, f)
}

/// `throwUnknownId id` (private).
pub fn throw_unknown_id<T>(m: &mut CommandM<'_>, id: &Name) -> R<T> {
    let msg = cat(vec![
        s("Unknown identifier `"),
        crate::data::vocab::message_format::of_const_name_port(id.clone(), false),
        s("`"),
    ]);
    throw_error_obj(m, msg)?;
    unreachable!("throwError returns an error")
}

/// `levelParamsToMessageData levelParams` (private): `.{u, v}`, or nothing.
pub fn level_params_to_message_data(level_params: &List<Name>) -> MessageData {
    let mut it = level_params.iter();
    let Some(u) = it.next() else {
        return s("");
    };
    let mut m = MessageData::compose(s(".{"), of_name(u));
    for u in it {
        m = MessageData::compose(MessageData::compose(m, s(", ")), of_name(u));
    }
    MessageData::compose(m, s("}"))
}

fn has_tag(
    attr: &lean_types::lean::attributes::TagAttribute,
    env: &LeanEnvironment,
    n: &Name,
) -> bool {
    crate::env::attributes::has_tag(attr, env.clone(), n.clone())
}

/// `mkHeader kind id levelParams type safety sig` (private): the attributes, modifiers, kind,
/// name, universe parameters and type of a declaration (`sig := false`: up to the kind).
pub fn mk_header(
    m: &mut CommandM<'_>,
    kind: &str,
    id: &Name,
    level_params: &List<Name>,
    ty: &Expr,
    safety: DefinitionSafety,
    sig: bool,
) -> R<MessageData> {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let mut attrs: Vec<MessageData> = Vec::new();
    let e = env(m);
    match crate::env::reducibility_attrs::get_reducibility_status_core_ex(e.clone(), id.clone())
        as u8
    {
        0 => attrs.push(s("reducible")),
        2 => attrs.push(s("irreducible")),
        3 => attrs.push(s("implicit_reducible")),
        4 => attrs.push(s("instance_reducible")),
        _ => {}
    }
    if crate::env::environment::header(&e).is_module() {
        let exported = crate::env::environment::set_exporting(e.clone(), true);
        let found = crate::env::environment::find_q(exported, id.clone(), false);
        if found
            .get()
            .is_some_and(crate::data::vocab::declaration::is_definition)
        {
            attrs.push(s("expose"));
        }
    }
    if has_tag(
        crate::lean_globals::lean::def_eq_attrib::DEFEQ_ATTR.get(),
        &e,
        id,
    ) {
        attrs.push(s("defeq"));
    } else if has_tag(
        crate::lean_globals::lean::def_eq_attrib::BACKWARD_DEFEQ_ATTR.get(),
        &e,
        id,
    ) {
        attrs.push(s("backward_defeq"));
    }
    let mut msg = s("");
    if !attrs.is_empty() {
        msg = cat(vec![
            msg,
            text("@["),
            crate::data::vocab::message::message_join_sep(List::from_vec(attrs), text(", ")),
            text("] "),
        ]);
    }
    match safety {
        DefinitionSafety::Unsafe => msg = MessageData::compose(msg, text("unsafe ")),
        DefinitionSafety::Partial => msg = MessageData::compose(msg, text("partial ")),
        _ => {}
    }
    let id_shown = match crate::core::private_name::private_to_user_name_q(id.clone()).get() {
        Some(user) => {
            msg = MessageData::compose(msg, text("private "));
            let opts = options(m)?;
            if crate::core::rt::options::get_bool(&opts, &name(&["pp", "privateNames"]), false) {
                id.clone()
            } else {
                user.clone()
            }
        }
        None => id.clone(),
    };
    let e = env(m);
    if crate::core::modifiers::is_protected(e.clone(), id.clone()) {
        msg = MessageData::compose(msg, text("protected "));
    }
    if crate::compiler_ir::compiler::meta_attr::is_marked_meta(e, id.clone()) {
        msg = MessageData::compose(msg, text("meta "));
    }
    if sig {
        Ok(cat(vec![
            msg,
            s(kind),
            s(" "),
            of_name(&id_shown),
            level_params_to_message_data(level_params),
            s(" : "),
            of_expr(ty),
        ]))
    } else {
        Ok(MessageData::compose(msg, s(kind)))
    }
}

/// `mkOmittedMsg value?` (private): the value, or `<not imported>`.
pub fn mk_omitted_msg(value_q: &lean_types::Option<Expr>) -> MessageData {
    match value_q.get() {
        Some(e) => of_expr(e),
        None => text("<not imported>"),
    }
}

/// `printAxiomLike kind id levelParams type safety` (private).
pub fn print_axiom_like(
    m: &mut CommandM<'_>,
    kind: &str,
    id: &Name,
    level_params: &List<Name>,
    ty: &Expr,
    safety: DefinitionSafety,
) -> R<()> {
    let msg = mk_header(m, kind, id, level_params, ty, safety, true)?;
    log_info(m, msg).map(|_| ())
}

/// `printDefLike sigOnly kind id levelParams type value? safety` (private).
#[allow(clippy::too_many_arguments)]
pub fn print_def_like(
    m: &mut CommandM<'_>,
    sig_only: bool,
    kind: &str,
    id: &Name,
    level_params: &List<Name>,
    ty: &Expr,
    value_q: &lean_types::Option<Expr>,
    safety: DefinitionSafety,
) -> R<()> {
    if sig_only {
        return print_axiom_like(m, kind, id, level_params, ty, safety);
    }
    let header = mk_header(m, kind, id, level_params, ty, safety, true)?;
    let msg = cat(vec![header, text(" :="), line(), mk_omitted_msg(value_q)]);
    log_info(m, msg).map(|_| ())
}

/// `printQuot id levelParams type` (private).
pub fn print_quot(m: &mut CommandM<'_>, id: &Name, level_params: &List<Name>, ty: &Expr) -> R<()> {
    print_axiom_like(
        m,
        "Quotient primitive",
        id,
        level_params,
        ty,
        DefinitionSafety::Safe,
    )
}

fn safety_of(is_unsafe: bool) -> DefinitionSafety {
    if is_unsafe {
        DefinitionSafety::Unsafe
    } else {
        DefinitionSafety::Safe
    }
}

/// `printInduct id levelParams numParams type ctors isUnsafe` (private).
pub fn print_induct(
    m: &mut CommandM<'_>,
    id: &Name,
    level_params: &List<Name>,
    num_params: &Nat,
    ty: &Expr,
    ctors: &List<Name>,
    is_unsafe: bool,
) -> R<()> {
    let mut msg = mk_header(
        m,
        "inductive",
        id,
        level_params,
        ty,
        safety_of(is_unsafe),
        true,
    )?;
    msg = cat(vec![
        msg,
        line(),
        text("number of parameters: "),
        text(slean_init::core_data::init::data::repr::nat_repr_fast(num_params.clone()).as_str()),
    ]);
    msg = cat(vec![msg, line(), text("constructors:")]);
    for ctor in ctors.iter() {
        let cinfo = get_const_info(m, ctor.clone())?;
        msg = cat(vec![
            msg,
            line(),
            of_name(ctor),
            text(" : "),
            of_expr(&crate::data::vocab::declaration::ci_type(&cinfo)),
        ]);
    }
    log_info(m, msg).map(|_| ())
}

lean_obj::import! {
    /// `collectAxioms constName`, the declaration itself, at the dictionaries it is given.
    fn collect_axioms_at(m_ty: Obj, inst_monad: Obj, inst_monad_env: Obj, const_name: Name) -> Obj =
        "l_Lean_collectAxioms"(m_ty, inst_monad, inst_monad_env, const_name);
    /// `MessageData.ofList ms`: `[m₁, m₂, …]`.
    fn of_list(ms: List<MessageData>) -> MessageData = "l_Lean_MessageData_ofList"(ms);
}

/// `printIdCore sigOnly id` (private): the declaration `id` printed by its kind.
pub fn print_id_core(m: &mut CommandM<'_>, sig_only: bool, id: &Name) -> R<()> {
    // version-diff 4.34..4.35 (V4_35): v4.34 prints recursors in full (`if_lt_4_35!` in
    // print_recursor).
    use lean_types::lean::declaration::{
        AxiomValApi as _, ConstantValApi as _, ConstructorValApi as _, DefinitionValApi as _,
        InductiveValApi as _, OpaqueValApi as _, QuotValApi as _, TheoremValApi as _,
    };
    let e = env(m);
    let Some(info) = crate::env::environment::find_q(e.clone(), id.clone(), false)
        .get()
        .cloned()
    else {
        return throw_unknown_id(m, id);
    };
    let some = |v: &Expr| lean_types::Option::some(v.clone());
    match info.view() {
        ConstantInfoView::AxiomInfo { val } => {
            let cv = val.to_constant_val();
            let (us, t) = (cv.level_params(), cv.r#type());
            let safety = safety_of(val.is_unsafe());
            let kind = crate::core::original_const_kind::get_original_const_kind_q(e, id.clone());
            use lean_types::lean::environment::ConstantKind;
            match kind.get().map(|k| k.get()) {
                Some(ConstantKind::Defn) => print_def_like(
                    m,
                    sig_only,
                    "def",
                    id,
                    us,
                    t,
                    &lean_types::Option::none(),
                    safety,
                ),
                Some(ConstantKind::Thm) => print_def_like(
                    m,
                    sig_only,
                    "theorem",
                    id,
                    us,
                    t,
                    &lean_types::Option::none(),
                    safety,
                ),
                _ => print_axiom_like(m, "axiom", id, us, t, safety),
            }
        }
        ConstantInfoView::DefnInfo { val } => {
            let cv = val.to_constant_val();
            print_def_like(
                m,
                sig_only,
                "def",
                id,
                cv.level_params(),
                cv.r#type(),
                &some(val.value()),
                val.safety(),
            )
        }
        ConstantInfoView::ThmInfo { val } => {
            let cv = val.to_constant_val();
            print_def_like(
                m,
                sig_only,
                "theorem",
                id,
                cv.level_params(),
                cv.r#type(),
                &some(val.value()),
                DefinitionSafety::Safe,
            )
        }
        ConstantInfoView::OpaqueInfo { val } => {
            let cv = val.to_constant_val();
            print_axiom_like(
                m,
                "opaque",
                id,
                cv.level_params(),
                cv.r#type(),
                safety_of(val.is_unsafe()),
            )
        }
        ConstantInfoView::QuotInfo { val } => {
            let cv = val.to_constant_val();
            print_quot(m, id, cv.level_params(), cv.r#type())
        }
        ConstantInfoView::CtorInfo { val } => {
            let cv = val.to_constant_val();
            print_axiom_like(
                m,
                "constructor",
                id,
                cv.level_params(),
                cv.r#type(),
                safety_of(val.is_unsafe()),
            )
        }
        ConstantInfoView::RecInfo { val } => print_recursor(m, sig_only, val),
        ConstantInfoView::InductInfo { val } => {
            let cv = val.to_constant_val();
            let (us, t) = (cv.level_params(), cv.r#type());
            if crate::env::structure::is_structure(e, id.clone()) {
                let ctor = val
                    .ctors()
                    .iter()
                    .next()
                    .cloned()
                    .expect("a structure has one constructor");
                print_structure(m, id, us, val.num_params(), t, &ctor, val.is_unsafe())
            } else {
                print_induct(m, id, us, val.num_params(), t, val.ctors(), val.is_unsafe())
            }
        }
        _ => unreachable!("ConstantInfo has eight constructors"),
    }
}

/// `liftCoreM <| realizeGlobalConstWithInfos id`.
fn realize_global_const_with_infos(m: &mut CommandM<'_>, id: &Syntax) -> R<List<Name>> {
    let stx = id.clone();
    let x = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::CoreFamily>(
        0,
        move |cm, _| {
            crate::elab::info_tree::main::realize_global_const_with_infos(cm, &stx, None)
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    );
    Ok(List::from_obj(crate::elab::command::lift_core_m(
        m,
        x.into_obj(),
    )?))
}

/// `printId id` / `printIdSig id` (private): every constant `id` resolves to, printed (its
/// completion and constant info recorded).
fn print_id_with(m: &mut CommandM<'_>, id: &Syntax, sig_only: bool) -> R<()> {
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi as _};
    let info = CompletionInfo::id(
        id.clone(),
        slean_init::core_data::init::prelude::syntax_get_id(id),
        false,
        crate::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        lean_types::Option::none(),
    );
    add_completion_info(m, info)?;
    let cs = realize_global_const_with_infos(m, id)?;
    for c in cs.iter() {
        print_id_core(m, sig_only, c)?;
    }
    Ok(())
}

/// `printId id` (private).
pub fn print_id(m: &mut CommandM<'_>, id: &Syntax) -> R<()> {
    print_id_with(m, id, false)
}

/// `printIdSig id` (private).
pub fn print_id_sig(m: &mut CommandM<'_>, id: &Syntax) -> R<()> {
    print_id_with(m, id, true)
}

fn is_of_kind(stx: &Syntax, k: &[&str]) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &name(k))
}

fn arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(i))
}

/// `elabPrint`: `#print id` or `#print "text"`.
pub fn elab_print(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    let invalid = |m: &mut CommandM<'_>| -> R<()> {
        throw_error_obj(m, s("invalid #print command")).map(|_| ())
    };
    if !is_of_kind(stx, &["Lean", "Parser", "Command", "print"]) {
        return invalid(m);
    }
    let tk = arg(stx, 0);
    let x = arg(stx, 1);
    if is_of_kind(&x, &["ident"]) {
        return with_ref(m, &tk, |m| print_id(m, &x));
    }
    if is_of_kind(&x, &["str"]) {
        let msg = text(
            slean_init::core_data::init::meta::defs::tsyntax_get_string(
                &lean_types::init::prelude::TSyntax::from_obj(x.into_obj()),
            )
            .as_str(),
        );
        return log_info_at(m, &tk, msg).map(|_| ());
    }
    invalid(m)
}

/// `elabPrintSig`: `#print sig id`.
pub fn elab_print_sig(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    let r = arg(stx, 0);
    with_ref(m, &r, |m| print_id_sig(m, &arg(stx, 2)))
}

/// `printAxiomsOf constName` (private): the axioms `constName` depends on, sorted.
pub fn print_axioms_of(m: &mut CommandM<'_>, const_name: &Name) -> R<()> {
    let axioms = collect_axioms(m, const_name.clone())?;
    let msg = if axioms.is_empty() {
        cat(vec![
            s("'"),
            of_name(const_name),
            s("' does not depend on any axioms"),
        ])
    } else {
        let mut sorted: Vec<Name> = axioms.iter().cloned().collect();
        sorted.sort_by(|a, b| {
            if crate::data::data::name::lt(a, b) {
                std::cmp::Ordering::Less
            } else if crate::data::data::name::lt(b, a) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
        let ms = sorted
            .into_iter()
            .map(|n| crate::data::vocab::message_format::of_const_name_port(n, false))
            .collect();
        cat(vec![
            s("'"),
            of_name(const_name),
            s("' depends on axioms: "),
            of_list(List::from_vec(ms)),
        ])
    };
    log_info(m, msg).map(|_| ())
}

/// `elabPrintAxioms`: `#print axioms id`.
pub fn elab_print_axioms(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    if !is_of_kind(stx, &["Lean", "Parser", "Command", "printAxioms"]) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let tk = arg(stx, 0);
    let id = arg(stx, 2);
    with_ref(m, &tk, |m| {
        let cs = realize_global_const_with_infos(m, &id)?;
        for c in cs.iter() {
            print_axioms_of(m, c)?;
        }
        Ok(())
    })
}

/// `printEqnsOf constName` (private): the equation theorems of `constName`.
pub fn print_eqns_of(m: &mut CommandM<'_>, const_name: &Name) -> R<()> {
    let n = const_name.clone();
    let x = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
        0,
        move |tm, _| {
            crate::meta::eqns::exports::get_eqns_for_q(tm.inner_mut(), n.clone())
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    );
    let eqns: lean_types::Option<LArray<Name>> =
        ::lean_obj::retype(crate::elab::command::lift_term_elab_m(m, x.into_obj())?);
    let Some(eqns) = eqns.get().cloned() else {
        let msg = cat(vec![
            s("'"),
            of_name(const_name),
            s("' does not have equations"),
        ]);
        return log_info(m, msg).map(|_| ());
    };
    let mut msg = s("equations:");
    for eq in eqns.iter() {
        let cinfo = get_const_info(m, eq.clone())?;
        let (us, t) = (
            crate::data::vocab::declaration::level_params(&cinfo),
            crate::data::vocab::declaration::ci_type(&cinfo),
        );
        let header = mk_header(m, "theorem", eq, &us, &t, DefinitionSafety::Safe, true)?;
        msg = cat(vec![msg, line(), header]);
    }
    log_info(m, msg).map(|_| ())
}

/// `elabPrintEqns`: `#print equations id`.
pub fn elab_print_eqns(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    let id = arg(stx, 2);
    let cs = realize_global_const_with_infos(m, &id)?;
    for c in cs.iter() {
        print_eqns_of(m, c)?;
    }
    Ok(())
}

/// `printRecursor.positionsString firstIndex count` (private).
pub fn positions_string(first_index: &Nat, count: &Nat) -> LString {
    let one = Nat::small(1);
    if count.is_zero() {
        LString::new("")
    } else if *count == one {
        LString::new(&format!(" (position {})", first_index.add(&one)))
    } else {
        LString::new(&format!(
            " (positions {}–{})",
            first_index.add(&one),
            first_index.add(count)
        ))
    }
}

fn nat_msg(n: &Nat) -> MessageData {
    text(slean_init::core_data::init::data::repr::nat_repr_fast(n.clone()).as_str())
}

/// `printRecursor sigOnly recInfo` (private): the recursor's signature and, unless `sigOnly`, its
/// argument layout and reduction rules.
pub fn print_recursor(m: &mut CommandM<'_>, sig_only: bool, rec_info: &RecursorVal) -> R<()> {
    use lean_types::lean::declaration::{ConstantValApi as _, RecursorValApi as _};
    let cv = rec_info.to_constant_val();
    let rec_name = cv.name().clone();
    let mut msg = mk_header(
        m,
        "recursor",
        &rec_name,
        cv.level_params(),
        cv.r#type(),
        safety_of(rec_info.is_unsafe()),
        false,
    )?;
    msg = cat(vec![
        msg,
        s(" "),
        crate::pp::pretty_printer::entries5::signature(rec_name.clone()),
    ]);
    if !sig_only {
        let field =
            |label: &str, n: &Nat, pos: LString| cat(vec![s(label), nat_msg(n), s(pos.as_str())]);
        let zero = Nat::small(0);
        let (np, nmo, nmi, ni) = (
            rec_info.num_params(),
            rec_info.num_motives(),
            rec_info.num_minors(),
            rec_info.num_indices(),
        );
        msg = cat(vec![
            msg,
            line(),
            field("number of parameters: ", np, positions_string(&zero, np)),
        ]);
        msg = cat(vec![
            msg,
            line(),
            field("number of motives: ", nmo, positions_string(np, nmo)),
        ]);
        let first_minor = crate::data::vocab::declaration::get_first_minor_idx(rec_info);
        msg = cat(vec![
            msg,
            line(),
            field(
                "number of minor premises: ",
                nmi,
                positions_string(&first_minor, nmi),
            ),
        ]);
        let first_index = crate::data::vocab::declaration::get_first_index_idx(rec_info);
        msg = cat(vec![
            msg,
            line(),
            field(
                "number of indices: ",
                ni,
                positions_string(&first_index, ni),
            ),
        ]);
        let major = crate::data::vocab::declaration::get_major_idx(rec_info).add(&Nat::small(1));
        msg = cat(vec![
            msg,
            line(),
            cat(vec![s("major premise position: "), nat_msg(&major)]),
        ]);
        if rec_info.k() {
            msg = cat(vec![msg, line(), s("supports K-like reduction")]);
        }
        if rec_info.rules().iter().next().is_none() {
            msg = cat(vec![msg, line(), s("rules: (none)")]);
        } else {
            msg = cat(vec![msg, line(), s("rules:")]);
            for rule in rec_info.rules().iter() {
                let (ri, r) = (rec_info.clone(), rule.clone());
                let x = lean_obj::closure::Closure::from_monadic_fn_local::<
                    lean_types::monad::TermFamily,
                >(0, move |tm, _| {
                    mk_rule_msg(tm, &ri, &r)
                        .map(Value::into_obj)
                        .map_err(Value::into_obj)
                });
                let rule_msg: MessageData =
                    ::lean_obj::retype(crate::elab::command::lift_term_elab_m(m, x.into_obj())?);
                msg = MessageData::compose(msg, indent_d(rule_msg));
            }
        }
    }
    log_info(m, msg).map(|_| ())
}

/// `panic msg` at `TermElabM MessageData`: Lean's panic with `instInhabitedTermElabM`'s default
/// action, which then runs.
fn panic_rule_msg(m: &mut lean_types::monad::TermM<'_>, msg: LString) -> R<MessageData> {
    let inst = crate::elab::term::term_elab_m::inst_inhabited_term_elab_m();
    let act: Obj = lean_types::externs::init::prelude::panic_core(&inst, msg);
    let r = lean_obj::closure::Closure::from_obj(act)
        .call(m, vec![])
        .map_err(Exception::from_obj)?;
    Ok(MessageData::from_obj(r))
}

/// `printRecursor.mkRuleMsg rule` (private): `rec params motives minors indices (ctor params
/// fields) ==> rhs`, with proofs shown.
pub fn mk_rule_msg(
    m: &mut lean_types::monad::TermM<'_>,
    rec_info: &RecursorVal,
    rule: &RecursorRule,
) -> R<MessageData> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::declaration::{
        ConstantValApi as _, RecursorRuleApi as _, RecursorValApi as _,
    };
    use lean_types::lean::level::{Level, LevelApi as _};
    let (ctx, xs, rhs) =
        crate::elab::port_util::lambda_telescope_ctx(m.inner_mut(), rule.rhs().clone(), false)?;
    let num_rec_args = rec_info
        .num_params()
        .add(rec_info.num_motives())
        .add(rec_info.num_minors());
    let n_rec = num_rec_args
        .to_u64()
        .map_or(usize::MAX, |n| n as usize)
        .min(xs.len());
    let cv = rec_info.to_constant_val();
    let levels = List::from_vec(
        cv.level_params()
            .iter()
            .map(|u| Level::param(u.clone()))
            .collect(),
    );
    let xs_v: Vec<Expr> = xs.iter().cloned().collect();
    let rec_app = crate::data::vocab::expr::mk_app_n(
        Expr::r#const(cv.name().clone(), levels),
        &LArray::from_vec(xs_v[..n_rec].to_vec()),
    );
    let fields = LArray::from_vec(xs_v[n_rec..].to_vec());
    if Nat::from_u64(fields.len() as u64) != *rule.nfields() {
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &LString::new("Lean.Elab.Print"),
            &LString::new("_private.Lean.Elab.Print.0.Lean.Elab.Command.printRecursor.mkRuleMsg"),
            Nat::small(143),
            Nat::small(6),
            &LString::new(
                "assertion violation: fields.size == rule.nfields\n      -- We can get the constructor inductive parameters from the type of the major premise,\n      -- taking all arguments before the reported number of indices.\n      -- We can also get the constructor universe levels from this.\n      ",
            ),
        );
        return m.with_inner(|meta| meta.rebind(&ctx), |m| panic_rule_msg(m, msg));
    }
    let num_indices = rec_info.num_indices().clone();
    let n_ind = num_indices.to_u64().map_or(usize::MAX, |n| n as usize);
    m.with_inner(
        |meta| meta.rebind(&ctx),
        |m| {
            let meta = m.inner_mut();
            let rec_app_ty = meta.infer_type(rec_app.clone())?;
            let (ctx2, xs2, _) = crate::elab::port_util::forall_bounded_telescope_ctx(
                meta,
                rec_app_ty,
                Some(n_ind.saturating_add(1)),
                false,
                false,
            )?;
            let (major_levels, params) = meta.with_ctx(&ctx2, |meta| -> R<_> {
                let major = xs2.get(n_ind).cloned().expect("the major premise is bound");
                let major_ty = meta.infer_type(major)?;
                let t = crate::data::vocab::expr::get_app_fn(&major_ty);
                let args: Vec<Expr> = crate::data::vocab::expr::get_app_args(major_ty.clone())
                    .iter()
                    .cloned()
                    .collect();
                let us = crate::data::vocab::expr::const_levels_bang(&t);
                let keep = args.len().saturating_sub(n_ind);
                Ok((us, LArray::from_vec(args[..keep].to_vec())))
            })?;
            let major = crate::data::vocab::expr::mk_app_n(
                crate::data::vocab::expr::mk_app_n(
                    Expr::r#const(rule.ctor().clone(), major_levels),
                    &params,
                ),
                &fields,
            );
            let major_ty = meta.infer_type(major.clone())?;
            let major_type_args: Vec<Expr> =
                crate::data::vocab::expr::get_app_args(major_ty.clone())
                    .iter()
                    .cloned()
                    .collect();
            let skip = major_type_args.len().saturating_sub(n_ind);
            let indices = LArray::from_vec(major_type_args[skip..].to_vec());
            let lhs = Expr::app(
                crate::data::vocab::expr::mk_app_n(rec_app.clone(), &indices),
                major,
            );
            let msg = MessageData::compose(
                of_expr(&lhs),
                indent_d(MessageData::compose(s("==> "), of_expr(&rhs))),
            );
            let recording = lean_types::compat::core_ctx_is_recording_deps(meta.inner().ctx());
            let pp_proofs = name(&["pp", "proofs"]);
            crate::meta::synth_instance::with_options_unrestricted_meta(
                meta,
                |opts| {
                    if recording {
                        crate::env::globals::core_report_violation(opts)
                    } else {
                        crate::data::data::options::set_bool(opts, pp_proofs.clone(), true)
                    }
                },
                &|meta| {
                    use crate::core::rt::trace::TraceM as _;
                    meta.add_message_context(msg.clone())
                },
            )
        },
    )
}

/// `getFieldOrigin structName field` (private): the field's information at the structure that
/// introduces it (the first parent providing it, recursively).
pub fn get_field_origin(
    m: &mut lean_types::monad::MetaM<'_>,
    struct_name: &Name,
    field: &Name,
) -> R<lean_types::lean::structure::StructureFieldInfo> {
    use crate::core::rt::CoreOps as _;
    use lean_types::lean::structure::StructureParentInfoApi as _;
    let env = m.inner().env().clone();
    for parent in
        crate::env::structure::get_structure_parent_info(env.clone(), struct_name.clone()).iter()
    {
        if crate::env::structure::find_field_q(env.clone(), parent.struct_name().clone(), field)
            .get()
            .is_some()
        {
            return get_field_origin(m, parent.struct_name(), field);
        }
    }
    match crate::env::structure::get_field_info_q(env, struct_name.clone(), field.clone()).get() {
        Some(fi) => Ok(fi.clone()),
        None => {
            let msg = cat(vec![
                s("no such field "),
                of_name(field),
                s(" in "),
                of_name(struct_name),
            ]);
            crate::elab::port_util::throw_error(m, msg)
        }
    }
}

/// Port entries of `Lean.Elab.Print`.
pub mod entries {
    use super::*;

    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.throwUnknownId", boxed)]
    pub fn throw_unknown_id(m: &mut CommandM<'_>, id: Name) -> R<()> {
        super::throw_unknown_id(m, &id)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Print.0.Lean.Elab.Command.levelParamsToMessageData"
    )]
    pub fn level_params_to_message_data(level_params: List<Name>) -> MessageData {
        super::level_params_to_message_data(&level_params)
    }
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.mkHeader", boxed, repr(x4 = u8))]
    pub fn mk_header(
        m: &mut CommandM<'_>,
        kind: LString,
        id: Name,
        level_params: List<Name>,
        ty: Expr,
        safety: DefinitionSafety,
        sig: bool,
    ) -> R<MessageData> {
        super::mk_header(m, kind.as_str(), &id, &level_params, &ty, safety, sig)
    }
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.mkOmittedMsg")]
    pub fn mk_omitted_msg(value_q: lean_types::Option<Expr>) -> MessageData {
        super::mk_omitted_msg(&value_q)
    }
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.printAxiomLike", boxed, repr(x4 = u8))]
    pub fn print_axiom_like(
        m: &mut CommandM<'_>,
        kind: LString,
        id: Name,
        level_params: List<Name>,
        ty: Expr,
        safety: DefinitionSafety,
    ) -> R<()> {
        super::print_axiom_like(m, kind.as_str(), &id, &level_params, &ty, safety)
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.printDefLike", boxed, repr(x6 = u8))]
    pub fn print_def_like(
        m: &mut CommandM<'_>,
        sig_only: bool,
        kind: LString,
        id: Name,
        level_params: List<Name>,
        ty: Expr,
        value_q: lean_types::Option<Expr>,
        safety: DefinitionSafety,
    ) -> R<()> {
        super::print_def_like(
            m,
            sig_only,
            kind.as_str(),
            &id,
            &level_params,
            &ty,
            &value_q,
            safety,
        )
    }
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.printQuot", boxed)]
    pub fn print_quot(m: &mut CommandM<'_>, id: Name, level_params: List<Name>, ty: Expr) -> R<()> {
        super::print_quot(m, &id, &level_params, &ty)
    }
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.printInduct", boxed)]
    pub fn print_induct(
        m: &mut CommandM<'_>,
        id: Name,
        level_params: List<Name>,
        num_params: Nat,
        ty: Expr,
        ctors: &List<Name>,
        is_unsafe: bool,
    ) -> R<()> {
        super::print_induct(m, &id, &level_params, &num_params, &ty, ctors, is_unsafe)
    }
    /// `<= v4.34` trampoline for `printRecursor` (before `sigOnly` was added in v4.35; spec 036 FR4).
    #[allow(dead_code)]
    pub fn print_recursor_v434(m: &mut CommandM<'_>, rec_info: RecursorVal) -> R<()> {
        super::print_recursor(m, false, &rec_info)
    }
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.printRecursor", boxed)]
    pub fn print_recursor(m: &mut CommandM<'_>, sig_only: bool, rec_info: RecursorVal) -> R<()> {
        super::print_recursor(m, sig_only, &rec_info)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Print.0.Lean.Elab.Command.printRecursor.mkRuleMsg",
        boxed
    )]
    pub fn mk_rule_msg(
        m: &mut lean_types::monad::TermM<'_>,
        rec_info: RecursorVal,
        rule: RecursorRule,
    ) -> R<MessageData> {
        super::mk_rule_msg(m, &rec_info, &rule)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Print.0.Lean.Elab.Command.printRecursor.positionsString",
        boxed
    )]
    pub fn positions_string(first_index: &Nat, count: &Nat) -> LString {
        super::positions_string(first_index, count)
    }
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.getFieldOrigin", boxed)]
    pub fn get_field_origin(
        m: &mut lean_types::monad::MetaM<'_>,
        struct_name: Name,
        field: Name,
    ) -> R<lean_types::lean::structure::StructureFieldInfo> {
        super::get_field_origin(m, &struct_name, &field)
    }
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.printIdCore", boxed)]
    pub fn print_id_core(m: &mut CommandM<'_>, sig_only: bool, id: Name) -> R<()> {
        super::print_id_core(m, sig_only, &id)
    }
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.printId", boxed)]
    pub fn print_id(m: &mut CommandM<'_>, id: Syntax) -> R<()> {
        super::print_id(m, &id)
    }
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.print",
        decl = "Lean.Elab.Command.elabPrint",
        lean_src = "Lean/Elab/Print.lean:118",
        range = "118:32-121:66",
        selection = "118:36-118:45"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabPrint", boxed)]
    pub fn elab_print(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::elab_print(m, &stx)
    }
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.printIdSig", boxed)]
    pub fn print_id_sig(m: &mut CommandM<'_>, id: Syntax) -> R<()> {
        super::print_id_sig(m, &id)
    }
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.printSig",
        decl = "Lean.Elab.Command.elabPrintSig",
        lean_src = "Lean/Elab/Print.lean:288"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabPrintSig", boxed)]
    pub fn elab_print_sig(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::elab_print_sig(m, stx)
    }
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.printAxiomsOf", boxed)]
    pub fn print_axioms_of(m: &mut CommandM<'_>, const_name: Name) -> R<()> {
        super::print_axioms_of(m, &const_name)
    }
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.printAxioms",
        decl = "Lean.Elab.Command.elabPrintAxioms",
        lean_src = "Lean/Elab/Print.lean:158",
        range = "158:38-162:31",
        selection = "158:42-158:57"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabPrintAxioms", boxed)]
    pub fn elab_print_axioms(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::elab_print_axioms(m, &stx)
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.printStructure", boxed)]
    pub fn print_structure(
        m: &mut CommandM<'_>,
        id: Name,
        level_params: List<Name>,
        num_params: Nat,
        ty: Expr,
        ctor: Name,
        is_unsafe: bool,
    ) -> R<()> {
        super::print_structure(m, &id, &level_params, &num_params, &ty, &ctor, is_unsafe)
    }
    #[lean_obj::lean_export("_private.Lean.Elab.Print.0.Lean.Elab.Command.printEqnsOf", boxed)]
    pub fn print_eqns_of(m: &mut CommandM<'_>, const_name: Name) -> R<()> {
        super::print_eqns_of(m, &const_name)
    }
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.printEqns",
        decl = "Lean.Elab.Command.elabPrintEqns",
        lean_src = "Lean/Elab/Print.lean:173",
        range = "173:36-176:21",
        selection = "173:40-173:53"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabPrintEqns", boxed)]
    pub fn elab_print_eqns(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::elab_print_eqns(m, stx)
    }
}

lean_obj::import! {
    /// `delabConstWithSignature (universes := u)`, the delaborator itself.
    fn delab_const_with_signature_at(m: &mut lean_types::monad::DelabM<'_>, universes: bool) -> Result<Syntax, Exception> =
        "l_Lean_PrettyPrinter_Delaborator_delabConstWithSignature"(universes, m..6);
    /// `PrettyPrinter.delabCore e optionsPerPos delab` (its result type erased).
    fn delab_core(m: &mut lean_types::monad::MetaM<'_>, ty: Obj, e: Expr, options_per_pos: Obj, delab: Obj) -> Result<lean_types::Prod<Syntax, Obj>, Exception> =
        "l_Lean_PrettyPrinter_delabCore"(ty, e, options_per_pos, delab, m..4);
}

/// `ofExcept x` in `TermElabM` at `Except String Syntax`: the value, or `throwError` of the error
/// string (`ToMessageData String`; was `printStructure`'s compiled specialization).
fn of_except_syntax(m: &mut lean_types::monad::TermM<'_>, x: Obj) -> Result<Syntax, Exception> {
    use lean_types::init::prelude::{Except, ExceptView};
    let x = Except::<lean_obj::LString, Syntax>::from_obj(x);
    match x.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => crate::elab::log::term_throw_error(
            m,
            crate::data::vocab::message_format::string_to_message_data_port(a0.clone()),
        ),
        ExceptView::_Phantom(..) => unreachable!(),
    }
}

/// `getStructureResolutionOrder structName` at the `MetaM` under `TermElabM` (its only effects are
/// on the environment).
fn get_structure_resolution_order(
    m: &mut lean_types::monad::TermM<'_>,
    struct_name: Name,
) -> R<LArray<Name>> {
    Ok(crate::env::structure::direct::get_structure_resolution_order(m.inner_mut(), &struct_name))
}

/// `logInfo msg` in `TermElabM`.
fn log_info_term(m: &mut lean_types::monad::TermM<'_>, msg: MessageData) -> R<()> {
    crate::core::rt::log::log_info(m, msg)
}

/// `instantiateStructDefaultValueFn? defFn (some levels) params (pure ∘ fieldMap.find?)` in
/// `TermElabM` (`Lean/Meta/Structure.lean`), the levels given: the default function's value at
/// `levels`, applied to `params`, then to the fields its lambdas name (each checked by defeq), an
/// `id` wrapper dropped; `none` at a missing field, a failed check or too few lambdas.
fn instantiate_struct_default_value(
    m: &mut lean_types::monad::TermM<'_>,
    def_fn: &Name,
    levels: &List<lean_types::lean::level::Level>,
    params: &LArray<Expr>,
    field_map: &lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Expr>,
) -> R<Option<Expr>> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::expr::ExprView;
    use slean_rt::containers::TreeMapExt as _;
    let cinfo = crate::core::rt::monad_env::get_const_info(m, def_fn.clone())?;
    if levels.iter().count()
        != crate::data::vocab::declaration::level_params(&cinfo)
            .iter()
            .count()
    {
        lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(Obj::boxed(0)),
            slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Meta.Structure"),
                &LString::new("Lean.Meta.instantiateStructDefaultValueFn?"),
                Nat::small(202),
                Nat::small(2),
                &LString::new("assertion violation: us.length == cinfo.levelParams.length\n  "),
            ),
        );
    }
    let mut val = crate::env::core_m_ops::instantiate_value_level_params(
        m.inner_mut().inner_mut(),
        &cinfo,
        levels.clone(),
        false,
    )?;
    for param in params.iter() {
        let ExprView::Lam { body, .. } = val.view() else {
            return Ok(None);
        };
        val = slean_leanobj::instantiate::instantiate1(body, param);
    }
    loop {
        match val.view() {
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                ..
            } => {
                let Some(v) = field_map
                    .get(slean_rt::containers::name::quick_cmp, binder_name)
                    .cloned()
                else {
                    return Ok(None);
                };
                let vt = m.inner_mut().infer_type(v.clone())?;
                if !m.inner_mut().is_def_eq(vt, binder_type.clone())? {
                    return Ok(None);
                }
                val = slean_leanobj::instantiate::instantiate1(body, &v);
            }
            _ => {
                let id = crate::elab::quot::name(&["id"]);
                if crate::data::vocab::expr::is_app_of_arity(&val, &id, Nat::small(2)) {
                    return Ok(Some(crate::data::vocab::expr::app_arg_bang(&val)));
                }
                return Ok(Some(val));
            }
        }
    }
}

/// `printStructure._lam_1`: the structure's signature, delaborated (`delabCore s (delab :=
/// delabConstWithSignature)`, then `ppTerm`), the lazy part of the message.
fn print_structure_signature(s: Expr) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![s.into_obj()],
        0,
        |mm, caps, _| {
            let delab = lean_obj::closure::Closure::from_monadic_fn_with::<
                lean_types::monad::DelabFamily,
            >(vec![], 0, |dm, _, _| {
                delab_const_with_signature_at(dm, true)
                    .map(Value::into_obj)
                    .map_err(Value::into_obj)
            });
            let p = delab_core(
                mm,
                Obj::boxed(0),
                Expr::from_obj(caps[0].clone()),
                Obj::boxed(1),
                delab.into_obj(),
            )
            .map_err(Value::into_obj)?;
            let fmt = crate::pp::pretty_printer::entries2::pp_term(
                mm.inner_mut(),
                lean_types::init::prelude::TSyntax::from_obj(p.fst().clone().into_obj()),
            )
            .map_err(Value::into_obj)?;
            Ok(Obj::new_ctor(0, [fmt.into_obj(), p.snd().clone()], 0).finish())
        },
    )
}

/// `printStructure id levelParams numParams type ctor isUnsafe` (private): the structure's
/// signature, parents, fields (their origins, auto-params and defaults), constructor and field
/// resolution order.
pub fn print_structure(
    m: &mut CommandM<'_>,
    id: &Name,
    level_params: &List<Name>,
    num_params: &Nat,
    ty: &Expr,
    ctor: &Name,
    is_unsafe: bool,
) -> R<()> {
    use lean_types::lean::level::{Level, LevelApi as _};
    let e = env(m);
    let kind = if crate::env::class::is_class(e.clone(), id) {
        "class"
    } else {
        "structure"
    };
    let header = mk_header(m, kind, id, level_params, ty, safety_of(is_unsafe), false)?;
    let levels = List::from_vec(
        level_params
            .iter()
            .map(|u| Level::param(u.clone()))
            .collect(),
    );
    let cinfo = get_const_info(m, id.clone())?;
    let cty = crate::data::vocab::declaration::ci_type(&cinfo);
    let (id, ctor, num_params) = (id.clone(), ctor.clone(), num_params.clone());
    let x = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
        0,
        move |tm, _| {
            print_structure_body(
                tm,
                &e,
                &id,
                &levels,
                &num_params,
                &cty,
                &ctor,
                header.clone(),
            )
            .map(|()| Obj::boxed(0))
            .map_err(Value::into_obj)
        },
    );
    let _: Obj = crate::elab::command::lift_term_elab_m(m, x.into_obj())?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn print_structure_body(
    m: &mut lean_types::monad::TermM<'_>,
    env: &LeanEnvironment,
    id: &Name,
    levels: &List<lean_types::lean::level::Level>,
    num_params: &Nat,
    cty: &Expr,
    ctor: &Name,
    header: MessageData,
) -> R<()> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::structure::{StructureFieldInfoApi as _, StructureParentInfoApi as _};
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt as _;
    let (ctx, params, _) =
        crate::elab::port_util::forall_telescope_ctx(m.inner_mut(), cty.clone(), false)?;
    let s_e = Expr::r#const(id.clone(), levels.clone());
    let self_ty = crate::data::vocab::expr::mk_app_n(s_e.clone(), &params);
    let (ctx2, self_) = m.with_inner(
        |meta| meta.rebind(&ctx),
        |m| {
            crate::elab::port_util::local_decl_ctx(
                m.inner_mut(),
                name(&["self"]),
                0,
                self_ty.clone(),
                0,
            )
        },
    )?;
    m.with_inner(
        |meta| meta.rebind(&ctx2),
        |m| {
            let mut msg = header;
            let sig = print_structure_signature(s_e.clone());
            msg = cat(vec![
                msg,
                s(" "),
                crate::pp::pretty_printer::entries5::of_format_with_infos_m(sig.into_obj()),
            ]);
            msg = cat(vec![
                msg,
                line(),
                MessageData::compose(s("number of parameters: "), nat_msg(num_params)),
            ]);
            // Parents
            let parents = crate::env::structure::get_structure_parent_info(env.clone(), id.clone());
            if !parents.is_empty() {
                msg = cat(vec![msg, line(), s("parents:")]);
                for parent in parents.iter() {
                    let f = crate::data::vocab::expr::mk_app_n(
                        Expr::r#const(parent.proj_fn().clone(), levels.clone()),
                        &params,
                    );
                    let ptype = m.inner_mut().infer_type(Expr::app(f, self_.clone()))?;
                    msg = MessageData::compose(
                        msg,
                        indent_d(cat(vec![
                            crate::data::vocab::message_format::of_const_name_port(
                                parent.proj_fn().clone(),
                                true,
                            ),
                            s(" : "),
                            of_expr(&ptype),
                        ])),
                    );
                }
            }
            // Fields: the auto-param tactics, which are all on the flat constructor.
            let flat_ctor_name =
                crate::env::structure::mk_flat_ctor_of_struct_ctor_name(ctor.clone());
            let flat_ctor_info = crate::core::rt::monad_env::get_const_info(m, flat_ctor_name)?;
            let (ctx3, args, _) = crate::elab::port_util::forall_telescope_ctx(
                m.inner_mut(),
                crate::data::vocab::declaration::ci_type(&flat_ctor_info),
                false,
            )?;
            let n_params = num_params.to_u64().map_or(usize::MAX, |n| n as usize);
            let auto_params: TreeMap<Name, Syntax> = m.with_inner(
                |meta| meta.rebind(&ctx3),
                |m| -> R<_> {
                    let mut set: TreeMap<Name, Syntax> = TreeMap::empty();
                    for arg in args.iter().skip(n_params) {
                        let decl = m
                            .inner_mut()
                            .get_fvar_decl(&crate::data::vocab::expr::fvar_id_bang(arg))?;
                        let dty = crate::data::vocab::local_context::ty(&decl);
                        if let Some(t) =
                            crate::data::vocab::expr2::get_auto_param_tactic_q(&dty).get()
                            && let lean_types::lean::expr::ExprView::Const { decl_name, .. } =
                                t.view()
                        {
                            use crate::core::rt::CoreOps as _;
                            let env_now = m.inner().inner().env().clone();
                            let opts =
                                crate::env::core_m_ops::checked_options(m.inner().inner().ctx());
                            let ex = crate::elab::util::eval_syntax_constant_unsafe(
                                env_now,
                                &opts,
                                decl_name.clone(),
                            );
                            let tactic = of_except_syntax(m, ex)?;
                            set = set.insert(
                                slean_rt::containers::name::quick_cmp,
                                crate::data::vocab::local_context::user_name(&decl),
                                tactic,
                            );
                        }
                    }
                    Ok(set)
                },
            )?;
            let fields = crate::env::structure::get_structure_fields_flattened(
                env.clone(),
                id.clone(),
                false,
            );
            if fields.is_empty() {
                msg = cat(vec![msg, line(), s("fields: (none)")]);
            } else {
                msg = cat(vec![msg, line(), s("fields:")]);
                let mut field_map: TreeMap<Name, Expr> = TreeMap::empty();
                for field in fields.iter() {
                    let p = crate::meta::app_builder::exports::mk_projection(
                        m.inner_mut(),
                        self_.clone(),
                        field.clone(),
                    )?;
                    field_map =
                        field_map.insert(slean_rt::containers::name::quick_cmp, field.clone(), p);
                }
                for field in fields.iter() {
                    let Some(source) =
                        crate::env::structure::find_field_q(env.clone(), id.clone(), field)
                            .get()
                            .cloned()
                    else {
                        return Err(lean_types::externs::init::prelude::panic_core(
                            &lean_types::init::prelude::Inhabited::mk(Exception::error(
                                Syntax::missing(),
                                s("missing structure field info"),
                            )),
                            slean_init::system::init::util::mk_panic_message_with_decl(
                                &LString::new("Lean.Elab.Print"),
                                &LString::new(
                                    "_private.Lean.Elab.Print.0.Lean.Elab.Command.printStructure",
                                ),
                                Nat::small(222),
                                Nat::small(54),
                                &LString::new("missing structure field info"),
                            ),
                        ));
                    };
                    let fi = get_field_origin(m.inner_mut(), &source, field)?;
                    let proj = fi.proj_fn().clone();
                    let modifier = if crate::core::private_name::is_private_name(&proj) {
                        "private "
                    } else {
                        ""
                    };
                    let fexpr = field_map
                        .get(slean_rt::containers::name::quick_cmp, field)
                        .cloned()
                        .expect("every field has its projection");
                    let ftype = m.inner_mut().infer_type(fexpr)?;
                    let value = if let Some(stx) =
                        auto_params.get(slean_rt::containers::name::quick_cmp, field)
                    {
                        MessageData::compose(
                            s(" := by"),
                            indent_d(crate::data::vocab::message_format::of_syntax(stx.clone())),
                        )
                    } else if let Some(def_fn) =
                        crate::env::structure::get_effective_default_fn_for_field_q(
                            env.clone(),
                            id.clone(),
                            field.clone(),
                        )
                        .get()
                        .cloned()
                    {
                        match instantiate_struct_default_value(
                            m, &def_fn, levels, &params, &field_map,
                        )? {
                            Some(v) => MessageData::compose(
                                s(" :="),
                                crate::data::vocab::message_format::indent_expr_port(v),
                            ),
                            None => s(" := <error>"),
                        }
                    } else {
                        s("")
                    };
                    msg = MessageData::compose(
                        msg,
                        indent_d(cat(vec![
                            s(modifier),
                            crate::data::vocab::message_format::of_const_name_port(proj, true),
                            s(" : "),
                            MessageData::nest(Nat::small(2), of_expr(&ftype)),
                            value,
                        ])),
                    );
                }
            }
            // Constructor
            let env_now = {
                use crate::core::rt::CoreOps as _;
                m.inner().inner().env().clone()
            };
            let cinfo = crate::env::structure::get_structure_ctor(env_now, id.clone());
            let cname = {
                use lean_types::lean::declaration::{ConstantValApi as _, ConstructorValApi as _};
                cinfo.to_constant_val().name().clone()
            };
            let ctor_modifier = if crate::core::private_name::is_private_name(&cname) {
                "private "
            } else {
                ""
            };
            msg = cat(vec![
                msg,
                line(),
                s("constructor:"),
                indent_d(MessageData::compose(
                    s(ctor_modifier),
                    crate::pp::pretty_printer::entries5::signature(cname),
                )),
            ]);
            // Resolution order
            let res_order = get_structure_resolution_order(m, id.clone())?;
            if res_order.len() > 1 {
                let names: Vec<MessageData> = res_order
                    .iter()
                    .map(|n| {
                        crate::data::vocab::message_format::of_const_name_port(n.clone(), true)
                    })
                    .collect();
                msg = cat(vec![
                    msg,
                    line(),
                    s("field notation resolution order:"),
                    indent_d(crate::data::vocab::message::message_join_sep(
                        List::from_vec(names),
                        s(", "),
                    )),
                ]);
            }
            let pp_proofs = name(&["pp", "proofs"]);
            crate::elab::port_util::with_options_t(
                m,
                |opts| crate::data::data::options::set_bool(opts, pp_proofs, false),
                |m| log_info_term(m, msg).map(|_| ()),
            )
        },
    )
}

/// `addCompletionInfo info` in `CommandElabM`.
fn add_completion_info(
    m: &mut CommandM<'_>,
    info: lean_types::lean::elab::info_tree::types::CompletionInfo,
) -> R<()> {
    crate::elab::info_tree::main::add_completion_info(m, info);
    Ok(())
}

/// `collectAxioms constName` in `CommandElabM`: the declaration run at `CommandElabM`'s `Monad`
/// and `MonadEnv` instances.
fn collect_axioms(m: &mut CommandM<'_>, const_name: Name) -> R<LArray<Name>> {
    let act = collect_axioms_at(
        Obj::boxed(0),
        crate::lean_globals::lean::elab::command::INST_MONAD_COMMAND_ELAB_M
            .get()
            .clone()
            .into_obj(),
        crate::lean_globals::lean::elab::command::INST_MONAD_ENV_COMMAND_ELAB_M
            .get()
            .clone()
            .into_obj(),
        const_name,
    );
    let r = lean_obj::closure::Closure::from_obj(act)
        .call(m, vec![])
        .map_err(Exception::from_obj)?;
    Ok(LArray::from_obj(r))
}
