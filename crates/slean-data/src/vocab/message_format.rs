//! Lean/Message.lean: rendering (`MessageData.formatAux`, `format`, `toString`, `mkPPContext`) and
//! the kernel's error messages (`Kernel.Exception.toMessageData`).

use lean_calls::lean::message::{of_const_name, of_expr, string_to_message_data, to_emoji};
use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{Int, LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi};
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::data::options::Options;
use lean_types::lean::data::pp_context::{PPContext, PPContextApi};
use lean_types::lean::environment::KernelEnvironment;
use lean_types::lean::expr::Expr;
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::message::{
    MessageData, MessageDataApi, MessageDataContext, MessageDataContextApi, MessageDataView,
    NamingContext, NamingContextApi, TraceDataApi,
};
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};

type LOption<T> = lean_types::Option<T>;

fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}
fn app(a: Format, b: Format) -> Format {
    Format::append(a, b)
}
/// `Format.joinSep fs sep`: `((f₀ ++ sep) ++ f₁) ++ …`.
fn join_sep(fs: Vec<Format>, sep: &Format) -> Format {
    let mut it = fs.into_iter();
    match it.next() {
        None => Format::nil(),
        Some(first) => it.fold(first, |acc, f| app(app(acc, sep.clone()), f)),
    }
}
fn name_text(n: &Name) -> Format {
    Format::text(lean_calls::init::data::to_string::name::to_string(
        n.clone(),
        true,
    ))
}
/// `toString (x : Float)`: C's `%f`.
fn float_text(x: f64) -> String {
    if x.is_nan() {
        "NaN".to_string()
    } else if x.is_infinite() {
        if x > 0.0 {
            "inf".to_string()
        } else {
            "-inf".to_string()
        }
    } else {
        format!("{x:.6}")
    }
}

/// `mkPPContext nCtx ctx`.
pub fn mk_pp_context(n_ctx: &NamingContext, ctx: &MessageDataContext) -> PPContext {
    PPContext::mk(
        ctx.env().clone(),
        ctx.mctx().clone(),
        ctx.lctx().clone(),
        ctx.opts().clone(),
        n_ctx.curr_namespace().clone(),
        n_ctx.open_decls().clone(),
    )
}

/// `Dynamic.get? MessageData dyn`: the object when the dynamic value's type name is
/// `MessageData`'s.
fn dynamic_message(dyn_: &Obj) -> Option<MessageData> {
    let p = Prod::<Name, Obj>::cast_ref(dyn_);
    let tn = lean_calls::lean::message::INST_TYPE_NAME_MESSAGE_DATA.get();
    (p.fst() == Name::cast_ref(tn.as_obj())).then(|| MessageData::from_obj(p.snd().clone()))
}

/// `formatAux nCtx ctx? msg`. `None` where the original panics (an `ofLazy` whose value is not a
/// `MessageData`): the caller runs the original instead.
fn format_aux_u(
    n_ctx: &NamingContext,
    ctx: Option<&MessageDataContext>,
    msg: &MessageData,
) -> Option<Format> {
    Some(match msg.view() {
        MessageDataView::OfFormatWithInfos { a0 } => {
            use lean_types::lean::util::pp_ext::FormatWithInfosApi;
            a0.fmt_().clone()
        }
        MessageDataView::OfGoal { a0 } => match ctx {
            None => lean_calls::lean::util::pp_ext::format_raw_goal(a0.clone()),
            Some(c) => lean_calls::lean::util::pp_ext::pp_goal(mk_pp_context(n_ctx, c), a0.clone()),
        },
        MessageDataView::OfWidget { a1, .. } => format_aux_u(n_ctx, ctx, a1)?,
        MessageDataView::WithContext { a0, a1 } => format_aux_u(n_ctx, Some(a0), a1)?,
        MessageDataView::WithNamingContext { a0, a1 } => format_aux_u(a0, ctx, a1)?,
        MessageDataView::Tagged { a1, .. } | MessageDataView::OfOriginatingSyntax { a1, .. } => {
            format_aux_u(n_ctx, ctx, a1)?
        }
        MessageDataView::Nest { a0, a1 } => {
            let n = Int::of_nat(a0);
            Format::nest(n, format_aux_u(n_ctx, ctx, a1)?)
        }
        MessageDataView::Compose { a0, a1 } => {
            let a = format_aux_u(n_ctx, ctx, a0)?;
            let b = format_aux_u(n_ctx, ctx, a1)?;
            app(a, b)
        }
        MessageDataView::Group { a0 } => {
            Format::group(format_aux_u(n_ctx, ctx, a0)?, FlattenBehavior::AllOrNone)
        }
        MessageDataView::Trace {
            data,
            msg: header,
            children,
        } => {
            let mut child_fmts = Vec::with_capacity(children.len());
            for c in children.iter() {
                child_fmts.push(format_aux_u(n_ctx, ctx, c)?);
            }
            if matches!(data.cls().view(), NameView::Anonymous) {
                // Top-level traces collected by `addTraceAsMessages`: not indented.
                return Some(join_sep(child_fmts, &text("\n")));
            }
            let mut m = app(app(text("["), name_text(data.cls())), text("]"));
            if data.start_time() != 0.0 {
                let d = float_text(data.stop_time() - data.start_time());
                m = app(app(app(m, text(" [")), text(&d)), text("]"));
            }
            let header_fmt = format_aux_u(n_ctx, ctx, header)?;
            let header_fmt = match data.result_q().get() {
                Some(r) => {
                    let e = to_emoji(r.get() as u8);
                    app(app(Format::text(e), text(" ")), header_fmt)
                }
                None => header_fmt,
            };
            m = app(
                app(m, text(" ")),
                Format::nest(Int::from_i64(2), header_fmt),
            );
            // `maxTraceChildren` truncates `children`, but the children were already formatted:
            // the truncation does not change the output.
            let mut all = vec![m];
            all.extend(child_fmts);
            Format::nest(Int::from_i64(2), join_sep(all, &text("\n")))
        }
        MessageDataView::OfLazy { f, .. } => {
            let arg = match ctx {
                Some(c) => LOption::some(mk_pp_context(n_ctx, c)).into_obj(),
                None => LOption::<PPContext>::none().into_obj(),
            };
            let dyn_ = decode_est_out(Closure::cast_ref(f).apply2(arg, Obj::boxed(0))).ok()?;
            let m = dynamic_message(&dyn_)?;
            format_aux_u(n_ctx, ctx, &m)?
        }
        _ => return None,
    })
}
/// `MessageData.formatAux nCtx ctx? msg`.
pub fn format_aux(
    n_ctx: NamingContext,
    ctx: LOption<MessageDataContext>,
    msg: MessageData,
) -> Format {
    match format_aux_u(&n_ctx, ctx.get(), &msg) {
        Some(f) => f,
        // pending: becomes `crate::exports::lean_message::originals::format_aux` when the entry is
        // switched on (a `#[slot]` import of a ported declaration reaches the port, spec 016 FR26).
        None => lean_calls::lean::message::format_aux(n_ctx, ctx, msg),
    }
}
fn empty_naming_context() -> NamingContext {
    NamingContext::mk(Name::anonymous(), lean_types::List::nil())
}
/// `MessageData.format msg ctx?`: from the empty naming context.
pub fn message_format(msg: MessageData, ctx: LOption<MessageDataContext>) -> Format {
    format_aux(empty_naming_context(), ctx, msg)
}
/// `MessageData.toString msg`: the format at the default width.
pub fn message_to_string(msg: MessageData) -> LString {
    let f = message_format(msg, LOption::none());
    lean_calls::init::data::format::basic::pretty(f, &Nat::small(120), Nat::small(0), Nat::small(0))
}

// ----- Kernel.Exception.toMessageData -----

/// `m!` pieces: a literal chunk is `toMessageData` of the string (`stringToMessageData`); the
/// pieces are composed from the left.
enum Piece {
    S(&'static str),
    M(MessageData),
}
fn m_bang(pieces: Vec<Piece>) -> MessageData {
    let mut it = pieces.into_iter().map(|p| match p {
        Piece::S(s) => string_to_message_data(LString::new(s)),
        Piece::M(m) => m,
    });
    let first = it.next().expect("m! with a piece");
    it.fold(first, MessageData::compose)
}
fn lit(s: &str) -> MessageData {
    crate::vocab::message::message_of_format(text(s))
}
fn indent_expr(e: &Expr) -> MessageData {
    let line = crate::vocab::message::message_of_format(Format::line());
    MessageData::nest(
        Nat::small(2),
        MessageData::compose(line, of_expr(e.clone())),
    )
}
/// `Kernel.Exception.mkCtx env lctx opts msg`.
fn mk_ctx(
    env: &KernelEnvironment,
    lctx: LocalContext,
    opts: &Options,
    msg: MessageData,
) -> MessageData {
    let env = lean_calls::lean::environment::of_kernel_env(env.clone());
    let mctx = lean_calls::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
        .get()
        .default()
        .clone();
    MessageData::with_context(MessageDataContext::mk(env, mctx, lctx, opts.clone()), msg)
}
fn empty_lctx() -> LocalContext {
    crate::vocab::local_context::mk_empty(Obj::boxed(0))
}
/// `Kernel.Exception.toMessageData e opts`.
pub fn kernel_exception_to_message_data(
    e: lean_types::lean::environment::Exception,
    opts: Options,
) -> MessageData {
    let (e, opts) = (&e, &opts);
    use Piece::{M, S};
    use lean_types::lean::declaration::{ConstantValApi, DeclarationView};
    use lean_types::lean::environment::ExceptionView as K;
    let name = |n: &Name| crate::vocab::message::message_of_name(n.clone());
    let cname = |n: &Name| of_const_name(n.clone(), true);
    match e.view() {
        K::UnknownConstant { env, name: n } => mk_ctx(
            env,
            empty_lctx(),
            opts,
            m_bang(vec![S("(kernel) unknown constant '"), M(name(n)), S("'")]),
        ),
        K::AlreadyDeclared { env, name: n } => mk_ctx(
            env,
            empty_lctx(),
            opts,
            m_bang(vec![
                S("(kernel) constant has already been declared '"),
                M(cname(n)),
                S("'"),
            ]),
        ),
        K::DeclTypeMismatch {
            env,
            decl,
            given_type,
        } => {
            let process = |n: &Name, expected: &Expr| {
                m_bang(vec![
                    S("(kernel) declaration type mismatch, '"),
                    M(name(n)),
                    S("' has type"),
                    M(indent_expr(given_type)),
                    S("\nbut it is expected to have type"),
                    M(indent_expr(expected)),
                ])
            };
            let msg = match decl.view() {
                DeclarationView::DefnDecl { val } => {
                    let cv = val.to_constant_val();
                    process(cv.name(), cv.r#type())
                }
                DeclarationView::ThmDecl { val } => {
                    let cv = val.to_constant_val();
                    process(cv.name(), cv.r#type())
                }
                _ => lit("(kernel) declaration type mismatch"),
            };
            mk_ctx(env, empty_lctx(), opts, msg)
        }
        K::DeclHasMVars { env, name: n, .. } => mk_ctx(
            env,
            empty_lctx(),
            opts,
            m_bang(vec![
                S("(kernel) declaration has metavariables '"),
                M(cname(n)),
                S("'"),
            ]),
        ),
        K::DeclHasFVars { env, name: n, expr } => mk_ctx(
            env,
            empty_lctx(),
            opts,
            m_bang(vec![
                S("(kernel) declaration has free variables '"),
                M(cname(n)),
                S("', expression: "),
                M(indent_expr(expr)),
            ]),
        ),
        K::FunExpected { env, lctx, expr } => mk_ctx(
            env,
            lctx.clone(),
            opts,
            m_bang(vec![S("(kernel) function expected"), M(indent_expr(expr))]),
        ),
        K::TypeExpected { env, lctx, expr } => mk_ctx(
            env,
            lctx.clone(),
            opts,
            m_bang(vec![S("(kernel) type expected"), M(indent_expr(expr))]),
        ),
        K::LetTypeMismatch {
            env, lctx, name: n, ..
        } => mk_ctx(
            env,
            lctx.clone(),
            opts,
            m_bang(vec![
                S("(kernel) let-declaration type mismatch '"),
                M(name(n)),
                S("'"),
            ]),
        ),
        K::ExprTypeMismatch {
            env, lctx, expr, ..
        } => mk_ctx(
            env,
            lctx.clone(),
            opts,
            m_bang(vec![S("(kernel) type mismatch at"), M(indent_expr(expr))]),
        ),
        K::AppTypeMismatch {
            env,
            lctx,
            app: a,
            fun_type,
            arg_type,
        } => mk_ctx(
            env,
            lctx.clone(),
            opts,
            m_bang(vec![
                S("(kernel) application type mismatch"),
                M(indent_expr(a)),
                S("\nargument has type"),
                M(indent_expr(arg_type)),
                S("\nbut function has type"),
                M(indent_expr(fun_type)),
            ]),
        ),
        K::InvalidProj { env, lctx, proj } => mk_ctx(
            env,
            lctx.clone(),
            opts,
            m_bang(vec![S("(kernel) invalid projection"), M(indent_expr(proj))]),
        ),
        K::ThmTypeIsNotProp {
            env,
            name: n,
            r#type,
        } => mk_ctx(
            env,
            empty_lctx(),
            opts,
            m_bang(vec![
                S("(kernel) type of theorem '"),
                M(cname(n)),
                S("' is not a proposition"),
                M(indent_expr(r#type)),
            ]),
        ),
        K::Other { msg } => MessageData::compose(
            string_to_message_data(LString::new("(kernel) ")),
            string_to_message_data(msg.clone()),
        ),
        K::DeterministicTimeout => lit("(kernel) deterministic timeout"),
        K::ExcessiveMemory => lit("(kernel) excessive memory consumption detected"),
        K::DeepRecursion => lit(
            "(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit",
        ),
        K::Interrupted => lit("(kernel) interrupted"),
    }
}

// ----- Lazy message data (`ofLazy`: rendered with the context of a surrounding `withContext`) -----

/// `Dynamic.mk msg` for a `MessageData`: the type name paired with the object.
fn dynamic_of_message(msg: MessageData) -> Obj {
    let tn = lean_calls::lean::message::INST_TYPE_NAME_MESSAGE_DATA.get();
    Prod::<Name, Obj>::new(Name::cast_ref(tn.as_obj()).clone(), msg.into_obj()).into_obj()
}
/// The `BaseIO` closure of an `ofLazy`: `ctx? ↦ Dynamic.mk (render ctx?)`.
fn lazy_pp(render: impl Fn(Option<&PPContext>) -> MessageData + 'static) -> Obj {
    Closure::from_fn(2, move |mut args| {
        let _world = args.pop();
        let ctx_q = args.pop().expect("ofLazy: the context argument");
        let msg = render(LOption::<PPContext>::cast_ref(&ctx_q).get());
        lean_obj::closure::est_out(Ok(dynamic_of_message(msg)))
    })
    .into_obj()
}
/// `fun _ => false`.
fn no_synthetic_sorry() -> Obj {
    Closure::from_fn(1, |_| Obj::boxed(0)).into_obj()
}
fn of_format_with_infos(f: lean_types::lean::util::pp_ext::FormatWithInfos) -> MessageData {
    MessageData::of_format_with_infos(f)
}
/// `MessageData.ofSyntax stx`: the syntax without its leading and trailing whitespace, pretty
/// printed as a term in context.
pub fn of_syntax(stx: lean_types::init::prelude::Syntax) -> MessageData {
    let missing = lean_types::init::prelude::Syntax::missing();
    let stx = lean_calls::init::meta::defs::copy_head_tail_info_from(stx, &missing);
    let pp = lazy_pp(move |ctx| {
        crate::vocab::message::message_of_format(match ctx {
            None => lean_calls::init::data::format::syntax::format_stx(
                stx.clone(),
                LOption::none(),
                false,
            ),
            Some(c) => lean_calls::lean::util::pp_ext::pp_term(
                c.clone(),
                lean_types::init::prelude::TSyntax::from_obj(stx.clone().into_obj()),
            ),
        })
    });
    MessageData::of_lazy(pp, no_synthetic_sorry())
}
/// `MessageData.ofExpr e`.
pub fn of_expr_port(e: Expr) -> MessageData {
    let e1 = e.clone();
    let pp = lazy_pp(move |ctx| match ctx {
        None => crate::vocab::message::message_of_format(Format::text(
            lean_calls::lean::expr::dbg_to_string(&e1),
        )),
        Some(c) => of_format_with_infos(lean_calls::lean::util::pp_ext::pp_expr_with_infos(
            c.clone(),
            e1.clone(),
        )),
    });
    let has_sorry = Closure::from_fn(1, move |mut args| {
        let mctx = args
            .pop()
            .expect("hasSyntheticSorry: the metavariable context");
        let r = lean_calls::lean::metavar_context::instantiate_m_vars_core(
            lean_types::lean::metavar_context::MetavarContext::from_obj(mctx),
            e.clone(),
        );
        Obj::boxed(crate::util::sorry::has_synthetic_sorry(r.fst()) as usize)
    })
    .into_obj();
    MessageData::of_lazy(pp, has_sorry)
}
/// `MessageData.ofLevel l`.
pub fn of_level(l: lean_types::lean::level::Level) -> MessageData {
    let pp = lazy_pp(move |ctx| {
        crate::vocab::message::message_of_format(match ctx {
            None => lean_calls::lean::level::level_format(
                l.clone(),
                true,
                Closure::from_fn(1, |_| Obj::boxed(0)).into_obj(),
            ),
            Some(c) => lean_calls::lean::util::pp_ext::pp_level(c.clone(), l.clone()),
        })
    });
    MessageData::of_lazy(pp, no_synthetic_sorry())
}
/// `MessageData.ofConstName constName fullNames`: hovers and go-to-definition in context.
pub fn of_const_name_port(const_name: Name, full_names: bool) -> MessageData {
    let pp = lazy_pp(move |ctx| match ctx {
        None => crate::vocab::message::message_of_format(name_text(&const_name)),
        Some(c) => {
            let c = if full_names {
                let opts = crate::data::options::set_bool(
                    c.opts().clone(),
                    crate::data::options::name("pp.fullNames"),
                    true,
                );
                PPContext::mk(
                    c.env().clone(),
                    c.mctx().clone(),
                    c.lctx().clone(),
                    opts,
                    c.curr_namespace().clone(),
                    c.open_decls().clone(),
                )
            } else {
                c.clone()
            };
            of_format_with_infos(lean_calls::lean::util::pp_ext::pp_const_name_with_infos(
                c,
                const_name.clone(),
            ))
        }
    });
    MessageData::of_lazy(pp, no_synthetic_sorry())
}
/// `MessageData.lazy f hasSyntheticSorry onMissingContext`.
pub fn message_lazy(f: Obj, has_synthetic_sorry: Obj, on_missing_context: Obj) -> MessageData {
    let pp = Closure::from_fn(2, move |mut args| {
        let world = args.pop().expect("BaseIO: the world");
        let ctx_q = args.pop().expect("ofLazy: the context argument");
        let r = match LOption::<PPContext>::cast_ref(&ctx_q).get() {
            None => Closure::cast_ref(&on_missing_context).apply2(Obj::boxed(0), world),
            Some(c) => Closure::cast_ref(&f).apply2(c.clone().into_obj(), world),
        };
        match decode_est_out(r) {
            Ok(m) => lean_obj::closure::est_out(Ok(dynamic_of_message(MessageData::from_obj(m)))),
            Err(e) => lean_obj::closure::est_out(Err(e)),
        }
    })
    .into_obj();
    MessageData::of_lazy(pp, has_synthetic_sorry)
}

// ----- Messages as strings -----

use lean_types::lean::data::position::{Position, PositionApi};
use lean_types::lean::message::{
    BaseMessage, BaseMessageApi, MessageSeverity, SerialMessage, SerialMessageApi,
};

fn nat_string(n: &Nat) -> String {
    n.to_string()
}
fn name_string(n: &Name) -> String {
    lean_calls::init::data::to_string::name::to_string(n.clone(), true)
        .as_str()
        .to_owned()
}
fn mk_error_string(
    file_name: &str,
    pos: &Position,
    msg: &str,
    end_pos: Option<&Position>,
    kind: Option<&str>,
    name: Option<&Name>,
) -> String {
    let end = match end_pos {
        Some(e) => format!("-{}:{}", nat_string(e.line()), nat_string(e.column())),
        None => String::new(),
    };
    let label = if name.is_some() || kind.is_some() {
        let name = name.map(|n| format!("({})", name_string(n)));
        format!(" {}{}:", kind.unwrap_or(""), name.as_deref().unwrap_or(""))
    } else {
        String::new()
    };
    format!(
        "{file_name}:{}:{}{end}:{label} {msg}",
        nat_string(pos.line()),
        nat_string(pos.column())
    )
}
/// `mkErrorStringWithPos fileName pos msg endPos kind name`.
pub fn mk_error_string_with_pos(
    file_name: LString,
    pos: Position,
    msg: &LString,
    end_pos: LOption<Position>,
    kind: &LOption<LString>,
    name: LOption<Name>,
) -> LString {
    LString::new(&mk_error_string(
        file_name.as_str(),
        &pos,
        msg.as_str(),
        end_pos.get(),
        kind.get().map(|k| k.as_str()),
        name.get(),
    ))
}
/// `SerialMessage.toString msg includeEndPos`: the caption, the position and the severity as a
/// label, ending in a newline.
pub fn serial_message_to_string(msg: SerialMessage, include_end_pos: bool) -> LString {
    let msg = &msg;
    let b = msg.to_base_message();
    let mut s = b.data().as_str().to_owned();
    let end_pos = if include_end_pos {
        b.end_pos().get()
    } else {
        None
    };
    if !b.caption().as_str().is_empty() {
        s = format!("{}:\n{}", b.caption().as_str(), s);
    }
    let err_name = crate::vocab::message::error_name_of_kind_q(msg.kind());
    match b.severity() {
        MessageSeverity::Information => {}
        MessageSeverity::Warning => {
            s = mk_error_string(
                b.file_name().as_str(),
                b.pos(),
                &s,
                end_pos,
                Some("warning"),
                err_name.get(),
            );
        }
        MessageSeverity::Error => {
            s = mk_error_string(
                b.file_name().as_str(),
                b.pos(),
                &s,
                end_pos,
                Some("error"),
                err_name.get(),
            );
        }
    }
    if s.is_empty() || !s.ends_with('\n') {
        s.push('\n');
    }
    LString::new(&s)
}
/// `Message.serialize msg`: the data rendered, the kind kept.
pub fn message_serialize(msg: BaseMessage<MessageData>) -> SerialMessage {
    let kind = crate::vocab::message::kind(msg.data());
    let data = message_to_string(msg.data().clone());
    SerialMessage::mk(
        BaseMessage::mk(
            msg.file_name().clone(),
            msg.pos().clone(),
            msg.end_pos().clone(),
            msg.keep_full_range(),
            msg.severity(),
            msg.is_silent(),
            msg.caption().clone(),
            data,
        ),
        kind,
    )
}
/// `Message.toString msg includeEndPos`.
pub fn message_to_string_full(msg: BaseMessage<MessageData>, include_end_pos: bool) -> LString {
    serial_message_to_string(message_serialize(msg), include_end_pos)
}
/// `stringToMessageData str`: the lines joined by `Format.line`.
pub fn string_to_message_data_port(s: LString) -> MessageData {
    let lines: lean_types::List<MessageData> = lean_types::List::from_vec(
        s.as_str()
            .split('\n')
            .map(|l| crate::vocab::message::message_of_format(text(l)))
            .collect(),
    );
    crate::vocab::message::message_join_sep(
        lines,
        crate::vocab::message::message_of_format(Format::line()),
    )
}
/// `indentExpr e`.
pub fn indent_expr_port(e: Expr) -> MessageData {
    indent_expr(&e)
}
/// `aquote msg`: `「msg」`.
pub fn aquote(msg: MessageData) -> MessageData {
    MessageData::compose(MessageData::compose(lit("「"), msg), lit("」"))
}
/// `toMessageList msgs`: indented, separated by blank lines.
pub fn to_message_list(msgs: lean_obj::LArray<MessageData>) -> MessageData {
    let joined = crate::vocab::message::message_join_sep(
        lean_types::List::from_vec(msgs.iter().cloned().collect()),
        string_to_message_data(LString::new("\n\n")),
    );
    let line = crate::vocab::message::message_of_format(Format::line());
    MessageData::nest(Nat::small(2), MessageData::compose(line, joined))
}
/// `Kernel.Exception.mkCtx env lctx opts msg`.
pub fn kernel_exception_mk_ctx(
    env: KernelEnvironment,
    lctx: LocalContext,
    opts: Options,
    msg: MessageData,
) -> MessageData {
    mk_ctx(&env, lctx, &opts, msg)
}
