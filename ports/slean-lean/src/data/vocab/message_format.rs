//! Lean/Message.lean: rendering (`MessageData.formatAux`, `format`, `toString`, `mkPPContext`) and
//! the kernel's error messages (`Kernel.Exception.toMessageData`).

use lean_obj::closure::Closure;
use lean_obj::{Int, LString, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::data::format::basic::{FlattenBehavior, Format};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::data::options::Options;
use lean_types::lean::data::pp_context::{PPContext, PPContextApi};
use lean_types::lean::environment::KernelEnvironment;
use lean_types::lean::expr::Expr;
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::message::{MessageData, MessageDataContext, MessageDataView, NamingContext};
use lean_types::prelude::*;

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
pub(crate) fn name_text(n: &Name) -> Format {
    Format::text(
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true),
    )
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
#[lean_obj::lean_export("Lean.MessageData.mkPPContext", boxed)]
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
    let tn = crate::lean_globals::lean::message::INST_TYPE_NAME_MESSAGE_DATA.get();
    (p.fst() == Name::cast_ref(tn.as_obj())).then(|| MessageData::from_obj(p.snd().clone()))
}

/// `formatAux nCtx ctx? msg`.
fn format_aux_u(
    n_ctx: &NamingContext,
    ctx: Option<&MessageDataContext>,
    msg: &MessageData,
) -> Format {
    match msg.view() {
        MessageDataView::OfFormatWithInfos { a0 } => {
            use lean_types::lean::util::pp_ext::FormatWithInfosApi;
            a0.fmt_().clone()
        }
        MessageDataView::OfGoal { a0 } => match ctx {
            None => crate::env::pp_ext::format_raw_goal(a0.clone()),
            Some(c) => crate::env::pp_ext::pp_goal(mk_pp_context(n_ctx, c), a0.clone()),
        },
        MessageDataView::OfWidget { a1, .. } => format_aux_u(n_ctx, ctx, a1),
        MessageDataView::WithContext { a0, a1 } => format_aux_u(n_ctx, Some(a0), a1),
        MessageDataView::WithNamingContext { a0, a1 } => format_aux_u(a0, ctx, a1),
        MessageDataView::Tagged { a1, .. } | MessageDataView::OfOriginatingSyntax { a1, .. } => {
            format_aux_u(n_ctx, ctx, a1)
        }
        MessageDataView::Nest { a0, a1 } => {
            let n = Int::of_nat(a0);
            Format::nest(n, format_aux_u(n_ctx, ctx, a1))
        }
        MessageDataView::Compose { a0, a1 } => {
            let a = format_aux_u(n_ctx, ctx, a0);
            let b = format_aux_u(n_ctx, ctx, a1);
            app(a, b)
        }
        MessageDataView::Group { a0 } => {
            Format::group(format_aux_u(n_ctx, ctx, a0), FlattenBehavior::AllOrNone)
        }
        MessageDataView::Trace {
            data,
            msg: header,
            children,
        } => {
            let child_fmts: Vec<Format> = children
                .iter()
                .map(|c| format_aux_u(n_ctx, ctx, c))
                .collect();
            if matches!(data.cls().view(), NameView::Anonymous) {
                // Top-level traces collected by `addTraceAsMessages`: not indented.
                return join_sep(child_fmts, &text("\n"));
            }
            let mut m = app(app(text("["), name_text(data.cls())), text("]"));
            if data.start_time() != 0.0 {
                let d = float_text(data.stop_time() - data.start_time());
                m = app(app(app(m, text(" [")), text(&d)), text("]"));
            }
            let header_fmt = format_aux_u(n_ctx, ctx, header);
            let header_fmt = match data.result_q().get() {
                Some(r) => {
                    let e = crate::data::vocab::message::trace_result_to_emoji(
                        lean_types::lean::message::TraceResult::from_repr(r.get() as u8),
                    );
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
            // `BaseIO` returns its value directly (no `EST.Out`: it cannot fail).
            let dyn_ = Closure::cast_ref(f).apply2(arg, Obj::boxed(0));
            match dynamic_message(&dyn_) {
                Some(m) => format_aux_u(n_ctx, ctx, &m),
                // The source's `panic!` (Lean/Message.lean:409) at `BaseIO Format`, whose
                // `default` (`instInhabitedOfMonad`) runs to `Format.nil`.
                None => crate::data::panic::panic_with_pos(
                    Format::nil(),
                    "Lean.Message",
                    "Lean.MessageData.formatAux",
                    409,
                    8,
                    &format!(
                        "MessageData.ofLazy: expected MessageData in Dynamic, got {}",
                        Prod::<Name, Obj>::cast_ref(&dyn_).fst()
                    ),
                ),
            }
        }
        MessageDataView::_Phantom(never, _) => match never {},
    }
}
/// `MessageData.formatAux nCtx ctx? msg`.
#[lean_obj::lean_export("Lean.MessageData.formatAux", world, boxed)]
pub fn format_aux(
    n_ctx: NamingContext,
    ctx: LOption<MessageDataContext>,
    msg: MessageData,
) -> Format {
    format_aux_u(&n_ctx, ctx.get(), &msg)
}
fn empty_naming_context() -> NamingContext {
    NamingContext::mk(Name::anonymous(), lean_types::List::nil())
}
/// `MessageData.format msg ctx?`: from the empty naming context.
#[lean_obj::lean_export("Lean.MessageData.format", world, boxed)]
pub fn message_format(msg: MessageData, ctx: LOption<MessageDataContext>) -> Format {
    format_aux(empty_naming_context(), ctx, msg)
}
/// `MessageData.toString msg`: the format at the default width.
#[lean_obj::lean_export("Lean.MessageData.toString", world, boxed)]
pub fn message_to_string(msg: MessageData) -> LString {
    let f = message_format(msg, LOption::none());
    slean_init::core_data::init::data::format::basic::pretty(
        f,
        &Nat::small(120),
        Nat::small(0),
        Nat::small(0),
    )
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
        Piece::S(s) => {
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
        }
        Piece::M(m) => m,
    });
    let first = it.next().expect("m! with a piece");
    it.fold(first, MessageData::compose)
}
fn lit(s: &str) -> MessageData {
    crate::data::vocab::message::of_format(text(s))
}
/// `indentExpr e`.
#[lean_obj::lean_export("Lean.indentExpr", lends = [0])]
pub fn indent_expr(e: &Expr) -> MessageData {
    let line = crate::data::vocab::message::of_format(Format::line());
    MessageData::nest(
        Nat::small(2),
        MessageData::compose(
            line,
            crate::data::vocab::message_format::of_expr_port(e.clone()),
        ),
    )
}
/// `Kernel.Exception.mkCtx env lctx opts msg`.
#[lean_obj::lean_export("_private.Lean.Message.0.Lean.Kernel.Exception.mkCtx", lends = [0, 2])]
pub fn mk_ctx(
    env: &KernelEnvironment,
    lctx: LocalContext,
    opts: &Options,
    msg: MessageData,
) -> MessageData {
    let env = crate::env::environment::of_kernel_env(env.clone());
    let mctx = crate::lean_globals::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
        .get()
        .default()
        .clone();
    MessageData::with_context(MessageDataContext::mk(env, mctx, lctx, opts.clone()), msg)
}
fn empty_lctx() -> LocalContext {
    crate::data::vocab::local_context::mk_empty(Obj::boxed(0))
}
/// `process` in `Kernel.Exception.toMessageData`'s `declTypeMismatch`, which Lean's compiler makes a function of its own.
#[lean_obj::lean_export("Lean.Kernel.Exception.toMessageData._lam_0")]
pub fn decl_type_mismatch(given_type: Expr, n: Name, expected: Expr) -> MessageData {
    use Piece::{M, S};
    m_bang(vec![
        S("(kernel) declaration type mismatch, '"),
        M(crate::data::vocab::message::message_of_name(n)),
        S("' has type"),
        M(indent_expr(&given_type)),
        S("\nbut it is expected to have type"),
        M(indent_expr(&expected)),
    ])
}
/// The words of the kernel's exception `e`.
pub fn kernel_words(e: &lean_types::lean::environment::Exception) -> String {
    let opts = crate::data::data::options::empty();
    let e = kernel_exception_to_message_data(e.clone(), opts);
    message_to_string(e).as_str().to_owned()
}
/// [`kernel_words`] as a part of another sentence: without the `(kernel) ` before them.
pub fn kernel_says(e: &lean_types::lean::environment::Exception) -> String {
    let said = kernel_words(e);
    said.strip_prefix("(kernel) ").unwrap_or(&said).to_owned()
}
/// `Kernel.Exception.toMessageData e opts`.
#[lean_obj::lean_export("Lean.Kernel.Exception.toMessageData")]
pub fn kernel_exception_to_message_data(
    e: lean_types::lean::environment::Exception,
    opts: Options,
) -> MessageData {
    let (e, opts) = (&e, &opts);
    use Piece::{M, S};
    use lean_types::lean::declaration::{ConstantValApi, DeclarationView};
    use lean_types::lean::environment::ExceptionView as K;
    let name = |n: &Name| crate::data::vocab::message::message_of_name(n.clone());
    let cname = |n: &Name| crate::data::vocab::message_format::of_const_name_port(n.clone(), true);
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
            let of = |cv: &lean_types::lean::declaration::ConstantVal| {
                let (n, expected) = (cv.name().clone(), cv.r#type().clone());
                decl_type_mismatch(given_type.clone(), n, expected)
            };
            let msg = match decl.view() {
                DeclarationView::DefnDecl { val } => of(val.to_constant_val()),
                DeclarationView::ThmDecl { val } => of(val.to_constant_val()),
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
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "(kernel) ",
            )),
            crate::data::vocab::message_format::string_to_message_data_port(msg.clone()),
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

/// The `TypeName MessageData` instance's name, the `Dynamic` tag of a lazy message's rendering.
fn type_name() -> Obj {
    let tn = crate::lean_globals::lean::message::INST_TYPE_NAME_MESSAGE_DATA.get();
    Name::cast_ref(tn.as_obj()).clone().into_obj()
}
/// `Dynamic.mk msg` for a `MessageData`: the type name paired with the object.
fn dynamic_of(tn: Obj, msg: MessageData) -> Obj {
    Prod::<Name, Obj>::new(Name::from_obj(tn), msg.into_obj()).into_obj()
}

// A lazy message's closures are those of the compiled code's lambdas (exported from here), over
// the message's arguments: a message crosses threads (snapshot reports), and only a Lean closure's
// captures are visible to `lean_mark_mt`.
lean_obj::import! {
    /// `ofSyntax`'s `fun _ => false`, shared by the messages without synthetic sorries.
    pap fn no_sorry_lam_pap() -> Closure = "l_Lean_MessageData_ofSyntax___lam__0___boxed" / 1;
    /// `ofSyntax`'s rendering, over the type name and the syntax.
    pap fn syntax_lam_1_pap(tn: Obj, stx: Obj) -> Closure = "l_Lean_MessageData_ofSyntax___lam__1___boxed" / 4;
    /// `ofExpr`'s `hasSyntheticSorry`, over the expression.
    pap fn expr_lam_0_pap(e: Obj) -> Closure = "l_Lean_MessageData_ofExpr___lam__0___boxed" / 2;
    /// `ofExpr`'s rendering, over the type name and the expression.
    pap fn expr_lam_1_pap(tn: Obj, e: Obj) -> Closure = "l_Lean_MessageData_ofExpr___lam__1___boxed" / 4;
    /// `ofLevel`'s `fun _ => none` (the level formatter's metavariable names).
    pap fn level_lam_0_pap() -> Closure = "l_Lean_MessageData_ofLevel___lam__0___boxed" / 1;
    /// `ofLevel`'s rendering, over the type name, the level and the names.
    pap fn level_lam_2_pap(tn: Obj, l: Obj, names: Obj) -> Closure = "l_Lean_MessageData_ofLevel___lam__2___boxed" / 5;
    /// `ofConstName`'s rendering, over the type name, the name and `fullNames`.
    pap fn const_lam_1_pap(tn: Obj, c: Obj, full_names: Obj) -> Closure = "l_Lean_MessageData_ofConstName___lam__1___boxed" / 5;
    /// `lazy`'s rendering, over the type name, `onMissingContext` and `f`.
    pap fn lazy_lam_0_pap(tn: Obj, on_missing: Obj, f: Obj) -> Closure = "l_Lean_MessageData_lazy___lam__0___boxed" / 5;
}

/// `fun _ => false` (`ofSyntax._closed_0`).
static NO_SORRY: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| no_sorry_lam_pap().into_obj());
/// `fun _ => none` (`ofLevel._closed_0`).
static LEVEL_NAMES: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| level_lam_0_pap().into_obj());

fn of_format_with_infos(f: lean_types::lean::util::pp_ext::FormatWithInfos) -> MessageData {
    MessageData::of_format_with_infos(f)
}
/// `{ fmt := .text s, infos := ∅ }`.
fn text_with_no_infos(s: LString) -> MessageData {
    use lean_types::lean::util::pp_ext::{FormatWithInfos, FormatWithInfosApi};
    of_format_with_infos(FormatWithInfos::mk(
        Format::text(s),
        lean_types::lean_std::data::tree_map::basic::TreeMap::from_obj(
            slean_rt::containers::tree_map::raw::empty(),
        ),
    ))
}

/// `MessageData.ofSyntax stx`: the syntax without its leading and trailing whitespace, pretty
/// printed as a term in context.
#[lean_obj::lean_export("Lean.MessageData.ofSyntax")]
pub fn of_syntax(stx: lean_types::init::prelude::Syntax) -> MessageData {
    let missing = lean_types::init::prelude::Syntax::missing();
    let stx =
        slean_init::core_data::init::meta::defs::syntax_copy_head_tail_info_from(stx, &missing);
    MessageData::of_lazy(
        syntax_lam_1_pap(type_name(), stx.into_obj()).into_obj(),
        NO_SORRY.get().clone(),
    )
}
/// `MessageData.ofExpr e`.
#[lean_obj::lean_export("Lean.MessageData.ofExpr")]
pub fn of_expr_port(e: Expr) -> MessageData {
    let has_sorry = expr_lam_0_pap(e.clone().into_obj());
    MessageData::of_lazy(
        expr_lam_1_pap(type_name(), e.into_obj()).into_obj(),
        has_sorry.into_obj(),
    )
}
/// `MessageData.ofLevel l`.
#[lean_obj::lean_export("Lean.MessageData.ofLevel")]
pub fn of_level(l: lean_types::lean::level::Level) -> MessageData {
    MessageData::of_lazy(
        level_lam_2_pap(type_name(), l.into_obj(), LEVEL_NAMES.get().clone()).into_obj(),
        NO_SORRY.get().clone(),
    )
}
/// `MessageData.ofConstName constName fullNames`: hovers and go-to-definition in context.
#[lean_obj::lean_export("Lean.MessageData.ofConstName", boxed)]
pub fn of_const_name_port(const_name: Name, full_names: bool) -> MessageData {
    MessageData::of_lazy(
        const_lam_1_pap(
            type_name(),
            const_name.into_obj(),
            Obj::boxed(full_names as usize),
        )
        .into_obj(),
        NO_SORRY.get().clone(),
    )
}
/// `MessageData.lazy f hasSyntheticSorry onMissingContext`.
#[lean_obj::lean_export("Lean.MessageData.lazy")]
pub fn message_lazy(f: Obj, has_synthetic_sorry: Obj, on_missing_context: Obj) -> MessageData {
    MessageData::of_lazy(
        lazy_lam_0_pap(type_name(), on_missing_context, f).into_obj(),
        has_synthetic_sorry,
    )
}

/// The exported lambdas of the lazy messages (their `BaseIO` results returned directly).
pub mod lazy_lambdas {
    use super::*;

    /// `ofSyntax._lam_0`: `fun _ => false`.
    #[lean_obj::lean_export("Lean.MessageData.ofSyntax._lam_0", boxed)]
    pub fn no_sorry_lam(_mctx: &Obj) -> u8 {
        0
    }

    /// `ofSyntax._lam_1`: the syntax formatted, or pretty printed as a term in context.
    #[lean_obj::lean_export("Lean.MessageData.ofSyntax._lam_1", world, boxed)]
    pub fn syntax_lam_1(tn: Obj, stx: Obj, ctx_q: Obj) -> Obj {
        let stx = lean_types::init::prelude::Syntax::from_obj(stx);
        let fmt = match LOption::<PPContext>::cast_ref(&ctx_q).get() {
            None => slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                stx,
                LOption::none(),
                false,
            ),
            Some(c) => crate::env::pp_ext::pp_term(
                c.clone(),
                lean_types::init::prelude::TSyntax::from_obj(stx.into_obj()),
            ),
        };
        dynamic_of(tn, crate::data::vocab::message::of_format(fmt))
    }

    /// `ofExpr._lam_1`: the expression's debug string, or pretty printed with infos in context.
    #[lean_obj::lean_export("Lean.MessageData.ofExpr._lam_1", world, boxed)]
    pub fn expr_lam_1(tn: Obj, e: Obj, ctx_q: Obj) -> Obj {
        let e = Expr::from_obj(e);
        let msg = match LOption::<PPContext>::cast_ref(&ctx_q).get() {
            None => text_with_no_infos(slean_leanobj::print::dbg_to_string(&e)),
            Some(c) => of_format_with_infos(crate::env::pp_ext::pp_expr_with_infos(c.clone(), e)),
        };
        dynamic_of(tn, msg)
    }

    /// `ofLevel._lam_0`: `fun _ => none`.
    #[lean_obj::lean_export("Lean.MessageData.ofLevel._lam_0", boxed)]
    pub fn level_lam_0(_m: &Obj) -> Obj {
        LOption::<Obj>::none().into_obj()
    }

    /// `ofLevel._lam_2`: the level formatted, or pretty printed in context.
    #[lean_obj::lean_export("Lean.MessageData.ofLevel._lam_2", world, boxed)]
    pub fn level_lam_2(tn: Obj, l: Obj, names: Obj, ctx_q: Obj) -> Obj {
        let l = lean_types::lean::level::Level::from_obj(l);
        let fmt = match LOption::<PPContext>::cast_ref(&ctx_q).get() {
            None => crate::data::vocab::level_pp::format_entries::level_format(l, true, names),
            Some(c) => crate::env::pp_ext::pp_level(c.clone(), l),
        };
        dynamic_of(tn, crate::data::vocab::message::of_format(fmt))
    }

    /// `ofConstName._lam_1`: the name, or pretty printed with infos in context (with
    /// `pp.fullNames` when `fullNames`).
    #[lean_obj::lean_export("Lean.MessageData.ofConstName._lam_1", world, boxed)]
    pub fn const_lam_1(tn: Obj, c: Obj, full_names: u8, ctx_q: Obj) -> Obj {
        let const_name = Name::from_obj(c);
        let msg = match LOption::<PPContext>::cast_ref(&ctx_q).get() {
            None => text_with_no_infos(
                slean_init::core_data::init::data::to_string::name::name_to_string(
                    const_name, true,
                ),
            ),
            Some(ctx) => {
                let ctx = if full_names != 0 {
                    let opts = crate::data::data::options::set_bool(
                        ctx.opts().clone(),
                        PP_FULL_NAMES.get().clone(),
                        true,
                    );
                    PPContext::mk(
                        ctx.env().clone(),
                        ctx.mctx().clone(),
                        ctx.lctx().clone(),
                        opts,
                        ctx.curr_namespace().clone(),
                        ctx.open_decls().clone(),
                    )
                } else {
                    ctx.clone()
                };
                of_format_with_infos(crate::env::pp_ext::pp_const_name_with_infos(
                    ctx, const_name,
                ))
            }
        };
        dynamic_of(tn, msg)
    }

    /// `lazy._lam_0`: `onMissingContext ()` without a context, else `f ctx`.
    #[lean_obj::lean_export("Lean.MessageData.lazy._lam_0", world, boxed)]
    pub fn lazy_lam_0(tn: Obj, on_missing: Obj, f: Obj, ctx_q: Obj) -> Obj {
        let r = match LOption::<PPContext>::cast_ref(&ctx_q).get() {
            None => Closure::from_obj(on_missing).into_apply2(Obj::boxed(0), Obj::boxed(0)),
            Some(c) => Closure::from_obj(f).into_apply2(c.clone().into_obj(), Obj::boxed(0)),
        };
        dynamic_of(tn, MessageData::from_obj(r))
    }
}

// ----- Messages as strings -----

use lean_types::lean::data::position::Position;
use lean_types::lean::message::{BaseMessage, MessageSeverity, SerialMessage, SerialMessageApi};

fn nat_string(n: &Nat) -> String {
    n.to_string()
}
/// (By bytes, as each of the strings may be no text: spec 010 FR84.)
fn mk_error_string(
    file_name: &LString,
    pos: &Position,
    msg: &[u8],
    end_pos: Option<&Position>,
    kind: Option<&[u8]>,
    name: Option<&Name>,
) -> Vec<u8> {
    let end = match end_pos {
        Some(e) => format!("-{}:{}", nat_string(e.line()), nat_string(e.column())),
        None => String::new(),
    };
    let at = format!(
        ":{}:{}{end}:",
        nat_string(pos.line()),
        nat_string(pos.column())
    );
    let mut said = [file_name.as_bytes(), at.as_bytes()].concat();
    if name.is_some() || kind.is_some() {
        let name = name.map(|n| format!("({})", n));
        said.push(b' ');
        said.extend(kind.unwrap_or(b""));
        said.extend(name.as_deref().unwrap_or("").as_bytes());
        said.push(b':');
    }
    said.push(b' ');
    said.extend(msg);
    said
}
/// `mkErrorStringWithPos fileName pos msg endPos kind name`.
#[lean_obj::lean_export("Lean.mkErrorStringWithPos", boxed)]
pub fn mk_error_string_with_pos(
    file_name: LString,
    pos: Position,
    msg: &LString,
    end_pos: LOption<Position>,
    kind: &LOption<LString>,
    name: LOption<Name>,
) -> LString {
    LString::from_bytes(&mk_error_string(
        &file_name,
        &pos,
        msg.as_bytes(),
        end_pos.get(),
        kind.get().map(|k| k.as_bytes()),
        name.get(),
    ))
}
/// `SerialMessage.toString msg includeEndPos`: the caption, the position and the severity as a
/// label, ending in a newline.
#[lean_obj::lean_export("Lean.SerialMessage.toString", reads = line, boxed)]
pub fn serial_message_to_string(msg: SerialMessage, include_end_pos: bool) -> LString {
    let msg = &msg;
    let b = msg.to_base_message();
    let mut s = b.data().as_bytes().to_vec();
    let end_pos = if include_end_pos {
        b.end_pos().get()
    } else {
        None
    };
    if !b.caption().as_bytes().is_empty() {
        s = [b.caption().as_bytes(), b":\n", &s].concat();
    }
    let err_name = crate::data::vocab::message::error_name_of_kind_q(msg.kind());
    match b.severity() {
        MessageSeverity::Information => {}
        MessageSeverity::Warning => {
            s = mk_error_string(
                b.file_name(),
                b.pos(),
                &s,
                end_pos,
                Some(b"warning"),
                err_name.get(),
            );
        }
        MessageSeverity::Error => {
            s = mk_error_string(
                b.file_name(),
                b.pos(),
                &s,
                end_pos,
                Some(b"error"),
                err_name.get(),
            );
        }
    }
    // (`String.back`, by where the last character begins)
    let s = LString::from_bytes(&s);
    let last = slean_rt::string::utf8_prev(&s, &Nat::small(s.as_bytes().len()));
    match slean_rt::string::utf8_get(&s, &last) == u32::from('\n') {
        true => s,
        false => s.push('\n'),
    }
}
/// `Message.serialize msg`: the data rendered, the kind kept.
#[lean_obj::lean_export("Lean.Message.serialize", world, boxed)]
pub fn message_serialize(msg: BaseMessage<MessageData>) -> SerialMessage {
    let kind = crate::data::vocab::message::kind(msg.data());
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
#[lean_obj::lean_export("Lean.Message.toString", reads = line, world, boxed)]
pub fn message_to_string_full(msg: BaseMessage<MessageData>, include_end_pos: bool) -> LString {
    serial_message_to_string(message_serialize(msg), include_end_pos)
}
/// `stringToMessageData str`: the lines joined by `Format.line`.
#[lean_obj::lean_export("Lean.stringToMessageData")]
pub fn string_to_message_data_port(s: LString) -> MessageData {
    let line = |s: LString| crate::data::vocab::message::of_format(Format::text(s));
    let mut lines = Vec::new();
    if s.is_text() {
        lines.extend(s.as_str().split('\n').map(|l| line(LString::new(l))));
    } else {
        // spec 010 FR84: each line's own bytes, as `String.extract` of this version cuts them
        let part = |from: usize, to: usize| {
            slean_rt::string::utf8_extract(&s, &Nat::small(from), &Nat::small(to))
        };
        let mut begins = 0;
        for (at, _) in slean_rt::string::characters(&s).filter(|x| x.1 == '\n') {
            lines.push(line(part(begins, at)));
            begins = at + 1;
        }
        lines.push(line(part(begins, s.as_bytes().len())));
    }
    let lines: lean_types::List<MessageData> = lean_types::List::from_vec(lines);
    crate::data::vocab::message::message_join_sep(
        lines,
        crate::data::vocab::message::of_format(Format::line()),
    )
}
/// `aquote msg`: `「msg」`.
#[lean_obj::lean_export("Lean.aquote")]
pub fn aquote(msg: MessageData) -> MessageData {
    MessageData::compose(MessageData::compose(lit("「"), msg), lit("」"))
}
/// `toMessageList msgs`: indented, separated by blank lines.
#[lean_obj::lean_export("Lean.toMessageList")]
pub fn to_message_list(msgs: lean_obj::LArray<MessageData>) -> MessageData {
    let joined = crate::data::vocab::message::message_join_sep(
        lean_types::List::from_vec(msgs.iter().cloned().collect()),
        crate::data::vocab::message_format::string_to_message_data_port(LString::new("\n\n")),
    );
    let line = crate::data::vocab::message::of_format(Format::line());
    MessageData::nest(Nat::small(2), MessageData::compose(line, joined))
}

/// `pp.fullNames`, built once.
static PP_FULL_NAMES: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| lean_name!("pp.fullNames"));

/// `MessageData.formatExpensively ctx msg` (private, Lean/Message.lean): the message formatted
/// under the context's naming context and message context, at the default width.
#[lean_obj::lean_export(
    "_private.Lean.Message.0.Lean.MessageData.formatExpensively",
    world,
    boxed
)]
pub fn format_expensively(ctx: &PPContext, msg: MessageData) -> LString {
    use lean_types::lean::message::{MessageDataApi, MessageDataContextApi, NamingContextApi};
    let n_ctx = NamingContext::mk(ctx.curr_namespace().clone(), ctx.open_decls().clone());
    let msg = MessageData::with_naming_context(n_ctx, msg);
    let m_ctx = MessageDataContext::mk(
        ctx.env().clone(),
        ctx.mctx().clone(),
        ctx.lctx().clone(),
        ctx.opts().clone(),
    );
    let f = message_format(msg, LOption::some(m_ctx));
    slean_init::core_data::init::data::format::basic::pretty(
        f,
        &Nat::small(120),
        Nat::small(0),
        Nat::small(0),
    )
}
