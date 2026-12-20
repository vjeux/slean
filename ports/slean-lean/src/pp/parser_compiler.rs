//! Port of Lean v4.37.0's `src/Lean/ParserCompiler.lean` (Copyright Sebastian Ullrich, Apache 2.0)
//! on lean-obj's safe API: compiling parser declarations into other programs (formatters and
//! parenthesizers): `replaceParserTy`, `parserNodeKind?`, `compileParserExpr` and
//! `compileEmbeddedParsers`. `registerParserCompiler` (unsafe: it evaluates constants) and the
//! combinator attribute (`Lean.ParserCompiler.Attribute`) stay compiled.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, Syntax};
use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::parser_compiler::{Context as PCtx, ContextApi as _};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `SimplePersistentEnvExtension.getState` (its type arguments erased).
    fn simple_get_state(inst: Obj, ext: &Obj, env: lean_types::lean::environment::LeanEnvironment, async_mode: &Obj, async_decl: Obj) -> Obj =
        "l_Lean_SimplePersistentEnvExtension_getState___redArg";
    /// `attr.setDeclFor env parserDecl decl`.
    fn set_decl_for(attr: Obj, env: lean_types::lean::environment::LeanEnvironment, parser_decl: Name, decl: Name) -> lean_types::lean::environment::LeanEnvironment =
        "l_Lean_ParserCompiler_CombinatorAttribute_setDeclFor";
}

fn is_marked_meta(env: lean_types::lean::environment::LeanEnvironment, n: Name) -> bool {
    crate::compiler_ir::compiler::meta_attr::is_marked_meta(env, n)
}

type Ctx = PCtx<Obj>;

fn env_of(m: &MetaM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    use lean_types::lean::core_m::StateApi as _;
    m.inner().with_state(|s| s.env().clone())
}

/// `ctx.tyName`: the value type of the category attribute.
fn ty_name(ctx: &Ctx) -> Name {
    use lean_types::lean::keyed_decls_attribute::{DefApi as _, KeyedDeclsAttributeApi as _};
    ctx.category_attr().defn().value_type_name().clone()
}

fn mk_const(n: Name) -> Expr {
    Expr::r#const(n, lean_types::List::nil())
}

fn app_fn_args(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut f = e.clone();
    loop {
        let next = match f.view() {
            ExprView::App { r#fn, arg } => {
                args.push(arg.clone());
                r#fn.clone()
            }
            _ => break,
        };
        f = next;
    }
    args.reverse();
    (f, args)
}

fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `e.getArg! i` (the default expression, after Lean's panic, when out of range).
fn get_arg_bang(e: &Expr, i: usize) -> Expr {
    let (_, args) = app_fn_args(e);
    match args.get(i) {
        Some(a) => a.clone(),
        None => crate::data::vocab::expr_odb::more_entries::get_arg_bang(
            e,
            &Nat::small(i),
            &Nat::small(args.len()),
        ),
    }
}

/// `replaceParserTy ctx e`: every `Parser` (an `optParam` around it dropped) replaced by
/// `ctx.tyName`.
pub fn replace_parser_ty(ctx: &Ctx, e: &Expr) -> Expr {
    let ty = mk_const(ty_name(ctx));
    let parser = name(&["Lean", "Parser", "Parser"]);
    let caps = vec![ty.into_obj(), parser.into_obj()];
    let f = lean_obj::closure::Closure::from_fn_with(caps, 1, |c, args: Vec<Obj>| {
        let (ty, parser) = (Expr::cast_ref(&c[0]), Name::cast_ref(&c[1]));
        let e = Expr::from_obj(args[0].clone());
        let e = if crate::data::vocab::expr2::is_opt_param(&e) {
            match e.view() {
                ExprView::App { r#fn, .. } => match r#fn.view() {
                    ExprView::App { arg, .. } => arg.clone(),
                    _ => e.clone(),
                },
                _ => e.clone(),
            }
        } else {
            e
        };
        if is_const_of(&e, parser) {
            lean_types::Option::some(ty.clone()).into_obj()
        } else {
            lean_types::Option::<Expr>::none().into_obj()
        }
    });
    crate::data::util::replace_expr::expr_replace(&f.into_obj(), e)
}

/// `lambdaLetTelescope (preserveNondepLet := false) e k`.
fn lambda_let_telescope<T>(
    m: &mut MetaM<'_>,
    e: Expr,
    k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> R<T>,
) -> R<T> {
    crate::meta::imports::lambda_telescope_imp(m, e, true, true, false, false, None, false, k)
}

/// `parserNodeKind? e`: the kind of the root node a parser expression produces.
pub fn parser_node_kind_q(m: &mut MetaM<'_>, e: Expr) -> R<Option<Name>> {
    let e = crate::meta::whnf::exports::whnf_core(m, e)?;
    if matches!(e.view(), ExprView::Lam { .. } | ExprView::LetE { .. }) {
        return lambda_let_telescope(m, e, |m, _, b| parser_node_kind_q(m, b));
    }
    let app_of = |n: &[&str], arity: usize| {
        crate::data::vocab::expr::is_app_of_arity(&e, &name(n), Nat::small(arity))
    };
    if app_of(&["Lean", "Parser", "leadingNode"], 3)
        || app_of(&["Lean", "Parser", "trailingNode"], 4)
        || app_of(&["Lean", "Parser", "node"], 2)
    {
        // `reduceEval? (e.getArg! 0)`
        let a = get_arg_bang(&e, 0);
        return lean_obj::except::try_catch(
            m,
            |m| reduce_eval_name(m, a).map(Some),
            |_, _| Ok(None),
        );
    }
    if app_of(&["Lean", "Parser", "withAntiquot"], 2) {
        return parser_node_kind_q(m, get_arg_bang(&e, 1));
    }
    let (f, _) = app_fn_args(&e);
    let fty = m.infer_type(f)?;
    let parser = name(&["Lean", "Parser", "Parser"]);
    m.forall_telescope(fty, false, |m, params, _| {
        let mut idxs = Vec::new();
        for (i, p) in params.iter().enumerate() {
            use crate::meta::basic::LocalDeclExt as _;
            let decl = m.get_fvar_local_decl(p)?;
            if is_const_of(decl.type_(), &parser) {
                idxs.push(i);
            }
        }
        if idxs.len() == 1 {
            parser_node_kind_q(m, get_arg_bang(&e, idxs[0]))
        } else {
            Ok(None)
        }
    })
}

fn msg_text(s: &str) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn msg_cat(
    parts: Vec<lean_types::lean::message::MessageData>,
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| msg_text(""));
    it.fold(first, MessageData::compose)
}

/// `compileParserExpr ctx builtin force e`: an expression of type `Parser` translated into one of
/// type `ctx.tyName`, tagging the intermediary constants with `ctx.combinatorAttr` (refusing
/// imported constants unless `force`).
pub fn compile_parser_expr(
    m: &mut MetaM<'_>,
    ctx: &Ctx,
    builtin: bool,
    force: bool,
    e: Expr,
) -> R<Expr> {
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, DefinitionSafety,
        DefinitionVal, DefinitionValApi as _, ReducibilityHints, ReducibilityHintsApi as _,
    };
    let e = crate::meta::whnf::exports::whnf_core(m, e)?;
    match e.view() {
        ExprView::Lam { .. } | ExprView::LetE { .. } => {
            // `mapLambdaLetTelescope (preserveNondepLet := false) e fun _ b => compileParserExpr b`
            return lambda_let_telescope(m, e, |m, xs, b| {
                let b = compile_parser_expr(m, ctx, builtin, force, b)?;
                crate::meta::imports::mk_lambda_fvars(
                    m,
                    &LArray::from_vec(xs.to_vec()),
                    b,
                    false,
                    true,
                    false,
                    false,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )
            });
        }
        ExprView::Fvar { .. } => return Ok(e),
        _ => {}
    }
    let (f, args) = app_fn_args(&e);
    let ExprView::Const { decl_name: c, .. } = f.view() else {
        let msg = msg_cat(vec![
            msg_text("call of unknown parser at `"),
            crate::data::vocab::message_format::of_expr_port(e.clone()),
            msg_text("`"),
        ]);
        return throw_error(m, msg).map(Expr::from_obj);
    };
    let c = c.clone();
    let ty_n = ty_name(ctx);
    // `mkCall p`: `p` applied to (a prefix of) `e`'s arguments, compiled where `p` expects the type
    let mk_call = |m: &mut MetaM<'_>, p: Name| -> R<Expr> {
        let ty = m.infer_type(mk_const(p.clone()))?;
        m.forall_telescope(ty, false, |m, params, _| {
            let mut acc = mk_const(p.clone());
            for i in 0..params.len().min(args.len()) {
                let param = params[i].clone();
                let arg = args[i].clone();
                let param_ty = m.infer_type(param)?;
                let result_ty = m.forall_telescope(param_ty, false, |_, _, b| Ok(b))?;
                let arg = if is_const_of(&result_ty, &ty_n) {
                    compile_parser_expr(m, ctx, builtin, force, arg)?
                } else {
                    arg
                };
                acc = Expr::app(acc, arg);
            }
            Ok(acc)
        })
    };
    let env = env_of(m);
    let attr = ctx.combinator_attr().clone().into_obj();
    if let Some(p) = get_decl_for(&attr, env.clone(), &c).get().cloned() {
        return mk_call(m, p);
    }
    let c2 = slean_init::core_data::init::prelude::name_append(c.clone(), ctx.var_name().clone());
    let cinfo = get_const_info(m, c.clone())?;
    let cty = crate::data::vocab::declaration::ci_type(&cinfo);
    let result_ty = m.forall_telescope(cty.clone(), false, |_, _, b| Ok(b))?;
    if !(is_const_of(&result_ty, &name(&["Lean", "Parser", "TrailingParser"]))
        || is_const_of(&result_ty, &name(&["Lean", "Parser", "Parser"])))
    {
        // a generic function: unfold it until parser combinators appear
        let unfolded = crate::meta::whnf::exports::unfold_definition_q(m, e.clone(), false)?;
        let Some(e2) = unfolded.get().cloned() else {
            let msg = msg_cat(vec![
                msg_text("don't know how to generate "),
                crate::data::vocab::message::message_of_name(ctx.var_name().clone()),
                msg_text(" for non-parser combinator `"),
                crate::data::vocab::message_format::of_expr_port(e.clone()),
                msg_text("`"),
            ]);
            return throw_error(m, msg).map(Expr::from_obj);
        };
        return compile_parser_expr(m, ctx, builtin, force, e2);
    }
    let Some(value) = crate::data::vocab::declaration::value_q(cinfo.clone(), false)
        .get()
        .cloned()
    else {
        let msg = msg_cat(vec![
            msg_text("don't know how to generate "),
            crate::data::vocab::message::message_of_name(ctx.var_name().clone()),
            msg_text(" for non-definition `"),
            crate::data::vocab::message_format::of_expr_port(e.clone()),
            msg_text("`"),
        ]);
        return throw_error(m, msg).map(Expr::from_obj);
    };
    let imported = crate::env::environment::get_module_idx_for_q(&env, &c)
        .get()
        .is_some();
    if imported && !force {
        let msg = msg_cat(vec![
            msg_text("refusing to generate code for imported parser declaration `"),
            crate::data::vocab::message::message_of_name(c.clone()),
            msg_text("`; use `@[run_parser_attribute_hooks]` on its definition instead."),
        ]);
        return throw_error(m, msg).map(Expr::from_obj);
    }
    let value = compile_parser_expr(m, ctx, builtin, force, replace_parser_ty(ctx, &value))?;
    let ty = m.forall_telescope(cty.clone(), false, |m, params, _| {
        let mut ty = mk_const(ty_n.clone());
        for param in params.iter().rev() {
            let pty = m.infer_type(param.clone())?;
            let pty = replace_parser_ty(ctx, &pty);
            ty = Expr::forall_e(
                name(&["_"]),
                pty,
                ty,
                lean_types::lean::expr::BinderInfo::Default,
            );
        }
        Ok(ty)
    })?;
    let decl = Declaration::defn_decl(DefinitionVal::mk(
        ConstantVal::mk(c2.clone(), lean_types::List::nil(), ty),
        value,
        ReducibilityHints::opaque(),
        DefinitionSafety::Safe,
        lean_types::List::from_vec(vec![c2.clone()]),
    ));
    let mark_meta = is_marked_meta(env_of(m), c.clone());
    crate::env::add_decl::add_and_compile(m.inner_mut(), decl, true, mark_meta)?;
    // `modifyEnv (ctx.combinatorAttr.setDeclFor · c c')` at MetaM: it also clears the Meta cache.
    {
        let attr = ctx.combinator_attr().clone().into_obj();
        let (c, c2) = (c.clone(), c2.clone());
        crate::meta::imports::meta_modify_env(m, move |env| set_decl_for(attr, env, c, c2));
    }
    if matches!(cty.view(), ExprView::Const { .. }) {
        if let Some(kind) = parser_node_kind_q(
            m,
            crate::data::vocab::declaration::value_bang(&cinfo, false),
        )? {
            use lean_types::lean::keyed_decls_attribute::{
                DefApi as _, KeyedDeclsAttributeApi as _,
            };
            let defn = ctx.category_attr().defn();
            let attr_name = if builtin {
                defn.builtin_name().clone()
            } else {
                defn.name().clone()
            };
            let stx = Syntax::node(
                lean_types::init::prelude::SourceInfo::none(),
                name(&["Lean", "Parser", "Attr", "simple"]),
                LArray::from_vec(vec![
                    slean_init::core_data::init::meta::defs::mk_ident(attr_name.clone())
                        .raw()
                        .clone(),
                    slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(vec![
                        slean_init::core_data::init::meta::defs::mk_ident(kind)
                            .raw()
                            .clone(),
                    ])),
                ]),
            );
            crate::env::attributes::attribute_add(
                m.inner_mut(),
                c2.clone(),
                attr_name,
                stx,
                lean_types::lean::attributes::AttributeKind::from_repr(0),
            )?;
        }
    }
    mk_call(m, c2)
}

/// `compileEmbeddedParsers ctx builtin d`: the parsers a parser description refers to compiled.
pub fn compile_embedded_parsers(
    m: &mut MetaM<'_>,
    ctx: &Ctx,
    builtin: bool,
    d: &lean_types::init::prelude::ParserDescr,
) -> R<()> {
    use lean_types::init::prelude::ParserDescrView as V;
    match d.view() {
        V::Const { .. }
        | V::Symbol { .. }
        | V::NonReservedSymbol { .. }
        | V::UnicodeSymbol { .. }
        | V::Cat { .. } => Ok(()),
        V::Unary { p, .. } => compile_embedded_parsers(m, ctx, builtin, p),
        V::Binary { p1, p2, .. } => {
            compile_embedded_parsers(m, ctx, builtin, p1)?;
            compile_embedded_parsers(m, ctx, builtin, p2)
        }
        V::Parser {
            decl_name: const_name,
        } => {
            compile_parser_expr(m, ctx, builtin, false, mk_const(const_name.clone()))?;
            Ok(())
        }
        V::Node { p, .. } => compile_embedded_parsers(m, ctx, builtin, p),
        V::NodeWithAntiquot { p, .. } => compile_embedded_parsers(m, ctx, builtin, p),
        V::SepBy { p, psep, .. } | V::SepBy1 { p, psep, .. } => {
            compile_embedded_parsers(m, ctx, builtin, p)?;
            compile_embedded_parsers(m, ctx, builtin, psep)
        }
        V::TrailingNode { p, .. } => compile_embedded_parsers(m, ctx, builtin, p),
        _ => Ok(()),
    }
}

/// Port entries of the parser compiler.
pub mod entries {
    use super::*;

    /// `ParserCompiler.Context.tyName`.
    #[lean_obj::lean_export("Lean.ParserCompiler.Context.tyName", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
    pub fn context_ty_name(ctx: &Ctx) -> Name {
        super::ty_name(ctx)
    }
    /// `ParserCompiler.replaceParserTy`.
    #[lean_obj::lean_export("Lean.ParserCompiler.replaceParserTy", erased = [0], boxed, red_arg(x1, x2 borrowed), red_arg_boxed)]
    pub fn replace_parser_ty(ctx: Ctx, e: &Expr) -> Expr {
        super::replace_parser_ty(&ctx, e)
    }
    /// `ParserCompiler.parserNodeKind?`.
    #[lean_obj::lean_export("Lean.ParserCompiler.parserNodeKind?", boxed)]
    pub fn parser_node_kind_q(m: &mut MetaM<'_>, e: Expr) -> R<lean_types::Option<Name>> {
        Ok(match super::parser_node_kind_q(m, e)? {
            Some(n) => lean_types::Option::some(n),
            None => lean_types::Option::none(),
        })
    }
    /// `ParserCompiler.compileParserExpr`.
    #[lean_obj::lean_export("Lean.ParserCompiler.compileParserExpr", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn compile_parser_expr(
        m: &mut MetaM<'_>,
        ctx: Ctx,
        builtin: bool,
        force: bool,
        e: Expr,
    ) -> R<Expr> {
        super::compile_parser_expr(m, &ctx, builtin, force, e)
    }
    /// `ParserCompiler.compileEmbeddedParsers`.
    #[lean_obj::lean_export("Lean.ParserCompiler.compileEmbeddedParsers", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn compile_embedded_parsers(
        m: &mut MetaM<'_>,
        ctx: Ctx,
        builtin: bool,
        d: lean_types::init::prelude::ParserDescr,
    ) -> R<()> {
        super::compile_embedded_parsers(m, &ctx, builtin, &d)
    }
}

/// `attr.getDeclFor? env parserDecl` (Lean/ParserCompiler/Attribute.lean): the declaration the
/// combinator attribute `attr` maps the parser `parserDecl` to.
pub fn get_decl_for(
    attr: &Obj,
    env: lean_types::lean::environment::LeanEnvironment,
    parser_decl: &Name,
) -> lean_types::Option<Name> {
    // `attr.ext.getState env` with the extension's own async mode, then `NameMap.find?`.
    let ext = attr.ctor().expect("CombinatorAttribute").field(1);
    let async_mode = ext
        .ctor()
        .expect("SimplePersistentEnvExtension")
        .field(0)
        .ctor()
        .expect("EnvExtension")
        .field(2);
    let st = simple_get_state(Obj::boxed(1), ext, env, async_mode, Obj::boxed(0));
    let cmp = |a: &Obj, b: &Obj| {
        slean_rt::containers::name::quick_cmp(
            &Name::from_obj(a.clone()),
            &Name::from_obj(b.clone()),
        )
    };
    match slean_rt::containers::tree_map::raw::get_entry(&cmp, &st, parser_decl.as_obj()) {
        Some((_, v)) => lean_types::Option::some(Name::from_obj(v.clone())),
        None => lean_types::Option::none(),
    }
}

/// Port entry of `Lean.ParserCompiler.Attribute`.
pub mod attribute_entries {
    use super::*;

    /// `CombinatorAttribute.getDeclFor?`.
    #[lean_obj::lean_export("Lean.ParserCompiler.CombinatorAttribute.getDeclFor?", boxed)]
    pub fn get_decl_for_q(
        attr: &lean_types::lean::parser_compiler::attribute::CombinatorAttribute,
        env: lean_types::lean::environment::LeanEnvironment,
        parser_decl: &Name,
    ) -> lean_types::Option<Name> {
        super::get_decl_for(attr.as_obj(), env, parser_decl)
    }
}

type IoError = lean_types::init::system::io_error::Error;

lean_obj::import! {
    pap fn parser_compiler_hook(empty: Obj, ctx: Obj) -> lean_obj::closure::Closure =
        "l_Lean_ParserCompiler_registerParserCompiler___redArg___lam__1___boxed" / 8;
    pap fn combinator_add_entry() -> lean_obj::closure::Closure =
        "l_Lean_ParserCompiler_registerCombinatorAttribute___lam__3" / 2;
    pap fn combinator_to_array() -> lean_obj::closure::Closure =
        "l_Lean_ParserCompiler_registerCombinatorAttribute___lam__2" / 1;
    pap fn combinator_add_imported(empty: Obj) -> lean_obj::closure::Closure =
        "l_Lean_mkStateFromImportedEntries___at___00Lean_ParserCompiler_registerCombinatorAttribute_spec__1___boxed" / 2;
    pap fn combinator_attr_add(is_meta: Obj, ext: Obj) -> lean_obj::closure::Closure =
        "l_Lean_ParserCompiler_registerCombinatorAttribute___lam__5___boxed" / 8;
    pap fn combinator_attr_erase(name: Name) -> lean_obj::closure::Closure =
        "l_Lean_ParserCompiler_registerCombinatorAttribute___lam__0___boxed" / 5;
}

/// `registerParserCompiler ctx` (src/Lean/ParserCompiler.lean): the parser-attribute hook
/// compiling each new parser for `ctx` (its `postAdd` a native closure of its lambda, Lean's).
#[lean_obj::lean_export("Lean.ParserCompiler.registerParserCompiler", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn register_parser_compiler(ctx: Ctx) -> Result<(), IoError> {
    // `ParserAttributeHook` is represented by its only field, `postAdd`
    let hook = lean_types::lean::parser::extension::ParserAttributeHook::from_obj(
        parser_compiler_hook(Obj::boxed(1), ctx.into_obj()).into_obj(),
    );
    crate::parser::safe::extension::alias_entries::register_parser_attribute_hook(hook)
}

/// `registerCombinatorAttribute name descr ref : IO CombinatorAttribute`
/// (src/Lean/ParserCompiler/Attribute.lean): the extension mapping parsers to their combinators
/// (`NameMap Name`, the descriptor's other fields their defaults) and the builtin attribute adding
/// to it, every function a native closure of its lambda (Lean's).
#[lean_obj::lean_export("Lean.ParserCompiler.registerCombinatorAttribute", io, boxed)]
pub fn register_combinator_attribute(
    name: Name,
    descr: LString,
    r#ref: Name,
) -> Result<lean_types::lean::parser_compiler::attribute::CombinatorAttribute, IoError> {
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    use lean_types::lean::parser_compiler::attribute::{
        CombinatorAttribute, CombinatorAttributeApi as _,
    };
    // `{}`: the empty `NameMap Name`
    let empty = Obj::boxed(1);
    let ext_descr =
        lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
            r#ref.clone(),
            combinator_add_entry().into_obj(),
            combinator_add_imported(empty.clone()).into_obj(),
            combinator_to_array().into_obj(),
            lean_types::Option::none(),
            AsyncMode::main_only(),
            lean_types::Option::none(),
            false,
        );
    let ext = crate::env::env_extension::register_simple_persistent_env_extension(
        &lean_obj::retype(Inhabited::mk(empty)),
        lean_obj::retype(ext_descr),
    )
    .map(lean_obj::Value::into_obj)?;
    let core = AttributeImplCore::mk(
        r#ref,
        name.clone(),
        descr,
        AttributeApplicationTime::AfterTypeChecking,
    );
    // `recordExtraModUseFromDecl (isMeta := false)`'s flag is the add lambda's first argument
    let attr = AttributeImpl::mk(
        core,
        combinator_attr_add(Obj::boxed(0), ext.clone()).into_obj(),
        combinator_attr_erase(name).into_obj(),
        crate::env::attributes::default_forwarded_attrs(),
    );
    crate::env::attributes::register_builtin_attribute(attr.clone())?;
    Ok(CombinatorAttribute::mk(attr, ext))
}

/// `Lean.PrettyPrinter.registerParserCompilers` (src/Lean/PrettyPrinter.lean): the parenthesizer
/// and formatter compilers.
#[lean_obj::lean_export("Lean.PrettyPrinter.registerParserCompilers", io, boxed)]
pub fn register_parser_compilers() -> Result<(), IoError> {
    let ctx =
        |var: &str,
         cat: &lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<Obj>,
         comb: &lean_types::lean::parser_compiler::attribute::CombinatorAttribute| {
            Ctx::mk(
                Name::str(Name::anonymous(), LString::new(var)),
                cat.clone(),
                comb.clone(),
            )
        };
    register_parser_compiler(ctx(
        "parenthesizer",
        crate::lean_globals::lean::pretty_printer::parenthesizer::PARENTHESIZER_ATTRIBUTE.get(),
        crate::lean_globals::lean::pretty_printer::parenthesizer::COMBINATOR_PARENTHESIZER_ATTRIBUTE.get(),
    ))?;
    register_parser_compiler(ctx(
        "formatter",
        crate::lean_globals::lean::pretty_printer::formatter::FORMATTER_ATTRIBUTE.get(),
        crate::lean_globals::lean::pretty_printer::formatter::COMBINATOR_FORMATTER_ATTRIBUTE.get(),
    ))
}

/// `CombinatorAttribute.setDeclFor attr env parserDecl decl` (src/Lean/ParserCompiler/Attribute.lean):
/// `attr.ext.addEntry env (parserDecl, decl)` (`PersistentEnvExtension.addEntry`'s defaults:
/// `asyncMode := ext.toEnvExtension.asyncMode`, `asyncDecl := .anonymous`, `log := .missing`).
#[lean_obj::lean_export("Lean.ParserCompiler.CombinatorAttribute.setDeclFor")]
pub fn combinator_attribute_set_decl_for(
    attr: lean_types::lean::parser_compiler::attribute::CombinatorAttribute,
    env: lean_types::lean::environment::LeanEnvironment,
    parser_decl: Name,
    decl: Name,
) -> lean_types::lean::environment::LeanEnvironment {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    use lean_types::lean::parser_compiler::attribute::CombinatorAttributeApi as _;
    use lean_types::{Prod, ProdApi as _};
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(attr.ext().clone());
    let mode = ext.to_env_extension().async_mode().clone();
    crate::env::environment::add_entry(
        ext,
        env,
        Prod::<Name, Name>::new(parser_decl, decl).into_obj(),
        &mode,
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::missing(),
    )
}

/// `throwError msg` at `MetaM`: slean_core's.
fn throw_error(
    m: &mut MetaM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Result<Obj, Exception> {
    crate::core::rt::monad_env::throw_error(m, msg)
}

/// `getConstInfo c` at `MetaM`: slean_core's.
fn get_const_info(
    m: &mut MetaM<'_>,
    c: Name,
) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> {
    crate::core::rt::monad_env::get_const_info(m, c)
}

/// Port entries of the lambdas and the specialization `registerCombinatorAttribute`'s extension
/// and attribute close over (aux decls of src/Lean/ParserCompiler/Attribute.lean), so their
/// closures are native.
pub mod combinator_lams {
    use super::*;
    use lean_types::lean::exception::Exception;
    use lean_types::lean::message::MessageData;

    /// `(p.1, p.2)` of a `Name × Name` entry.
    fn entry(p: &Obj) -> (Name, Obj) {
        let c = p.ctor().expect("a pair");
        (Name::cast_ref(c.field(0)).clone(), c.field(1).clone())
    }

    /// `registerCombinatorAttribute._lam_2`, the extension's `addEntryFn`: `fun s p => s.insert
    /// p.1 p.2` (a `NameMap Name`).
    #[lean_obj::lean_export("Lean.ParserCompiler.registerCombinatorAttribute._lam_3")]
    pub fn add_entry_lam_2(s: Obj, p: Obj) -> Obj {
        let (k, v) = entry(&p);
        crate::data::data::name_map::basic::name_map_insert(s, k, v).into_obj()
    }

    /// `registerCombinatorAttribute._lam_1`, the extension's `toArrayFn`: `fun es => es.toArray`.
    #[lean_obj::lean_export("Lean.ParserCompiler.registerCombinatorAttribute._lam_2")]
    pub fn to_array_lam_1(es: Obj) -> Obj {
        let es = lean_types::List::<Obj>::from_obj(es);
        lean_obj::LArray::from_vec(es.iter().cloned().collect()).into_obj()
    }

    /// `mkStateFromImportedEntries (fun s p => s.insert p.1 p.2) {}` (its specialization at
    /// `registerCombinatorAttribute`), the extension's `addImportedFn`: every module's entries
    /// inserted in order.
    #[lean_obj::lean_export(
        "Lean.mkStateFromImportedEntries._at_.Lean.ParserCompiler.registerCombinatorAttribute.spec_1",
        boxed
    )]
    pub fn mk_state_from_imported_entries_spec_1(init_state: Obj, r#as: &Obj) -> Obj {
        let r#as = lean_obj::LArray::<lean_obj::LArray<Obj>>::cast_ref(r#as);
        let mut s = init_state;
        for es in r#as.iter() {
            for p in es.iter() {
                let (k, v) = entry(p);
                s = crate::data::data::name_map::basic::name_map_insert(s, k, v).into_obj();
            }
        }
        s
    }

    /// `registerCombinatorAttribute._lam_0`, the attribute's `erase` (`AttributeImpl`'s default):
    /// ``throwError "Attribute `[{name}]` cannot be erased"``.
    #[lean_obj::lean_export(
        "Lean.ParserCompiler.registerCombinatorAttribute._lam_0",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn erase_lam_0(
        m: &mut lean_types::monad::CoreM<'_>,
        name: Obj,
        _decl: &Obj,
    ) -> Result<Obj, Exception> {
        let s = |x: &str| {
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(x))
        };
        let msg = MessageData::compose(
            MessageData::compose(
                s("Attribute `["),
                crate::data::vocab::message::message_of_name(Name::from_obj(name)),
            ),
            s("]` cannot be erased"),
        );
        crate::core::rt::monad_env::throw_error(m, msg)
    }
}

/// `CombinatorAttribute.runDeclFor attr parserDecl` (`unsafe`, `CoreM`): `evalConst` of the
/// declaration `attr` maps `parserDecl` to (`checkMeta`; its error thrown as a message), else
/// ``throwError "no declaration of attribute [{attr.impl.name}] found for `{parserDecl}`"``.
#[lean_obj::lean_export("Lean.ParserCompiler.CombinatorAttribute.runDeclFor", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn run_decl_for(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: lean_types::lean::parser_compiler::attribute::CombinatorAttribute,
    parser_decl: Name,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::attributes::{AttributeImplApi as _, AttributeImplCoreApi as _};
    use lean_types::lean::core_m::{ContextApi as _, StateApi as _};
    use lean_types::lean::parser_compiler::attribute::CombinatorAttributeApi as _;
    let text =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let env = m.with_state(|s| s.env().clone());
    match attribute_entries::get_decl_for_q(&attr, env.clone(), &parser_decl).get() {
        Some(d) => {
            let opts = {
                use lean_types::lean::core_m::ColdApi as _;
                m.ctx().to_cold().options().clone()
            };
            match crate::env::environment::eval_const(&env, &opts, d, true).view() {
                ExceptView::Ok { a0 } => Ok(a0.clone()),
                ExceptView::Error { a0 } => crate::core::rt::monad_env::throw_error(
                    m,
                    crate::data::vocab::message_format::string_to_message_data_port(a0.clone()),
                ),
            }
        }
        None => {
            let attr_name = attr.r#impl().to_attribute_impl_core().name().clone();
            let msg = [
                crate::data::vocab::message::message_of_name(attr_name),
                text("] found for `"),
                crate::data::vocab::message::message_of_name(parser_decl),
                text("`"),
            ]
            .into_iter()
            .fold(text("no declaration of attribute ["), |a, b| {
                lean_types::lean::message::MessageData::compose(a, b)
            });
            crate::core::rt::monad_env::throw_error(m, msg)
        }
    }
}

/// `reduceEval e : MetaM Name` (src/Lean/Meta/ReduceEval.lean): `evalName e` with at least default
/// transparency.
fn reduce_eval_name(m: &mut MetaM<'_>, e: Expr) -> Result<Name, Exception> {
    crate::meta::imports::with_at_least_transparency(
        m,
        lean_types::init::meta_types::TransparencyMode::Default,
        |m| crate::meta::reduce_eval::eval_name(m, &e),
    )
}

/// `registerCombinatorAttribute`'s `add := fun decl stx _ => do …`
/// (src/Lean/ParserCompiler/Attribute.lean:34): the parser the attribute names, resolved with
/// info and recorded as an extra module use (`isMeta`, its first argument, closed over), then
/// `(parserDeclName, decl)` added to the extension of the environment read first (as Lean's code
/// does, so changes the resolution made to the environment are not kept).
#[lean_obj::lean_export(
    "Lean.ParserCompiler.registerCombinatorAttribute._lam_5",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn register_combinator_attribute_lam_4(
    m: &mut lean_types::monad::CoreM<'_>,
    is_meta: u8,
    ext: Obj,
    decl: Obj,
    stx: Obj,
    _kind: u8,
) -> Result<Obj, Exception> {
    let decl = Name::from_obj(decl);
    let stx = lean_types::init::prelude::Syntax::from_obj(stx);
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let env = m.env().clone();
    let id = crate::env::attributes::get_ident(m, stx)?;
    let parser_decl_name =
        crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
            m,
            id,
            lean_types::Option::none(),
        )?;
    crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, &parser_decl_name, is_meta != 0)?;
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext);
    let async_mode = ext.to_env_extension().async_mode().clone();
    let entry = lean_types::Prod::<Name, Name>::new(parser_decl_name, decl).into_obj();
    let env = crate::env::environment::add_entry(
        ext,
        env,
        entry,
        &async_mode,
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::missing(),
    );
    m.modify_env(|_| env);
    Ok(Obj::boxed(0))
}

/// `withExporting (isExporting := e) x` at `CoreM` (src/Lean/Environment.lean): outside a `module`
/// file, or when the flag already has the value, just `x`; otherwise `x` with the flag set,
/// restored afterwards, error or not.
fn with_exporting_core<T>(
    m: &mut lean_types::monad::CoreM<'_>,
    is_exporting: bool,
    x: impl FnOnce(&mut lean_types::monad::CoreM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let (is_module, old) = {
        let env = m.env();
        (
            crate::env::environment::header(&env).is_module(),
            env.is_exporting(),
        )
    };
    if !is_module || old == is_exporting {
        return x(m);
    }
    m.modify_env(|env| crate::env::environment::set_exporting(env, is_exporting));
    let r = x(m);
    m.modify_env(|env| crate::env::environment::set_exporting(env, old));
    r
}

/// `MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
fn run_meta_default<T>(
    core: &mut lean_types::monad::CoreM<'_>,
    f: impl FnOnce(&mut MetaM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `evalConstCheck α typeName constName` at `CoreM`: `ofExcept` of the environment's.
fn eval_const_check_core(
    m: &mut lean_types::monad::CoreM<'_>,
    type_name: Name,
    const_name: Name,
) -> Result<Obj, Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::init::prelude::{Except, ExceptView};
    let env = m.env().clone();
    let opts = m.options().clone();
    let r = crate::env::environment::eval_const_check(env, &opts, type_name, const_name);
    match Except::<LString, Obj>::cast_ref(&r).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => crate::core::rt::monad_env::throw_error(
            m,
            crate::data::vocab::message_format::string_to_message_data_port(a0.clone()),
        ),
    }
}

/// `registerParserCompiler ctx`'s `postAdd := fun catName constName builtin => withoutExporting do
/// …` (src/Lean/ParserCompiler.lean:153): a `ParserDescr`/`TrailingParserDescr` constant's value
/// evaluated and its embedded parsers compiled; any other parser compiled from its constant (forced
/// for `[run_builtin_parser_attribute_hooks]`, the anonymous category). Its first argument is
/// unused.
#[lean_obj::lean_export(
    "Lean.ParserCompiler.registerParserCompiler._redArg._lam_1",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn register_parser_compiler_lam_1(
    m: &mut lean_types::monad::CoreM<'_>,
    _x: Obj,
    ctx: Obj,
    cat_name: Obj,
    const_name: Obj,
    builtin: u8,
) -> Result<Obj, Exception> {
    use lean_obj::except::LeanException as _;
    let ctx = Ctx::from_obj(ctx);
    let cat_name = Name::from_obj(cat_name);
    let const_name = Name::from_obj(const_name);
    let builtin = builtin != 0;
    with_exporting_core(m, false, |m| {
        let info = crate::core::rt::monad_env::get_const_info(m, const_name.clone())?;
        let ty = crate::data::vocab::declaration::ci_type(&info);
        let descr = name(&["Lean", "ParserDescr"]);
        let trailing = name(&["Lean", "TrailingParserDescr"]);
        let is_const_of =
            |n: &Name| matches!(ty.view(), ExprView::Const { decl_name, .. } if decl_name == n);
        if is_const_of(&descr) || is_const_of(&trailing) {
            // `evalConstCheck ParserDescr … <|> evalConstCheck TrailingParserDescr …`
            let d = match eval_const_check_core(m, descr, const_name.clone()) {
                Ok(d) => d,
                Err(e) if e.is_interrupt() || e.is_runtime() => return Err(e),
                Err(_) => eval_const_check_core(m, trailing, const_name.clone())?,
            };
            let d = lean_types::init::prelude::ParserDescr::from_obj(d);
            run_meta_default(m, |mm| compile_embedded_parsers(mm, &ctx, builtin, &d))?;
        } else {
            let force = matches!(
                cat_name.view(),
                lean_types::init::prelude::NameView::Anonymous
            );
            let e = Expr::r#const(const_name.clone(), lean_types::List::nil());
            run_meta_default(m, |mm| compile_parser_expr(mm, &ctx, builtin, force, e))?;
        }
        Ok(Obj::boxed(0))
    })
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_instinhabitedenvextension_default_redarg() -> lean_obj::Obj = "l_Lean_instInhabitedEnvExtension_default___redArg";
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_lean_parsercompiler_instinhabitedcombinatorattribute_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_ParserCompiler_instInhabitedCombinatorAttribute_default___lam__0___boxed" / 3;
        pap fn p_l_lean_parsercompiler_instinhabitedcombinatorattribute_default_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_ParserCompiler_instInhabitedCombinatorAttribute_default___lam__1___boxed" / 2;
        pap fn p_l_lean_parsercompiler_instinhabitedcombinatorattribute_default_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_ParserCompiler_instInhabitedCombinatorAttribute_default___lam__2___boxed" / 2;
        pap fn p_l_lean_parsercompiler_instinhabitedcombinatorattribute_default_lam_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_ParserCompiler_instInhabitedCombinatorAttribute_default___lam__3___boxed" / 1;
    }
    lean_obj::global! {
        pub static G_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT: lean_obj::Obj = "l_Lean_instInhabitedAttributeImpl_default";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.ParserCompiler.instInhabitedCombinatorAttribute", module = "Lean.ParserCompiler.Attribute")] pub c_l_lean_parsercompiler_instinhabitedcombinatorattribute "Lean.ParserCompiler.instInhabitedCombinatorAttribute" = {
        c_l_lean_parsercompiler_instinhabitedcombinatorattribute_default()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.ParserCompiler.instInhabitedCombinatorAttribute.default", module = "Lean.ParserCompiler.Attribute")] pub c_l_lean_parsercompiler_instinhabitedcombinatorattribute_default "Lean.ParserCompiler.instInhabitedCombinatorAttribute.default" = {
        let v1523_x_1 = obj(p_l_lean_parsercompiler_instinhabitedcombinatorattribute_default_lam_3_boxed_0());
        let v1523_x_2 = obj(p_l_lean_parsercompiler_instinhabitedcombinatorattribute_default_lam_2_boxed_0());
        let v1523_x_3 = obj(p_l_lean_parsercompiler_instinhabitedcombinatorattribute_default_lam_1_boxed_0());
        let v1523_x_4 = obj(p_l_lean_parsercompiler_instinhabitedcombinatorattribute_default_lam_0_boxed_0());
        let v1523_x_5 = boxed(0);
        let v1523_x_6 = f_l_lean_instinhabitedenvextension_default_redarg();
        let v1524_x_1 = ctor(0, [v1523_x_6.clone(), v1523_x_5.clone(), v1523_x_4.clone(), v1523_x_3.clone(), v1523_x_2.clone(), v1523_x_1.clone()], 0).finish();
        let v1524_x_2 = G_L_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT.get().clone();
        ctor(0, [v1524_x_2.clone(), v1524_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.ParserCompiler.registerCombinatorAttribute._auto_1", module = "Lean.ParserCompiler.Attribute")] pub c_l_lean_parsercompiler_registercombinatorattribute_auto_1 "Lean.ParserCompiler.registerCombinatorAttribute._auto_1" = {
        let v1532_x_1 = s("decl_name%");
        let v1533_x_1 = f_l_lean_mkatom(v1532_x_1.clone());
        let v1533_x_2 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_5();
        let v1534_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1533_x_2.clone()).push(v1533_x_1.clone()));
        let v1530_x_1 = s("declName");
        let v1530_x_2 = s("Term");
        let v1530_x_3 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_1();
        let v1530_x_4 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_0();
        let v1534_x_2 = f_l_lean_name_mkstr4(v1530_x_4.clone(), v1530_x_3.clone(), v1530_x_2.clone(), v1530_x_1.clone());
        let v1534_x_3 = boxed(2);
        let v1535_x_1 = ctor(1, [v1534_x_3.clone(), v1534_x_2.clone(), v1534_x_1.clone()], 0).finish();
        let v1526_x_1 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_10();
        let v1527_x_1 = f_l_lean_mkatom(v1526_x_1.clone());
        let v1527_x_2 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_5();
        let v1535_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1527_x_2.clone()).push(v1527_x_1.clone()));
        let v1536_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1535_x_2.clone()).push(v1535_x_1.clone()));
        let v1525_x_1 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_10();
        let v1525_x_2 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_2();
        let v1525_x_3 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_1();
        let v1525_x_4 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_0();
        let v1536_x_2 = f_l_lean_name_mkstr4(v1525_x_4.clone(), v1525_x_3.clone(), v1525_x_2.clone(), v1525_x_1.clone());
        let v1536_x_3 = boxed(2);
        let v1537_x_1 = ctor(1, [v1536_x_3.clone(), v1536_x_2.clone(), v1536_x_1.clone()], 0).finish();
        let v1537_x_2 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_5();
        let v1538_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1537_x_2.clone()).push(v1537_x_1.clone()));
        let v1548_x_1 = s("null");
        let v1538_x_2 = f_l_lean_name_mkstr1(v1548_x_1.clone());
        let v1538_x_3 = boxed(2);
        let v1539_x_1 = ctor(1, [v1538_x_3.clone(), v1538_x_2.clone(), v1538_x_1.clone()], 0).finish();
        let v1539_x_2 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_5();
        let v1540_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1539_x_2.clone()).push(v1539_x_1.clone()));
        let v1546_x_1 = s("tacticSeq1Indented");
        let v1546_x_2 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_2();
        let v1546_x_3 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_1();
        let v1546_x_4 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_0();
        let v1540_x_2 = f_l_lean_name_mkstr4(v1546_x_4.clone(), v1546_x_3.clone(), v1546_x_2.clone(), v1546_x_1.clone());
        let v1540_x_3 = boxed(2);
        let v1541_x_1 = ctor(1, [v1540_x_3.clone(), v1540_x_2.clone(), v1540_x_1.clone()], 0).finish();
        let v1541_x_2 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_5();
        let v1542_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1541_x_2.clone()).push(v1541_x_1.clone()));
        let v1544_x_1 = s("tacticSeq");
        let v1544_x_2 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_2();
        let v1544_x_3 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_1();
        let v1544_x_4 = c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_0();
        let v1542_x_2 = f_l_lean_name_mkstr4(v1544_x_4.clone(), v1544_x_3.clone(), v1544_x_2.clone(), v1544_x_1.clone());
        let v1542_x_3 = boxed(2);
        ctor(1, [v1542_x_3.clone(), v1542_x_2.clone(), v1542_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_0 "Lean.ParserCompiler.registerCombinatorAttribute._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_1 "Lean.ParserCompiler.registerCombinatorAttribute._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_10 "Lean.ParserCompiler.registerCombinatorAttribute._auto_1._closed_10" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_2 "Lean.ParserCompiler.registerCombinatorAttribute._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parsercompiler_registercombinatorattribute_auto_1_closed_5 "Lean.ParserCompiler.registerCombinatorAttribute._auto_1._closed_5" = {
        let _x_1 = nat(0);
        obj(lean_obj::LArray::<lean_obj::Obj>::new())
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "parser_compiler/derived.rs"]
pub mod derived;
