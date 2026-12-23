//! Startup code of `Lean.Elab.DocString` (src/Lean/Elab/DocString.lean, Copyright Lean FRO, LLC,
//! Apache 2.0), continued: the `initFn`s of its sixteen `builtin_initialize registerBuiltinAttribute`
//! blocks (the docstring extension attributes), with the lambdas their closures run (each `add`,
//! and the "cannot be erased" `erase` they share) as aux ports.
//!
//! Each `add` runs as the source's: a suggestion provider's type is checked to be `StrLit → DocM
//! (Array _)`; an expander's wrapper is generated (`genWrapper`, Rust in `elab::doc_string`) under
//! `TermElabM.run {} {} |>.run {} {}` from the attribute's `CoreM`, and a Markdown renderer's
//! (`mkMdRendererWrapper`) under `MetaM.run' {} {}`; then the extension entry
//! (`ScopedEnvExtension.add` / `PersistentEnvExtension.addEntry`) or the builtin declaration
//! (`declareBuiltin`). What an `initFn` registers is made persistent-safe first
//! (`lean_obj::Shared`).

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::monad::{CoreM, MetaM, TermM};
use lean_types::prelude::*;

type IoError = lean_types::init::system::io_error::Error;
type R<T> = Result<T, Exception>;
type LOption<T> = lean_types::Option<T>;

use crate::core::rt::names::name;

fn konst(parts: &[&str], levels: Vec<lean_types::lean::level::Level>) -> Expr {
    Expr::r#const(name(parts), lean_types::List::from_vec(levels))
}

fn level0() -> lean_types::lean::level::Level {
    crate::data::vocab::level::of_nat(&Nat::small(0))
}

/// `toExpr n` for a name (`instToExprName`'s `Name.toExprAux`).
fn to_expr_name(n: Name) -> Expr {
    crate::data::vocab::to_expr::name_to_expr_aux(n)
}

// ----- `x |>.run {} {}` from `CoreM` -----
/// `x.run' {} {}` for a `MetaM` computation, from `CoreM`.
fn run_meta<T>(core: &mut CoreM<'_>, f: impl FnOnce(&mut MetaM<'_>) -> R<T>) -> R<T> {
    use lean_obj::monad::MonadHandle as _;
    let (r, _) = lean_obj::monad::Layer::run(
        &crate::core::rt::defaults::meta_context(),
        crate::core::rt::defaults::meta_state(),
        core.reborrow(),
        |m2| {
            let mut m3 = m2.reborrow();
            f(&mut m3)
        },
    );
    r
}

/// `x |>.run {} {} |>.run {} {}` for a `TermElabM` computation, from `CoreM` (`TermElabM.run`
/// under the elaborator's `isDefEq` configuration, `withConfig setElabConfig`).
fn run_term<T>(core: &mut CoreM<'_>, f: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    run_meta(core, |m| {
        let mctx = m.ctx().clone();
        let cfg = crate::elab::config::set_elab_config(
            crate::meta::basic_state::exports::context_config(&mctx),
        );
        let mctx = mctx
            .with_keyed_config(crate::meta::basic_state::exports::config_to_config_with_key(cfg));
        m.with_ctx(&mctx, |m| {
            let (r, _) = lean_obj::monad::Layer::run(
                &crate::core::rt::defaults::term_context(),
                crate::core::rt::defaults::term_state(),
                m.reborrow(),
                |t2| {
                    let mut t3 = t2.reborrow();
                    f(&mut t3)
                },
            );
            r
        })
    })
}

// ----- the attributes' steps -----

lean_obj::import! {
    /// `Lean.declareBuiltinDocStringAndRanges` (src/Lean/BuiltinDocAttr.lean).
    fn declare_builtin_doc_string_and_ranges(m: &mut lean_types::monad::CoreM<'_>, decl_name: Name) -> core::result::Result<Obj, lean_types::lean::exception::Exception> =
        "l_Lean_declareBuiltinDocStringAndRanges"(decl_name, m..2);
}

/// `if let `(attr|<kind> $x) := stx then realizeGlobalConstNoOverloadWithInfo x else pure decl`:
/// an attribute written `@[kind x]` (the generic `Lean.Parser.Attr.simple` syntax, its ident
/// `kind` and one argument) names `x`; otherwise the attribute names its declaration.
fn target_name(core: &mut CoreM<'_>, stx: &Syntax, kind: &str, decl: Name) -> R<Name> {
    let simple = name(&["Lean", "Parser", "Attr", "simple"]);
    if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &simple)
        && slean_init::core_data::init::prelude::syntax_matches_ident(
            &slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(0)),
            &name(&[kind]),
        )
    {
        let arg = slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(1));
        if slean_init::core_data::init::prelude::syntax_matches_null(arg.clone(), &Nat::small(1)) {
            let x = slean_init::core_data::init::prelude::syntax_get_arg(&arg, &Nat::small(0));
            return crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                core,
                x,
                LOption::none(),
            );
        }
    }
    Ok(decl)
}

/// `ext.add b` (`ScopedEnvExtension.add`, kind `global`) at `CoreM`: `modifyEnv (ext.addCore · b
/// kind (← getCurrNamespace))`.
fn scoped_add(core: &mut CoreM<'_>, ext: Obj, b: Obj) -> R<()> {
    use crate::core::rt::CoreOps as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let ns = core.ctx().to_cold().curr_namespace().clone();
    let ext =
        lean_types::lean::scoped_env_extension::ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(ext);
    core.modify_env(|env| {
        crate::env::scoped_env_extension::add_core(
            env,
            ext,
            b,
            lean_types::lean::attributes::AttributeKind::from_repr(0),
            ns,
        )
    });
    Ok(())
}

/// `modifyEnv fun env => ext.addEntry env b` for a persistent extension (its own async mode, no
/// async declaration, the default write log).
fn persistent_add(
    core: &mut CoreM<'_>,
    ext: lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>,
    b: Obj,
) -> R<()> {
    use crate::core::rt::CoreOps as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let mode = ext.to_env_extension().async_mode().clone();
    core.modify_env(|env| {
        crate::core::rt::compat::persistent_ext_add_entry(ext, env, b, &mode, Name::anonymous())
    });
    Ok(())
}

/// `addDeclarationRangesFromSyntax decl stx` at `CoreM` (slean-meta's port over CoreM's
/// `MonadEnv` and `MonadFileMap`).
fn add_declaration_ranges_from_syntax(core: &mut CoreM<'_>, decl: Name, stx: &Syntax) -> R<()> {
    crate::meta::declaration_range::add_declaration_ranges_from_syntax(
        core,
        decl,
        stx,
        &lean_types::init::prelude::Syntax::missing(),
    );
    Ok(())
}

/// `if (← findInternalDocString? (← getEnv) decl).isSome then addInheritedDocString wrapper decl`:
/// a documented expander's wrapper inherits its docstring.
fn inherit_doc_string(core: &mut CoreM<'_>, wrapper: Name, decl: Name) -> R<()> {
    use crate::core::rt::CoreOps as _;
    let doc = crate::parser::safe::doc_extension::rest::find_internal_doc_string_q(
        core.env(),
        decl.clone(),
        true,
    );
    let doc = crate::elab::inherit_doc::lift_io(core, doc)?;
    if doc.get().is_some() {
        crate::elab::inherit_doc::add_inherited_doc_string(core, wrapper, decl)?;
    }
    Ok(())
}

/// The builtin form's tail: `addDeclarationRangesFromSyntax wrapper stx; declareBuiltin target
/// (mkApp3 (.const adder []) (toExpr target) (toExpr wrapper) (.const wrapper []))`, the docstring
/// inherited (`inherit_doc_string`), then `declareBuiltinDocStringAndRanges wrapper`.
fn declare_builtin_expander(
    core: &mut CoreM<'_>,
    adder: &str,
    target: Name,
    wrapper: Name,
    decl: Name,
    stx: &Syntax,
) -> R<()> {
    add_declaration_ranges_from_syntax(core, wrapper.clone(), stx)?;
    let value = Expr::app(
        Expr::app(
            Expr::app(
                konst(&["Lean", "Doc", adder], vec![]),
                to_expr_name(target.clone()),
            ),
            to_expr_name(wrapper.clone()),
        ),
        Expr::r#const(wrapper.clone(), lean_types::List::nil()),
    );
    crate::compiler_ir::compiler::init_attr::declare_builtin(core, target, value)?;
    inherit_doc_string(core, wrapper.clone(), decl)?;
    declare_builtin_doc_string_and_ranges(core, wrapper)?;
    Ok(())
}

/// `declareBuiltin forDecl (mkApp2 (.const adder []) (toExpr key) (.const value []))`.
fn declare_builtin_pair(
    core: &mut CoreM<'_>,
    adder: Name,
    for_decl: Name,
    key: Name,
    value: Name,
) -> R<()> {
    let e = Expr::app(
        Expr::app(
            Expr::r#const(adder, lean_types::List::nil()),
            to_expr_name(key),
        ),
        Expr::r#const(value, lean_types::List::nil()),
    );
    crate::compiler_ir::compiler::init_attr::declare_builtin(core, for_decl, e)?;
    Ok(())
}

fn check_meta(core: &mut CoreM<'_>, decl: &Name, kind: &str) -> R<()> {
    crate::doc::elab::doc_string::check_doc_ext_meta(core, decl.clone(), LString::new(kind))
}

/// `.app (.const ``TSyntaxArray []) (mkApp3 (.const ``List.cons [0]) (.const ``SyntaxNodeKind [])
/// (toExpr kind) (.app (.const ``List.nil [0]) (.const ``SyntaxNodeKind [])))`: the argument type
/// of a role (`` `inline ``) or a directive (`` `block ``).
fn tsyntax_array_of(kind: &str) -> Expr {
    let node_kind = || konst(&["Lean", "SyntaxNodeKind"], vec![]);
    let nil = Expr::app(konst(&["List", "nil"], vec![level0()]), node_kind());
    let cons = Expr::app(konst(&["List", "cons"], vec![level0()]), node_kind());
    let kinds = Expr::app(Expr::app(cons, to_expr_name(name(&[kind]))), nil);
    Expr::app(konst(&["Lean", "TSyntaxArray"], vec![]), kinds)
}

/// `.const ``StrLit []`: a code block's argument type.
fn str_lit() -> Expr {
    konst(&["Lean", "Syntax", "StrLit"], vec![])
}

/// `Inline.{0} ElabInline`.
fn inline_ret() -> Expr {
    Expr::app(
        konst(&["Lean", "Doc", "Inline"], vec![level0()]),
        konst(&["Lean", "ElabInline"], vec![]),
    )
}

/// `Block.{0, 0} ElabInline ElabBlock`.
fn block_ret() -> Expr {
    Expr::app(
        Expr::app(
            konst(&["Lean", "Doc", "Block"], vec![level0(), level0()]),
            konst(&["Lean", "ElabInline"], vec![]),
        ),
        konst(&["Lean", "ElabBlock"], vec![]),
    )
}

fn pair(a: Name, b: Name) -> Obj {
    lean_types::Prod::new(a, b).into_obj()
}

/// `let ((wrapper, _), _) ← genWrapper decl argTy ret |>.run {} {} |>.run {} {}`.
fn gen_wrapper(core: &mut CoreM<'_>, decl: &Name, arg_ty: LOption<Expr>, ret: Expr) -> R<Name> {
    let d = decl.clone();
    run_term(core, move |t| {
        crate::doc::elab::doc_string::gen_wrapper(t, d, arg_ty, ret)
    })
}

/// The suggestion providers' check: `decl` is defined (`(← getEnv).find? decl`) with a type that
/// `matches .forallE _ (.const ``StrLit _) (.app (.const ``DocM _) (.app (.const ``Array _)
/// (.const suggestion _))) .default`; else `throwError "Wrong type for {.ofConstName decl}:
/// {indentD <| repr d.type}"` or `throwError "{.ofConstName decl} is not defined"`.
fn check_suggester(core: &mut CoreM<'_>, decl: &Name, suggestion: &[&str]) -> R<()> {
    use crate::core::rt::CoreOps as _;
    use crate::core::rt::message as msg;
    use lean_types::lean::expr::{BinderInfo, ExprView};
    let ofc = |n: &Name| crate::data::vocab::message_format::of_const_name_port(n.clone(), false);
    let env = core.env();
    let Some(d) = crate::env::environment::find_q(env, decl.clone(), false)
        .get()
        .cloned()
    else {
        return crate::doc::log::throw_error(core, crate::m!(ofc(decl), " is not defined"));
    };
    let ty = crate::data::vocab::declaration::ci_type(&d);
    let is_const = |e: &Expr, n: &[&str]| matches!(e.view(), ExprView::Const { decl_name, .. } if *decl_name == name(n));
    let app_of = |e: &Expr, f: &[&str]| match e.view() {
        ExprView::App { r#fn, arg } if is_const(r#fn, f) => Some(arg.clone()),
        _ => None,
    };
    let ok = match ty.view() {
        ExprView::ForallE {
            binder_type,
            body,
            binder_info: BinderInfo::Default,
            ..
        } => {
            is_const(binder_type, &["Lean", "Syntax", "StrLit"])
                && app_of(body, &["Lean", "Doc", "DocM"])
                    .and_then(|a| app_of(&a, &["Array"]))
                    .is_some_and(|s| is_const(&s, suggestion))
        }
        _ => false,
    };
    if !ok {
        let shown = crate::data::vocab::expr::derived::lean_inst_repr_expr_repr(ty, &Nat::small(0));
        let shown = msg::indent_d(msg::of_format(shown));
        let m = crate::m!("Wrong type for ", ofc(decl), ": ", shown);
        return crate::doc::log::throw_error(core, m);
    }
    Ok(())
}

fn md_renderer_wrapper(core: &mut CoreM<'_>, decl: &Name, is_inline: bool) -> R<(Name, Name)> {
    use lean_types::ProdApi as _;
    let d = decl.clone();
    let p = run_meta(core, move |m| {
        crate::doc::elab::doc_string::mk_md_renderer_wrapper(m, d, is_inline)
    })?;
    Ok((p.fst().clone(), p.snd().clone()))
}

// ----- the sixteen `add`s -----

/// `doc_code_suggestions`: the provider's type checked, then `codeSuggestionExt.add decl`.
fn add_doc_code_suggestions(core: &mut CoreM<'_>, decl: Name, _stx: Syntax) -> R<()> {
    check_suggester(core, &decl, &["Lean", "Doc", "CodeSuggestion"])?;
    scoped_add(
        core,
        crate::lean_globals::lean::elab::doc_string::CODE_SUGGESTION_EXT
            .get()
            .clone(),
        decl.into_obj(),
    )
}

/// `builtin_doc_code_suggestions`: the provider's type checked, then `declareBuiltin decl
/// (mkApp2 (.const ``addBuiltinCodeSuggestion []) (toExpr decl) (.const decl []))`.
fn add_builtin_doc_code_suggestions(core: &mut CoreM<'_>, decl: Name, _stx: Syntax) -> R<()> {
    check_suggester(core, &decl, &["Lean", "Doc", "CodeSuggestion"])?;
    declare_builtin_pair(
        core,
        name(&["Lean", "Doc", "addBuiltinCodeSuggestion"]),
        decl.clone(),
        decl.clone(),
        decl,
    )
}

/// `doc_role`: meta checked, the role named, its wrapper generated, `docRoleExt.add (roleName,
/// wrapper)`, the docstring inherited.
fn add_doc_role(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    check_meta(core, &decl, "role")?;
    let role = target_name(core, &stx, "doc_role", decl.clone())?;
    let arg = LOption::some(tsyntax_array_of("inline"));
    let w = gen_wrapper(core, &decl, arg, inline_ret())?;
    scoped_add(
        core,
        crate::lean_globals::lean::elab::doc_string::DOC_ROLE_EXT
            .get()
            .clone(),
        pair(role, w.clone()),
    )?;
    inherit_doc_string(core, w, decl)
}

/// `builtin_doc_role`: the role named, its wrapper generated and declared as a builtin.
fn add_builtin_doc_role(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    let role = target_name(core, &stx, "builtin_doc_role", decl.clone())?;
    let arg = LOption::some(tsyntax_array_of("inline"));
    let w = gen_wrapper(core, &decl, arg, inline_ret())?;
    declare_builtin_expander(core, "addBuiltinDocRole", role, w, decl, &stx)
}

/// `doc_code_block`: meta checked, the block named, its wrapper generated, `docCodeBlockExt.add`,
/// the docstring inherited.
fn add_doc_code_block(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    check_meta(core, &decl, "code block")?;
    let block = target_name(core, &stx, "doc_code_block", decl.clone())?;
    let w = gen_wrapper(core, &decl, LOption::some(str_lit()), block_ret())?;
    scoped_add(
        core,
        crate::lean_globals::lean::elab::doc_string::DOC_CODE_BLOCK_EXT
            .get()
            .clone(),
        pair(block, w.clone()),
    )?;
    inherit_doc_string(core, w, decl)
}

/// `builtin_doc_code_block`.
fn add_builtin_doc_code_block(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    let block = target_name(core, &stx, "builtin_doc_code_block", decl.clone())?;
    let w = gen_wrapper(core, &decl, LOption::some(str_lit()), block_ret())?;
    declare_builtin_expander(core, "addBuiltinDocCodeBlock", block, w, decl, &stx)
}

/// `doc_code_block_suggestions`: the provider's type checked, then `codeBlockSuggestionExt.add
/// decl`.
fn add_doc_code_block_suggestions(core: &mut CoreM<'_>, decl: Name, _stx: Syntax) -> R<()> {
    check_suggester(core, &decl, &["Lean", "Doc", "CodeBlockSuggestion"])?;
    scoped_add(
        core,
        crate::lean_globals::lean::elab::doc_string::CODE_BLOCK_SUGGESTION_EXT
            .get()
            .clone(),
        decl.into_obj(),
    )
}

/// `builtin_doc_code_block_suggestions`.
fn add_builtin_doc_code_block_suggestions(core: &mut CoreM<'_>, decl: Name, _stx: Syntax) -> R<()> {
    check_suggester(core, &decl, &["Lean", "Doc", "CodeBlockSuggestion"])?;
    declare_builtin_pair(
        core,
        name(&["Lean", "Doc", "addBuiltinCodeBlockSuggestion"]),
        decl.clone(),
        decl.clone(),
        decl,
    )
}

/// `doc_directive`.
fn add_doc_directive(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    check_meta(core, &decl, "directive")?;
    let dir = target_name(core, &stx, "doc_directive", decl.clone())?;
    let arg = LOption::some(tsyntax_array_of("block"));
    let w = gen_wrapper(core, &decl, arg, block_ret())?;
    scoped_add(
        core,
        crate::lean_globals::lean::elab::doc_string::DOC_DIRECTIVE_EXT
            .get()
            .clone(),
        pair(dir, w.clone()),
    )?;
    inherit_doc_string(core, w, decl)
}

/// `builtin_doc_directive`.
fn add_builtin_doc_directive(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    let dir = target_name(core, &stx, "builtin_doc_directive", decl.clone())?;
    let arg = LOption::some(tsyntax_array_of("block"));
    let w = gen_wrapper(core, &decl, arg, block_ret())?;
    declare_builtin_expander(core, "addBuiltinDocDirective", dir, w, decl, &stx)
}

/// `doc_command`.
fn add_doc_command(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    check_meta(core, &decl, "command")?;
    let cmd = target_name(core, &stx, "doc_command", decl.clone())?;
    let w = gen_wrapper(core, &decl, LOption::none(), block_ret())?;
    scoped_add(
        core,
        crate::lean_globals::lean::elab::doc_string::DOC_COMMAND_EXT
            .get()
            .clone(),
        pair(cmd, w.clone()),
    )?;
    inherit_doc_string(core, w, decl)
}

/// `builtin_doc_command`.
fn add_builtin_doc_command(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    let cmd = target_name(core, &stx, "builtin_doc_command", decl.clone())?;
    let w = gen_wrapper(core, &decl, LOption::none(), block_ret())?;
    declare_builtin_expander(core, "addBuiltinDocCommand", cmd, w, decl, &stx)
}

/// `doc_inline_md`: meta checked, the renderer's wrapper, `docInlineMdExt.addEntry`.
fn add_doc_inline_md(core: &mut CoreM<'_>, decl: Name, _stx: Syntax) -> R<()> {
    check_meta(core, &decl, "inline Markdown renderer")?;
    let (key, w) = md_renderer_wrapper(core, &decl, true)?;
    let ext = crate::lean_globals::lean::doc_string::markdown::DOC_INLINE_MD_EXT
        .get()
        .clone();
    persistent_add(
        core,
        lean_types::lean::environment::PersistentEnvExtension::from_obj(ext.into_obj()),
        pair(key, w),
    )
}

/// `builtin_doc_inline_md`.
fn add_builtin_doc_inline_md(core: &mut CoreM<'_>, decl: Name, _stx: Syntax) -> R<()> {
    let (key, w) = md_renderer_wrapper(core, &decl, true)?;
    declare_builtin_pair(
        core,
        name(&["Lean", "Doc", "addBuiltinInlineMdRenderer"]),
        w.clone(),
        key,
        w,
    )
}

/// `doc_block_md`.
fn add_doc_block_md(core: &mut CoreM<'_>, decl: Name, _stx: Syntax) -> R<()> {
    check_meta(core, &decl, "block Markdown renderer")?;
    let (key, w) = md_renderer_wrapper(core, &decl, false)?;
    let ext = crate::lean_globals::lean::doc_string::markdown::DOC_BLOCK_MD_EXT
        .get()
        .clone();
    persistent_add(
        core,
        lean_types::lean::environment::PersistentEnvExtension::from_obj(ext.into_obj()),
        pair(key, w),
    )
}

/// `builtin_doc_block_md`.
fn add_builtin_doc_block_md(core: &mut CoreM<'_>, decl: Name, _stx: Syntax) -> R<()> {
    let (key, w) = md_renderer_wrapper(core, &decl, false)?;
    declare_builtin_pair(
        core,
        name(&["Lean", "Doc", "addBuiltinBlockMdRenderer"]),
        w.clone(),
        key,
        w,
    )
}

// ----- the attributes' closures, as aux ports -----

/// The compiled closures each `initFn` registers, as aux ports (their own `ports.txt` lines): the
/// `add` lambda (`initFn._lam_0` or `initFn._lam_1`) and the shared `erase` (`initFn._lam_1` of
/// the first attribute). Each takes the closed terms the compiler captured (unused here: the add
/// steps above build their own), then the attribute's arguments; the registered closures are paps
/// of their boxed symbols, so what an `initFn` stores is an ordinary Lean closure (an environment
/// snapshot compacts the attribute table: no Rust closure objects).
pub mod attr_lams {
    use super::*;

    type CoreRes = Result<Obj, Exception>;

    fn run(m: &mut CoreM<'_>, add: AddFn, decl: Obj, stx: Syntax) -> CoreRes {
        add(m, Name::from_obj(decl), stx).map(|()| Obj::boxed(0))
    }

    /// The suggestion attributes' `add`s with their three captures borrowed, then the declaration,
    /// the syntax (borrowed) and the kind.
    macro_rules! lams3_borrowed {
        ($($(#[$f_lean:meta])* $f:ident => $add:ident;)*) => {$(
            $(#[$f_lean])* pub fn $f(
                m: &mut CoreM<'_>,
                _c1: &Obj,
                _c2: &Obj,
                _c3: &Obj,
                decl: Obj,
                stx: &Obj,
                _kind: u8,
            ) -> CoreRes {
                run(m, super::$add, decl, Syntax::cast_ref(stx).clone())
            }
        )*};
    }

    /// The builtin suggestion attributes' `add`s: three captures (the first borrowed), then the
    /// declaration, the syntax (borrowed) and the kind.
    macro_rules! lams3_owned {
        ($($(#[$f_lean:meta])* $f:ident => $add:ident;)*) => {$(
            $(#[$f_lean])* pub fn $f(
                m: &mut CoreM<'_>,
                _c1: &Obj,
                _c2: Obj,
                _c3: Obj,
                decl: Obj,
                stx: &Obj,
                _kind: u8,
            ) -> CoreRes {
                run(m, super::$add, decl, Syntax::cast_ref(stx).clone())
            }
        )*};
    }

    /// The expander attributes' `add`s: six captures (the last borrowed), then the declaration,
    /// the syntax and the kind.
    macro_rules! lams6 {
        ($($(#[$f_lean:meta])* $f:ident => $add:ident;)*) => {$(
            #[allow(clippy::too_many_arguments)]
            $(#[$f_lean])* pub fn $f(
                m: &mut CoreM<'_>,
                _c1: Obj,
                _c2: Obj,
                _c3: Obj,
                _c4: Obj,
                _c5: Obj,
                _c6: &Obj,
                decl: Obj,
                stx: Obj,
                _kind: u8,
            ) -> CoreRes {
                run(m, super::$add, decl, Syntax::from_obj(stx))
            }
        )*};
    }

    lams3_borrowed! {
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_0._@.Lean.Elab.DocString.1913258924._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] doc_code_suggestions_lam_0 => add_doc_code_suggestions;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_0._@.Lean.Elab.DocString.3303397355._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] doc_code_block_suggestions_lam_0 => add_doc_code_block_suggestions;
    }

    lams3_owned! {
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_0._@.Lean.Elab.DocString.202337124._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] builtin_doc_code_suggestions_lam_0 => add_builtin_doc_code_suggestions;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_0._@.Lean.Elab.DocString.891821846._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] builtin_doc_code_block_suggestions_lam_0 => add_builtin_doc_code_block_suggestions;
    }

    lams6! {
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.1346352463._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] doc_role_lam_1 => add_doc_role;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.1159782169._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] builtin_doc_role_lam_1 => add_builtin_doc_role;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.3297654570._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] doc_code_block_lam_1 => add_doc_code_block;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.3816024403._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] builtin_doc_code_block_lam_1 => add_builtin_doc_code_block;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.1651598379._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] doc_directive_lam_1 => add_doc_directive;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.4206382855._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] builtin_doc_directive_lam_1 => add_builtin_doc_directive;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.567514881._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] doc_command_lam_1 => add_doc_command;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.3828486179._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] builtin_doc_command_lam_1 => add_builtin_doc_command;
    }

    /// `doc_inline_md`'s `add`: three captures, the declaration, the syntax (borrowed), the kind.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_0._@.Lean.Elab.DocString.2207032658._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn doc_inline_md_lam_0(
        m: &mut CoreM<'_>,
        _c1: Obj,
        _c2: Obj,
        _c3: Obj,
        decl: Obj,
        stx: &Obj,
        _kind: u8,
    ) -> CoreRes {
        run(m, add_doc_inline_md, decl, Syntax::cast_ref(stx).clone())
    }

    /// `doc_block_md`'s `add`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_0._@.Lean.Elab.DocString.6324635._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn doc_block_md_lam_0(
        m: &mut CoreM<'_>,
        _c1: Obj,
        _c2: Obj,
        _c3: Obj,
        decl: Obj,
        stx: &Obj,
        _kind: u8,
    ) -> CoreRes {
        run(m, add_doc_block_md, decl, Syntax::cast_ref(stx).clone())
    }

    /// `builtin_doc_inline_md`'s `add`: four captures, the declaration, the syntax (borrowed), the
    /// kind.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_0._@.Lean.Elab.DocString.647825297._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn builtin_doc_inline_md_lam_0(
        m: &mut CoreM<'_>,
        _c1: Obj,
        _c2: Obj,
        _c3: Obj,
        _c4: Obj,
        decl: Obj,
        stx: &Obj,
        _kind: u8,
    ) -> CoreRes {
        run(
            m,
            add_builtin_doc_inline_md,
            decl,
            Syntax::cast_ref(stx).clone(),
        )
    }

    /// `builtin_doc_block_md`'s `add`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_0._@.Lean.Elab.DocString.627192069._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn builtin_doc_block_md_lam_0(
        m: &mut CoreM<'_>,
        _c1: Obj,
        _c2: Obj,
        _c3: Obj,
        _c4: Obj,
        decl: Obj,
        stx: &Obj,
        _kind: u8,
    ) -> CoreRes {
        run(
            m,
            add_builtin_doc_block_md,
            decl,
            Syntax::cast_ref(stx).clone(),
        )
    }

    /// The `erase` every attribute here shares (`AttributeImpl`'s default): ``throwError
    /// m!"Attribute `[{attrName}]` cannot be erased"``.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.1913258924._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn erase_lam_1(m: &mut CoreM<'_>, attr_name: Obj, _decl: &Obj) -> CoreRes {
        use lean_types::lean::message::{MessageData, MessageDataApi as _};
        let s = |x: &str| {
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(x))
        };
        let msg = MessageData::compose(
            MessageData::compose(
                s("Attribute `["),
                crate::data::vocab::message::message_of_name(Name::from_obj(attr_name)),
            ),
            s("]` cannot be erased"),
        );
        crate::core::rt::monad_env::throw_error::<_, Obj>(m, msg)
    }
}

// ----- registration -----

type AddFn = fn(&mut CoreM<'_>, Name, Syntax) -> R<()>;

lean_obj::import! {
    pap fn erase_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_1913258924____hygCtx___hyg_2____boxed" / 5;
    pap fn doc_code_suggestions_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__0_00___x40_Lean_Elab_DocString_1913258924____hygCtx___hyg_2____boxed" / 9;
    pap fn builtin_doc_code_suggestions_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__0_00___x40_Lean_Elab_DocString_202337124____hygCtx___hyg_2____boxed" / 9;
    pap fn doc_role_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_1346352463____hygCtx___hyg_2____boxed" / 12;
    pap fn builtin_doc_role_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_1159782169____hygCtx___hyg_2____boxed" / 12;
    pap fn doc_code_block_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_3297654570____hygCtx___hyg_2____boxed" / 12;
    pap fn builtin_doc_code_block_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_3816024403____hygCtx___hyg_2____boxed" / 12;
    pap fn doc_code_block_suggestions_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__0_00___x40_Lean_Elab_DocString_3303397355____hygCtx___hyg_2____boxed" / 9;
    pap fn builtin_doc_code_block_suggestions_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__0_00___x40_Lean_Elab_DocString_891821846____hygCtx___hyg_2____boxed" / 9;
    pap fn doc_directive_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_1651598379____hygCtx___hyg_2____boxed" / 12;
    pap fn builtin_doc_directive_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_4206382855____hygCtx___hyg_2____boxed" / 12;
    pap fn doc_command_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_567514881____hygCtx___hyg_2____boxed" / 12;
    pap fn builtin_doc_command_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_3828486179____hygCtx___hyg_2____boxed" / 12;
    pap fn doc_inline_md_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__0_00___x40_Lean_Elab_DocString_2207032658____hygCtx___hyg_2____boxed" / 9;
    pap fn builtin_doc_inline_md_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__0_00___x40_Lean_Elab_DocString_647825297____hygCtx___hyg_2____boxed" / 10;
    pap fn doc_block_md_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__0_00___x40_Lean_Elab_DocString_6324635____hygCtx___hyg_2____boxed" / 9;
    pap fn builtin_doc_block_md_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__0_00___x40_Lean_Elab_DocString_627192069____hygCtx___hyg_2____boxed" / 10;
}

/// `registerBuiltinAttribute { ref := decl_name%, name, descr, applicationTime :=
/// .afterCompilation, add }` with `AttributeImpl`'s default `erase`; `ref` is the `initFn`'s own
/// name, `add` the pap of its compiled lambda over `captures` closed terms (placeholders: the
/// aux port builds its own).
fn register(
    hyg: u64,
    attr: &str,
    descr: &str,
    add: Closure,
    captures: usize,
) -> Result<Obj, IoError> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Elab", "DocString"],
        &["Lean", "Doc", "initFn"],
        hyg,
        2,
    );
    let attr_name = name(&[attr]);
    let core = AttributeImplCore::mk(
        r,
        attr_name.clone(),
        LString::new(descr),
        AttributeApplicationTime::AfterCompilation,
    );
    let add = add.into_apply((0..captures).map(|_| Obj::boxed(0)).collect());
    let erase = erase_pap().apply1(attr_name.into_obj());
    let attr = AttributeImpl::mk(core, add, erase);
    let attr = lean_obj::Shared::new(attr).into_inner();
    crate::env::attributes::register_builtin_attribute(attr).map(|_| Obj::boxed(0))
}

macro_rules! attr_init_fns {
    ($($(#[$f_lean:meta])* $f:ident = $hyg:literal, $attr:literal, $descr:literal, $pap:ident / $caps:literal;)*) => {$(
        #[doc = concat!("`builtin_initialize registerBuiltinAttribute { name := `", $attr, ", … }`.")]
        $(#[$f_lean])* pub fn $f() -> Result<Obj, IoError> {
            register($hyg, $attr, $descr, $pap(), $caps)
        }
    )*};
}

attr_init_fns! {
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.1913258924._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_code_suggestions = 1913258924, "doc_code_suggestions",
        "docstring code element suggestion provider", doc_code_suggestions_pap / 3;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.202337124._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_code_suggestions = 202337124, "builtin_doc_code_suggestions",
        "docstring code element suggestion provider", builtin_doc_code_suggestions_pap / 3;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.1346352463._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_role = 1346352463, "doc_role", "docstring role expander", doc_role_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.1159782169._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_role = 1159782169, "builtin_doc_role", "docstring role expander",
        builtin_doc_role_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.3297654570._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_code_block = 3297654570, "doc_code_block", "docstring code block expander",
        doc_code_block_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.3816024403._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_code_block = 3816024403, "builtin_doc_code_block",
        "docstring code block expander", builtin_doc_code_block_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.3303397355._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_code_block_suggestions = 3303397355, "doc_code_block_suggestions",
        "docstring code block suggestion provider", doc_code_block_suggestions_pap / 3;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.891821846._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_code_block_suggestions = 891821846, "builtin_doc_code_block_suggestions",
        "builtin docstring code block suggestion provider",
        builtin_doc_code_block_suggestions_pap / 3;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.1651598379._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_directive = 1651598379, "doc_directive", "docstring directive expander",
        doc_directive_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.4206382855._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_directive = 4206382855, "builtin_doc_directive",
        "docstring directive expander", builtin_doc_directive_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.567514881._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_command = 567514881, "doc_command", "docstring command expander",
        doc_command_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.3828486179._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_command = 3828486179, "builtin_doc_command",
        "builtin docstring command expander", builtin_doc_command_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.2207032658._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_inline_md = 2207032658, "doc_inline_md",
        "Markdown renderer for a docstring inline element of type `InlineMdRendererOf X`",
        doc_inline_md_pap / 3;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.647825297._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_inline_md = 647825297, "builtin_doc_inline_md",
        "builtin Markdown renderer for a docstring inline element", builtin_doc_inline_md_pap / 4;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.6324635._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_block_md = 6324635, "doc_block_md",
        "Markdown renderer for a docstring block element of type `BlockMdRendererOf X`",
        doc_block_md_pap / 3;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.627192069._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_block_md = 627192069, "builtin_doc_block_md",
        "builtin Markdown renderer for a docstring block element", builtin_doc_block_md_pap / 4;
}
