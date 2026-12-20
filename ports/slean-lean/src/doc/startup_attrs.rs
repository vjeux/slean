//! Startup code of `Lean.Elab.DocString` (src/Lean/Elab/DocString.lean, Copyright Lean FRO, LLC,
//! Apache 2.0), continued: the `initFn`s of its sixteen `builtin_initialize registerBuiltinAttribute`
//! blocks (the docstring extension attributes), with the lambdas their closures run (`initFn._lam_1`s,
//! the builtin Markdown forms' `_lam_0`s, the shared "cannot be erased" `initFn._lam_2`) as aux
//! ports.
//!
//! Each `add` runs as the source's: the elaboration step (`checkSuggester`, `genWrapper`,
//! `mkMdRendererWrapper`, all Rust in `elab::doc_string`) under `TermElabM.run {} {}` and
//! `MetaM.run {} {}` from the attribute's `CoreM`, then the extension entry
//! (`ScopedEnvExtension.add` / `PersistentEnvExtension.addEntry`) or the builtin declaration
//! (`declareBuiltin`). What an `initFn` registers is made persistent-safe first
//! (`lean_obj::Shared`).

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::environment::WriteLogApi as _;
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
        crate::env::typed::persistent_ext_add_entry(
            ext,
            env,
            b,
            &mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        )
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

/// The builtin form's tail: `addDeclarationRangesFromSyntax wrapper stx; declareBuiltin target
/// (mkApp3 (.const adder []) (toExpr target) (toExpr wrapper) (.const wrapper []));
/// declareBuiltinDocStringAndRanges wrapper`.
fn declare_builtin_expander(
    core: &mut CoreM<'_>,
    adder: &str,
    target: Name,
    wrapper: Name,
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

fn gen_wrapper(
    core: &mut CoreM<'_>,
    decl: &Name,
    arg_ty: LOption<Expr>,
    ret: Expr,
    view: LOption<lean_types::Prod<Expr, Name>>,
) -> R<Name> {
    let d = decl.clone();
    run_term(core, move |t| {
        crate::doc::elab::doc_string::gen_wrapper(t, d, arg_ty, ret, view)
    })
}

fn check_suggester(core: &mut CoreM<'_>, decl: &Name, content: Expr, suggestion: Expr) -> R<Name> {
    let d = decl.clone();
    run_term(core, move |t| {
        crate::doc::elab::doc_string::check_suggester(t, d, content, suggestion)
    })
}

fn md_renderer_wrapper(core: &mut CoreM<'_>, decl: &Name, is_inline: bool) -> R<(Name, Name)> {
    use lean_types::ProdApi as _;
    let d = decl.clone();
    let p = run_meta(core, move |m| {
        crate::doc::elab::doc_string::mk_md_renderer_wrapper(m, d, is_inline)
    })?;
    Ok((p.fst().clone(), p.snd().clone()))
}

mod specs {
    pub use crate::doc::elab::doc_string::constants::{
        code_block_view_spec, command_view_spec, directive_view_spec, role_view_spec,
    };
}

// ----- the sixteen `add`s -----

/// `doc_code_suggestions`: the suggester checked, then `codeSuggestionExt.add name`.
fn add_doc_code_suggestions(core: &mut CoreM<'_>, decl: Name, _stx: Syntax) -> R<()> {
    let n = check_suggester(
        core,
        &decl,
        konst(&["Lean", "Doc", "VersoCode"], vec![]),
        konst(&["Lean", "Doc", "CodeSuggestion"], vec![]),
    )?;
    scoped_add(
        core,
        crate::lean_globals::lean::elab::doc_string::CODE_SUGGESTION_EXT
            .get()
            .clone(),
        n.into_obj(),
    )
}

/// `builtin_doc_code_suggestions`: the suggester checked, then `declareBuiltin decl
/// (mkApp2 (.const addBuiltinCodeSuggester []) (toExpr decl) (.const name []))`.
fn add_builtin_doc_code_suggestions(core: &mut CoreM<'_>, decl: Name, _stx: Syntax) -> R<()> {
    let n = check_suggester(
        core,
        &decl,
        konst(&["Lean", "Doc", "VersoCode"], vec![]),
        konst(&["Lean", "Doc", "CodeSuggestion"], vec![]),
    )?;
    declare_builtin_pair(
        core,
        name(&["Lean", "Doc", "addBuiltinCodeSuggester"]),
        decl.clone(),
        decl,
        n,
    )
}

/// `doc_role`: meta checked, the role named, its wrapper generated, `docRoleExt.add (roleName,
/// wrapper)`.
fn add_doc_role(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    check_meta(core, &decl, "role")?;
    let role = target_name(core, &stx, "doc_role", decl.clone())?;
    let arg = crate::doc::elab::doc_string::t_syntax_array_of_cat(name(&[
        "Lean", "Doc", "Parser", "inline",
    ]));
    let w = gen_wrapper(
        core,
        &decl,
        LOption::some(arg),
        inline_ret(),
        specs::role_view_spec(),
    )?;
    scoped_add(
        core,
        crate::lean_globals::lean::elab::doc_string::DOC_ROLE_EXT
            .get()
            .clone(),
        pair(role, w),
    )
}

/// `builtin_doc_role`: the role named, its wrapper generated and declared as a builtin.
fn add_builtin_doc_role(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    let role = target_name(core, &stx, "builtin_doc_role", decl.clone())?;
    let arg = crate::doc::elab::doc_string::t_syntax_array_of_cat(name(&[
        "Lean", "Doc", "Parser", "inline",
    ]));
    let w = gen_wrapper(
        core,
        &decl,
        LOption::some(arg),
        inline_ret(),
        specs::role_view_spec(),
    )?;
    declare_builtin_expander(core, "addBuiltinRoleExpander", role, w, &stx)
}

/// `doc_code_block`: meta checked, the block named, its wrapper generated, `docCodeBlockExt.add`.
fn add_doc_code_block(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    check_meta(core, &decl, "code block")?;
    let block = target_name(core, &stx, "doc_code_block", decl.clone())?;
    let w = gen_wrapper(
        core,
        &decl,
        LOption::some(konst(&["Lean", "Doc", "VersoCodeBlock"], vec![])),
        block_ret(),
        specs::code_block_view_spec(),
    )?;
    scoped_add(
        core,
        crate::lean_globals::lean::elab::doc_string::DOC_CODE_BLOCK_EXT
            .get()
            .clone(),
        pair(block, w),
    )
}

/// `builtin_doc_code_block`.
fn add_builtin_doc_code_block(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    let block = target_name(core, &stx, "builtin_doc_code_block", decl.clone())?;
    let w = gen_wrapper(
        core,
        &decl,
        LOption::some(konst(&["Lean", "Doc", "VersoCodeBlock"], vec![])),
        block_ret(),
        specs::code_block_view_spec(),
    )?;
    declare_builtin_expander(core, "addBuiltinCodeBlockExpander", block, w, &stx)
}

/// `doc_code_block_suggestions`: `codeBlockSuggestionExt.add name`.
fn add_doc_code_block_suggestions(core: &mut CoreM<'_>, decl: Name, _stx: Syntax) -> R<()> {
    let n = check_suggester(
        core,
        &decl,
        konst(&["Lean", "Doc", "VersoCodeBlock"], vec![]),
        konst(&["Lean", "Doc", "CodeBlockSuggestion"], vec![]),
    )?;
    scoped_add(
        core,
        crate::lean_globals::lean::elab::doc_string::CODE_BLOCK_SUGGESTION_EXT
            .get()
            .clone(),
        n.into_obj(),
    )
}

/// `builtin_doc_code_block_suggestions`.
fn add_builtin_doc_code_block_suggestions(core: &mut CoreM<'_>, decl: Name, _stx: Syntax) -> R<()> {
    let n = check_suggester(
        core,
        &decl,
        konst(&["Lean", "Doc", "VersoCodeBlock"], vec![]),
        konst(&["Lean", "Doc", "CodeBlockSuggestion"], vec![]),
    )?;
    declare_builtin_pair(
        core,
        name(&["Lean", "Doc", "addBuiltinCodeBlockSuggester"]),
        decl.clone(),
        decl,
        n,
    )
}

/// `doc_directive`.
fn add_doc_directive(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    check_meta(core, &decl, "directive")?;
    let dir = target_name(core, &stx, "doc_directive", decl.clone())?;
    let arg = crate::doc::elab::doc_string::t_syntax_array_of_cat(name(&[
        "Lean", "Doc", "Parser", "block",
    ]));
    let w = gen_wrapper(
        core,
        &decl,
        LOption::some(arg),
        block_ret(),
        specs::directive_view_spec(),
    )?;
    scoped_add(
        core,
        crate::lean_globals::lean::elab::doc_string::DOC_DIRECTIVE_EXT
            .get()
            .clone(),
        pair(dir, w),
    )
}

/// `builtin_doc_directive`.
fn add_builtin_doc_directive(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    let dir = target_name(core, &stx, "builtin_doc_directive", decl.clone())?;
    let arg = crate::doc::elab::doc_string::t_syntax_array_of_cat(name(&[
        "Lean", "Doc", "Parser", "block",
    ]));
    let w = gen_wrapper(
        core,
        &decl,
        LOption::some(arg),
        block_ret(),
        specs::directive_view_spec(),
    )?;
    declare_builtin_expander(core, "addBuiltinDirectiveExpander", dir, w, &stx)
}

/// `doc_command`.
fn add_doc_command(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    check_meta(core, &decl, "command")?;
    let cmd = target_name(core, &stx, "doc_command", decl.clone())?;
    let w = gen_wrapper(
        core,
        &decl,
        LOption::none(),
        block_ret(),
        specs::command_view_spec(),
    )?;
    scoped_add(
        core,
        crate::lean_globals::lean::elab::doc_string::DOC_COMMAND_EXT
            .get()
            .clone(),
        pair(cmd, w),
    )
}

/// `builtin_doc_command`.
fn add_builtin_doc_command(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    let cmd = target_name(core, &stx, "builtin_doc_command", decl.clone())?;
    let w = gen_wrapper(
        core,
        &decl,
        LOption::none(),
        block_ret(),
        specs::command_view_spec(),
    )?;
    declare_builtin_expander(core, "addBuiltinCommandExpander", cmd, w, &stx)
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
/// `add` lambda (`initFn._lam_1`, the builtin Markdown forms' `_lam_0`) and the shared `erase`
/// (`initFn._lam_2` of the first attribute). Each takes the closed terms the compiler captured
/// (unused here: the add steps above build their own), then the attribute's arguments; the
/// registered closures are paps of their boxed symbols, so what an `initFn` stores is an ordinary
/// Lean closure (an environment snapshot compacts the attribute table: no Rust closure objects).
pub mod attr_lams {
    use super::*;

    type CoreRes = Result<Obj, Exception>;

    fn run(m: &mut CoreM<'_>, add: AddFn, decl: Obj, stx: Syntax) -> CoreRes {
        add(m, Name::from_obj(decl), stx).map(|()| Obj::boxed(0))
    }

    /// The suggestion attributes' `add`s: five captures, then the declaration, the syntax
    /// (borrowed) and the kind.
    macro_rules! lams5 {
        ($($(#[$f_lean:meta])* $f:ident => $add:ident;)*) => {$(
            #[allow(clippy::too_many_arguments)]
            $(#[$f_lean])* pub fn $f(
                m: &mut CoreM<'_>,
                _c1: Obj,
                _c2: Obj,
                _c3: Obj,
                _c4: Obj,
                _c5: Obj,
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

    lams5! {
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.406435892._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] doc_code_suggestions_lam_1 => add_doc_code_suggestions;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.3012667787._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] builtin_doc_code_suggestions_lam_1 => add_builtin_doc_code_suggestions;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.3302344128._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] doc_code_block_suggestions_lam_1 => add_doc_code_block_suggestions;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.117358691._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] builtin_doc_code_block_suggestions_lam_1 => add_builtin_doc_code_block_suggestions;
    }

    lams6! {
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.2433914457._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] doc_role_lam_1 => add_doc_role;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.1425945125._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] builtin_doc_role_lam_1 => add_builtin_doc_role;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.4079295832._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] doc_code_block_lam_1 => add_doc_code_block;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.1743325469._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] builtin_doc_code_block_lam_1 => add_builtin_doc_code_block;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.1190586923._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] doc_directive_lam_1 => add_doc_directive;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.4071728719._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] builtin_doc_directive_lam_1 => add_builtin_doc_directive;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.470231149._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] doc_command_lam_1 => add_doc_command;
        #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.239944653._hygCtx._hyg.2", via = "Lean.Core.CoreM", boxed)] builtin_doc_command_lam_1 => add_builtin_doc_command;
    }

    /// `doc_inline_md`'s `add`: three captures, the declaration, the syntax (borrowed), the kind.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.2207032658._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn doc_inline_md_lam_1(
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
        "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_1._@.Lean.Elab.DocString.6324635._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn doc_block_md_lam_1(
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
        "_private.Lean.Elab.DocString.0.Lean.Doc.initFn._lam_2._@.Lean.Elab.DocString.406435892._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn erase_lam_2(m: &mut CoreM<'_>, attr_name: Obj, _decl: &Obj) -> CoreRes {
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
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__2_00___x40_Lean_Elab_DocString_406435892____hygCtx___hyg_2____boxed" / 5;
    pap fn doc_code_suggestions_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_406435892____hygCtx___hyg_2____boxed" / 11;
}

lean_obj::import! {
    pap fn builtin_doc_code_suggestions_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_3012667787____hygCtx___hyg_2____boxed" / 11;
    pap fn doc_role_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_2433914457____hygCtx___hyg_2____boxed" / 12;
    pap fn builtin_doc_role_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_1425945125____hygCtx___hyg_2____boxed" / 12;
    pap fn doc_code_block_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_4079295832____hygCtx___hyg_2____boxed" / 12;
    pap fn builtin_doc_code_block_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_1743325469____hygCtx___hyg_2____boxed" / 12;
    pap fn doc_code_block_suggestions_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_3302344128____hygCtx___hyg_2____boxed" / 11;
    pap fn builtin_doc_code_block_suggestions_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_117358691____hygCtx___hyg_2____boxed" / 11;
    pap fn doc_directive_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_1190586923____hygCtx___hyg_2____boxed" / 12;
    pap fn builtin_doc_directive_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_4071728719____hygCtx___hyg_2____boxed" / 12;
    pap fn doc_command_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_470231149____hygCtx___hyg_2____boxed" / 12;
    pap fn builtin_doc_command_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_239944653____hygCtx___hyg_2____boxed" / 12;
    pap fn doc_inline_md_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_2207032658____hygCtx___hyg_2____boxed" / 9;
    pap fn builtin_doc_inline_md_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__0_00___x40_Lean_Elab_DocString_647825297____hygCtx___hyg_2____boxed" / 10;
    pap fn doc_block_md_pap() -> Closure =
        "l___private_Lean_Elab_DocString_0__Lean_Doc_initFn___lam__1_00___x40_Lean_Elab_DocString_6324635____hygCtx___hyg_2____boxed" / 9;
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
    let add = add.apply((0..captures).map(|_| Obj::boxed(0)).collect());
    let erase = erase_pap().apply1(attr_name.into_obj());
    let attr = AttributeImpl::mk(
        core,
        add,
        erase,
        crate::env::attributes::default_forwarded_attrs(),
    );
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
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.406435892._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_code_suggestions = 406435892, "doc_code_suggestions",
        "docstring code element suggestion provider", doc_code_suggestions_pap / 5;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.3012667787._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_code_suggestions = 3012667787, "builtin_doc_code_suggestions",
        "docstring code element suggestion provider", builtin_doc_code_suggestions_pap / 5;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.2433914457._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_role = 2433914457, "doc_role", "docstring role expander", doc_role_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.1425945125._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_role = 1425945125, "builtin_doc_role", "docstring role expander",
        builtin_doc_role_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.4079295832._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_code_block = 4079295832, "doc_code_block", "docstring code block expander",
        doc_code_block_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.1743325469._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_code_block = 1743325469, "builtin_doc_code_block",
        "docstring code block expander", builtin_doc_code_block_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.3302344128._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_code_block_suggestions = 3302344128, "doc_code_block_suggestions",
        "docstring code block suggestion provider", doc_code_block_suggestions_pap / 5;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.117358691._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_code_block_suggestions = 117358691, "builtin_doc_code_block_suggestions",
        "builtin docstring code block suggestion provider",
        builtin_doc_code_block_suggestions_pap / 5;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.1190586923._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_directive = 1190586923, "doc_directive", "docstring directive expander",
        doc_directive_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.4071728719._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_directive = 4071728719, "builtin_doc_directive",
        "docstring directive expander", builtin_doc_directive_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.470231149._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_doc_command = 470231149, "doc_command", "docstring command expander",
        doc_command_pap / 6;
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.239944653._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_builtin_doc_command = 239944653, "builtin_doc_command",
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
