//! Startup code of `Lean.Elab.DocString` (src/Lean/Elab/DocString.lean, Copyright Lean FRO, LLC,
//! Apache 2.0), continued: the `initFn`s of its sixteen `builtin_initialize registerBuiltinAttribute`
//! blocks (the docstring extension attributes), each attribute's `add` and `erase` written in Rust
//! (the compiled originals close over lambdas of this module: `initFn._lam_1`s and the shared
//! "cannot be erased" `initFn._lam_2`).
//!
//! Each `add` runs as the source's: the elaboration step (`checkSuggester`, `genWrapper`,
//! `mkMdRendererWrapper`, all Rust in `elab::doc_string`) under `TermElabM.run {} {}` and
//! `MetaM.run {} {}` from the attribute's `CoreM`, then the extension entry
//! (`ScopedEnvExtension.add` / `PersistentEnvExtension.addEntry`) or the builtin declaration
//! (`declareBuiltin`). What an `initFn` registers is made persistent-safe first
//! (`lean_obj::Shared`).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::monad::{CoreM, MetaM, TermM};
use lean_types::prelude::*;

type IoError = lean_types::init::system::io_error::Error;
type R<T> = Result<T, Exception>;
type LOption<T> = lean_types::Option<T>;

/// A name from its components.
fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

fn konst(parts: &[&str], levels: Vec<lean_types::lean::level::Level>) -> Expr {
    Expr::r#const(name(parts), lean_types::List::from_vec(levels))
}

fn level0() -> lean_types::lean::level::Level {
    lean_calls::lean::level::of_nat(&Nat::small(0))
}

/// `toExpr n` for a name (`instToExprName`'s `Name.toExprAux`).
fn to_expr_name(n: Name) -> Expr {
    lean_calls::lean::to_expr::name_to_expr_aux(n)
}

// ----- `x |>.run {} {}` from `CoreM` -----

/// An empty `PersistentHashMap` (the same object whatever its key and value types).
fn empty_phm<T: Value>() -> T {
    use lean_containers::phash_map::PersistentHashMapExt as _;
    let m: lean_types::lean::data::persistent_hash_map::PersistentHashMap<Nat, Obj> =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty();
    T::from_obj(m.into_obj())
}

/// The empty `Std.TreeMap`/`TreeSet` (`Impl.leaf`, the second constructor).
fn leaf() -> Obj {
    Obj::boxed(1)
}

/// `Meta.Context`'s `{}`.
fn default_meta_context() -> lean_types::lean::meta::basic::Context {
    use lean_types::init::meta_types::{EtaStructMode, TransparencyMode};
    use lean_types::lean::meta::basic::{
        Config, ConfigApi as _, ConfigWithKey, ConfigWithKeyApi as _, Context, ContextApi as _,
        ProjReductionKind,
    };
    let config = Config::mk(
        false,
        false,
        false,
        false,
        false,
        true,
        true,
        false,
        true,
        TransparencyMode::from_repr(1),
        EtaStructMode::from_repr(0),
        true,
        true,
        true,
        ProjReductionKind::from_repr(2),
        true,
        true,
        true,
        true,
        false,
    );
    let key = lean_calls::lean::meta::basic::to_key(&config);
    Context::mk(
        ConfigWithKey::mk(config, key),
        false,
        lean_types::lean_std::data::tree_set::basic::TreeSet::from_obj(leaf()),
        lean_calls::lean::local_context::EMPTY.get().clone(),
        LArray::new(),
        LOption::none(),
        Nat::small(0),
        LOption::none(),
        false,
        false,
        true,
    )
}

/// `Meta.State`'s `{}`.
fn default_meta_state() -> lean_types::lean::meta::basic::State {
    use lean_containers::persistent_array::PersistentArrayExt as _;
    use lean_types::lean::meta::basic::{
        Cache, CacheApi as _, Diagnostics, DiagnosticsApi as _, State, StateApi as _,
    };
    let mctx = lean_types::lean::metavar_context::MetavarContext::from_obj(
        lean_calls::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
            .get()
            .clone()
            .into_obj(),
    );
    State::mk(
        mctx,
        Cache::mk(
            empty_phm(),
            empty_phm(),
            empty_phm(),
            empty_phm(),
            empty_phm(),
            empty_phm(),
        ),
        lean_types::lean_std::data::tree_set::basic::TreeSet::from_obj(leaf()),
        lean_types::lean::data::persistent_array::PersistentArray::empty(),
        Diagnostics::mk(
            empty_phm(),
            empty_phm(),
            empty_phm(),
            empty_phm(),
            empty_phm(),
        ),
    )
}

/// `Term.Context`'s `{}`.
fn default_term_context() -> lean_types::lean::elab::term::term_elab_m::Context {
    use lean_types::lean::elab::term::term_elab_m::{Context, ContextApi as _};
    let never = Closure::from_fn_with(Vec::new(), 1, |_, _| Obj::boxed(0));
    Context::mk(
        LOption::none(),
        lean_types::List::nil(),
        true,
        true,
        LOption::none(),
        never.into_obj(),
        leaf(),
        leaf(),
        true,
        true,
        false,
        false,
        false,
        false,
        LOption::none(),
        true,
        false,
        true,
        LArray::new(),
    )
}

/// `Term.State`'s `{}`.
fn default_term_state() -> lean_types::lean::elab::term::term_elab_m::TermState {
    use lean_types::lean::elab::term::term_elab_m::{TermState, TermStateApi as _};
    TermState::mk(
        lean_types::List::nil(),
        leaf(),
        lean_types::List::nil(),
        lean_types::List::nil(),
        lean_types::List::nil(),
        leaf(),
        lean_types::List::nil(),
    )
}

/// `x.run' {} {}` for a `MetaM` computation, from `CoreM`.
fn run_meta<T>(core: &mut CoreM<'_>, f: impl FnOnce(&mut MetaM<'_>) -> R<T>) -> R<T> {
    use lean_obj::monad::MonadHandle as _;
    let (r, _) = lean_obj::monad::Layer::run(
        &default_meta_context(),
        default_meta_state(),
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
        let cfg = slean_elab::config::set_elab_config(lean_calls::lean::meta::basic::config(&mctx));
        let mctx = mctx.with_keyed_config(lean_calls::lean::meta::basic::to_config_with_key(cfg));
        m.with_ctx(&mctx, |m| {
            let (r, _) = lean_obj::monad::Layer::run(
                &default_term_context(),
                default_term_state(),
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
    use lean_calls::init::prelude::get_arg;
    let simple = name(&["Lean", "Parser", "Attr", "simple"]);
    if lean_calls::init::prelude::is_of_kind(stx.clone(), &simple)
        && lean_calls::init::prelude::matches_ident(&get_arg(stx, &Nat::small(0)), &name(&[kind]))
    {
        let arg = get_arg(stx, &Nat::small(1));
        if lean_calls::init::prelude::matches_null(arg.clone(), &Nat::small(1)) {
            let x = get_arg(&arg, &Nat::small(0));
            return lean_calls::lean::elab::info_tree::main::realize_global_const_no_overload_with_info(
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
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use slean_core::rt::CoreOps as _;
    let ns = core.ctx().to_cold().curr_namespace().clone();
    let ext =
        lean_types::lean::scoped_env_extension::ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(ext);
    core.modify_env(|env| lean_calls::lean::scoped_env_extension::add_core(env, ext, b, 0, ns));
    Ok(())
}

/// `modifyEnv fun env => ext.addEntry env b` for a persistent extension (its own async mode, no
/// async declaration, the default write log).
fn persistent_add(
    core: &mut CoreM<'_>,
    ext: lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>,
    b: Obj,
) -> R<()> {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use slean_core::rt::CoreOps as _;
    let mode = ext.to_env_extension().async_mode().clone();
    core.modify_env(|env| {
        lean_calls::lean::environment::add_entry(
            ext,
            env,
            b,
            &mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::from_obj(Obj::boxed(0)),
        )
    });
    Ok(())
}

/// `addDeclarationRangesFromSyntax decl stx` at `CoreM` (the generic declaration on `CoreM`'s
/// dictionaries).
fn add_declaration_ranges_from_syntax(core: &mut CoreM<'_>, decl: Name, stx: &Syntax) -> R<()> {
    use lean_types::lean::log::MonadLogApi as _;
    let fm = lean_calls::lean::core_m::INST_MONAD_LOG_CORE_M
        .get()
        .to_monad_file_map()
        .clone();
    let action = lean_calls::lean::elab::declaration_range::add_declaration_ranges_from_syntax::<Obj>(
        lean_calls::lean::core_m::INST_MONAD_CORE_M.get().clone(),
        lean_calls::lean::core_m::INST_MONAD_ENV_CORE_M
            .get()
            .clone(),
        fm,
        decl,
        stx,
        lean_types::init::prelude::Syntax::missing(),
    );
    Closure::cast_ref(&action)
        .call(core, Vec::new())
        .map(|_| ())
        .map_err(Exception::from_obj)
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
    lean_calls::lean::compiler::init_attr::declare_builtin(core, target, value)?;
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
    lean_calls::lean::compiler::init_attr::declare_builtin(core, for_decl, e)?;
    Ok(())
}

fn check_meta(core: &mut CoreM<'_>, decl: &Name, kind: &str) -> R<()> {
    crate::elab::doc_string::check_doc_ext_meta(core, decl.clone(), LString::new(kind))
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
        crate::elab::doc_string::gen_wrapper(t, d, arg_ty, ret, view)
    })
}

fn check_suggester(core: &mut CoreM<'_>, decl: &Name, content: Expr, suggestion: Expr) -> R<Name> {
    let d = decl.clone();
    run_term(core, move |t| {
        crate::elab::doc_string::check_suggester(t, d, content, suggestion)
    })
}

fn md_renderer_wrapper(core: &mut CoreM<'_>, decl: &Name, is_inline: bool) -> R<(Name, Name)> {
    use lean_types::ProdApi as _;
    let d = decl.clone();
    let p = run_meta(core, move |m| {
        crate::elab::doc_string::mk_md_renderer_wrapper(m, d, is_inline)
    })?;
    Ok((p.fst().clone(), p.snd().clone()))
}

mod specs {
    pub use crate::elab::doc_string::constants::{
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
        lean_calls::lean::elab::doc_string::CODE_SUGGESTION_EXT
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
    let arg =
        crate::elab::doc_string::t_syntax_array_of_cat(name(&["Lean", "Doc", "Parser", "inline"]));
    let w = gen_wrapper(
        core,
        &decl,
        LOption::some(arg),
        inline_ret(),
        specs::role_view_spec(),
    )?;
    scoped_add(
        core,
        lean_calls::lean::elab::doc_string::DOC_ROLE_EXT
            .get()
            .clone(),
        pair(role, w),
    )
}

/// `builtin_doc_role`: the role named, its wrapper generated and declared as a builtin.
fn add_builtin_doc_role(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    let role = target_name(core, &stx, "builtin_doc_role", decl.clone())?;
    let arg =
        crate::elab::doc_string::t_syntax_array_of_cat(name(&["Lean", "Doc", "Parser", "inline"]));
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
        lean_calls::lean::elab::doc_string::DOC_CODE_BLOCK_EXT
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
        lean_calls::lean::elab::doc_string::CODE_BLOCK_SUGGESTION_EXT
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
    let arg =
        crate::elab::doc_string::t_syntax_array_of_cat(name(&["Lean", "Doc", "Parser", "block"]));
    let w = gen_wrapper(
        core,
        &decl,
        LOption::some(arg),
        block_ret(),
        specs::directive_view_spec(),
    )?;
    scoped_add(
        core,
        lean_calls::lean::elab::doc_string::DOC_DIRECTIVE_EXT
            .get()
            .clone(),
        pair(dir, w),
    )
}

/// `builtin_doc_directive`.
fn add_builtin_doc_directive(core: &mut CoreM<'_>, decl: Name, stx: Syntax) -> R<()> {
    let dir = target_name(core, &stx, "builtin_doc_directive", decl.clone())?;
    let arg =
        crate::elab::doc_string::t_syntax_array_of_cat(name(&["Lean", "Doc", "Parser", "block"]));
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
        lean_calls::lean::elab::doc_string::DOC_COMMAND_EXT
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
    let ext = lean_calls::lean::doc_string::markdown::DOC_INLINE_MD_EXT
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
    let ext = lean_calls::lean::doc_string::markdown::DOC_BLOCK_MD_EXT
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

// ----- registration -----

type AddFn = fn(&mut CoreM<'_>, Name, Syntax) -> R<()>;

/// `registerBuiltinAttribute { ref := decl_name%, name, descr, applicationTime :=
/// .afterCompilation, add }`, its `erase` `AttributeImpl`'s default (``throwError "Attribute
/// `[{name}]` cannot be erased"``); `ref` is the `initFn`'s own name.
fn register(hyg: u64, attr: &str, descr: &str, add: AddFn) -> Result<Obj, IoError> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    use lean_types::monad::CoreFamily;
    let r = slean_core::rt::names::hygienic_private_name(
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
    let add = Closure::from_monadic_fn_with::<CoreFamily>(Vec::new(), 3, move |m, _, args| {
        let mut args = args.into_iter();
        let decl = Name::from_obj(args.next().expect("decl"));
        let stx = Syntax::from_obj(args.next().expect("stx"));
        add(m, decl, stx)
            .map(|()| Obj::boxed(0))
            .map_err(Value::into_obj)
    });
    let erase =
        Closure::from_monadic_fn_with::<CoreFamily>(vec![attr_name.into_obj()], 1, |m, caps, _| {
            use lean_types::lean::message::{MessageData, MessageDataApi as _};
            let s = |x: &str| lean_calls::lean::message::string_to_message_data(LString::new(x));
            let msg = MessageData::compose(
                MessageData::compose(
                    s("Attribute `["),
                    lean_calls::lean::message::of_name(Name::cast_ref(&caps[0]).clone()),
                ),
                s("]` cannot be erased"),
            );
            slean_core::rt::monad_env::throw_error::<_, Obj>(m, msg).map_err(Value::into_obj)
        });
    let attr = AttributeImpl::mk(core, add.into_obj(), erase.into_obj());
    let attr = lean_obj::Shared::new(attr).into_inner();
    lean_calls::lean::attributes::register_builtin_attribute(attr).map(|_| Obj::boxed(0))
}

macro_rules! attr_init_fns {
    ($($f:ident = $hyg:literal, $attr:literal, $descr:literal, $add:ident;)*) => {$(
        #[doc = concat!("`builtin_initialize registerBuiltinAttribute { name := `", $attr, ", … }`.")]
        pub fn $f() -> Result<Obj, IoError> {
            register($hyg, $attr, $descr, $add)
        }
    )*};
}

attr_init_fns! {
    init_fn_doc_code_suggestions = 406435892, "doc_code_suggestions",
        "docstring code element suggestion provider", add_doc_code_suggestions;
    init_fn_builtin_doc_code_suggestions = 3012667787, "builtin_doc_code_suggestions",
        "docstring code element suggestion provider", add_builtin_doc_code_suggestions;
    init_fn_doc_role = 2433914457, "doc_role", "docstring role expander", add_doc_role;
    init_fn_builtin_doc_role = 1425945125, "builtin_doc_role", "docstring role expander",
        add_builtin_doc_role;
    init_fn_doc_code_block = 4079295832, "doc_code_block", "docstring code block expander",
        add_doc_code_block;
    init_fn_builtin_doc_code_block = 1743325469, "builtin_doc_code_block",
        "docstring code block expander", add_builtin_doc_code_block;
    init_fn_doc_code_block_suggestions = 3302344128, "doc_code_block_suggestions",
        "docstring code block suggestion provider", add_doc_code_block_suggestions;
    init_fn_builtin_doc_code_block_suggestions = 117358691, "builtin_doc_code_block_suggestions",
        "builtin docstring code block suggestion provider", add_builtin_doc_code_block_suggestions;
    init_fn_doc_directive = 1190586923, "doc_directive", "docstring directive expander",
        add_doc_directive;
    init_fn_builtin_doc_directive = 4071728719, "builtin_doc_directive",
        "docstring directive expander", add_builtin_doc_directive;
    init_fn_doc_command = 470231149, "doc_command", "docstring command expander", add_doc_command;
    init_fn_builtin_doc_command = 239944653, "builtin_doc_command",
        "builtin docstring command expander", add_builtin_doc_command;
    init_fn_doc_inline_md = 2207032658, "doc_inline_md",
        "Markdown renderer for a docstring inline element of type `InlineMdRendererOf X`",
        add_doc_inline_md;
    init_fn_builtin_doc_inline_md = 647825297, "builtin_doc_inline_md",
        "builtin Markdown renderer for a docstring inline element", add_builtin_doc_inline_md;
    init_fn_doc_block_md = 6324635, "doc_block_md",
        "Markdown renderer for a docstring block element of type `BlockMdRendererOf X`",
        add_doc_block_md;
    init_fn_builtin_doc_block_md = 627192069, "builtin_doc_block_md",
        "builtin Markdown renderer for a docstring block element", add_builtin_doc_block_md;
}
