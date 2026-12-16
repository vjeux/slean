//! Multi-version C-ABI compatibility entry trampolines for `slean-doc` (spec 036 FR2, FR4).
//!
//! Referenced only from `crates/slean-doc/ports-compat.txt` on non-default Lean versions.

#![forbid(unsafe_code)]

slean_version::if_lt_4_36! {
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Obj, Value as _};
    use lean_types::init::prelude::{
        Monad, Name, Syntax, TSyntax, TSyntaxApi as _,
    };
    use lean_types::lean::data::options::MonadOptions;
    use lean_types::lean::data::position::{FileMap, MonadFileMap};
    use lean_types::lean::doc_string::add::VersoDocResult;
    use lean_types::lean::doc_string::deferred_check::DeferredCheck;
    use lean_types::lean::doc_string::extension::ElabInline;
    use lean_types::lean::doc_string::types::Inline;
    use lean_types::lean::elab::doc_string::builtin::scopes::DocScope;
    use lean_types::lean::environment::MonadEnv;
    use lean_types::lean::exception::{Exception, MonadError};
    use lean_types::lean::expr::Expr;
    use lean_types::lean::log::MonadLog;
    use lean_types::lean::resolve_name::MonadResolveName;
    use lean_types::monad::{CoreFamily, CoreM, DocM, TermM};
    use lean_types::{Option as LOption, OptionApi as _, Prod};

    type R<T> = Result<T, Exception>;
    type Inl = Inline<ElabInline>;

    /// `Lean.parseVersoDocString` in <= v4.35 was polymorphic over `[Monad m] ...`; at runtime
    /// `CoreM` is the sole monad called through our compiled bridge.
    #[allow(clippy::too_many_arguments)]
    pub fn parse_verso_doc_string(
        _inst_monad: Monad<Obj>,
        _inst_file_map: MonadFileMap<Obj>,
        _inst_error: MonadError<Obj>,
        _inst_env: MonadEnv<Obj>,
        _inst_opts: MonadOptions<Obj>,
        _inst_log: MonadLog<Obj>,
        _inst_resolve: MonadResolveName<Obj>,
        doc_comment: TSyntax,
    ) -> Obj {
        Closure::from_monadic_fn_with::<CoreFamily>(vec![doc_comment.into_obj()], 0, |core, caps, _| {
            crate::doc::doc_string::add::parse_verso_doc_string(core, TSyntax::cast_ref(&caps[0]))
                .map(|o| o.into_obj())
                .map_err(|e| e.into_obj())
        })
        .into_obj()
    }

    /// `Lean.reportVersoParseFailure` in <= v4.35 was polymorphic over `[Monad m] ...`.
    #[allow(clippy::too_many_arguments)]
    pub fn report_verso_parse_failure(
        _inst_monad: Monad<Obj>,
        _inst_file_map: MonadFileMap<Obj>,
        _inst_error: &MonadError<Obj>,
        _inst_env: MonadEnv<Obj>,
        _inst_opts: MonadOptions<Obj>,
        _inst_log: MonadLog<Obj>,
        _inst_resolve: MonadResolveName<Obj>,
        parse_failure: &Syntax,
    ) -> Obj {
        Closure::from_monadic_fn_with::<CoreFamily>(
            vec![parse_failure.clone().into_obj()],
            0,
            |core, caps, _| {
                let doc = TSyntax::mk(Syntax::cast_ref(&caps[0]).clone());
                crate::doc::doc_string::add::parse_verso_doc_string(core, &doc)
                    .map(|_| Obj::boxed(0))
                    .map_err(|e| e.into_obj())
            },
        )
        .into_obj()
    }

    pub fn exec_verso_blocks_entry(
        t: &mut TermM<'_>,
        decl_name: Name,
        binders: Syntax,
        blocks: LArray<Syntax>,
        file_map_q: LOption<FileMap>,
    ) -> R<VersoDocResult> {
        crate::doc::doc_string::add::exec_verso_blocks_entry(
            t,
            decl_name,
            binders,
            blocks.into_obj(),
            file_map_q,
        )
    }

    pub fn verso_doc_string(
        t: &mut TermM<'_>,
        decl_name: Name,
        binders: Syntax,
        doc_comment: TSyntax,
    ) -> R<VersoDocResult> {
        crate::doc::doc_string::add::verso_doc_string(t, decl_name, binders, &doc_comment)
    }

    pub fn add_verso_doc_string(
        t: &mut TermM<'_>,
        decl_name: Name,
        binders: Syntax,
        doc_comment: TSyntax,
    ) -> R<()> {
        crate::doc::doc_string::add::add_verso_doc_string(t, decl_name, binders, &doc_comment)
    }

    pub fn as_named(stx: Syntax) -> LOption<Prod<TSyntax, TSyntax>> {
        crate::doc::elab::doc_string::as_named(TSyntax::mk(stx))
    }

    pub fn gen_wrapper(
        t: &mut TermM<'_>,
        decl_name: Name,
        arg_type: LOption<Expr>,
        ret_type: Expr,
    ) -> R<Name> {
        crate::doc::elab::doc_string::gen_wrapper(t, decl_name, arg_type, ret_type, LOption::none())
    }

    pub fn get_conv_tactic(m: &mut DocM<'_>, tok: &TSyntax) -> R<Name> {
        let text = crate::parser::safe::doc_syntax::entries::get_verso_code(tok);
        crate::doc::elab::doc_string::builtin::get_conv_tactic(m, tok.raw(), text)
    }

    pub fn with_scope_entry(core: &mut CoreM<'_>, c: &DeferredCheck, act: Obj) -> R<Obj> {
        crate::doc::elab::doc_string::builtin::postponed::with_scope_entry(core, c.clone(), act)
    }

    pub fn name(
        m: &mut DocM<'_>,
        full: LOption<TSyntax>,
        scope: DocScope,
        xs: &Obj,
    ) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::name(m, full, scope, xs.clone())
    }

    pub fn module(m: &mut DocM<'_>, checked: u8, xs: &Obj) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::module(m, checked, xs.clone())
    }

    pub fn syntax_cat(m: &mut DocM<'_>, xs: &Obj) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::syntax_cat(m, xs.clone())
    }

    pub fn syntax(m: &mut DocM<'_>, cat: TSyntax, xs: &Obj) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::syntax(m, cat, xs.clone())
    }

    pub fn given(
        m: &mut DocM<'_>,
        ty_q: &LOption<TSyntax>,
        show: u8,
        used: u8,
        xs: &Obj,
    ) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::given(m, ty_q, show, used, xs.clone())
    }

    pub fn given_instance(m: &mut DocM<'_>, show: u8, xs: &Obj) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::given_instance(m, show, xs.clone())
    }

    pub fn lit(m: &mut DocM<'_>, xs: &Obj) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::lit(m, xs.clone())
    }

    pub fn conv(m: &mut DocM<'_>, xs: &Obj) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::conv(m, xs.clone())
    }

    pub fn attr(m: &mut DocM<'_>, xs: &Obj) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::attr(m, xs.clone())
    }

    pub fn tactic(m: &mut DocM<'_>, conv: u8, xs: &Obj) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::tactic(m, conv, xs.clone())
    }

    pub fn lean_role(m: &mut DocM<'_>, ty_q: LOption<TSyntax>, xs: &Obj) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::lean_role(m, ty_q, xs.clone())
    }

    pub fn option(m: &mut DocM<'_>, xs: &Obj) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::option(m, xs.clone())
    }

    pub fn assert(m: &mut DocM<'_>, xs: &Obj) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::assert(m, xs.clone())
    }

    pub fn kw(m: &mut DocM<'_>, of: &TSyntax, in_stx: TSyntax, xs: &Obj) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::keywords::kw(m, of, in_stx, xs.clone())
    }

    pub fn kw_q(m: &mut DocM<'_>, of: &TSyntax, in_stx: TSyntax, xs: &Obj) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::keywords::kw_q(m, of, in_stx, xs.clone())
    }

    pub fn kw_bang(
        m: &mut DocM<'_>,
        of: LOption<TSyntax>,
        scope: DocScope,
        xs: &Obj,
    ) -> R<Inl> {
        crate::doc::elab::doc_string::builtin::keywords::kw_bang(m, of, scope, xs.clone())
    }

    macro_rules! get_args_trampoline {
        ($($fn_name:ident),* $(,)?) => {
            $(
                pub fn $fn_name(
                    m: &mut DocM<'_>,
                    xs: &Obj,
                    args: LArray<TSyntax>,
                ) -> R<Prod<Inl, LArray<TSyntax>>> {
                    crate::doc::elab::doc_string::builtin::get_args::$fn_name(m, xs.clone(), args)
                }
            )*
        };
    }

    get_args_trampoline!(
        assert_get_args,
        attr_get_args,
        conv_get_args,
        given_instance_get_args,
        given_get_args,
        lean_role_get_args,
        lit_get_args,
        module_get_args,
        name_get_args,
        option_get_args,
        syntax_cat_get_args,
        syntax_get_args,
        tactic_get_args,
        kw_get_args,
        kw_q_get_args,
        kw_bang_get_args,
    );
}
