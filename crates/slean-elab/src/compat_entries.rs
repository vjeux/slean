//! Multi-version C-ABI compatibility entry trampolines for `slean-elab` (spec 036 FR2, FR4).
//!
//! Referenced only from `crates/slean-elab/ports-compat.txt` on non-default Lean versions.

#![forbid(unsafe_code)]

slean_version::if_lt_4_36! {
    use lean_obj::{LArray, Nat};
    use lean_types::init::prelude::{Name, NameApi as _, SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _};
    use lean_types::init::system::cancel_token::CancelToken;
    use lean_types::init::system::promise::Promise;
    use lean_types::lean::elab::command::State as CommandState;
    use lean_types::lean::elab::pre_definition::basic::PreDefinition;
    use lean_types::lean::exception::Exception;
    use lean_types::lean::language::basic::{DynamicSnapshot, SnapshotBundle};
    use lean_types::lean::language::lean::LeanProcessingContext;
    use lean_types::lean::language::lean::types::CommandParsedSnapshot;
    use lean_types::lean::local_context::LocalContext;
    use lean_types::lean::metavar_context::LocalInstance;
    use lean_types::lean::parser::module::ModuleParserState;
    use lean_types::monad::{CommandM, TermM};
    use lean_types::{List, ListApi as _, Option as LOption, Prod};

    type CommandResult<T> = Result<T, Exception>;
    type TermResult<T> = Result<T, Exception>;
    type DocCtx = Prod<LocalContext, LArray<LocalInstance>>;

    pub fn elab_choice_aux(
        m: &mut CommandM<'_>,
        alts: &LArray<Syntax>,
        i: Nat,
    ) -> CommandResult<()> {
        let choice_stx = Syntax::node(SourceInfo::none(), Name::anonymous(), alts.clone());
        crate::builtin_command::elab_choice_aux(m, choice_stx, i)
    }

    pub fn elab_choice(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
        crate::builtin_command::elab_choice(m, stx.clone())
    }

    slean_version::if_lt_4_37! {
    pub fn elab_deprecated_syntax(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
        crate::builtin_command::elab_deprecated_syntax(m, stx.clone())
    }
    }

    pub fn run_linters_async(
        m: &mut CommandM<'_>,
        stx: Syntax,
        cmds: LArray<Syntax>,
    ) -> CommandResult<()> {
        crate::command_linters::entries::run_linters_async(m, stx.clone())?;
        if slean_parser::safe::entries2::is_terminal_command(stx) {
            crate::command_linters::run_module_linters_async(m, cmds)?;
        }
        Ok(())
    }

    pub fn elab_command_top_level(
        m: &mut CommandM<'_>,
        stx: Syntax,
        cmds: LArray<Syntax>,
    ) -> CommandResult<()> {
        crate::command::elab_command_top_level(m, stx.clone())?;
        if slean_parser::safe::entries2::is_terminal_command(stx) {
            crate::command_linters::run_module_linters_async(m, cmds)?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub fn add_non_rec_aux(
        m: &mut TermM<'_>,
        doc_ctx: DocCtx,
        pre_def: PreDefinition,
        compile: bool,
        all: List<Name>,
        apply_attr_after_compilation: bool,
        cache_proofs: bool,
        cleanup_value: bool,
        is_recursive: bool,
    ) -> TermResult<()> {
        crate::pre_definition::basic::add_non_rec_aux(
            m,
            doc_ctx,
            pre_def,
            compile,
            all,
            apply_attr_after_compilation,
            cache_proofs,
            cleanup_value,
            is_recursive,
            true,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn add_non_rec(
        m: &mut TermM<'_>,
        doc_ctx: DocCtx,
        pre_def: PreDefinition,
        apply_attr_after_compilation: bool,
        all: List<Name>,
        cache_proofs: bool,
        cleanup_value: bool,
        is_recursive: bool,
    ) -> TermResult<()> {
        crate::pre_definition::basic::add_non_rec(
            m,
            doc_ctx,
            pre_def,
            apply_attr_after_compilation,
            all,
            cache_proofs,
            cleanup_value,
            is_recursive,
            true,
        )
    }

    fn cmds_array_to_rev_list(cmds: LArray<Syntax>) -> List<Syntax> {
        let mut v: Vec<Syntax> = cmds.iter().cloned().collect();
        v.reverse();
        List::from_vec(v)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn process_parse_cmd(
        old_q: LOption<CommandParsedSnapshot>,
        parser_state: ModuleParserState,
        cmd_state: CommandState,
        cmd_parsed_promise: Promise<CommandParsedSnapshot>,
        has_error: bool,
        cancel_tk: CancelToken,
        cmds: LArray<Syntax>,
        ctx: &LeanProcessingContext,
    ) {
        crate::language::lean::main::process_parse_cmd(
            old_q,
            parser_state,
            cmd_state,
            cmd_parsed_promise,
            has_error,
            cancel_tk,
            cmds_array_to_rev_list(cmds),
            ctx,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn process_do_elab(
        stx: Syntax,
        cmds: LArray<Syntax>,
        cmd_state: CommandState,
        begin_pos: lean_types::init::prelude::PosRaw,
        snap: SnapshotBundle<DynamicSnapshot>,
        cancel_tk: CancelToken,
        ctx: &LeanProcessingContext,
    ) -> CommandState {
        crate::language::lean::main::process_do_elab(
            stx,
            cmds_array_to_rev_list(cmds),
            cmd_state,
            begin_pos,
            snap,
            cancel_tk,
            ctx,
        )
    }
}
