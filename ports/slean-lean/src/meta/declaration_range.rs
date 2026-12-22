//! Declaration ranges (Lean v4.36.0's `src/Lean/Elab/DeclarationRange.lean`:
//! `getDeclarationRange?`, `addDeclarationRangesFromSyntax`, `addDeclarationRangesForBuiltin`;
//! `src/Lean/DeclarationRange.lean`: `addDeclarationRanges`; Copyright Microsoft Corporation,
//! Apache 2.0), run directly on each monad's environment and file map ([`DeclRangeM`]).

use lean_types::lean::exception::Exception;
use lean_types::monad::{CoreM, MetaM};

/// `addDeclarationRangesFromSyntax declName rangeStx selectionRangeStx` at `MetaM`.
pub fn add_declaration_ranges_from_syntax_meta(
    m: &mut MetaM<'_>,
    decl_name: lean_types::init::prelude::Name,
    range_stx: &lean_types::init::prelude::Syntax,
    selection_range_stx: lean_types::init::prelude::Syntax,
) -> Result<(), Exception> {
    add_declaration_ranges_from_syntax(m, decl_name, range_stx, &selection_range_stx);
    Ok(())
}

/// `addDeclarationRangesForBuiltin declName modsStx declStx` at `MetaM`.
pub fn add_declaration_ranges_for_builtin_meta(
    m: &mut MetaM<'_>,
    decl_name: lean_types::init::prelude::Name,
    mods_stx: lean_types::init::prelude::TSyntax,
    decl_stx: lean_types::init::prelude::Syntax,
) -> Result<(), Exception> {
    add_declaration_ranges_for_builtin(
        m,
        decl_name,
        lean_types::init::prelude::Syntax::from_obj(mods_stx.into_obj()),
        decl_stx,
    );
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Declaration ranges (Lean/Elab/DeclarationRange.lean's `getDeclarationRange?`,
// `addDeclarationRangesFromSyntax`, `addDeclarationRangesForBuiltin`; Lean/DeclarationRange.lean's
// `addDeclarationRanges`) over each monad's `MonadEnv` and `MonadFileMap`.

/// The environment and file map the declaration-range declarations read and write.
pub trait DeclRangeM {
    /// `getEnv`.
    fn decl_range_env(&mut self) -> lean_types::lean::environment::LeanEnvironment;
    /// `modifyEnv fun _ => env` (each monad's: MetaM's also clears its caches).
    fn decl_range_set_env(&mut self, env: lean_types::lean::environment::LeanEnvironment);
    /// `getFileMap`.
    fn decl_range_file_map(&mut self) -> lean_types::lean::data::position::FileMap;
}

impl DeclRangeM for CoreM<'_> {
    fn decl_range_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        use lean_types::lean::core_m::StateApi as _;
        self.with_state(|s| s.env().clone())
    }
    fn decl_range_set_env(&mut self, env: lean_types::lean::environment::LeanEnvironment) {
        crate::core::rt::core_m::CoreOps::modify_env(self, |_| env);
    }
    fn decl_range_file_map(&mut self) -> lean_types::lean::data::position::FileMap {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.ctx().to_cold().file_map().clone()
    }
}

impl DeclRangeM for MetaM<'_> {
    fn decl_range_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        self.inner_mut().decl_range_env()
    }
    fn decl_range_set_env(&mut self, env: lean_types::lean::environment::LeanEnvironment) {
        crate::meta::imports::meta_modify_env(self, |_| env);
    }
    fn decl_range_file_map(&mut self) -> lean_types::lean::data::position::FileMap {
        self.inner_mut().decl_range_file_map()
    }
}

/// `getDeclarationRange? stx`: the range of `stx` in the file, if it has one.
pub fn get_declaration_range_q<M: DeclRangeM>(
    m: &mut M,
    stx: &lean_types::init::prelude::Syntax,
) -> lean_types::Option<lean_types::lean::data::declaration_range::DeclarationRange> {
    use lean_types::OptionApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    let Some(range) = crate::data::vocab::syntax::get_range_q(stx, false)
        .get()
        .cloned()
    else {
        return lean_types::Option::none();
    };
    let file_map = m.decl_range_file_map();
    lean_types::Option::some(crate::data::data::lsp_utf16::of_string_positions(
        file_map,
        range.start(),
        range.stop(),
    ))
}

/// `addDeclarationRanges declName declRanges`: the first ranges recorded for a name stay.
pub fn add_declaration_ranges<M: DeclRangeM>(
    m: &mut M,
    decl_name: lean_types::init::prelude::Name,
    ranges: lean_types::lean::data::declaration_range::DeclarationRanges,
) {
    use lean_types::init::prelude::NameApi as _;
    use lean_types::lean::environment::AsyncModeApi as _;
    if lean_types::externs::init::prelude::name_beq(
        &decl_name,
        &lean_types::init::prelude::Name::anonymous(),
    ) {
        return;
    }
    let env = m.decl_range_env();
    let ext = crate::lean_globals::lean::declaration_range::DECL_RANGE_EXT.get();
    let default = lean_types::init::prelude::Inhabited::from_obj(
        crate::lean_globals::lean::data::declaration_range::INST_INHABITED_DECLARATION_RANGES_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    if crate::core::rt::compat::map_ext_contains(
        default,
        ext,
        env.clone(),
        decl_name.clone(),
        &lean_types::lean::environment::AsyncMode::local(),
    ) {
        return;
    }
    let env = crate::core::rt::compat::map_ext_insert(ext.clone(), env, decl_name, ranges, false);
    m.decl_range_set_env(env);
}

/// `addDeclarationRangesFromSyntax declName rangeStx selectionRangeStx`: nothing when `rangeStx`
/// has no range (partial syntax); the selection range defaults to the range.
pub fn add_declaration_ranges_from_syntax<M: DeclRangeM>(
    m: &mut M,
    decl_name: lean_types::init::prelude::Name,
    range_stx: &lean_types::init::prelude::Syntax,
    selection_range_stx: &lean_types::init::prelude::Syntax,
) {
    use lean_types::OptionApi as _;
    use lean_types::lean::data::declaration_range::{DeclarationRanges, DeclarationRangesApi as _};
    let Some(range) = get_declaration_range_q(m, range_stx).get().cloned() else {
        return;
    };
    let selection = get_declaration_range_q(m, selection_range_stx)
        .get()
        .cloned()
        .unwrap_or_else(|| range.clone());
    add_declaration_ranges(m, decl_name, DeclarationRanges::mk(range, selection));
}

/// `addDeclarationRangesForBuiltin declName modsStx declStx`: nothing for `example`; the
/// modifiers and the declaration's range, its name's (or keyword's) as the selection range
/// (`getDeclarationSelectionRef`).
pub fn add_declaration_ranges_for_builtin<M: DeclRangeM>(
    m: &mut M,
    decl_name: lean_types::init::prelude::Name,
    mods_stx: lean_types::init::prelude::Syntax,
    decl_stx: lean_types::init::prelude::Syntax,
) {
    let example = slean_init::core_data::init::prelude::name_mk_str4(
        lean_obj::LString::new("Lean"),
        lean_obj::LString::new("Parser"),
        lean_obj::LString::new("Command"),
        lean_obj::LString::new("example"),
    );
    if lean_types::externs::init::prelude::name_beq(
        &slean_init::core_data::init::prelude::syntax_get_kind(decl_stx.clone()),
        &example,
    ) {
        return;
    }
    let stx = slean_init::core_data::init::prelude::mk_null_node(lean_obj::LArray::from_vec(vec![
        mods_stx,
        decl_stx.clone(),
    ]));
    let sel = crate::elab::declaration_range::get_declaration_selection_ref(decl_stx);
    add_declaration_ranges_from_syntax(m, decl_name, &stx, &sel);
}
