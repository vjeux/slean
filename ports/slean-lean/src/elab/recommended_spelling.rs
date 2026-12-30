//! Port of Lean v4.36.0's `src/Lean/Elab/RecommendedSpelling.lean` (Copyright Lean FRO, Apache
//! 2.0): the `recommended_spelling` command.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;

/// `recordExtraModUseFromDecl declName isMeta` at `CommandElabM` (syntax.rs's, through `liftCoreM`).
fn record_extra_mod_use_from_decl(
    m: &mut CommandM<'_>,
    decl: Name,
    is_meta: bool,
) -> Result<Obj, Exception> {
    crate::elab::syntax::es_imports::record_extra_mod_use_from_decl(m, decl, is_meta)
}

static K_RECOMMENDED_SPELLING: LeanLazy<Name> = LeanLazy::new(|| {
    crate::elab::quot::name(&["Lean", "Parser", "Command", "recommended_spelling"])
});
static K_DOC_COMMENT: LeanLazy<Name> =
    LeanLazy::new(|| crate::elab::quot::name(&["Lean", "Parser", "Command", "docComment"]));
static K_STR: LeanLazy<Name> = LeanLazy::new(|| crate::elab::quot::name(&["str"]));
static K_IDENT: LeanLazy<Name> = LeanLazy::new(|| crate::elab::quot::name(&["ident"]));

/// `elabRecommendedSpelling stx`: the recommended spelling of the notation, recorded for the
/// declarations it names (each resolved with its info tree entry and recorded as a module use).
#[lean_obj::builtin_command_elab(
    "Lean.Parser.Command.recommended_spelling",
    decl = "Lean.Elab.Term.Doc.elabRecommendedSpelling",
    lean_src = "Lean/Elab/RecommendedSpelling.lean:18"
)]
#[lean_obj::lean_export("Lean.Elab.Term.Doc.elabRecommendedSpelling", boxed)]
pub fn elab_recommended_spelling(m: &mut CommandM<'_>, stx: Syntax) -> Result<(), Exception> {
    use crate::elab::quot::{arg, is_none, is_of_kind, matches_null};
    use lean_types::OptionApi as _;
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::parser::term::doc::{RecommendedSpelling, RecommendedSpellingApi as _};
    let malformed = |m: &mut CommandM<'_>| {
        crate::core::rt::monad_env::throw_error::<_, ()>(
            m,
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "Malformed recommended spelling command",
            )),
        )
    };
    if !is_of_kind(&stx, K_RECOMMENDED_SPELLING.get()) {
        return malformed(m);
    }
    let d = arg(&stx, 0);
    let docs = if is_none(&d) {
        None
    } else if matches_null(&d, 1) && is_of_kind(&arg(&d, 0), K_DOC_COMMENT.get()) {
        Some(arg(&d, 0))
    } else {
        return malformed(m);
    };
    let spelling = arg(&stx, 2);
    if !is_of_kind(&spelling, K_STR.get()) {
        return malformed(m);
    }
    let notation = arg(&stx, 4);
    if !is_of_kind(&notation, K_STR.get()) {
        return malformed(m);
    }
    let decls = slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg(&stx, 7));
    if !decls.iter().all(|d| is_of_kind(d, K_IDENT.get())) {
        return malformed(m);
    }
    // let declNames ← liftTermElabM <| decls.mapM realizeGlobalConstNoOverloadWithInfo
    let x = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![decls.into_obj()],
        0,
        |m, caps, _| {
            (|| -> Result<Obj, Exception> {
                let decls = LArray::<Syntax>::cast_ref(&caps[0]);
                let mut names = Vec::with_capacity(decls.len());
                for d in decls.iter() {
                    names.push(
                        crate::elab::info_tree::main::realize_global_const_no_overload_with_info(
                            m.inner_mut().inner_mut(),
                            d,
                            None,
                        )?,
                    );
                }
                Ok(LArray::from_vec(names).into_obj())
            })()
            .map_err(|e| e.into_obj())
        },
    );
    let decl_names =
        LArray::<Name>::from_obj(crate::elab::command::lift_term_elab_m(m, x.into_obj())?);
    for n in decl_names.iter() {
        record_extra_mod_use_from_decl(m, n.clone(), false)?;
    }
    let rs = RecommendedSpelling::mk(
        slean_init::core_data::init::meta::defs::tsyntax_get_string(&TSyntax::from_obj(
            notation.into_obj(),
        )),
        slean_init::core_data::init::meta::defs::tsyntax_get_string(&TSyntax::from_obj(
            spelling.into_obj(),
        )),
        lean_types::Option::from_option(docs.map(|d| {
            slean_init::core_data::init::meta::defs::tsyntax_get_doc_string(&TSyntax::from_obj(
                d.into_obj(),
            ))
        })),
    );
    m.state().update(|s| {
        let env = s.env().clone();
        s.with_env(crate::parser::safe::term_doc::add_recommended_spelling(
            env, rs, decl_names,
        ))
    });
    Ok(())
}

/// `allRecommendedSpellings`: every recommended spelling, the imported modules' then this
/// module's exported ones (`recommendedSpellingExt`'s states read with the default `#[]`, the
/// extension's async mode and no async declaration).
#[lean_obj::lean_export("Lean.Elab.Term.Doc.allRecommendedSpellings", boxed, red_arg(x3 borrowed, void), red_arg_boxed)]
pub fn all_recommended_spellings(
    m: &mut lean_types::monad::MetaM<'_>,
) -> Result<LArray<lean_types::lean::parser::term::doc::RecommendedSpelling>, Exception> {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, OLeanEntriesApi as _, PersistentEnvExtensionApi as _,
        PersistentEnvExtensionStateApi as _,
    };
    use lean_types::lean::parser::term::doc::RecommendedSpelling;
    type Arr = LArray<RecommendedSpelling>;
    let env = {
        use lean_types::lean::core_m::StateApi as _;
        m.inner().with_state(|s| s.env().clone())
    };
    let ext = crate::lean_globals::lean::parser::term::doc::RECOMMENDED_SPELLING_EXT.get();
    let mode = ext.to_env_extension().async_mode().clone();
    let dflt = || lean_types::init::prelude::Inhabited::<Arr>::from_obj(Arr::new().into_obj());
    let inst: lean_types::init::prelude::Inhabited<
        lean_types::lean::environment::PersistentEnvExtensionState<RecommendedSpelling, Arr>,
    > = lean_obj::retype(
        crate::env::environment::inst_inhabited_persistent_env_extension_state(lean_obj::retype(
            dflt(),
        )),
    );
    let st = crate::core::rt::compat::env_ext_get_state_unsafe(
        &inst,
        ext.to_env_extension(),
        env.clone(),
        &mode,
        <Name as lean_types::init::prelude::NameApi>::anonymous(),
        false,
    );
    let s = crate::core::rt::compat::persistent_ext_get_state(
        dflt(),
        ext,
        env.clone(),
        &mode,
        <Name as lean_types::init::prelude::NameApi>::anonymous(),
        false,
    );
    let exported = lean_types::lean::environment::OLeanEntries::<Arr>::from_obj(
        Closure::from_obj(ext.export_entries_fn().clone())
            .into_apply(vec![env.into_obj(), s.into_obj()]),
    )
    .exported()
    .clone();
    // `all.flatMap id`
    let mut out: Vec<RecommendedSpelling> = Vec::new();
    for entries in st.imported_entries().iter() {
        let entries = crate::env::pack_read::built(lean_obj::retype(entries.clone()));
        out.extend(lean_obj::retype::<_, Arr>(entries).iter().cloned());
    }
    out.extend(exported.iter().cloned());
    Ok(LArray::from_vec(out))
}
