//! Port of Lake's `Lake.DSL.Config` (`src/lake/Lake/DSL/Config.lean`): the term elaborators of
//! `__name__`, `__dir__` and `get_config? key`, which read the package name, directory and options
//! the Lakefile is elaborated with from their environment extensions. Lake code is not under a
//! heartbeat budget.

#![forbid(unsafe_code)]

use super::decl_util::package_decl_name;
use super::package::{mk_c_app, name_ext_state_of, quote_from, quote_nat};
use super::quote::{self, Quot, name};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as Opt;
use lean_types::init::prelude::{Name, NameApi, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::TermM;

lean_obj::global! {
    pub static DIR_EXT: Obj = "l_Lake_dirExt";
    pub static OPTS_EXT: Obj = "l_Lake_optsExt";
}

lean_obj::import! {
    /// `elabTerm stx expectedType? catchExPostpone implicitLambda` as a `TermElabM` action
    pap fn elab_term_pap(stx: Syntax, expected: Obj, catch_ex_postpone: Obj, implicit_lambda: Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Term_elabTerm___boxed" / 11;
    /// `Lean.Elab.Term.tryPostponeIfNoneOrMVar`
    pub(crate) fn try_postpone_if_none_or_mvar(m: &mut TermM<'_>, e: Obj) -> Result<Obj, Exception> = "l_Lean_Elab_Term_tryPostponeIfNoneOrMVar"(e, m..6);
}

type R<T> = Result<T, Exception>;

/// The environment of a `TermElabM` computation.
fn term_env(m: &mut TermM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    use lean_types::lean::core_m::StateApi;
    m.inner().inner().with_state(|s| s.env().clone())
}

/// A quotation's context in `TermElabM`: the reference's info, the main module and the current
/// macro scope of the `CoreM` context.
pub(crate) fn term_quot(m: &mut TermM<'_>) -> Quot {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let core = m.inner().inner().ctx().clone();
    let cold = core.to_cold();
    Quot::new(
        core.r#ref(),
        cold.quot_context().clone(),
        cold.curr_macro_scope().clone(),
    )
}

/// `withMacroExpansion stx exp <| elabTerm exp expectedType?`.
fn elab_expansion(m: &mut TermM<'_>, stx: Syntax, exp: Syntax, expected: Obj) -> R<Expr> {
    let t = Obj::boxed(1);
    let x = elab_term_pap(exp.clone(), expected, t.clone(), t);
    with_macro_expansion(m, stx, exp, x.into_obj()).map(Expr::from_obj)
}

/// `mkCIdentFrom ref c` (not canonical).
fn mk_c_ident_from(r: &Syntax, c: &str) -> Syntax {
    Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_c_ident_from(r, name(c), false).into_obj(),
    )
}

/// `Syntax.mkApp f args`.
fn mk_app(f: Syntax, args: Vec<Syntax>) -> Syntax {
    let app = slean_init::core_data::init::meta::defs::syntax_mk_app(
        lean_types::init::prelude::TSyntax::from_obj(f.into_obj()),
        LArray::from_vec(args).into_obj(),
    );
    Syntax::from_obj(app.into_obj())
}

/// `Syntax.mkStrLit s info`.
fn mk_str_lit(s: LString, info: lean_types::init::prelude::SourceInfo) -> Syntax {
    Syntax::from_obj(slean_init::core_data::init::meta::defs::syntax_mk_str_lit(s, info).into_obj())
}

/// `_private.Lake.DSL.Config.0.Lake.DSL.elabNameConst` (`@[builtin_term_elab nameConst]`):
/// `__name__` as `Name.num` of the package's name (or the `origName` of the package declaration
/// when it has none) and its workspace index.
#[lean_obj::builtin_term_elab(
    "Lake.DSL.nameConst",
    decl = "_private.Lake.DSL.Config.0.Lake.DSL.elabNameConst",
    lean_src = "Lake/DSL/Config.lean:18"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Config.0.Lake.DSL.elabNameConst", boxed)]
pub fn elab_name_const(m: &mut TermM<'_>, stx: Syntax, expected: Opt<Expr>) -> R<Expr> {
    let expected = expected.into_obj();
    let env = term_env(m);
    if !slean_lean::env::environment::contains(env.clone(), package_decl_name(), true) {
        let msg = slean_lean::data::vocab::message_format::string_to_message_data_port(
            LString::new("`__name__` can only be used after the `package` declaration"),
        );
        return slean_lean::elab::term::term_elab_m::throw_error_spec(m, msg)
            .map(|_| unreachable!("throwError returns no value"));
    }
    let (idx, pkg_name) = name_ext_state_of(env);
    let name_stx = if pkg_name.as_obj().unbox() == Some(0) {
        let n = Name::str(package_decl_name(), LString::new("origName"));
        Syntax::from_obj(slean_init::core_data::init::meta::defs::mk_ident(n).into_obj())
    } else {
        quote_from(&stx, pkg_name)
    };
    let exp = mk_c_app("Lean.Name.num", vec![name_stx, quote_nat(&idx)]);
    elab_expansion(m, stx, exp, expected)
}

/// `_private.Lake.DSL.Config.0.Lake.DSL.elabDirConst` (`@[builtin_term_elab dirConst]`):
/// `__dir__` as the package directory (`System.FilePath.mk "…"`), or `id dummyDir` outside a
/// Lakefile elaboration.
#[lean_obj::builtin_term_elab(
    "Lake.DSL.dirConst",
    decl = "_private.Lake.DSL.Config.0.Lake.DSL.elabDirConst",
    lean_src = "Lake/DSL/Config.lean:36"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Config.0.Lake.DSL.elabDirConst", boxed)]
pub fn elab_dir_const(m: &mut TermM<'_>, stx: Syntax, expected: Opt<Expr>) -> R<Expr> {
    let expected = expected.into_obj();
    let env = term_env(m);
    let dir: Obj = ext_state_or_none(DIR_EXT.get(), env);
    let exp = match dir.ctor().filter(|c| c.tag() == 1) {
        Some(c) => {
            let s = LString::cast_ref(c.field(0)).clone();
            let lit = mk_str_lit(
                s,
                slean_init::core_data::init::prelude::source_info_from_ref(&stx, false),
            );
            mk_app(mk_c_ident_from(&stx, "System.FilePath.mk"), vec![lit])
        }
        None => mk_app(
            mk_c_ident_from(&stx, "id"),
            vec![mk_c_ident_from(&stx, "Lake.DSL.dummyDir")],
        ),
    };
    elab_expansion(m, stx, exp, expected)
}

/// `ext.getState env` of an extension whose default state is `none`.
fn ext_state_or_none(ext: &Obj, env: lean_types::lean::environment::LeanEnvironment) -> Obj {
    let mode = ext.ctor().expect("an EnvExtension").field(2).clone();
    let none = Obj::boxed(0);
    slean_lean::env::environment::get_state_unsafe(
        lean_types::init::prelude::Inhabited::cast_ref(&none),
        lean_types::lean::environment::EnvExtension::cast_ref(ext),
        env,
        lean_types::lean::environment::AsyncMode::cast_ref(&mode),
        Name::anonymous(),
        false,
    )
}

/// The namespaces the hygienic parenthesis of `(none : Option String)` records.
const CONFIG_OPEN: &[&str] = &["Lake.DSL", "Lean.Elab.Term", "Lean.Elab", "Lean"];

/// `quote n` of a name: `` `n `` when its parts need no escaping, else the `Name.mkStr…` term.
pub(crate) fn quote_name(n: Name) -> Syntax {
    let parts: Obj = slean_init::core_data::init::meta::defs::get_escaped_name_parts_q(
        {
            use lean_types::ListApi;
            lean_types::List::nil()
        },
        n.clone(),
    )
    .into_obj();
    match parts.ctor().filter(|c| c.tag() == 1) {
        Some(c) => {
            let parts = lean_types::List::<LString>::cast_ref(c.field(0)).clone();
            // `"`" ++ ".".intercalate parts`
            use lean_types::ListApi;
            let joined: Vec<String> = parts.iter().map(|s| s.as_str().to_string()).collect();
            let lit = format!("`{}", joined.join("."));
            let name_lit = slean_init::core_data::init::meta::defs::syntax_mk_name_lit(
                LString::new(&lit),
                quote::none_info(),
            );
            quote::mk_node(
                &name("Lean.Parser.Term.quotedName"),
                vec![Syntax::from_obj(name_lit.into_obj())],
            )
        }
        None => {
            Syntax::from_obj(slean_init::core_data::init::meta::defs::quote_name_mk(n).into_obj())
        }
    }
}

/// `_private.Lake.DSL.Config.0.Lake.DSL.elabGetConfig` (`@[builtin_term_elab getConfig]`):
/// `get_config? key` as `some "value"` of the Lakefile's option `key`, `(none : Option String)`
/// when it is unset, or `dummyGetConfig? key` outside a Lakefile elaboration.
#[lean_obj::builtin_term_elab(
    "Lake.DSL.getConfig",
    decl = "_private.Lake.DSL.Config.0.Lake.DSL.elabGetConfig",
    lean_src = "Lake/DSL/Config.lean:53"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Config.0.Lake.DSL.elabGetConfig", boxed)]
pub fn elab_get_config(m: &mut TermM<'_>, stx: Syntax, expected: Opt<Expr>) -> R<Expr> {
    let expected = expected.into_obj();
    try_postpone_if_none_or_mvar(m, expected.clone())?;
    if !quote::is_of_kind(&stx, &name("Lake.DSL.getConfig")) {
        // `throwUnsupportedSyntax`
        use lean_types::lean::data::kv_map::{KVMap, KVMapApi};
        use lean_types::lean::exception::ExceptionApi;
        return Err(Exception::internal(
            slean_lean::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID
                .get()
                .clone(),
            KVMap::mk({
                use lean_types::ListApi;
                lean_types::List::nil()
            }),
        ));
    }
    let key = quote::arg(&stx, 1);
    let key_id = super::decl_util::tsyntax_get_id(&key);
    let env = term_env(m);
    let opts: Obj = ext_state_or_none(OPTS_EXT.get(), env);
    let exp = match opts.ctor().filter(|c| c.tag() == 1) {
        Some(c) => {
            let found: Obj =
                slean_lean::data::data::name_map::basic::name_map_find_q(c.field(0), &key_id)
                    .into_obj();
            let q = term_quot(m);
            match found.ctor().filter(|c| c.tag() == 1) {
                Some(v) => {
                    // `(some $(Syntax.mkStrLit val <| SourceInfo.fromRef (← getRef)))`
                    let some = q.ident("some", &name("some"), quote::decl("Option.some"));
                    let lit = mk_str_lit(LString::cast_ref(v.field(0)).clone(), q.info.clone());
                    q.node(&name("Lean.Parser.Term.app"), vec![some, q.null(vec![lit])])
                }
                None => {
                    // `((none : Option String))`
                    let lparen = q.node(
                        &name("Lean.Parser.Term.hygienicLParen"),
                        vec![q.atom("("), q.hygiene_info(CONFIG_OPEN)],
                    );
                    let none = q.ident("none", &name("none"), quote::decl("Option.none"));
                    let option = q.ident(
                        "Option",
                        &name("Option"),
                        quote::decl_namespaces("Option", &["Option", "Lean.Option"]),
                    );
                    let string = q.ident(
                        "String",
                        &name("String"),
                        quote::decl_namespaces("String", &["String", "Lean.String"]),
                    );
                    let ty = q.node(
                        &name("Lean.Parser.Term.app"),
                        vec![option, q.null(vec![string])],
                    );
                    q.node(
                        &name("Lean.Parser.Term.typeAscription"),
                        vec![lparen, none, q.atom(":"), q.null(vec![ty]), q.atom(")")],
                    )
                }
            }
        }
        None => mk_app(
            mk_c_ident_from(&stx, "Lake.DSL.dummyGetConfig?"),
            vec![quote_name(key_id)],
        ),
    };
    elab_expansion(m, stx, exp, expected)
}

/// `withMacroExpansion before after x` at `TermElabM` (`src/Lean/Elab/Term/TermElabM.lean`,
/// `controlAt TermElabM` being the identity there): `x` with the expansion pushed on the macro
/// stack, inside a macro expansion info node (`withMacroExpansionInfo`; its local context is
/// the reader's, the same before and after `x`).
fn with_macro_expansion(
    m: &mut TermM<'_>,
    before: Syntax,
    after: Syntax,
    x: Obj,
) -> Result<Obj, Exception> {
    use lean_types::lean::elab::info_tree::types::{Info, MacroExpansionInfo};
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::prelude::*;
    let lctx = m.inner().ctx().lctx().clone();
    let (b, a) = (before.clone(), after.clone());
    slean_lean::elab::info_tree::main::with_info_context(
        m,
        |m| {
            slean_lean::elab::term::term_elab_m::with_push_macro_expansion_stack(
                m, before, after, x,
            )
        },
        move |_| {
            Ok(Info::of_macro_expansion_info(MacroExpansionInfo::mk(
                lctx, b, a,
            )))
        },
    )
}

/// `Lake.DSL.dummyDir`: the `opaque`'s default (`__dir__` outside a Lakefile elaboration).
#[lean_obj::lean_export("Lake.DSL.dummyDir", module = "Lake.DSL.Config")]
pub fn dummy_dir() -> lean_types::init::system::file_path::FilePath {
    use lean_types::init::system::file_path::FilePathApi;
    lean_types::init::system::file_path::FilePath::mk(LString::new(""))
}

/// `Lake.DSL.dummyGetConfig? key`: the `opaque`'s default, `none`.
#[lean_obj::lean_export("Lake.DSL.dummyGetConfig?", boxed, red_arg(void), red_arg_boxed)]
pub fn dummy_get_config_q(_key: &Name) -> Opt<LString> {
    use lean_types::OptionApi as _;
    Opt::none()
}
