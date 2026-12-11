//! Port of Lake's `Lake.CLI.Translate` (`src/lake/Lake/CLI/Translate.lean`): the syntax of a
//! translated configuration without macro scopes, and `Package.mkConfigString`: the configuration
//! in the other language, its Lean form pretty-printed in a `CoreM` over an environment importing
//! `Lake` (`CoreM.toIO` with a fresh context). Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LArray;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, SyntaxApi, SyntaxView, TSyntax};

/// `descopeSyntax stx` (private): identifiers without their macro scopes, everywhere in the
/// tree.
pub fn descope_syntax(stx: Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => Syntax::ident(
            info.clone(),
            raw_val.clone(),
            lean_calls::init::prelude::erase_macro_scopes(val),
            preresolved.clone(),
        ),
        SyntaxView::Node { info, kind, args } => {
            let args: Vec<Syntax> = args.iter().map(|a| descope_syntax(a.clone())).collect();
            Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args))
        }
        _ => stx,
    }
}

/// `descopeTSyntax stx` (private): `descopeSyntax` on the typed syntax (`TSyntax ks` is its
/// syntax).
pub fn descope_t_syntax(_ks: &List<Name>, stx: TSyntax) -> TSyntax {
    TSyntax::from_obj(descope_syntax(Syntax::from_obj(stx.into_obj())).into_obj())
}

/// `{ module := `Lake }` (an exported, non-`meta` import of the whole module's public part).
fn import_lake() -> lean_obj::Obj {
    use lean_types::init::prelude::NameApi as _;
    let n = Name::str(Name::anonymous(), lean_obj::LString::new("Lake"));
    lean_obj::Obj::new_ctor(0, [lean_obj::Value::into_obj(n)], 3)
        .u8(0, 0)
        .u8(1, 1)
        .u8(2, 0)
        .finish()
}

/// `s.trimAscii` (`Char.isWhitespace`: space, tab, carriage return, newline).
fn trim_ascii(s: &str) -> &str {
    s.trim_matches([' ', '\t', '\r', '\n'])
}

/// A `LogIO` failure: `msg` logged as an error, the error at the log's size before it.
fn log_io_error(msg: lean_obj::LString, log: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::{Obj, Value as _};
    let entry = Obj::new_ctor(0, [msg.into_obj()], 1).u8(0, 3).finish();
    let log = LArray::<Obj>::from_obj(log);
    let pos = lean_obj::Nat::from_u64(log.len() as u64).into_obj();
    Obj::new_ctor(1, [pos, log.push(entry).into_obj()], 0).finish()
}

/// `Lake.Package.mkConfigString pkg lang` (`LogIO`): `ppTable pkg.mkTomlConfig` for TOML; for
/// Lean, `pkg.mkLeanConfig` without macro scopes pretty-printed (`ppModule`) in a `CoreM` over
/// `importModulesUsingCache #[`Lake] {} 1024`, trimmed and ended with a newline. An import
/// failure logs the I/O error; a pretty-printer failure logs `(internal) failed to pretty print
/// Lean configuration: {ex}`.
pub fn package_mk_config_string(pkg: lean_obj::Obj, lang: u8, log: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::{LString, Obj, Value as _};
    use lean_types::monad::CoreFamily;
    let ok = |a: Obj, log: Obj| Obj::new_ctor(0, [a, log], 0).finish();
    // `ConfigLang`: 0 `lean`, 1 `toml`.
    if lang != 0 {
        let t = crate::cli::translate_toml::package_mk_toml_config(
            pkg,
            crate::toml::dict::empty_dict(),
        );
        return ok(crate::toml::value::pp_table(&t).into_obj(), log);
    }
    let imports = LArray::from_obj(LArray::from_vec(vec![import_lake()]).into_obj());
    let opts = lean_calls::lean::data::options::EMPTY.get().clone();
    let env = match crate::load::lean::elab::import_modules_using_cache(
        imports,
        lean_types::lean::data::options::Options::from_obj(opts.into_obj()),
        1024,
    ) {
        Ok(env) => env,
        Err(e) => {
            return log_io_error(lean_calls::init::system::io_error::to_string(e), log);
        }
    };
    let stx = descope_syntax(Syntax::from_obj(package_mk_lean_config_obj(pkg)));
    let stx = TSyntax::from_obj(stx.into_obj());
    let x = lean_obj::closure::Closure::from_monadic_fn::<CoreFamily>(0, move |m, _| {
        lean_calls::lean::pretty_printer::pp_module(m, stx.clone())
            .map(|f| f.into_obj())
            .map_err(|e| e.into_obj())
    });
    let ctx = crate::toml::load::core_context(
        LString::new("").into_obj(),
        lean_calls::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    let s = crate::toml::load::core_state(env.into_obj());
    match lean_calls::lean::core_m::to_io::<Obj>(
        x.into_obj(),
        lean_types::lean::core_m::Context::from_obj(ctx),
        lean_types::lean::core_m::State::from_obj(s),
    ) {
        Ok(r) => {
            use lean_types::containers::ProdApi as _;
            let fmt = lean_types::init::data::format::basic::Format::from_obj(r.fst().clone());
            let w = lean_calls::init::data::format::basic::DEF_WIDTH.get();
            let text = lean_calls::init::data::format::basic::pretty(
                fmt,
                w,
                lean_obj::Nat::from_u64(0),
                lean_obj::Nat::from_u64(0),
            );
            let out = format!("{}\n", trim_ascii(text.as_str()));
            ok(LString::new(&out).into_obj(), log)
        }
        Err(e) => {
            let ex = lean_calls::init::system::io_error::to_string(e);
            let msg = format!(
                "(internal) failed to pretty print Lean configuration: {}",
                ex.as_str()
            );
            log_io_error(LString::new(&msg), log)
        }
    }
}

/// `pkg.mkLeanConfig` as an object.
fn package_mk_lean_config_obj(pkg: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::Value::into_obj(crate::cli::translate_lean::package_mk_lean_config(pkg))
}
