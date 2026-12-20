//! Port of Lake's `Lake.CLI.Translate` (`src/lake/Lake/CLI/Translate.lean`): the syntax of a
//! translated configuration without macro scopes, and the package's configuration as a TOML or
//! Lean string (`Package.mkConfigString`). Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::LArray;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, SyntaxApi, SyntaxView, TSyntax};

/// `descopeSyntax stx` (private): identifiers without their macro scopes, everywhere in the
/// tree.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.0.Lake.descopeSyntax")]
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
            slean_init::core_data::init::prelude::name_erase_macro_scopes(val),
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
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.0.Lake.descopeTSyntax",
    boxed,
    red_arg(x1)
)]
pub fn descope_t_syntax(_ks: &List<Name>, stx: TSyntax) -> TSyntax {
    TSyntax::from_obj(descope_syntax(Syntax::from_obj(stx.into_obj())).into_obj())
}

lean_obj::import! {
    /// `Lean.Core.CoreM.toIO x ctx s`: the result and the final state, an exception as a user
    /// error.
    fn core_m_to_io(x: lean_obj::Obj, ctx: lean_obj::Obj, s: lean_obj::Obj) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "l_Lean_Core_CoreM_toIO___redArg";
}

/// `Package.mkConfigString pkg lang` (`LogIO`): the package's configuration as TOML
/// (`ppTable pkg.mkTomlConfig`) or as `lakefile.lean` syntax, descoped and pretty-printed by
/// `ppModule` in an environment importing `Lake` (`CoreM.toIO` with `{fileName := "", fileMap :=
/// default}` and `{env}`), trimmed, with a final newline. A failed import or pretty-printing is a
/// logged error.
#[lean_obj::lean_export("Lake.Package.mkConfigString", world, boxed)]
pub fn package_mk_config_string(pkg: lean_obj::Obj, lang: u8, log: lean_obj::Obj) -> lean_obj::Obj {
    use crate::util::elog::Log;
    use lean_obj::Value;
    let mut log = Log::of(log);
    // `ConfigLang.lean` is 0, `.toml` 1.
    let r = if lang == 0 {
        lean_config_string(pkg, &mut log).map(Value::into_obj)
    } else {
        let t = crate::cli::translate_toml::package_mk_toml_config(
            pkg,
            crate::toml::dict::empty_dict(),
        );
        Ok(crate::toml::value::pp_table(&t).into_obj())
    };
    log.finish(r)
}

/// The `.lean` case of [`package_mk_config_string`].
fn lean_config_string(
    pkg: lean_obj::Obj,
    log: &mut crate::util::elog::Log,
) -> Result<lean_obj::LString, crate::util::elog::Failed> {
    use lean_obj::closure::Closure;
    use lean_obj::{LString, Nat, Value};
    use lean_types::lean::setup::{Import, ImportApi as _};
    // `importModulesUsingCache #[`Lake] {} 1024`
    let imports = LArray::from_vec(vec![Import::mk(
        crate::dsl::quote::name("Lake"),
        false,
        true,
        false,
    )]);
    let env = log.io(crate::load::lean::elab::import_modules_using_cache(
        imports,
        slean_lean::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
        1024,
    ))?;
    // `ppModule <| descopeTSyntax <| pkg.mkLeanConfig` (spec 031 FR85: Lean's pretty printer and
    // its builtins, the frontend's).
    crate::lake_main::ensure_frontend();
    let stx = descope_syntax(Syntax::from_obj(
        crate::cli::translate_lean::package_mk_lean_config(pkg).into_obj(),
    ));
    let pp = Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
        vec![stx.into_obj()],
        0,
        |m, caps, _| {
            slean_lean::pp::pretty_printer::pp_module(m, TSyntax::from_obj(caps[0].clone()))
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    );
    let ctx = crate::util::core_ctx::core_context(
        LString::new("").into_obj(),
        slean_lean::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    let s = crate::util::core_ctx::core_state(env.into_obj());
    match core_m_to_io(pp.into_obj(), ctx, s) {
        Ok(r) => {
            // `(fmt, _)`
            let fmt = r.ctor().expect("a pair").field(0).clone();
            let text = slean_init::core_data::init::data::format::basic::pretty(
                Value::from_obj(fmt),
                slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
                Nat::small(0),
                Nat::small(0),
            );
            let mut out = crate::util::elog::trim_ascii(text.as_str()).to_owned();
            out.push('\n');
            Ok(LString::new(&out))
        }
        Err(ex) => {
            let msg = slean_init::system::init::system::io_error::to_string(ex);
            Err(log.error(&format!(
                "(internal) failed to pretty print Lean configuration: {}",
                msg.as_str()
            )))
        }
    }
}
