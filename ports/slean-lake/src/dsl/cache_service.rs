//! Port of Lake's `Lake.DSL.CacheService` (`src/lake/Lake/DSL/CacheService.lean`, v4.37): the
//! `cache_service` declaration, a `def` of type `CacheService` with the `cache_service`
//! attribute, the service renamed (`CacheService.withNameD`) when the declaration names it. Lake
//! code is not under a heartbeat budget.
//!
//! A `cacheServiceCommand` node holds `docComment?`, `attributes?`, the `cache_service` keyword,
//! `identOrStr?` and a `declVal`. The quotations' kinds, atoms and preresolved names are the
//! compiled closed constants'.

#![forbid(unsafe_code)]

use super::decl_util::{expand_attrs_s, mk_config_decl_ident_s, msg};
use super::package::{command_quot, modifiers};
use super::quote;
use super::script::{
    decl_id, decl_val_simple, lean_opt, matches_null, opt_where_decls, simple_attr,
};
use lean_obj::Value as _;
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::command::ContextApi;
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use slean_base::names::NameLit;
use slean_lean::core::rt::monad_env::throw_error_at;

lean_obj::import! {
    /// `elabCommand cmd` as a `CommandElabM` action
    pap fn elab_command_pap(cmd: Syntax) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_elabCommand___boxed" / 4;
    /// `Lake.DSL.expandIdentOrStrAsStrLit stx` (v4.37, `Lake.DSL.DeclUtil`)
    fn expand_ident_or_str_as_str_lit(stx: Syntax) -> Syntax = "l_Lake_DSL_expandIdentOrStrAsStrLit";
}

/// The namespaces open where the source's `` ``(…) `` quotation is (`Lake.DSL`, then
/// `open Lean Parser Elab Command`), as its parentheses' `hygieneInfo` records them.
const CACHE_SERVICE_OPEN: &[NameLit] = &[
    name!("Lake.DSL"),
    name!("Lean.Parser.Command"),
    name!("Lean.Elab.Command"),
    name!("Lean.Elab"),
    name!("Lean.Parser"),
    name!("Lean"),
];

/// `_private.Lake.DSL.CacheService.0.Lake.DSL.elabCacheServiceCommand` (v4.37,
/// `@[builtin_command_elab cacheServiceCommand]`): `def $id : CacheService := $defn` with the
/// `cache_service` attribute (and the declaration's own), elaborated as the expansion of the
/// command; a named declaration's `defn` is `CacheService.withNameD $defn
/// (CacheServiceName.ofString $name)`.
#[lean_obj::builtin_command_elab(
    "Lake.DSL.cacheServiceCommand",
    decl = "_private.Lake.DSL.CacheService.0.Lake.DSL.elabCacheServiceCommand",
    lean_src = "Lake/DSL/CacheService.lean:20"
)]
#[lean_obj::lean_export(
    "_private.Lake.DSL.CacheService.0.Lake.DSL.elabCacheServiceCommand",
    boxed
)]
pub fn elab_cache_service_command(m: &mut CommandM<'_>, stx: Syntax) -> Result<(), Exception> {
    let bad = |m: &mut CommandM<'_>| {
        throw_error_at::<_, ()>(m, &stx, msg("ill-formed cache_service declaration"))
    };
    // `(cacheServiceCommand|$(doc?)? $(attrs?)? cache_service%$kw $(nameStx?)? := $defn
    //   $[$wds?:whereDecls]?)`
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.cacheServiceCommand")) {
        return bad(m);
    }
    let v = quote::arg(&stx, 4);
    if !quote::is_of_kind(&v, &lean_name!("Lean.Parser.Command.declValSimple")) {
        return bad(m);
    }
    let suffix = quote::arg(&v, 2);
    if !quote::is_of_kind(&suffix, &lean_name!("Lean.Parser.Termination.suffix"))
        || !matches_null(&quote::arg(&suffix, 0), 0)
        || !matches_null(&quote::arg(&suffix, 1), 0)
    {
        return bad(m);
    }
    let kw = quote::arg(&stx, 2);
    let defn = quote::arg(&v, 1);
    let Some(wds) = opt_where_decls(&quote::arg(&v, 3)) else {
        return bad(m);
    };
    let name_stx = quote::get_optional(&quote::arg(&stx, 3));
    let attrs = quote::get_optional(&quote::arg(&stx, 1));
    let doc = quote::get_optional(&quote::arg(&stx, 0));
    // `withRef kw`
    let r = slean_init::core_data::init::prelude::replace_ref(&kw, m.ctx().r#ref());
    let ctx = m.ctx().clone().with_ref(r);
    m.with_ctx(&ctx, |m| {
        let id = mk_config_decl_ident_s(m, lean_opt(name_stx.clone()))?;
        let defn = match &name_stx {
            None => defn,
            Some(name_stx) => {
                let name_lit = expand_ident_or_str_as_str_lit(name_stx.clone());
                // `withRef nameStx ``(CacheService.withNameD $defn (CacheServiceName.ofString
                // $name))`
                let r =
                    slean_init::core_data::init::prelude::replace_ref(name_stx, m.ctx().r#ref());
                let ctx = m.ctx().clone().with_ref(r);
                m.with_ctx(&ctx, |m| {
                    let q = command_quot(m);
                    let app = |f: Syntax, args: Vec<Syntax>| {
                        q.node(&lean_name!("Lean.Parser.Term.app"), vec![f, q.null(args)])
                    };
                    let with_name = q.ident(
                        "CacheService.withNameD",
                        &lean_name!("CacheService.withNameD"),
                        quote::decl(name!("Lake.CacheService.withNameD")),
                    );
                    let of_string = q.ident(
                        "CacheServiceName.ofString",
                        &lean_name!("CacheServiceName.ofString"),
                        quote::decl(name!("Lake.CacheServiceName.ofString")),
                    );
                    let lparen = q.node(
                        &lean_name!("Lean.Parser.Term.hygienicLParen"),
                        vec![q.atom("("), q.hygiene_info(CACHE_SERVICE_OPEN)],
                    );
                    let paren = q.node(
                        &lean_name!("Lean.Parser.Term.paren"),
                        vec![lparen, app(of_string, vec![name_lit]), q.atom(")")],
                    );
                    Ok::<_, Exception>(app(with_name, vec![defn, paren]))
                })?
            }
        };
        // `(Term.attrInstance| «cache_service»)`
        let q = command_quot(m);
        let mut all_attrs = vec![simple_attr(&q, name!("cache_service"))];
        all_attrs.extend(expand_attrs_s(lean_opt(attrs.clone())).iter().cloned());
        // `($[$doc?:docComment]? @[$attrs,*] def $id : CacheService := $defn
        //   $[$wds?:whereDecls]?)`
        let q = command_quot(m);
        let ty = q.ident(
            "CacheService",
            &lean_name!("CacheService"),
            quote::decl_namespaces(name!("Lake.CacheService"), &[name!("Lake.CacheService")]),
        );
        let type_spec = q.node(
            &lean_name!("Lean.Parser.Term.typeSpec"),
            vec![q.atom(":"), ty],
        );
        let sig = q.node(
            &lean_name!("Lean.Parser.Command.optDeclSig"),
            vec![q.null(vec![]), q.null(vec![type_spec])],
        );
        let def = q.node(
            &lean_name!("Lean.Parser.Command.definition"),
            vec![
                q.atom("def"),
                decl_id(id),
                sig,
                decl_val_simple(&q, defn, &wds),
                q.null(vec![]),
            ],
        );
        let cmd = q.node(
            &lean_name!("Lean.Parser.Command.declaration"),
            vec![modifiers(&q, &doc, Some(&all_attrs)), def],
        );
        let elab = elab_command_pap(cmd.clone());
        slean_lean::elab::command::with_macro_expansion(m, stx.clone(), cmd, elab.into_obj())
            .map(drop)
    })
}
