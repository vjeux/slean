//! Port of Lake's `Lake.DSL.Key` (`src/lake/Lake/DSL/Key.lean`): the build key literals
//! `` `+Mod:facet `` and `` `@pkg/+tgt:facet ``, expanded to `PartialBuildKey` terms. Lake code is
//! not under a heartbeat budget.

#![forbid(unsafe_code)]

use super::decl_util::tsyntax_get_id;
use super::package::quote_from;
use super::quote::{self, Quot};
use super::script::{MacroContext, MacroCtx, MacroResult, MacroState, macro_ok};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, Syntax, TSyntax};
use slean_base::names::NameLit;

lean_obj::import! {
    /// `Macro.throwUnsupported`
    fn macro_throw_unsupported(state: Obj) -> Obj = "l_Lean_Macro_throwUnsupported___redArg";
    /// `Macro.throwError`
    fn macro_throw_error(msg: LString, ctx: &Obj, state: Obj) -> Obj = "l_Lean_Macro_throwError___redArg";
}

/// `` ``(BuildKey.facet $tgt $lit) `` and the like: `f` applied to `args`.
fn app(q: &Quot, f: NameLit, decl: NameLit, ns: bool, args: Vec<Syntax>) -> Syntax {
    let pre = if ns {
        quote::decl_namespaces(decl, &[decl])
    } else {
        quote::decl(decl)
    };
    let f = q.ident(f.text(), &slean_lean::data::names::of(f), pre);
    q.node(&lean_name!("Lean.Parser.Term.app"), vec![f, q.null(args)])
}

/// The identifiers of `$[:$facets]*` (`facetSuffix` nodes), `None` for anything else.
fn facet_idents(stx: &Syntax) -> Option<Vec<Syntax>> {
    quote::args(stx)
        .into_iter()
        .map(|f| {
            quote::is_of_kind(&f, &lean_name!("Lake.DSL.facetSuffix")).then(|| quote::arg(&f, 1))
        })
        .collect()
}

/// `_private.Lake.DSL.Key.0.Lake.DSL.expandFacets tgt facets` (`MacroM`): `tgt` with each facet
/// applied (`BuildKey.facet`).
#[lean_obj::lean_export("_private.Lake.DSL.Key.0.Lake.DSL.expandFacets", boxed)]
pub fn expand_facets(
    tgt: TSyntax,
    facets: LArray<TSyntax>,
    ctx: &MacroContext,
    state: MacroState,
) -> MacroResult {
    let facets: Vec<Syntax> = facets
        .iter()
        .map(|f| Syntax::cast_ref(f.as_obj()).clone())
        .collect();
    let key = expand_facets_s(Syntax::from_obj(tgt.into_obj()), &facets, ctx.as_obj());
    MacroResult::from_obj(macro_ok(key, state.into_obj()))
}

/// [`expand_facets`] on untyped syntax.
fn expand_facets_s(tgt: Syntax, facets: &[Syntax], ctx: &Obj) -> Syntax {
    let lits: Vec<Syntax> = facets
        .iter()
        .map(|f| quote_from(f, tsyntax_get_id(f)))
        .collect();
    lits.into_iter().fold(tgt, |tgt, lit| {
        let q = MacroCtx(ctx).quot();
        app(
            &q,
            name!("BuildKey.facet"),
            name!("Lake.BuildKey.facet"),
            true,
            vec![tgt, lit],
        )
    })
}

/// `_private.Lake.DSL.Key.0.Lake.DSL.expandPackageTargetLit pkg stx` (`MacroM`, under
/// `withRef stx`): `BuildKey.packageModule $pkg $tgt` for `+tgt`, else
/// `BuildKey.packageTarget $pkg $tgt`.
#[lean_obj::lean_export("_private.Lake.DSL.Key.0.Lake.DSL.expandPackageTargetLit", boxed)]
pub fn expand_package_target_lit(
    pkg: TSyntax,
    stx: TSyntax,
    ctx: &MacroContext,
    state: MacroState,
) -> MacroResult {
    let r = expand_package_target_lit_s(
        Syntax::from_obj(pkg.into_obj()),
        Syntax::from_obj(stx.into_obj()),
        ctx.as_obj(),
        state.into_obj(),
    );
    MacroResult::from_obj(r)
}

/// [`expand_package_target_lit`] on untyped syntax and `MacroM` objects.
fn expand_package_target_lit_s(pkg: Syntax, stx: Syntax, ctx: &Obj, state: Obj) -> Obj {
    let c = MacroCtx(ctx).with_ref(&stx);
    let bad = |state: Obj| {
        macro_throw_error(LString::new("ill-formed package target literal"), &c, state)
    };
    // `(packageTargetLit|$[+%$mod?]?$tgt)`
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.packageTargetLit")) {
        return bad(state);
    }
    let Some(module) = super::script::opt_child(&quote::arg(&stx, 0)) else {
        return bad(state);
    };
    let tgt = quote::arg(&stx, 1);
    let tgt_lit = quote_from(&tgt, tsyntax_get_id(&tgt));
    let q = MacroCtx(&c).quot();
    let key = if module.is_some() {
        app(
            &q,
            name!("BuildKey.packageModule"),
            name!("Lake.BuildKey.packageModule"),
            true,
            vec![pkg, tgt_lit],
        )
    } else {
        app(
            &q,
            name!("BuildKey.packageTarget"),
            name!("Lake.BuildKey.packageTarget"),
            true,
            vec![pkg, tgt_lit],
        )
    };
    macro_ok(key, state)
}

/// `` `(PartialBuildKey.mk $key) ``.
fn partial_build_key(q: &Quot, key: Syntax) -> Syntax {
    app(
        q,
        name!("PartialBuildKey.mk"),
        name!("Lake.PartialBuildKey.mk"),
        false,
        vec![key],
    )
}

/// `_private.Lake.DSL.Key.0.Lake.DSL.expandModuleTargetKeyLit` (`@[builtin_macro
/// moduleTargetKeyLit]`): `` `+Mod:facet… `` as `PartialBuildKey.mk` of the module's key with its
/// facets.
#[lean_obj::builtin_macro(
    "Lake.DSL.moduleTargetKeyLit",
    decl = "_private.Lake.DSL.Key.0.Lake.DSL.expandModuleTargetKeyLit",
    lean_src = "Lake/DSL/Key.lean:37"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Key.0.Lake.DSL.expandModuleTargetKeyLit", boxed)]
pub fn expand_module_target_key_lit(
    stx: Syntax,
    ctx: &MacroContext,
    state: MacroState,
) -> MacroResult {
    let (c, s) = (ctx.as_obj(), state.into_obj());
    // `` `(`+%$tk$mod$[:$facets]*) ``
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.moduleTargetKeyLit")) {
        return MacroResult::from_obj(macro_throw_unsupported(s));
    }
    let Some(facets) = facet_idents(&quote::arg(&stx, 2)) else {
        return MacroResult::from_obj(macro_throw_unsupported(s));
    };
    let module = quote::arg(&stx, 1);
    let tk = quote::arg(&stx, 0);
    let mod_lit = quote_from(&module, tsyntax_get_id(&module));
    // `withRef tk`
    let c2 = MacroCtx(c).with_ref(&tk);
    let q = MacroCtx(&c2).quot();
    let tgt = app(
        &q,
        name!("BuildKey.module"),
        name!("Lake.BuildKey.module"),
        true,
        vec![mod_lit],
    );
    let key = expand_facets_s(tgt, &facets, &c2);
    let q = MacroCtx(&c2).quot();
    MacroResult::from_obj(macro_ok(partial_build_key(&q, key), s))
}

/// `_private.Lake.DSL.Key.0.Lake.DSL.expandPackageTargetKeyLit` (`@[builtin_macro
/// packageTargetKeyLit]`): `` `@pkg/tgt:facet… `` as `PartialBuildKey.mk` of the package's (or
/// target's) key with its facets.
#[lean_obj::builtin_macro(
    "Lake.DSL.packageTargetKeyLit",
    decl = "_private.Lake.DSL.Key.0.Lake.DSL.expandPackageTargetKeyLit",
    lean_src = "Lake/DSL/Key.lean:47"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Key.0.Lake.DSL.expandPackageTargetKeyLit", boxed)]
pub fn expand_package_target_key_lit(
    stx: Syntax,
    ctx: &MacroContext,
    state: MacroState,
) -> MacroResult {
    let (c, s) = (ctx.as_obj(), state.into_obj());
    let unsupported = |s: Obj| MacroResult::from_obj(macro_throw_unsupported(s));
    // `` `(`@%$tk$(pkg?)?$[/$tgt?]?$[:$facets]*) ``
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.packageTargetKeyLit")) {
        return unsupported(s);
    }
    let tk = quote::arg(&stx, 0);
    let pkg = quote::arg(&stx, 1);
    let tgt_part = quote::arg(&stx, 2);
    let tgt = if slean_init::core_data::init::meta::defs::syntax_is_none(&tgt_part) {
        None
    } else if super::script::matches_null(&tgt_part, 2) {
        Some(quote::arg(&tgt_part, 1))
    } else {
        return unsupported(s);
    };
    let Some(facets) = facet_idents(&quote::arg(&stx, 3)) else {
        return unsupported(s);
    };
    let pkg_lit = match quote::get_optional(&pkg) {
        Some(p) => quote_from(&p, tsyntax_get_id(&p)),
        None => quote_from(&tk, Name::anonymous()),
    };
    // `withRef tk`
    let c2 = MacroCtx(c).with_ref(&tk);
    let (tgt, s) = match tgt {
        Some(t) => {
            let r = expand_package_target_lit_s(pkg_lit, t, &c2, s);
            let rc = r.ctor().expect("an EStateM.Result");
            if rc.tag() != 0 {
                return MacroResult::from_obj(r);
            }
            (Syntax::cast_ref(rc.field(0)).clone(), rc.field(1).clone())
        }
        None => {
            let q = MacroCtx(&c2).quot();
            (
                app(
                    &q,
                    name!("BuildKey.package"),
                    name!("Lake.BuildKey.package"),
                    true,
                    vec![pkg_lit],
                ),
                s,
            )
        }
    };
    let key = expand_facets_s(tgt, &facets, &c2);
    let q = MacroCtx(&c2).quot();
    MacroResult::from_obj(macro_ok(partial_build_key(&q, key), s))
}
