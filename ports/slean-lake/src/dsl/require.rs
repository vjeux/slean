//! Port of Lake's `Lake.DSL.Require` (`src/lake/Lake/DSL/Require.lean`): the `require`
//! declaration, expanded to a `@[package_dep] def` of the dependency's `Dependency`. Lake code is
//! not under a heartbeat budget.
//!
//! The quotations' kinds, atoms and preresolved names are the compiled closed constants'
//! (`cargo xtask abi-gen --ir-resolve Lake.DSL.Require ""`); `quoteOptTerm`, generic in its
//! monad, stays the original's and is written out here for `MacroM`.

#![forbid(unsafe_code)]

use super::decl_util::expand_ident_or_str_as_ident_s;
use super::quote::{self, Quot};
use super::script::{
    MacroContext, MacroCtx, MacroResult, MacroState, attributes, decl_id, macro_ok,
    macro_throw_error_at, matches_null, opt_child, simple_attr,
};
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Preresolved, Syntax, TSyntax};
use lean_types::{List, ListApi};
use slean_base::names::NameLit;

/// The namespaces a hygienic parenthesis records in `Lake.DSL.Require`.
const REQUIRE_OPEN: &[NameLit] = &[
    name!("Lake.DSL"),
    name!("Lean.Parser.Command"),
    name!("Lean.Parser"),
    name!("Lean"),
];

fn nil() -> List<Preresolved> {
    List::nil()
}

/// `` ``(some $term) `` (`withRef term`) or `` ``(none) ``: `quoteOptTerm term?` in `MacroM`.
fn quote_opt_term(ctx: &Obj, term: &Option<Syntax>) -> Syntax {
    let mctx = MacroCtx(ctx);
    match term {
        Some(t) => {
            let c = mctx.with_ref(t);
            let q = MacroCtx(&c).quot();
            let some = q.ident(
                "some",
                &lean_name!("some"),
                quote::decl(name!("Option.some")),
            );
            q.node(
                &lean_name!("Lean.Parser.Term.app"),
                vec![some, q.null(vec![t.clone()])],
            )
        }
        None => {
            let q = mctx.quot();
            q.ident(
                "none",
                &lean_name!("none"),
                quote::decl(name!("Option.none")),
            )
        }
    }
}

/// `` ``(InputVer.git $rev) ``.
fn input_ver_git(q: &Quot, rev: Syntax) -> Syntax {
    let f = q.ident(
        "InputVer.git",
        &lean_name!("InputVer.git"),
        quote::decl_namespaces(name!("Lake.InputVer.git"), &[name!("Lake.InputVer.git")]),
    );
    q.node(
        &lean_name!("Lean.Parser.Term.app"),
        vec![f, q.null(vec![rev])],
    )
}

/// `` ``(InputVer.none) ``.
fn input_ver_none(q: &Quot) -> Syntax {
    q.ident(
        "InputVer.none",
        &lean_name!("InputVer.none"),
        quote::decl_namespaces(name!("Lake.InputVer.none"), &[name!("Lake.InputVer.none")]),
    )
}

/// An optional clause child: `none`, or the argument `i` of the one clause of kind `kind`;
/// `Err(())` for anything else.
fn opt_clause(stx: &Syntax, kind: NameLit, i: usize) -> Result<Option<Syntax>, ()> {
    match opt_child(stx).ok_or(())? {
        None => Ok(None),
        Some(c) if quote::is_of_kind(&c, &slean_lean::data::names::of(kind)) => {
            Ok(Some(quote::arg(&c, i)))
        }
        Some(_) => Err(()),
    }
}

/// `throwErrorAt r msg` as a macro result.
fn fail(r: &Syntax, msg: &str, ctx: &Obj, state: Obj) -> Obj {
    macro_throw_error_at(r, LString::new(msg), ctx, state)
}

/// The `src?` of a `from` clause: `DependencySrc.git` or `DependencySrc.path` (`Err` with the
/// error result for ill-formed syntax).
fn expand_from_source(src: &Syntax, ctx: &Obj, state: Obj) -> Result<Syntax, Obj> {
    let bad = |state: Obj| fail(src, "ill-formed from syntax", ctx, state);
    if !quote::is_of_kind(src, &lean_name!("Lake.DSL.fromSource")) {
        return Err(bad(state));
    }
    let g = quote::arg(src, 0);
    if quote::is_of_kind(&g, &lean_name!("Lake.DSL.fromGit")) {
        // `(fromSource|git%$tk $url $[@ $rev?]? $[/ $subDir?]?)`
        let tk = quote::arg(&g, 0);
        let url = quote::arg(&g, 1);
        let opt2 = |x: &Syntax| -> Result<Option<Syntax>, ()> {
            if slean_init::core_data::init::meta::defs::syntax_is_none(x) {
                Ok(None)
            } else if matches_null(x, 2) {
                Ok(Some(quote::arg(x, 1)))
            } else {
                Err(())
            }
        };
        let Ok(rev) = opt2(&quote::arg(&g, 2)) else {
            return Err(bad(state));
        };
        let Ok(sub_dir) = opt2(&quote::arg(&g, 3)) else {
            return Err(bad(state));
        };
        // `withRef tk`
        let c = MacroCtx(ctx).with_ref(&tk);
        let rev = quote_opt_term(&c, &rev);
        let sub_dir = quote_opt_term(&c, &sub_dir);
        let q = MacroCtx(&c).quot();
        let f = q.ident(
            "DependencySrc.git",
            &lean_name!("DependencySrc.git"),
            quote::decl_namespaces(
                name!("Lake.DependencySrc.git"),
                &[name!("Lake.DependencySrc.git")],
            ),
        );
        return Ok(q.node(
            &lean_name!("Lean.Parser.Term.app"),
            vec![f, q.null(vec![url, rev, sub_dir])],
        ));
    }
    if quote::is_of_kind(&g, &lean_name!("Lake.DSL.fromPath")) {
        // `(fromSource|$[copy%$copyTk?]? $path:term)`
        let Some(copy_tk) = opt_child(&quote::arg(&g, 0)) else {
            return Err(bad(state));
        };
        let path = quote::arg(&g, 1);
        // `withRef src`
        let c = MacroCtx(ctx).with_ref(src);
        let q = MacroCtx(&c).quot();
        let f = q.ident(
            "DependencySrc.path",
            &lean_name!("DependencySrc.path"),
            quote::decl_namespaces(
                name!("Lake.DependencySrc.path"),
                &[name!("Lake.DependencySrc.path")],
            ),
        );
        // `quote copyTk?.isSome`
        let b = if copy_tk.is_some() {
            name!("Bool.true")
        } else {
            name!("Bool.false")
        };
        let b = Syntax::from_obj(
            slean_init::core_data::init::meta::defs::mk_c_ident_from(
                &quote::missing(),
                slean_lean::data::names::of(b),
                false,
            )
            .into_obj(),
        );
        return Ok(q.node(
            &lean_name!("Lean.Parser.Term.app"),
            vec![f, q.null(vec![path, b])],
        ));
    }
    Err(bad(state))
}

/// `_private.Lake.DSL.Require.0.Lake.DSL.expandDepSpec stx doc?` (`MacroM`): the dependency as
/// `$[$doc?]? @[package_dep] def $name : Dependency := {name, scope, version, src?, opts}`.
#[lean_obj::lean_export("_private.Lake.DSL.Require.0.Lake.DSL.expandDepSpec", boxed)]
pub fn expand_dep_spec(
    stx: TSyntax,
    doc: lean_types::Option<TSyntax>,
    ctx: &MacroContext,
    state: MacroState,
) -> MacroResult {
    use lean_types::containers::OptionApi;
    let doc = doc.get().map(|d| Syntax::cast_ref(d.as_obj()).clone());
    MacroResult::from_obj(expand_dep_spec_s(
        Syntax::from_obj(stx.into_obj()),
        doc,
        ctx.as_obj(),
        state.into_obj(),
    ))
}

/// [`expand_dep_spec`] on untyped syntax and `MacroM` objects.
fn expand_dep_spec_s(stx: Syntax, doc: Option<Syntax>, ctx: &Obj, state: Obj) -> Obj {
    let bad = |state: Obj| fail(&stx, "ill-formed require syntax", ctx, state);
    // `(depSpec| $fullNameStx $[@ $ver?]? $[from $src?]? $[with $opts?]?)`
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.depSpec")) {
        return bad(state);
    }
    let full_name = quote::arg(&stx, 0);
    let Ok(ver) = opt_clause(&quote::arg(&stx, 1), name!("Lake.DSL.verClause"), 1) else {
        return bad(state);
    };
    let Ok(src) = opt_clause(&quote::arg(&stx, 2), name!("Lake.DSL.fromClause"), 1) else {
        return bad(state);
    };
    let Ok(opts) = opt_clause(&quote::arg(&stx, 3), name!("Lake.DSL.withClause"), 1) else {
        return bad(state);
    };
    let src_val = match &src {
        Some(s) => match expand_from_source(s, ctx, state.clone()) {
            Ok(v) => Some(v),
            Err(e) => return e,
        },
        None => None,
    };
    // `(depName|$[$scope? /]? $nameStx)`
    if !quote::is_of_kind(&full_name, &lean_name!("Lake.DSL.depName")) {
        return fail(&full_name, "ill-formed name syntax", ctx, state);
    }
    let scope_part = quote::arg(&full_name, 0);
    let scope = if slean_init::core_data::init::meta::defs::syntax_is_none(&scope_part) {
        // `Syntax.mkStrLit "" (.fromRef fullNameStx)`
        Syntax::from_obj(
            slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
                LString::new(""),
                slean_init::core_data::init::prelude::source_info_from_ref(&full_name, false),
            )
            .into_obj(),
        )
    } else if matches_null(&scope_part, 2) {
        quote::arg(&scope_part, 0)
    } else {
        return fail(&full_name, "ill-formed name syntax", ctx, state);
    };
    let name_stx = quote::arg(&full_name, 1);
    let mctx = MacroCtx(ctx);
    let ver = match &ver {
        Some(v) => {
            // `withRef ver`
            let c = mctx.with_ref(v);
            let bad_ver = |state: Obj| fail(v, "ill-formed version syntax", &c, state);
            if !quote::is_of_kind(v, &lean_name!("Lake.DSL.verSpec")) {
                return bad_ver(state);
            }
            let git = quote::arg(v, 0);
            let q = MacroCtx(&c).quot();
            if matches_null(&git, 1) {
                // `(verSpec|git $rev)`
                input_ver_git(&q, quote::arg(v, 1))
            } else if matches_null(&git, 0) {
                // `(verSpec|$ver:term)`: `((eval_ver% $ver : InputVer))`
                let lparen = q.node(
                    &lean_name!("Lean.Parser.Term.hygienicLParen"),
                    vec![q.atom("("), q.hygiene_info(REQUIRE_OPEN)],
                );
                let eval = q.node(
                    &lean_name!("Lake.DSL.evalVer"),
                    vec![q.atom("eval_ver%"), quote::arg(v, 1)],
                );
                let ty = q.ident(
                    "InputVer",
                    &lean_name!("InputVer"),
                    quote::decl_namespaces(name!("Lake.InputVer"), &[name!("Lake.InputVer")]),
                );
                q.node(
                    &lean_name!("Lean.Parser.Term.typeAscription"),
                    vec![lparen, eval, q.atom(":"), q.null(vec![ty]), q.atom(")")],
                )
            } else {
                return bad_ver(state);
            }
        }
        None => {
            // `(fromSource|git $_ @ $rev $[/ $_]?)`, matched (as in the original) against `src?`
            // after `mapM`, the `DependencySrc` term, so it falls through to `InputVer.none`.
            let rev = src_val.as_ref().and_then(|s| {
                if !quote::is_of_kind(s, &lean_name!("Lake.DSL.fromSource")) {
                    return None;
                }
                let g = quote::arg(s, 0);
                if !quote::is_of_kind(&g, &lean_name!("Lake.DSL.fromGit")) {
                    return None;
                }
                let at = quote::arg(&g, 2);
                if !matches_null(&at, 2) {
                    return None;
                }
                let sub = quote::arg(&g, 3);
                if !slean_init::core_data::init::meta::defs::syntax_is_none(&sub)
                    && !matches_null(&sub, 2)
                {
                    return None;
                }
                Some(quote::arg(&at, 1))
            });
            match rev {
                Some(rev) => {
                    let c = mctx.with_ref(&rev);
                    input_ver_git(&MacroCtx(&c).quot(), rev)
                }
                None => input_ver_none(&mctx.quot()),
            }
        }
    };
    let name_id = expand_ident_or_str_as_ident_s(name_stx);
    let src_q = quote_opt_term(ctx, &src_val);
    let q = mctx.quot();
    // `({})`: a choice of the empty collection and the empty structure instance.
    let lbrace = q.atom("{");
    let rbrace = q.atom("}");
    let empty = q.null(vec![]);
    let ellipsis = q.node(
        &lean_name!("Lean.Parser.Term.optEllipsis"),
        vec![empty.clone()],
    );
    let empty_coll = q.node(
        &lean_name!("«term{}»"),
        vec![lbrace.clone(), rbrace.clone()],
    );
    let empty_struct = q.node(
        &lean_name!("Lean.Parser.Term.structInst"),
        vec![
            lbrace.clone(),
            empty.clone(),
            q.node(
                &lean_name!("Lean.Parser.Term.structInstFields"),
                vec![empty.clone()],
            ),
            ellipsis.clone(),
            empty.clone(),
            rbrace.clone(),
        ],
    );
    let empty_opts = q.node(&lean_name!("choice"), vec![empty_coll, empty_struct]);
    let opts = opts.unwrap_or(empty_opts);
    // `$[$doc?:docComment]? @[package_dep] def $name : $(mkCIdent ``Dependency) := { … }`
    let mods = q.node(
        &lean_name!("Lean.Parser.Command.declModifiers"),
        vec![
            q.null(doc.into_iter().collect()),
            q.null(vec![attributes(
                &q,
                &[simple_attr(&q, name!("package_dep"))],
            )]),
            empty.clone(),
            empty.clone(),
            empty.clone(),
            empty.clone(),
            empty.clone(),
        ],
    );
    let dep_ty = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_c_ident_from(
            &quote::missing(),
            lean_name!("Lake.Dependency"),
            false,
        )
        .into_obj(),
    );
    let sig = q.node(
        &lean_name!("Lean.Parser.Command.optDeclSig"),
        vec![
            empty.clone(),
            q.null(vec![q.node(
                &lean_name!("Lean.Parser.Term.typeSpec"),
                vec![q.atom(":"), dep_ty],
            )]),
        ],
    );
    let field = |f: NameLit, pre: List<Preresolved>, v: Syntax| {
        let lval = q.node(
            &lean_name!("Lean.Parser.Term.structInstLVal"),
            vec![
                q.ident(f.text(), &slean_lean::data::names::of(f), pre),
                empty.clone(),
            ],
        );
        let def = q.node(
            &lean_name!("Lean.Parser.Term.structInstFieldDef"),
            vec![q.atom(":="), empty.clone(), v],
        );
        q.node(
            &lean_name!("Lean.Parser.Term.structInstField"),
            vec![lval, q.null(vec![empty.clone(), empty.clone(), def])],
        )
    };
    let quoted_name = slean_init::core_data::init::meta::defs::quote_name(
        &super::decl_util::tsyntax_get_id(&name_id),
    );
    let comma = q.atom(",");
    let fields = vec![
        field(name!("name"), nil(), quoted_name),
        comma.clone(),
        field(name!("scope"), nil(), scope),
        comma.clone(),
        field(
            name!("version"),
            quote::decl_namespaces(
                name!("Lean.Parser.Command.version"),
                &[name!("Lean.Parser.Command.version"), name!("Lean.version")],
            ),
            ver,
        ),
        comma.clone(),
        field(name!("src?"), nil(), src_q),
        comma.clone(),
        field(name!("opts"), nil(), opts),
        comma,
    ];
    let val = q.node(
        &lean_name!("Lean.Parser.Term.structInst"),
        vec![
            lbrace,
            empty.clone(),
            q.node(
                &lean_name!("Lean.Parser.Term.structInstFields"),
                vec![q.null(fields)],
            ),
            ellipsis,
            empty.clone(),
            rbrace,
        ],
    );
    let def = q.node(
        &lean_name!("Lean.Parser.Command.definition"),
        vec![
            q.atom("def"),
            decl_id(name_id),
            sig,
            super::script::decl_val_simple(&q, val, &None),
            empty,
        ],
    );
    let out = q.node(
        &lean_name!("Lean.Parser.Command.declaration"),
        vec![mods, def],
    );
    macro_ok(out, state)
}

/// `_private.Lake.DSL.Require.0.Lake.DSL.expandRequireDecl` (`@[builtin_macro requireDecl]`):
/// `$[$doc?]? require%$kw $spec` as the dependency's definition (`expandDepSpec` under
/// `withRef kw`).
#[lean_obj::builtin_macro(
    "Lake.DSL.requireDecl",
    decl = "_private.Lake.DSL.Require.0.Lake.DSL.expandRequireDecl",
    lean_src = "Lake/DSL/Require.lean:64"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Require.0.Lake.DSL.expandRequireDecl", boxed)]
pub fn expand_require_decl(stx: Syntax, ctx: &MacroContext, state: MacroState) -> MacroResult {
    let c = ctx.as_obj();
    let s = state.into_obj();
    let r = (|| {
        if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.requireDecl")) {
            return fail(&stx, "ill-formed require declaration", c, s);
        }
        let Some(doc) = opt_child(&quote::arg(&stx, 0)) else {
            return fail(&stx, "ill-formed require declaration", c, s);
        };
        let kw = quote::arg(&stx, 1);
        let spec = quote::arg(&stx, 2);
        let c2 = MacroCtx(c).with_ref(&kw);
        expand_dep_spec_s(spec, doc, &c2, s)
    })();
    MacroResult::from_obj(r)
}
