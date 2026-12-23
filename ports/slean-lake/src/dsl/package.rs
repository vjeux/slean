//! Port of Lake's `Lake.DSL.Package` (`src/lake/Lake/DSL/Package.lean`): the `package`
//! declaration (its configuration elaborated by `elabConfig`, then the `PackageDecl` abbreviation
//! with the `package` attribute) and the `post_update` hook. Lake code is not under a heartbeat
//! budget.
//!
//! A `packageCommand` node holds `docComment?`, `attributes?`, the `package` keyword,
//! `identOrStr?` and an `optConfig`. The quotations' kinds and atoms are the compiled closed
//! constants'.

#![forbid(unsafe_code)]

use super::decl_util::{
    elab_config_s, expand_attrs_s, mk_config_decl_ident_s, msg, package_decl_name, tsyntax_get_id,
};
use super::quote::{self, Quot};
use super::script::{attributes, decl_id, decl_val_simple, lean_opt, opt_child, simple_attr};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, Syntax};
use lean_types::lean::elab::command::{ContextApi, StateApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use slean_base::names::NameLit;
use slean_lean::core::rt::monad_env::throw_error_at;

lean_obj::global! {
    pub static NAME_EXT: Obj = "l_Lake_nameExt";
    pub static PACKAGE_CONFIG_INFO: Obj = "l_Lake_PackageConfig_instConfigInfo";
}

lean_obj::import! {
    /// `elabCommand cmd` as a `CommandElabM` action
    pap fn elab_command_pap(cmd: Syntax) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_elabCommand___boxed" / 4;
}

type R<T> = Result<T, Exception>;

/// A quotation's context in `CommandElabM`: the reference's info, the main module
/// (`quotContext?`, else the environment's) and the current macro scope.
pub(crate) fn command_quot(m: &mut CommandM<'_>) -> Quot {
    use lean_types::containers::OptionApi;
    let r = m.ctx().r#ref().clone();
    let scope = m.ctx().curr_macro_scope().clone();
    let main = match m.ctx().quot_context_q().get() {
        Some(n) => n.clone(),
        None => m.with_state(|s| slean_lean::env::environment::main_module(s.env())),
    };
    Quot::new(&r, main, scope)
}

/// `nameExt.getState env`: the workspace index and the name of the package being elaborated.
pub(crate) fn name_ext_state(m: &mut CommandM<'_>) -> (Obj, Name) {
    let env = m.with_state(|s| s.env().clone());
    name_ext_state_of(env)
}

/// `nameExt.getState env` for an environment.
pub(crate) fn name_ext_state_of(
    env: lean_types::lean::environment::LeanEnvironment,
) -> (Obj, Name) {
    let ext = NAME_EXT.get().clone();
    let mode = ext.ctor().expect("an EnvExtension").field(2).clone();
    // The default state, `(0, .anonymous)`.
    let default = Obj::new_ctor(
        0,
        [Nat::from_u64(0).into_obj(), Name::anonymous().into_obj()],
        0,
    )
    .finish();
    let st: Obj = slean_lean::env::environment::get_state_unsafe(
        lean_types::init::prelude::Inhabited::cast_ref(&default),
        lean_types::lean::environment::EnvExtension::cast_ref(&ext),
        env,
        lean_types::lean::environment::AsyncMode::cast_ref(&mode),
        Name::anonymous(),
    );
    let c = st.ctor().expect("a pair");
    (c.field(0).clone(), Name::cast_ref(c.field(1)).clone())
}

/// `quote n` of a natural number: a numeric literal with no info.
pub(crate) fn quote_nat(n: &Obj) -> Syntax {
    let s = Nat::cast_ref(n).to_string();
    let lit = slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
        LString::new(&s),
        quote::none_info(),
    );
    Syntax::from_obj(lit.into_obj())
}

/// `Syntax.mkCApp f args`.
pub(crate) fn mk_c_app(f: NameLit, args: Vec<Syntax>) -> Syntax {
    let app = slean_init::core_data::init::meta::defs::syntax_mk_c_app(
        slean_lean::data::names::of(f),
        LArray::from_vec(args).into_obj(),
    );
    Syntax::from_obj(app.into_obj())
}

/// `Lake.Name.quoteFrom ref n` (not canonical).
pub(crate) fn quote_from(r: &Syntax, n: Name) -> Syntax {
    Syntax::from_obj(crate::util::name::quote_from(r.clone(), n, false).into_obj())
}

/// `mkIdentFrom src val` (not canonical).
fn mk_ident_from(src: &Syntax, val: Name) -> Syntax {
    Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_ident_from(src, val, false).into_obj(),
    )
}

/// `{f₁ := v₁, …}`: a structure instance of the fields.
pub(crate) fn struct_inst(q: &Quot, fields: &[(NameLit, Syntax)]) -> Syntax {
    let empty = q.null(vec![]);
    let mut elems = Vec::new();
    for (i, (f, v)) in fields.iter().enumerate() {
        if i > 0 {
            elems.push(q.atom(","));
        }
        let lval = q.node(
            &lean_name!("Lean.Parser.Term.structInstLVal"),
            vec![
                q.ident(f.text(), &slean_lean::data::names::of(*f), nil()),
                empty.clone(),
            ],
        );
        let def = q.node(
            &lean_name!("Lean.Parser.Term.structInstFieldDef"),
            vec![q.atom(":="), empty.clone(), v.clone()],
        );
        let rest = q.null(vec![empty.clone(), empty.clone(), def]);
        elems.push(q.node(
            &lean_name!("Lean.Parser.Term.structInstField"),
            vec![lval, rest],
        ));
    }
    let fields = q.node(
        &lean_name!("Lean.Parser.Term.structInstFields"),
        vec![q.null(elems)],
    );
    let ellipsis = q.node(
        &lean_name!("Lean.Parser.Term.optEllipsis"),
        vec![empty.clone()],
    );
    q.node(
        &lean_name!("Lean.Parser.Term.structInst"),
        vec![
            q.atom("{"),
            empty.clone(),
            fields,
            ellipsis,
            empty,
            q.atom("}"),
        ],
    )
}

fn nil() -> lean_types::List<lean_types::init::prelude::Preresolved> {
    use lean_types::ListApi;
    lean_types::List::nil()
}

/// `declModifiers` with the doc comment and attributes, no other modifier.
pub(crate) fn modifiers(q: &Quot, doc: &Option<Syntax>, attrs: Option<&[Syntax]>) -> Syntax {
    let empty = q.null(vec![]);
    let attrs = match attrs {
        Some(a) => q.null(vec![attributes(q, a)]),
        None => empty.clone(),
    };
    q.node(
        &lean_name!("Lean.Parser.Command.declModifiers"),
        vec![
            q.null(doc.iter().cloned().collect()),
            attrs,
            empty.clone(),
            empty.clone(),
            empty.clone(),
            empty.clone(),
            empty,
        ],
    )
}

/// `abbrev $id $sig := $val`.
pub(crate) fn abbrev(q: &Quot, id: Syntax, ty: Option<Syntax>, val: Syntax) -> Syntax {
    let empty = q.null(vec![]);
    let ty = match ty {
        Some(ty) => q.null(vec![q.node(
            &lean_name!("Lean.Parser.Term.typeSpec"),
            vec![q.atom(":"), ty],
        )]),
        None => empty.clone(),
    };
    let sig = q.node(
        &lean_name!("Lean.Parser.Command.optDeclSig"),
        vec![empty, ty],
    );
    q.node(
        &lean_name!("Lean.Parser.Command.abbrev"),
        vec![
            q.atom("abbrev"),
            decl_id(id),
            sig,
            decl_val_simple(q, val, &None),
        ],
    )
}

/// `_private.Lake.DSL.Package.0.Lake.DSL.elabPackageCommand` (`@[builtin_command_elab
/// packageCommand]`): the configuration as a `PackageConfig` definition, then
/// `@[package] abbrev _package : PackageDecl := {baseName, origName, keyName, config}` (as the
/// expansion of the command), then the deprecated `_package.name`.
#[lean_obj::builtin_command_elab(
    "Lake.DSL.packageCommand",
    decl = "_private.Lake.DSL.Package.0.Lake.DSL.elabPackageCommand",
    lean_src = "Lake/DSL/Package.lean:22"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Package.0.Lake.DSL.elabPackageCommand", boxed)]
pub fn elab_package_command(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
    let bad = |m: &mut CommandM<'_>| {
        throw_error_at::<_, ()>(m, &stx, msg("ill-formed package declaration"))
    };
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.packageCommand")) {
        return bad(m);
    }
    let Some(doc) = opt_child(&quote::arg(&stx, 0)) else {
        return bad(m);
    };
    let Some(attrs) = opt_child(&quote::arg(&stx, 1)) else {
        return bad(m);
    };
    let kw = quote::arg(&stx, 2);
    let Some(name_stx) = opt_child(&quote::arg(&stx, 3)) else {
        return bad(m);
    };
    let cfg = quote::arg(&stx, 4);
    // `withRef kw`
    let r = slean_init::core_data::init::prelude::replace_ref(&kw, m.ctx().r#ref());
    let ctx = m.ctx().clone().with_ref(r);
    m.with_ctx(&ctx, |m| {
        let q = command_quot(m);
        // `(pkgConfig)`
        let config_id = q.ident("pkgConfig", &lean_name!("pkgConfig"), nil());
        let id = mk_config_decl_ident_s(m, lean_opt(name_stx))?;
        let orig_name = quote_from(&id, tsyntax_get_id(&id));
        let (ws_idx, pkg_name) = name_ext_state(m);
        let base_name = if pkg_name.as_obj().unbox() == Some(0) {
            orig_name.clone()
        } else {
            quote_from(&id, pkg_name)
        };
        let key_name = mk_c_app(
            name!("Lean.Name.num"),
            vec![base_name.clone(), quote_nat(&ws_idx)],
        );
        let ty = mk_c_app(
            name!("Lake.PackageConfig"),
            vec![key_name.clone(), orig_name.clone()],
        );
        elab_config_s(
            m,
            lean_name!("Lake.PackageConfig"),
            PACKAGE_CONFIG_INFO.get(),
            config_id.clone(),
            ty,
            cfg,
        )?;
        let q = command_quot(m);
        let mut all_attrs = vec![simple_attr(&q, name!("package"))];
        all_attrs.extend(expand_attrs_s(lean_opt(attrs)).iter().cloned());
        let id = mk_ident_from(&id, package_decl_name());
        let q = command_quot(m);
        let decl = struct_inst(
            &q,
            &[
                (name!("baseName"), base_name),
                (name!("origName"), orig_name),
                (name!("keyName"), key_name),
                (name!("config"), config_id),
            ],
        );
        // `($[$doc?]? @[$attrs,*] abbrev $id : PackageDecl := $decl)`
        let q = command_quot(m);
        let pkg_decl = q.ident("PackageDecl", &lean_name!("PackageDecl"), {
            use lean_types::ListApi;
            use lean_types::init::prelude::{Preresolved, PreresolvedApi};
            lean_types::List::from_vec(vec![
                Preresolved::decl(lean_name!("Lake.PackageDecl"), lean_types::List::nil()),
                Preresolved::namespace(lean_name!("Lake.PackageDecl")),
            ])
        });
        let cmd = q.node(
            &lean_name!("Lean.Parser.Command.declaration"),
            vec![
                modifiers(&q, &doc, Some(&all_attrs)),
                abbrev(&q, id.clone(), Some(pkg_decl), decl),
            ],
        );
        let elab = elab_command_pap(cmd.clone());
        slean_lean::elab::command::with_macro_expansion(m, stx.clone(), cmd, elab.into_obj())?;
        let name_id = mk_ident_from(&id, Name::str(package_decl_name(), LString::new("name")));
        // `(@[deprecated "Use `__name__` instead." (since := "2025-09-18")]
        //   abbrev $nameId := __name__)`
        let q = command_quot(m);
        let empty = q.null(vec![]);
        let str_lit = |s: &str| q.node(&lean_name!("str"), vec![q.atom(s)]);
        let since = q.null(vec![
            q.atom("("),
            q.atom("since"),
            q.atom(":="),
            str_lit("\"2025-09-18\""),
            q.atom(")"),
        ]);
        // v4.33.1's `deprecated` attribute: `"deprecated" (ident)? (str)? ("(since := " str ")")?`
        // (Init/Notation.lean; no `deprecatedTypeChanged` slot before the `since` clause).
        let deprecated = q.node(
            &lean_name!("Lean.deprecated"),
            vec![
                q.atom("deprecated"),
                empty.clone(),
                q.null(vec![str_lit("\"Use `__name__` instead.\"")]),
                since,
            ],
        );
        let attr = q.node(
            &lean_name!("Lean.Parser.Term.attrInstance"),
            vec![
                q.node(
                    &lean_name!("Lean.Parser.Term.attrKind"),
                    vec![empty.clone()],
                ),
                deprecated,
            ],
        );
        let name_const = q.node(&lean_name!("Lake.DSL.nameConst"), vec![q.atom("__name__")]);
        let cmd = q.node(
            &lean_name!("Lean.Parser.Command.declaration"),
            vec![
                modifiers(&q, &None, Some(&[attr])),
                abbrev(&q, name_id, None, name_const),
            ],
        );
        slean_lean::elab::command::elab_command(m, cmd).map(drop)
    })
}

/// `_private.Lake.DSL.Package.0.Lake.DSL.expandPostUpdateDecl` (`@[builtin_macro
/// postUpdateDecl]`): a `do` hook as a `:= do` one; a `:=` hook as
/// `def postUpdateHook : PostUpdateHookDecl := {pkg := __name__, fn := fun $pkg => $defn}` with
/// the `post_update` attribute.
#[lean_obj::builtin_macro(
    "Lake.DSL.postUpdateDecl",
    decl = "_private.Lake.DSL.Package.0.Lake.DSL.expandPostUpdateDecl",
    lean_src = "Lake/DSL/Package.lean:50"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Package.0.Lake.DSL.expandPostUpdateDecl", boxed)]
pub fn expand_post_update_decl(
    stx: Syntax,
    ctx: &super::script::MacroContext,
    state: super::script::MacroState,
) -> super::script::MacroResult {
    super::script::MacroResult::from_obj(expand_post_update_decl_s(
        stx,
        ctx.as_obj(),
        state.into_obj(),
    ))
}

/// [`expand_post_update_decl`] on `MacroM` objects.
fn expand_post_update_decl_s(stx: Syntax, ctx: &Obj, state: Obj) -> Obj {
    use super::script::{MacroCtx, macro_ok, matches_null, opt_where_decls};
    use lean_obj::Value;
    use lean_types::init::prelude::SyntaxApi;
    let fail = |state: Obj| {
        super::script::macro_throw_error_at(
            &stx,
            LString::new("ill-formed post_update declaration"),
            ctx,
            state,
        )
    };
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.postUpdateDecl")) {
        return fail(state);
    }
    let Some(doc) = opt_child(&quote::arg(&stx, 0)) else {
        return fail(state);
    };
    let Some(attrs) = opt_child(&quote::arg(&stx, 1)) else {
        return fail(state);
    };
    let kw = quote::arg(&stx, 2);
    let Some(pkg) = opt_child(&quote::arg(&stx, 3)) else {
        return fail(state);
    };
    let v = quote::arg(&stx, 4);
    let mctx = MacroCtx(ctx);
    let opt_node = |q: &Quot, x: &Option<Syntax>| q.null(x.iter().cloned().collect());
    if quote::is_of_kind(&v, &lean_name!("Lake.DSL.declValDo")) {
        // `($[$doc?]? $[$attrs?]? post_update%$kw $[$pkg?]? do $seq $[$wds?:whereDecls]?)`
        let d = quote::arg(&v, 0);
        if !quote::is_of_kind(&d, &lean_name!("Lean.Parser.Term.do")) {
            return fail(state);
        }
        let seq = quote::arg(&d, 1);
        let Some(wds) = opt_where_decls(&quote::arg(&v, 1)) else {
            return fail(state);
        };
        let q = mctx.quot();
        let kw_atom = Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(&kw, true),
            LString::new("post_update"),
        );
        let body = q.node(&lean_name!("Lean.Parser.Term.do"), vec![q.atom("do"), seq]);
        let out = q.node(
            &lean_name!("Lake.DSL.postUpdateDecl"),
            vec![
                opt_node(&q, &doc),
                opt_node(&q, &attrs),
                kw_atom,
                opt_node(&q, &pkg),
                decl_val_simple(&q, body, &wds),
            ],
        );
        return macro_ok(out, state);
    }
    if !quote::is_of_kind(&v, &lean_name!("Lean.Parser.Command.declValSimple")) {
        return fail(state);
    }
    // `($[$doc?]? $[$attrs?]? post_update%$kw $[$pkg?]? := $defn $[$wds?:whereDecls]?)`
    let suffix = quote::arg(&v, 2);
    if !quote::is_of_kind(&suffix, &lean_name!("Lean.Parser.Termination.suffix"))
        || !matches_null(&quote::arg(&suffix, 0), 0)
        || !matches_null(&quote::arg(&suffix, 1), 0)
    {
        return fail(state);
    }
    let defn = quote::arg(&v, 1);
    let Some(wds) = opt_where_decls(&quote::arg(&v, 3)) else {
        return fail(state);
    };
    // `withRef kw`
    let ctx2 = mctx.with_ref(&kw);
    let r = super::decl_util::expand_opt_simple_binder_s(lean_opt(pkg), &ctx2, state);
    let rc = r.ctor().expect("an EStateM.Result");
    if rc.tag() != 0 {
        return r;
    }
    let pkg = Syntax::cast_ref(rc.field(0)).clone();
    let state = rc.field(1).clone();
    let q = MacroCtx(&ctx2).quot();
    let mut all_attrs = vec![simple_attr(&q, name!("post_update"))];
    all_attrs.extend(expand_attrs_s(lean_opt(attrs)).iter().cloned());
    let empty = q.null(vec![]);
    let hook_id = q.ident("postUpdateHook", &lean_name!("postUpdateHook"), nil());
    let hook_ty = q.ident("PostUpdateHookDecl", &lean_name!("PostUpdateHookDecl"), {
        use lean_types::ListApi;
        use lean_types::init::prelude::{Preresolved, PreresolvedApi};
        lean_types::List::from_vec(vec![
            Preresolved::decl(
                lean_name!("Lake.PostUpdateHookDecl"),
                lean_types::List::nil(),
            ),
            Preresolved::namespace(lean_name!("Lake.PostUpdateHookDecl")),
        ])
    });
    let name_const = q.node(&lean_name!("Lake.DSL.nameConst"), vec![q.atom("__name__")]);
    let basic_fun = q.node(
        &lean_name!("Lean.Parser.Term.basicFun"),
        vec![q.null(vec![pkg]), empty.clone(), q.atom("=>"), defn],
    );
    let fun = q.node(
        &lean_name!("Lean.Parser.Term.fun"),
        vec![q.atom("fun"), basic_fun],
    );
    let val = struct_inst(&q, &[(name!("pkg"), name_const), (name!("fn"), fun)]);
    // `def postUpdateHook : PostUpdateHookDecl := … $[$wds?:whereDecls]?`: the declaration's
    // identifier is quoted, so its `declId` carries the quotation's info.
    let decl_id = q.node(
        &lean_name!("Lean.Parser.Command.declId"),
        vec![hook_id, empty.clone()],
    );
    let type_spec = q.node(
        &lean_name!("Lean.Parser.Term.typeSpec"),
        vec![q.atom(":"), hook_ty],
    );
    let sig = q.node(
        &lean_name!("Lean.Parser.Command.optDeclSig"),
        vec![empty.clone(), q.null(vec![type_spec])],
    );
    let def = q.node(
        &lean_name!("Lean.Parser.Command.definition"),
        vec![
            q.atom("def"),
            decl_id,
            sig,
            decl_val_simple(&q, val, &wds),
            empty,
        ],
    );
    let out = q.node(
        &lean_name!("Lean.Parser.Command.declaration"),
        vec![modifiers(&q, &doc, Some(&all_attrs)), def],
    );
    macro_ok(out, state)
}
