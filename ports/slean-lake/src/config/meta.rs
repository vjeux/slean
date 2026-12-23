//! Port of Lake's `Lake.Config.Meta` (`src/lake/Lake/Config/Meta.lean`, Copyright Mac Malone,
//! Apache 2.0): the `configuration` declaration (`configDecl`), expanded by `expandConfigDecl` to
//! a `structure` and, per field, its `ConfigProj` projection with its `ConfigField` instances (one
//! per name) or `ConfigParent` instance, then the `_fields` metadata and the `ConfigFields`,
//! `ConfigInfo` and `EmptyCollection` instances. The `configField`/`configDecl` parsers and the
//! `FieldView`/`FieldMetadata` structures stay the original's. Lake code is not under a heartbeat
//! budget.
//!
//! Quotation identifiers carry the macro scope of the `MacroM` context and the names the
//! quotations preresolved where they were elaborated (`namespace Lake` under `open Lean Syntax
//! Parser Command`); `Unhygienic.run` quotations have no source information.
//!
//! Layouts: a `FieldView` holds `ref`, `mods`, `id`, `ids`, `type`, `defVal`, `decl?` and the
//! `parent` byte; a `MacroM` result is `EStateM.Result.ok a s` (tag 0) or `.error e s` (tag 1).

#![forbid(unsafe_code)]

use crate::dsl::quote::{self, Quot, decl, decl_namespaces};
use crate::dsl::script::MacroCtx;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi as _, Syntax, TSyntax};
use slean_base::names::NameLit;

lean_obj::import! {
    /// `Macro.throwError`
    fn macro_throw_error(msg: LString, ctx: &Obj, state: Obj) -> Obj = "l_Lean_Macro_throwError___redArg";
    /// `Macro.throwErrorAt`
    fn macro_throw_error_at(r: &Syntax, msg: LString, ctx: &Obj, state: Obj) -> Obj = "l_Lean_Macro_throwErrorAt___redArg";
    /// The `Coe Ident (TSyntax ``Term.structInstLVal)` instance's `coe` (its `_lam_0`, ported below).
    pap fn coe_struct_inst_lval_pap() -> lean_obj::closure::Closure = "l___private_Lake_Config_Meta_0__Lake_instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil__lake___lam__0" / 1;
}

/// `instance : Coe Ident (TSyntax ``Term.structInstLVal)` (private, line 38): its closed term, the
/// `Coe` of its `_lam_0` (one field: the structure is the function itself), as the compiled
/// original's static closure `pap(_lam_0, 1)` is.
#[lean_obj::lean_export(
    "_private.Lake.Config.Meta.0.Lake.instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil_lake",
    module = "Lake.Config.Meta"
)]
pub fn inst_coe_ident_struct_inst_lval() -> Obj {
    coe_struct_inst_lval_pap().into_obj()
}

/// The namespaces open where the quotations were elaborated (their `hygieneInfo`).
const OPEN: &[NameLit] = &[
    name!("Lake"),
    name!("Lean.Parser.Command"),
    name!("Lean.Parser"),
    name!("Lean.Syntax"),
    name!("Lean"),
];

/// A failed `MacroM` computation: its `EStateM.Result.error`.
struct Failed(Obj);

type M<T> = Result<(T, Obj), Failed>;

type MacroContext = lean_types::init::prelude::Context;
type MacroState = lean_types::init::prelude::State;
type MacroResult<T> =
    lean_types::init::prelude::Result<lean_types::init::prelude::Exception, MacroState, T>;

fn ok(a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(0, [a, s], 0).finish()
}

/// A `MacroM` result's value and state, or the failed result.
fn run(r: Obj) -> M<Obj> {
    let c = r.ctor().expect("an EStateM.Result");
    if c.tag() == 0 {
        Ok((c.field(0).clone(), c.field(1).clone()))
    } else {
        Err(Failed(r))
    }
}

/// `Macro.throwError msg` under the context `ctx`.
fn throw<T>(msg: &str, ctx: &Obj, state: Obj) -> M<T> {
    Err(Failed(macro_throw_error(LString::new(msg), ctx, state)))
}

fn nil<T: Value>() -> List<T> {
    use lean_types::ListApi as _;
    List::nil()
}

fn ts(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

fn sx(t: TSyntax) -> Syntax {
    Syntax::from_obj(t.into_obj())
}

/// `stx.getId`.
fn get_id(stx: &Syntax) -> Name {
    slean_init::core_data::init::prelude::syntax_get_id(stx)
}

/// `mkIdentFrom src val`.
fn mk_ident_from(src: &Syntax, val: Name) -> Syntax {
    sx(slean_init::core_data::init::meta::defs::mk_ident_from(
        src, val, false,
    ))
}

/// `n.modifyBase f`: `f` on the name without its macro scopes, which are put back.
fn modify_base(n: Name, f: impl FnOnce(Name) -> Name) -> Name {
    use lean_types::init::prelude::MacroScopesViewApi as _;
    if slean_init::core_data::init::prelude::name_has_macro_scopes(&n) {
        let view = slean_init::core_data::init::prelude::extract_macro_scopes(n);
        let base = f(view.name().clone());
        slean_init::core_data::init::prelude::macro_scopes_view_review(view.with_name(base))
    } else {
        f(n)
    }
}

/// `structId.getId ++ base |>.str s` under `id`'s macro scopes, as an identifier from `id`.
fn member_ident(id: &Syntax, struct_id: &Syntax, s: &str) -> Syntax {
    let struct_name = get_id(struct_id);
    let n = modify_base(get_id(id), |base| {
        Name::str(
            slean_init::core_data::init::prelude::name_append(struct_name, base),
            LString::new(s),
        )
    });
    mk_ident_from(id, n)
}

/// `structId.getId.str s` (under its macro scopes), as an identifier from `structId`.
fn struct_ident(struct_id: &Syntax, s: &str) -> Syntax {
    let n = modify_base(get_id(struct_id), |base| Name::str(base, LString::new(s)));
    mk_ident_from(struct_id, n)
}

/// `Name.quoteFrom id id.getId`.
fn quote_name_from(id: &Syntax) -> Syntax {
    sx(crate::util::name::quote_from(id.clone(), get_id(id), false))
}

/// A `FieldView`.
#[derive(Clone)]
struct FieldView {
    r#ref: Syntax,
    mods: Syntax,
    id: Syntax,
    ids: Vec<Syntax>,
    ty: Syntax,
    def_val: Syntax,
    decl: Option<Syntax>,
    parent: bool,
}

impl FieldView {
    fn into_obj(self) -> Obj {
        use lean_types::OptionApi as _;
        let decl = match self.decl {
            Some(d) => lean_types::Option::some(d),
            None => lean_types::Option::none(),
        };
        Obj::new_ctor(
            0,
            [
                self.r#ref.into_obj(),
                self.mods.into_obj(),
                self.id.into_obj(),
                LArray::from_vec(self.ids).into_obj(),
                self.ty.into_obj(),
                self.def_val.into_obj(),
                decl.into_obj(),
            ],
            1,
        )
        .u8(0, self.parent as u8)
        .finish()
    }

    fn of_obj(o: &Obj) -> FieldView {
        let c = o.ctor().expect("a FieldView");
        let s = |i: usize| Syntax::cast_ref(c.field(i)).clone();
        FieldView {
            r#ref: s(0),
            mods: s(1),
            id: s(2),
            ids: LArray::<Syntax>::cast_ref(c.field(3))
                .iter()
                .cloned()
                .collect(),
            ty: s(4),
            def_val: s(5),
            decl: c
                .field(6)
                .ctor()
                .map(|d| Syntax::cast_ref(d.field(0)).clone()),
            parent: c.u8(0) != 0,
        }
    }
}

/// The `Coe Ident (TSyntax ``Term.structInstLVal)` instance's `coe stx` (its `_lam_0`):
/// `Unhygienic.run `(Term.structInstLVal| $stx:ident)`.
#[lean_obj::lean_export(
    "_private.Lake.Config.Meta.0.Lake.instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil_lake._lam_0"
)]
pub fn inst_coe_ident_struct_inst_lval_lam_0(stx: Obj) -> Obj {
    struct_inst_lval_unhygienic(Syntax::from_obj(stx)).into_obj()
}

fn struct_inst_lval_unhygienic(id: Syntax) -> Syntax {
    quote::mk_node(
        &lean_name!("Lean.Parser.Term.structInstLVal"),
        vec![id, quote::mk_null_node(vec![])],
    )
}

/// `$[$vis?:visibility]?` as declaration modifiers.
fn decl_modifiers(q: &Quot, vis: &Option<Syntax>) -> Syntax {
    let e = || q.null(vec![]);
    q.node(
        &lean_name!("Lean.Parser.Command.declModifiers"),
        vec![
            e(),
            e(),
            q.null(vis.iter().cloned().collect()),
            e(),
            e(),
            e(),
            e(),
        ],
    )
}

fn declaration(q: &Quot, mods: Syntax, decl: Syntax) -> Syntax {
    q.node(
        &lean_name!("Lean.Parser.Command.declaration"),
        vec![mods, decl],
    )
}

fn decl_id(q: &Quot, id: Syntax) -> Syntax {
    q.node(
        &lean_name!("Lean.Parser.Command.declId"),
        vec![id, q.null(vec![])],
    )
}

fn type_spec(q: &Quot, ty: Syntax) -> Syntax {
    q.node(
        &lean_name!("Lean.Parser.Term.typeSpec"),
        vec![q.atom(":"), ty],
    )
}

fn app(q: &Quot, f: Syntax, args: Vec<Syntax>) -> Syntax {
    q.node(&lean_name!("Lean.Parser.Term.app"), vec![f, q.null(args)])
}

/// `:= $val` with no termination hints or `where` declarations.
fn decl_val_simple(q: &Quot, val: Syntax) -> Syntax {
    q.node(
        &lean_name!("Lean.Parser.Command.declValSimple"),
        vec![
            q.atom(":="),
            val,
            q.node(
                &lean_name!("Lean.Parser.Termination.suffix"),
                vec![q.null(vec![]), q.null(vec![])],
            ),
            q.null(vec![]),
        ],
    )
}

/// `⟨$x⟩`.
fn anonymous_ctor(q: &Quot, x: Syntax) -> Syntax {
    q.node(
        &lean_name!("Lean.Parser.Term.anonymousCtor"),
        vec![q.atom("⟨"), q.null(vec![x]), q.atom("⟩")],
    )
}

/// `$[$vis?:visibility]? instance $instId:ident : $ty := $val`.
fn instance(q: &Quot, vis: &Option<Syntax>, inst_id: Syntax, ty: Syntax, val: Syntax) -> Syntax {
    let inst = q.node(
        &lean_name!("Lean.Parser.Command.instance"),
        vec![
            q.node(
                &lean_name!("Lean.Parser.Term.attrKind"),
                vec![q.null(vec![])],
            ),
            q.atom("instance"),
            q.null(vec![]),
            q.null(vec![decl_id(q, inst_id)]),
            q.node(
                &lean_name!("Lean.Parser.Command.declSig"),
                vec![q.null(vec![]), type_spec(q, ty)],
            ),
            decl_val_simple(q, val),
        ],
    );
    declaration(q, decl_modifiers(q, vis), inst)
}

/// A field `$lval $binders* := $val` of a structure instance.
fn struct_inst_field(q: &Quot, lval: Syntax, binders: Vec<Syntax>, val: Syntax) -> Syntax {
    let def = q.node(
        &lean_name!("Lean.Parser.Term.structInstFieldDef"),
        vec![q.atom(":="), q.null(vec![]), val],
    );
    q.node(
        &lean_name!("Lean.Parser.Term.structInstField"),
        vec![lval, q.null(vec![q.null(binders), q.null(vec![]), def])],
    )
}

/// The structure-instance left-hand side of a quotation identifier.
fn struct_inst_lval(q: &Quot, id: Syntax) -> Syntax {
    q.node(
        &lean_name!("Lean.Parser.Term.structInstLVal"),
        vec![id, q.null(vec![])],
    )
}

/// `{ $[$with* with]? $fields $[..]? $[: $ty]? }` from its parts.
fn struct_inst(
    q: &Quot,
    with: Option<Syntax>,
    fields: Vec<Syntax>,
    ellipsis: bool,
    ty: Option<Syntax>,
) -> Syntax {
    let with = match with {
        Some(s) => q.null(vec![q.null(vec![s]), q.atom("with")]),
        None => q.null(vec![]),
    };
    let ellipsis = q.node(
        &lean_name!("Lean.Parser.Term.optEllipsis"),
        vec![q.null(if ellipsis { vec![q.atom("..")] } else { vec![] })],
    );
    let ty = match ty {
        Some(t) => q.null(vec![q.atom(":"), t]),
        None => q.null(vec![]),
    };
    q.node(
        &lean_name!("Lean.Parser.Term.structInst"),
        vec![
            q.atom("{"),
            with,
            q.node(
                &lean_name!("Lean.Parser.Term.structInstFields"),
                vec![q.null(fields)],
            ),
            ellipsis,
            ty,
            q.atom("}"),
        ],
    )
}

/// `fun $binders* => $body`.
fn fun(q: &Quot, binders: Vec<Syntax>, body: Syntax) -> Syntax {
    q.node(
        &lean_name!("Lean.Parser.Term.fun"),
        vec![
            q.atom("fun"),
            q.node(
                &lean_name!("Lean.Parser.Term.basicFun"),
                vec![q.null(binders), q.null(vec![]), q.atom("=>"), body],
            ),
        ],
    )
}

/// `$x.$field` (`Term.proj`).
fn proj(q: &Quot, x: Syntax, field: Syntax) -> Syntax {
    q.node(
        &lean_name!("Lean.Parser.Term.proj"),
        vec![x, q.atom("."), field],
    )
}

/// `$x |>.$field $args*` (`Term.pipeProj`).
fn pipe_proj(q: &Quot, x: Syntax, field: Syntax, args: Vec<Syntax>) -> Syntax {
    q.node(
        &lean_name!("Lean.Parser.Term.pipeProj"),
        vec![x, q.atom("|>."), field, q.null(vec![]), q.null(args)],
    )
}

/// The quotation identifier `raw` (no preresolved names).
fn qid(q: &Quot, raw: NameLit) -> Syntax {
    q.ident(raw.text(), &slean_lean::data::names::of(raw), nil())
}

/// A field `lval := val` of a multi-line structure instance (no separator) or of an inline one.
fn simple_field(q: &Quot, lval: NameLit, val: Syntax) -> Syntax {
    struct_inst_field(q, struct_inst_lval(q, qid(q, lval)), vec![], val)
}

/// `$(fields) |>.push { name := $name, realName := $realName, $flag := $flagVal : ConfigFieldInfo }`
/// (each field on its own line, as the quotation is written).
fn push_field_info(
    q: &Quot,
    fields: Syntax,
    name_lit: Syntax,
    real_name_lit: Syntax,
    flag: NameLit,
    flag_val: Syntax,
) -> Syntax {
    let sep = || q.null(vec![]);
    let info = struct_inst(
        q,
        None,
        vec![
            simple_field(q, name!("name"), name_lit),
            sep(),
            simple_field(q, name!("realName"), real_name_lit),
            sep(),
            simple_field(q, flag, flag_val),
            sep(),
        ],
        false,
        Some(q.ident(
            "ConfigFieldInfo",
            &lean_name!("ConfigFieldInfo"),
            decl_namespaces(
                name!("Lake.ConfigFieldInfo"),
                &[name!("Lake.ConfigFieldInfo")],
            ),
        )),
    );
    pipe_proj(q, fields, qid(q, name!("push")), vec![info])
}

/// `_private.Lake.Config.Meta.0.Lake.mkConfigAuxDecls vis? structId structArity structTy views`
/// (`MacroM`): per field, its projection and instances; then the field metadata, `ConfigFields`,
/// `ConfigInfo` and `EmptyCollection` instances.
#[lean_obj::lean_export("_private.Lake.Config.Meta.0.Lake.mkConfigAuxDecls", boxed)]
pub fn mk_config_aux_decls(
    vis: lean_types::Option<TSyntax>,
    struct_id: TSyntax,
    struct_arity: Nat,
    struct_ty: TSyntax,
    views: LArray<Obj>,
    ctx: &MacroContext,
    state: MacroState,
) -> MacroResult<Obj> {
    let vis = vis
        .as_obj()
        .ctor()
        .map(|c| Syntax::cast_ref(c.field(0)).clone());
    let views: Vec<FieldView> = views.iter().map(FieldView::of_obj).collect();
    let cmds = config_aux_decls(
        &vis,
        &sx(struct_id),
        &struct_arity,
        &sx(struct_ty),
        &views,
        ctx.as_obj(),
    );
    MacroResult::from_obj(ok(LArray::from_vec(cmds).into_obj(), state.into_obj()))
}

fn config_aux_decls(
    vis: &Option<Syntax>,
    struct_id: &Syntax,
    struct_arity: &Nat,
    struct_ty: &Syntax,
    views: &[FieldView],
    ctx: &Obj,
) -> Vec<Syntax> {
    let q = MacroCtx(ctx).quot();
    // `FieldMetadata`'s default `fields`: `Unhygienic.run `(Array.empty)`
    let unhygienic = Quot::unhygienic();
    let mut fields = unhygienic.ident(
        "Array.empty",
        &lean_name!("Array.empty"),
        decl(name!("Array.empty")),
    );
    let mut cmds: Vec<Syntax> = Vec::new();
    // `({$[$(views.map (·.id)):ident],* ..})`
    let pat_fields: Vec<Syntax> = views
        .iter()
        .map(|v| {
            q.node(
                &lean_name!("Lean.Parser.Term.structInstField"),
                vec![struct_inst_lval(&q, v.id.clone()), q.null(vec![])],
            )
        })
        .collect();
    let struct_pat = struct_inst(&q, None, quote::sep_array(",", &pat_fields), true, None);
    let config_proj = q.ident(
        "ConfigProj",
        &lean_name!("ConfigProj"),
        decl_namespaces(name!("Lake.ConfigProj"), &[name!("Lake.ConfigProj")]),
    );
    let cfg = || qid(&q, name!("cfg"));
    for view in views {
        let id = &view.id;
        let proj_id = member_ident(id, struct_id, "_proj");
        // `get cfg := cfg.$id` … `mkDefault := fun $structPat => $defVal`
        let get = struct_inst_field(
            &q,
            struct_inst_lval(
                &q,
                q.ident("get", &lean_name!("get"), decl(name!("MonadState.get"))),
            ),
            vec![cfg()],
            proj(&q, cfg(), id.clone()),
        );
        let set = struct_inst_field(
            &q,
            struct_inst_lval(
                &q,
                q.ident("set", &lean_name!("set"), decl(name!("MonadStateOf.set"))),
            ),
            vec![qid(&q, name!("val")), cfg()],
            struct_inst(
                &q,
                Some(cfg()),
                vec![struct_inst_field(
                    &q,
                    struct_inst_lval_unhygienic(id.clone()),
                    vec![],
                    qid(&q, name!("val")),
                )],
                false,
                None,
            ),
        );
        let modify = struct_inst_field(
            &q,
            struct_inst_lval(
                &q,
                q.ident("modify", &lean_name!("modify"), decl(name!("modify"))),
            ),
            vec![qid(&q, name!("f")), cfg()],
            struct_inst(
                &q,
                Some(cfg()),
                vec![struct_inst_field(
                    &q,
                    struct_inst_lval_unhygienic(id.clone()),
                    vec![],
                    app(&q, qid(&q, name!("f")), vec![proj(&q, cfg(), id.clone())]),
                )],
                false,
                None,
            ),
        );
        let mk_default = struct_inst_field(
            &q,
            struct_inst_lval(&q, qid(&q, name!("mkDefault"))),
            vec![],
            fun(&q, vec![struct_pat.clone()], view.def_val.clone()),
        );
        let where_fields = q.node(
            &lean_name!("Lean.Parser.Term.structInstFields"),
            vec![q.null(vec![
                get,
                q.null(vec![]),
                set,
                q.null(vec![]),
                modify,
                q.null(vec![]),
                mk_default,
            ])],
        );
        let def = q.node(
            &lean_name!("Lean.Parser.Command.definition"),
            vec![
                q.atom("def"),
                decl_id(&q, proj_id.clone()),
                q.node(
                    &lean_name!("Lean.Parser.Command.optDeclSig"),
                    vec![
                        q.null(vec![]),
                        q.null(vec![type_spec(
                            &q,
                            app(
                                &q,
                                config_proj.clone(),
                                vec![struct_ty.clone(), view.ty.clone()],
                            ),
                        )]),
                    ],
                ),
                q.node(
                    &lean_name!("Lean.Parser.Command.whereStructInst"),
                    vec![q.atom("where"), where_fields, q.null(vec![])],
                ),
                q.null(vec![]),
            ],
        );
        cmds.push(declaration(&q, decl_modifiers(&q, vis), def));
        let real_name_lit = quote_name_from(id);
        if view.parent {
            let inst_id = member_ident(id, struct_id, "instConfigParent");
            let config_parent = q.ident(
                "ConfigParent",
                &lean_name!("ConfigParent"),
                decl_namespaces(name!("Lake.ConfigParent"), &[name!("Lake.ConfigParent")]),
            );
            cmds.push(instance(
                &q,
                vis,
                inst_id,
                app(&q, config_parent, vec![struct_ty.clone(), view.ty.clone()]),
                anonymous_ctor(&q, proj_id.clone()),
            ));
            // `withRef fields `($(fields) |>.append (ConfigFields.fields $type))`
            let qf = quot_at(ctx, &fields);
            let paren = qf.node(
                &lean_name!("Lean.Parser.Term.paren"),
                vec![
                    qf.node(
                        &lean_name!("Lean.Parser.Term.hygienicLParen"),
                        vec![qf.atom("("), qf.hygiene_info(OPEN)],
                    ),
                    app(
                        &qf,
                        qf.ident(
                            "ConfigFields.fields",
                            &lean_name!("ConfigFields.fields"),
                            decl(name!("Lake.ConfigFields.fields")),
                        ),
                        vec![view.ty.clone()],
                    ),
                    qf.atom(")"),
                ],
            );
            fields = pipe_proj(&qf, fields.clone(), qid(&qf, name!("append")), vec![paren]);
            let qf = quot_at(ctx, &fields);
            let true_id = qf.ident("true", &lean_name!("true"), decl(name!("Bool.true")));
            fields = push_field_info(
                &qf,
                fields.clone(),
                real_name_lit.clone(),
                real_name_lit,
                name!("parent"),
                true_id,
            );
        } else {
            let config_field = q.ident(
                "ConfigField",
                &lean_name!("ConfigField"),
                decl_namespaces(name!("Lake.ConfigField"), &[name!("Lake.ConfigField")]),
            );
            for (i, alias) in view.ids.iter().enumerate() {
                let canonical = i == 0;
                let name_lit = quote_name_from(alias);
                let inst_id = member_ident(alias, struct_id, "instConfigField");
                cmds.push(instance(
                    &q,
                    vis,
                    inst_id,
                    app(
                        &q,
                        config_field.clone(),
                        vec![struct_ty.clone(), name_lit.clone(), view.ty.clone()],
                    ),
                    anonymous_ctor(&q, proj_id.clone()),
                ));
                // `quote canonical`: `mkCIdent ``Bool.true` or `` ``Bool.false ``
                let canonical_lit = Syntax::from_obj(
                    slean_init::core_data::init::meta::defs::mk_c_ident_from(
                        &quote::missing(),
                        slean_lean::data::names::of(if canonical {
                            name!("Bool.true")
                        } else {
                            name!("Bool.false")
                        }),
                        false,
                    )
                    .into_obj(),
                );
                let qf = quot_at(ctx, &fields);
                fields = push_field_info(
                    &qf,
                    fields.clone(),
                    name_lit,
                    real_name_lit.clone(),
                    name!("canonical"),
                    canonical_lit,
                );
            }
        }
    }
    // `def $fieldsId:ident := $(data.fields)`
    let fields_id = struct_ident(struct_id, "_fields");
    let fields_def = q.node(
        &lean_name!("Lean.Parser.Command.definition"),
        vec![
            q.atom("def"),
            decl_id(&q, fields_id.clone()),
            q.node(
                &lean_name!("Lean.Parser.Command.optDeclSig"),
                vec![q.null(vec![]), q.null(vec![])],
            ),
            decl_val_simple(&q, fields),
            q.null(vec![]),
        ],
    );
    cmds.push(declaration(&q, decl_modifiers(&q, vis), fields_def));
    let inst_id = struct_ident(struct_id, "instConfigFields");
    let config_fields = q.ident(
        "ConfigFields",
        &lean_name!("ConfigFields"),
        decl_namespaces(name!("Lake.ConfigFields"), &[name!("Lake.ConfigFields")]),
    );
    cmds.push(instance(
        &q,
        vis,
        inst_id,
        app(&q, config_fields, vec![struct_ty.clone()]),
        anonymous_ctor(&q, fields_id.clone()),
    ));
    // `ConfigInfo `` `structId ``: `{fields := $fieldsId, arity := $(quote structArity)}`
    let inst_id = struct_ident(struct_id, "instConfigInfo");
    let struct_name_lit = quote::mk_node(
        &lean_name!("Lean.Parser.Term.doubleQuotedName"),
        vec![
            slean_init::core_data::init::prelude::mk_atom(LString::new("`")),
            slean_init::core_data::init::prelude::mk_atom(LString::new("`")),
            struct_id.clone(),
        ],
    );
    let arity = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
            LString::new(&struct_arity.to_string()),
            quote::none_info(),
        )
        .into_obj(),
    );
    let info = struct_inst(
        &q,
        None,
        vec![
            simple_field(&q, name!("fields"), fields_id),
            q.atom(","),
            simple_field(&q, name!("arity"), arity),
        ],
        false,
        None,
    );
    let config_info = q.ident(
        "ConfigInfo",
        &lean_name!("ConfigInfo"),
        decl_namespaces(name!("Lake.ConfigInfo"), &[name!("Lake.ConfigInfo")]),
    );
    cmds.push(instance(
        &q,
        vis,
        inst_id,
        app(&q, config_info, vec![struct_name_lit]),
        info,
    ));
    // `EmptyCollection $structTy := ⟨{}⟩`: `{}` is ambiguous, a `choice` node.
    let inst_id = struct_ident(struct_id, "instEmptyCollection");
    let empty_collection = q.ident(
        "EmptyCollection",
        &lean_name!("EmptyCollection"),
        decl_namespaces(name!("EmptyCollection"), &[name!("EmptyCollection")]),
    );
    let empty = q.node(
        &Name::str(Name::anonymous(), LString::new("choice")),
        vec![
            q.node(
                &Name::str(Name::anonymous(), LString::new("term{}")),
                vec![q.atom("{"), q.atom("}")],
            ),
            struct_inst(&q, None, vec![], false, None),
        ],
    );
    cmds.push(instance(
        &q,
        vis,
        inst_id,
        app(&q, empty_collection, vec![struct_ty.clone()]),
        anonymous_ctor(&q, empty),
    ));
    cmds
}

/// A quotation under `withRef r` in the context `ctx`.
fn quot_at(ctx: &Obj, r: &Syntax) -> Quot {
    MacroCtx(&MacroCtx(ctx).with_ref(r)).quot()
}

/// `_private.Lake.Config.Meta.0.Lake.mkFieldView stx` (`MacroM`, under `withRef stx`): a field's
/// view from `$mods $[$id? @]? $ids,* $bs* : $rty := $val`, its type the dependent arrow of its
/// binders, its default value the function of them and its structure binder.
#[lean_obj::lean_export("_private.Lake.Config.Meta.0.Lake.mkFieldView", boxed)]
pub fn mk_field_view(stx: TSyntax, ctx: &MacroContext, state: MacroState) -> MacroResult<Obj> {
    MacroResult::from_obj(match field_view(sx(stx), ctx.as_obj(), state.into_obj()) {
        Ok((v, s)) => ok(v.into_obj(), s),
        Err(Failed(e)) => e,
    })
}

fn field_view(stx: Syntax, ctx: &Obj, state: Obj) -> M<FieldView> {
    const ILL_FORMED: &str = "ill-formed configuration field declaration";
    let ctx = &MacroCtx(ctx).with_ref(&stx);
    if !quote::is_of_kind(&stx, &lean_name!("Lake.configField")) {
        return throw(ILL_FORMED, ctx, state);
    }
    let mods = quote::arg(&stx, 0);
    if !quote::is_of_kind(&mods, &lean_name!("Lean.Parser.Command.declModifiers")) {
        return throw(ILL_FORMED, ctx, state);
    }
    let id_q = quote::arg(&stx, 1);
    let id_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&id_q) {
        None
    } else if matches_null(&id_q, 2) {
        Some(quote::arg(&id_q, 0))
    } else {
        return throw(ILL_FORMED, ctx, state);
    };
    let sig = quote::arg(&stx, 3);
    if !quote::is_of_kind(&sig, &lean_name!("Lean.Parser.Command.declSig")) {
        return throw(ILL_FORMED, ctx, state);
    }
    let spec = quote::arg(&sig, 1);
    if !quote::is_of_kind(&spec, &lean_name!("Lean.Parser.Term.typeSpec")) {
        return throw(ILL_FORMED, ctx, state);
    }
    let ids = quote::arg(&stx, 2);
    let bs = quote::arg(&sig, 0);
    let rty = quote::arg(&spec, 1);
    let val_q = quote::arg(&stx, 4);
    let val_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&val_q) {
        None
    } else if matches_null(&val_q, 2) {
        Some(quote::arg(&val_q, 1))
    } else {
        return throw(ILL_FORMED, ctx, state);
    };
    let bs = LArray::from_vec(quote::args(&bs));
    let (bvs, state) = run(expand_binders(&bs, ctx, state))?;
    let bvs = LArray::<Obj>::from_obj(bvs);
    let ty = sx(crate::util::binder::mk_dep_arrow(&bvs, ts(rty)));
    // `$ids,*`: the identifiers without their separators
    let ids: Vec<Syntax> = quote::args(&ids).into_iter().step_by(2).collect();
    let Some(id) = id_q.or_else(|| ids.first().cloned()) else {
        return throw("expected at least one field name", ctx, state);
    };
    let ctx = &MacroCtx(ctx).with_ref(&id);
    let Some(val) = val_q else {
        return throw("expected a default value", ctx, state);
    };
    let q = MacroCtx(ctx).quot();
    // `fun $(bvs.map (·.id))* => $val`
    let bv_ids: Vec<Syntax> = bvs
        .iter()
        .map(|v| Syntax::cast_ref(v.ctor().expect("a BinderSyntaxView").field(1)).clone())
        .collect();
    let def_val = fun(&q, bv_ids, val);
    // `structSimpleBinder|$mods:declModifiers $id : $type := $defVal`
    let decl = q.node(
        &lean_name!("Lean.Parser.Command.structSimpleBinder"),
        vec![
            mods.clone(),
            id.clone(),
            q.node(
                &lean_name!("Lean.Parser.Command.optDeclSig"),
                vec![q.null(vec![]), q.null(vec![type_spec(&q, ty.clone())])],
            ),
            q.null(vec![q.node(
                &lean_name!("Lean.Parser.Term.binderDefault"),
                vec![q.atom(":="), def_val.clone()],
            )]),
        ],
    );
    Ok((
        FieldView {
            r#ref: stx,
            mods,
            id,
            ids,
            ty,
            def_val,
            decl: Some(decl),
            parent: false,
        },
        state,
    ))
}

/// `_private.Lake.Config.Meta.0.Lake.mkParentFieldView stx` (`MacroM`, under `withRef stx`): a
/// parent's view from `$[$id? :]? $type`, its name `to<Type>` by default, its default value `∅`.
#[lean_obj::lean_export("_private.Lake.Config.Meta.0.Lake.mkParentFieldView", boxed)]
pub fn mk_parent_field_view(
    stx: TSyntax,
    ctx: &MacroContext,
    state: MacroState,
) -> MacroResult<Obj> {
    MacroResult::from_obj(
        match parent_field_view(sx(stx), ctx.as_obj(), state.into_obj()) {
            Ok((v, s)) => ok(v.into_obj(), s),
            Err(Failed(e)) => e,
        },
    )
}

fn parent_field_view(stx: Syntax, ctx: &Obj, state: Obj) -> M<FieldView> {
    let ctx = &MacroCtx(ctx).with_ref(&stx);
    if !quote::is_of_kind(&stx, &lean_name!("Lean.Parser.Command.structParent")) {
        return throw("ill-formed parent", ctx, state);
    }
    let id_q = quote::arg(&stx, 0);
    let id_q = if slean_init::core_data::init::meta::defs::syntax_is_none(&id_q) {
        None
    } else if matches_null(&id_q, 2) {
        Some(quote::arg(&id_q, 0))
    } else {
        return throw("ill-formed parent", ctx, state);
    };
    let ty = quote::arg(&stx, 1);
    let id = match id_q {
        Some(id) => id,
        None => {
            // `($id:ident)` or `($id:ident $(_)*)`
            let type_id = if slean_init::core_data::init::prelude::syntax_is_ident(&ty) {
                ty.clone()
            } else if quote::is_of_kind(&ty, &lean_name!("Lean.Parser.Term.app"))
                && slean_init::core_data::init::prelude::syntax_is_ident(&quote::arg(&ty, 0))
            {
                quote::arg(&ty, 0)
            } else {
                let msg = LString::new("unsupported parent syntax");
                return Err(Failed(macro_throw_error_at(&ty, msg, ctx, state)));
            };
            let n = modify_base(get_id(&type_id), |type_name| {
                let s = get_string_bang(&type_name);
                slean_init::core_data::init::prelude::name_mk_simple(LString::new(&format!(
                    "to{s}"
                )))
            });
            mk_ident_from(&type_id, n)
        }
    };
    let q = MacroCtx(ctx).quot();
    // `(∅)`
    let def_val = q.node(
        &Name::str(Name::anonymous(), LString::new("term∅")),
        vec![q.atom("∅")],
    );
    // `FieldView`'s default `mods`: `Unhygienic.run `(declModifiers|)`
    let mods = decl_modifiers(&Quot::unhygienic(), &None);
    Ok((
        FieldView {
            r#ref: stx,
            mods,
            id: id.clone(),
            ids: vec![id],
            ty,
            def_val,
            decl: None,
            parent: true,
        },
        state,
    ))
}

/// `Lake.expandConfigDecl stx` (the `configDecl` macro, `MacroM`): `$mods configuration $declId
/// $bs* $[$ty?]? $[extends $ps?,* $[$xty?]?]? $[where $[$ctor?]? $fs?*]? $drv` as its
/// `structure` (fields as simple binders) and the auxiliary declarations, in a null node.
#[lean_obj::lean_export("Lake.expandConfigDecl", boxed)]
pub fn expand_config_decl(
    stx: Syntax,
    ctx: &MacroContext,
    state: MacroState,
) -> MacroResult<Syntax> {
    MacroResult::from_obj(match config_decl(stx, ctx.as_obj(), state.into_obj()) {
        Ok((cmds, s)) => ok(cmds.into_obj(), s),
        Err(Failed(e)) => e,
    })
}

fn config_decl(stx: Syntax, ctx: &Obj, state: Obj) -> M<Syntax> {
    const ILL_FORMED: &str = "ill-formed configuration declaration";
    if !quote::is_of_kind(&stx, &lean_name!("Lake.configDecl")) {
        return throw(ILL_FORMED, ctx, state);
    }
    let mods = quote::arg(&stx, 0);
    if !quote::is_of_kind(&mods, &lean_name!("Lean.Parser.Command.declModifiers")) {
        return throw(ILL_FORMED, ctx, state);
    }
    let tk = quote::arg(&stx, 1);
    let decl_id = quote::arg(&stx, 2);
    let bs = quote::args(&quote::arg(&stx, 3));
    let opt = |s: Syntax| -> Result<Option<Syntax>, ()> {
        if slean_init::core_data::init::meta::defs::syntax_is_none(&s) {
            Ok(None)
        } else if matches_null(&s, 1) {
            Ok(Some(quote::arg(&s, 0)))
        } else {
            Err(())
        }
    };
    let Ok(ty) = opt(quote::arg(&stx, 4)) else {
        return throw(ILL_FORMED, ctx, state);
    };
    // `$[extends $ps?,* $[$xty?]?]?`
    let Ok(ext) = opt(quote::arg(&stx, 5)) else {
        return throw(ILL_FORMED, ctx, state);
    };
    let (ps, xty) = match ext {
        None => (None, None),
        Some(e) => {
            if !quote::is_of_kind(&e, &lean_name!("Lean.Parser.Command.extends")) {
                return throw(ILL_FORMED, ctx, state);
            }
            let Ok(xty) = opt(quote::arg(&e, 2)) else {
                return throw(ILL_FORMED, ctx, state);
            };
            (Some(quote::args(&quote::arg(&e, 1))), Some(xty))
        }
    };
    // `$[where $[$ctor?]? $fs?*]?`
    let body = quote::arg(&stx, 6);
    let (ctor, fs) = if slean_init::core_data::init::meta::defs::syntax_is_none(&body) {
        (None, None)
    } else if matches_null(&body, 3) {
        let where_tk = quote::arg(&body, 0);
        let where_kind = Name::str(
            Name::str(Name::anonymous(), LString::new("token")),
            LString::new(" where "),
        );
        if !quote::is_of_kind(&where_tk, &where_kind) {
            return throw(ILL_FORMED, ctx, state);
        }
        let Ok(ctor) = opt(quote::arg(&body, 1)) else {
            return throw(ILL_FORMED, ctx, state);
        };
        (Some(ctor), Some(quote::args(&quote::arg(&body, 2))))
    } else {
        return throw(ILL_FORMED, ctx, state);
    };
    let drv = quote::arg(&stx, 7);
    // `withRef tk do`
    let ctx = &MacroCtx(ctx).with_ref(&tk);
    let bs_arr = LArray::from_vec(bs.clone());
    let (bvs, mut state) = run(expand_binders(&bs_arr, ctx, state))?;
    let bvs = LArray::<Obj>::from_obj(bvs);
    let struct_id = quote::arg(&decl_id, 0);
    // `Syntax.mkApp structId (bvs.map (⟨·.mkArgument⟩))`
    let args: Vec<Syntax> = bvs
        .iter()
        .map(|v| {
            sx(crate::util::binder::binder_syntax_view_mk_argument(
                v.clone(),
            ))
        })
        .collect();
    let struct_ty = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_app(
            ts(struct_id.clone()),
            LArray::from_vec(args).into_obj(),
        )
        .into_obj(),
    );
    let mut views: Vec<FieldView> = Vec::new();
    for f in fs.clone().unwrap_or_default() {
        let (v, s) = field_view(f, ctx, state)?;
        views.push(v);
        state = s;
    }
    // `ps.getElems`: the parents without their separators
    let parents: Vec<Syntax> = ps
        .clone()
        .unwrap_or_default()
        .into_iter()
        .step_by(2)
        .collect();
    for p in parents {
        let (v, s) = parent_field_view(p, ctx, state)?;
        views.push(v);
        state = s;
    }
    let fields: Vec<Syntax> = views.iter().filter_map(|v| v.decl.clone()).collect();
    let q = MacroCtx(ctx).quot();
    // `$mods:declModifiers structure $declId $bs* $[$ty?]? extends $ps,* $(xty?.join)? where
    // $(ctor?.join)? $fields* $drv:optDeriving`
    let structure = q.node(
        &lean_name!("Lean.Parser.Command.structure"),
        vec![
            q.node(
                &lean_name!("Lean.Parser.Command.structureTk"),
                vec![q.atom("structure")],
            ),
            decl_id,
            q.node(
                &lean_name!("Lean.Parser.Command.optDeclSig"),
                vec![q.null(bs), q.null(ty.into_iter().collect())],
            ),
            q.null(vec![q.node(
                &lean_name!("Lean.Parser.Command.extends"),
                vec![
                    q.atom("extends"),
                    q.null(ps.unwrap_or_default()),
                    q.null(xty.flatten().into_iter().collect()),
                ],
            )]),
            q.null(vec![
                q.atom("where"),
                q.null(ctor.flatten().into_iter().collect()),
                q.node(
                    &lean_name!("Lean.Parser.Command.structFields"),
                    vec![q.null(fields)],
                ),
            ]),
            drv,
        ],
    );
    let struct_cmd = declaration(&q, mods.clone(), structure);
    // `mods.raw[2].getOptional?`
    let vis = quote::get_optional(&quote::arg(&mods, 2));
    let aux = config_aux_decls(
        &vis,
        &struct_id,
        &Nat::from_u64(bvs_count(&bs_arr) as u64),
        &struct_ty,
        &views,
        ctx,
    );
    let mut cmds = vec![struct_cmd];
    cmds.extend(aux);
    Ok((quote::mk_null_node(cmds), state))
}

/// `bs.size`: the number of bracketed binders.
fn bvs_count(bs: &LArray<Syntax>) -> usize {
    bs.len()
}

/// `Lake.expandBinders bs` on `MacroM` objects.
fn expand_binders(bs: &LArray<Syntax>, ctx: &Obj, state: Obj) -> Obj {
    use lean_types::init::prelude::{Context, State};
    crate::util::binder::expand_binders(bs, Context::cast_ref(ctx), State::from_obj(state))
        .into_obj()
}

/// `stx.matchesNull n`.
fn matches_null(stx: &Syntax, n: u64) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(stx.clone(), &Nat::from_u64(n))
}

/// `n.getString!`: the last component's string (`""` after the panic of a non-string one).
fn get_string_bang(n: &Name) -> String {
    use lean_types::init::prelude::{InhabitedApi as _, NameView};
    match n.view() {
        NameView::Str { str, .. } => str.as_str().to_owned(),
        _ => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Init.Meta.Defs"),
                &LString::new("Lean.Name.getString!"),
                Nat::small(0),
                Nat::small(0),
                &LString::new("unreachable code has been reached"),
            );
            let _: Obj = lean_types::externs::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::mk(LString::new("").into_obj()),
                msg,
            );
            String::new()
        }
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.configDecl", module = "Lake.Config.Meta")] pub c_l_lake_configdecl "Lake.configDecl" = {
        let v72_x_1 = s("optDeriving");
        let v72_x_2 = c_l_lake_configdecl_closed_31();
        let v72_x_3 = c_l_lake_configdecl_closed_25();
        let v72_x_4 = c_l_lake_configdecl_closed_24();
        let v73_x_1 = f_l_lean_name_mkstr4(v72_x_4.clone(), v72_x_3.clone(), v72_x_2.clone(), v72_x_1.clone());
        let v74_x_1 = ctor(8, [v73_x_1.clone()], 0).finish();
        let v64_x_1 = c_l_lake_configfield();
        let v63_x_1 = s("ppGroup");
        let v64_x_2 = f_l_lean_name_mkstr1(v63_x_1.clone());
        let v65_x_1 = ctor(1, [v64_x_2.clone(), v64_x_1.clone()], 0).finish();
        let v59_x_1 = s("colGe");
        let v60_x_1 = f_l_lean_name_mkstr1(v59_x_1.clone());
        let v61_x_1 = ctor(0, [v60_x_1.clone()], 0).finish();
        let v55_x_1 = s("ppLine");
        let v56_x_1 = f_l_lean_name_mkstr1(v55_x_1.clone());
        let v61_x_2 = ctor(0, [v56_x_1.clone()], 0).finish();
        let v61_x_3 = c_l_lake_configfield_closed_4();
        let v65_x_2 = ctor(2, [v61_x_3.clone(), v61_x_2.clone(), v61_x_1.clone()], 0).finish();
        let v65_x_3 = c_l_lake_configfield_closed_4();
        let v66_x_1 = ctor(2, [v65_x_3.clone(), v65_x_2.clone(), v65_x_1.clone()], 0).finish();
        let v53_x_1 = s("manyIndent");
        let v66_x_2 = f_l_lean_name_mkstr1(v53_x_1.clone());
        let v67_x_1 = ctor(1, [v66_x_2.clone(), v66_x_1.clone()], 0).finish();
        let v48_x_1 = s("structCtor");
        let v48_x_2 = c_l_lake_configdecl_closed_31();
        let v48_x_3 = c_l_lake_configdecl_closed_25();
        let v48_x_4 = c_l_lake_configdecl_closed_24();
        let v49_x_1 = f_l_lean_name_mkstr4(v48_x_4.clone(), v48_x_3.clone(), v48_x_2.clone(), v48_x_1.clone());
        let v50_x_1 = ctor(8, [v49_x_1.clone()], 0).finish();
        let v50_x_2 = c_l_lake_configfield_closed_11();
        let v51_x_1 = ctor(1, [v50_x_2.clone(), v50_x_1.clone()], 0).finish();
        let v43_x_1 = c_l_lake_configdecl_closed_44();
        let v44_x_1 = ctor(5, [v43_x_1.clone()], 0).finish();
        let v42_x_1 = c_l_lake_configdecl_closed_44();
        let v42_x_2 = c_l_lake_configdecl_closed_41();
        let v44_x_2 = f_l_lean_name_mkstr2(v42_x_2.clone(), v42_x_1.clone());
        let v44_x_3 = c_l_lake_configdecl_closed_44();
        let v45_x_1 = ctor(9, [v44_x_3.clone(), v44_x_2.clone(), v44_x_1.clone()], 0).finish();
        let v41_x_1 = c_l_lake_configfield_closed_32();
        let v40_x_1 = c_l_lake_configfield_closed_31();
        let v40_x_2 = c_l_lake_configdecl_closed_41();
        let v41_x_2 = f_l_lean_name_mkstr2(v40_x_2.clone(), v40_x_1.clone());
        let v41_x_3 = c_l_lake_configfield_closed_31();
        let v45_x_2 = ctor(9, [v41_x_3.clone(), v41_x_2.clone(), v41_x_1.clone()], 0).finish();
        let v39_x_1 = s("orelse");
        let v45_x_3 = f_l_lean_name_mkstr1(v39_x_1.clone());
        let v51_x_2 = ctor(2, [v45_x_3.clone(), v45_x_2.clone(), v45_x_1.clone()], 0).finish();
        let v51_x_3 = c_l_lake_configfield_closed_4();
        let v67_x_2 = ctor(2, [v51_x_3.clone(), v51_x_2.clone(), v51_x_1.clone()], 0).finish();
        let v67_x_3 = c_l_lake_configfield_closed_4();
        let v68_x_1 = ctor(2, [v67_x_3.clone(), v67_x_2.clone(), v67_x_1.clone()], 0).finish();
        let v68_x_2 = c_l_lake_configfield_closed_11();
        let v70_x_1 = ctor(1, [v68_x_2.clone(), v68_x_1.clone()], 0).finish();
        let v31_x_1 = s("extends");
        let v31_x_2 = c_l_lake_configdecl_closed_31();
        let v31_x_3 = c_l_lake_configdecl_closed_25();
        let v31_x_4 = c_l_lake_configdecl_closed_24();
        let v32_x_1 = f_l_lean_name_mkstr4(v31_x_4.clone(), v31_x_3.clone(), v31_x_2.clone(), v31_x_1.clone());
        let v33_x_1 = ctor(8, [v32_x_1.clone()], 0).finish();
        let v33_x_2 = c_l_lake_configfield_closed_11();
        let v34_x_1 = ctor(1, [v33_x_2.clone(), v33_x_1.clone()], 0).finish();
        let v26_x_1 = s("optType");
        let v26_x_2 = s("Term");
        let v26_x_3 = c_l_lake_configdecl_closed_25();
        let v26_x_4 = c_l_lake_configdecl_closed_24();
        let v27_x_1 = f_l_lean_name_mkstr4(v26_x_4.clone(), v26_x_3.clone(), v26_x_2.clone(), v26_x_1.clone());
        let v29_x_1 = ctor(8, [v27_x_1.clone()], 0).finish();
        let v20_x_1 = s("bracketedBinder");
        let v21_x_1 = f_l_lean_name_mkstr1(v20_x_1.clone());
        let v22_x_1 = ctor(0, [v21_x_1.clone()], 0).finish();
        let v16_x_1 = s("ppSpace");
        let v17_x_1 = f_l_lean_name_mkstr1(v16_x_1.clone());
        let v22_x_2 = ctor(0, [v17_x_1.clone()], 0).finish();
        let v22_x_3 = c_l_lake_configfield_closed_4();
        let v23_x_1 = ctor(2, [v22_x_3.clone(), v22_x_2.clone(), v22_x_1.clone()], 0).finish();
        let v14_x_1 = s("many");
        let v23_x_2 = f_l_lean_name_mkstr1(v14_x_1.clone());
        let v29_x_2 = ctor(1, [v23_x_2.clone(), v23_x_1.clone()], 0).finish();
        let v29_x_3 = c_l_lake_configfield_closed_4();
        let v34_x_2 = ctor(2, [v29_x_3.clone(), v29_x_2.clone(), v29_x_1.clone()], 0).finish();
        let v34_x_3 = c_l_lake_configfield_closed_4();
        let v35_x_1 = ctor(2, [v34_x_3.clone(), v34_x_2.clone(), v34_x_1.clone()], 0).finish();
        let v12_x_1 = s("ppIndent");
        let v35_x_2 = f_l_lean_name_mkstr1(v12_x_1.clone());
        let v36_x_1 = ctor(1, [v35_x_2.clone(), v35_x_1.clone()], 0).finish();
        let v77_x_1 = s("declId");
        let v9_x_1 = f_l_lean_name_mkstr1(v77_x_1.clone());
        let v10_x_1 = ctor(0, [v9_x_1.clone()], 0).finish();
        let v58_x_1 = s("configuration ");
        let v69_x_1 = ctor(5, [v58_x_1.clone()], 0).finish();
        let v28_x_1 = s("declModifiers");
        let v38_x_1 = f_l_lean_name_mkstr1(v28_x_1.clone());
        let v69_x_2 = ctor(0, [v38_x_1.clone()], 0).finish();
        let v69_x_3 = c_l_lake_configfield_closed_4();
        let v10_x_2 = ctor(2, [v69_x_3.clone(), v69_x_2.clone(), v69_x_1.clone()], 0).finish();
        let v10_x_3 = c_l_lake_configfield_closed_4();
        let v36_x_2 = ctor(2, [v10_x_3.clone(), v10_x_2.clone(), v10_x_1.clone()], 0).finish();
        let v36_x_3 = c_l_lake_configfield_closed_4();
        let v70_x_2 = ctor(2, [v36_x_3.clone(), v36_x_2.clone(), v36_x_1.clone()], 0).finish();
        let v70_x_3 = c_l_lake_configfield_closed_4();
        let v74_x_2 = ctor(2, [v70_x_3.clone(), v70_x_2.clone(), v70_x_1.clone()], 0).finish();
        let v74_x_3 = c_l_lake_configfield_closed_4();
        let v75_x_1 = ctor(2, [v74_x_3.clone(), v74_x_2.clone(), v74_x_1.clone()], 0).finish();
        let v75_x_2 = nat(1022);
        let v8_x_1 = s("configDecl");
        let v8_x_2 = c_l_lake_configfield_closed_1();
        let v75_x_3 = f_l_lean_name_mkstr2(v8_x_2.clone(), v8_x_1.clone());
        ctor(3, [v75_x_3.clone(), v75_x_2.clone(), v75_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_configdecl_closed_24 "Lake.configDecl._closed_24" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lake_configdecl_closed_25 "Lake.configDecl._closed_25" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lake_configdecl_closed_31 "Lake.configDecl._closed_31" = { s("Command") } }
    lean_obj::lean_const! { pub(crate) c_l_lake_configdecl_closed_41 "Lake.configDecl._closed_41" = { s("token") } }
    lean_obj::lean_const! { pub(crate) c_l_lake_configdecl_closed_44 "Lake.configDecl._closed_44" = { s(" where ") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.configField", module = "Lake.Config.Meta")] pub c_l_lake_configfield "Lake.configField" = {
        let v101_x_1 = nat(0);
        let v100_x_1 = s("term");
        let v101_x_2 = f_l_lean_name_mkstr1(v100_x_1.clone());
        let v102_x_1 = ctor(7, [v101_x_2.clone(), v101_x_1.clone()], 0).finish();
        let v102_x_2 = c_l_lake_configfield_closed_32();
        let v102_x_3 = c_l_lake_configfield_closed_4();
        let v103_x_1 = ctor(2, [v102_x_3.clone(), v102_x_2.clone(), v102_x_1.clone()], 0).finish();
        let v103_x_2 = c_l_lake_configfield_closed_11();
        let v104_x_1 = ctor(1, [v103_x_2.clone(), v103_x_1.clone()], 0).finish();
        let v95_x_1 = s("declSig");
        let v96_x_1 = f_l_lean_name_mkstr1(v95_x_1.clone());
        let v98_x_1 = ctor(0, [v96_x_1.clone()], 0).finish();
        let v91_x_1 = 0u8;
        let v90_x_1 = s(", ");
        let v91_x_2 = ctor(5, [v90_x_1.clone()], 0).finish();
        let v91_x_3 = s(",");
        let v91_x_4 = c_l_lake_configfield_closed_14();
        let v92_x_1 = ctor(11, [v91_x_4.clone(), v91_x_3.clone(), v91_x_2.clone()], 1).u8(0, v91_x_1).finish();
        let v82_x_1 = s(" @ ");
        let v83_x_1 = ctor(5, [v82_x_1.clone()], 0).finish();
        let v83_x_2 = c_l_lake_configfield_closed_14();
        let v83_x_3 = c_l_lake_configfield_closed_4();
        let v84_x_1 = ctor(2, [v83_x_3.clone(), v83_x_2.clone(), v83_x_1.clone()], 0).finish();
        let v84_x_2 = c_l_lake_configfield_closed_6();
        let v85_x_1 = ctor(1, [v84_x_2.clone(), v84_x_1.clone()], 0).finish();
        let v85_x_2 = c_l_lake_configfield_closed_11();
        let v87_x_1 = ctor(1, [v85_x_2.clone(), v85_x_1.clone()], 0).finish();
        let v108_x_1 = s("nestedDeclModifiers");
        let v109_x_1 = f_l_lean_name_mkstr1(v108_x_1.clone());
        let v87_x_2 = ctor(0, [v109_x_1.clone()], 0).finish();
        let v87_x_3 = c_l_lake_configfield_closed_4();
        let v92_x_2 = ctor(2, [v87_x_3.clone(), v87_x_2.clone(), v87_x_1.clone()], 0).finish();
        let v92_x_3 = c_l_lake_configfield_closed_4();
        let v93_x_1 = ctor(2, [v92_x_3.clone(), v92_x_2.clone(), v92_x_1.clone()], 0).finish();
        let v93_x_2 = c_l_lake_configfield_closed_6();
        let v98_x_2 = ctor(1, [v93_x_2.clone(), v93_x_1.clone()], 0).finish();
        let v98_x_3 = c_l_lake_configfield_closed_4();
        let v104_x_2 = ctor(2, [v98_x_3.clone(), v98_x_2.clone(), v98_x_1.clone()], 0).finish();
        let v104_x_3 = c_l_lake_configfield_closed_4();
        let v105_x_1 = ctor(2, [v104_x_3.clone(), v104_x_2.clone(), v104_x_1.clone()], 0).finish();
        let v86_x_1 = c_l_lake_configfield_closed_0();
        let v86_x_2 = c_l_lake_configfield_closed_1();
        let v105_x_2 = f_l_lean_name_mkstr2(v86_x_2.clone(), v86_x_1.clone());
        let v105_x_3 = c_l_lake_configfield_closed_0();
        ctor(9, [v105_x_3.clone(), v105_x_2.clone(), v105_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_configfield_closed_0 "Lake.configField._closed_0" = { s("configField") } }
    lean_obj::lean_const! { pub(crate) c_l_lake_configfield_closed_1 "Lake.configField._closed_1" = { s("Lake") } }
    lean_obj::lean_const! { pub(crate) c_l_lake_configfield_closed_11 "Lake.configField._closed_11" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lake_configfield_closed_14 "Lake.configField._closed_14" = { let v80_x_1 = s("ident"); let x_1 = f_l_lean_name_mkstr1(v80_x_1.clone()); ctor(0, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lake_configfield_closed_31 "Lake.configField._closed_31" = { s(" := ") } }
    lean_obj::lean_const! { pub(crate) c_l_lake_configfield_closed_32 "Lake.configField._closed_32" = { let x_1 = c_l_lake_configfield_closed_31(); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lake_configfield_closed_4 "Lake.configField._closed_4" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lake_configfield_closed_6 "Lake.configField._closed_6" = { let x_1 = s("atomic"); f_l_lean_name_mkstr1(x_1.clone()) } }
}
