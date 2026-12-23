//! Port of Lake's `Lake.DSL.DeclUtil` (`src/lake/Lake/DSL/DeclUtil.lean`): the declarative
//! configuration of a Lake declaration (`where` fields or a structure instance), elaborated as a
//! `def` of the configuration type, and the shared syntax helpers of the DSL's commands. Lake
//! code is not under a heartbeat budget.
//!
//! The quotations are built with [`super::quote`]; their kinds and atoms are the compiled closed
//! constants'. A `ConfigFieldInfo` holds `name`, `realName` and the byte `canonical`; a
//! `ConfigInfo` instance holds the field list and the field map (field 1).

#![forbid(unsafe_code)]

use super::quote::{self, Quot};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Name, NameApi as _, Syntax, SyntaxApi, TSyntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::monad::CommandM;
use slean_base::names::NameLit;
use slean_lean::core::rt::monad_env::throw_error_at;

type R<T> = Result<T, Exception>;

lean_obj::import! {
    /// `Elab.Term.mkFreshIdent ref canonical` (generic: `[Monad m] [MonadQuotation m]`): the action.
    fn mk_fresh_ident_generic(i_monad: Obj, i_quot: Obj, r: Syntax, canonical: u8) -> Obj = "l_Lean_Elab_Term_mkFreshIdent"(_, i_monad, i_quot, r, canonical);
    /// `MessageData.ofConstName`
    fn of_const_name(n: Name, full_names: bool) -> MessageData = "l_Lean_MessageData_ofConstName";
    /// `MessageData.ofName`
    fn of_name(n: Name) -> MessageData = "l_Lean_MessageData_ofName";
    /// `stringToMessageData`
    fn string_to_message_data(s: LString) -> MessageData = "l_Lean_stringToMessageData";
    /// `Lean.mkIdentFrom`
    fn mk_ident_from(src: &Syntax, val: Name, canonical: bool) -> Syntax = "l_Lean_mkIdentFrom";
    /// `Lean.TSyntax.getString`
    fn tsyntax_get_string(stx: &Syntax) -> LString = "l_Lean_TSyntax_getString";
    /// `Lean.TSyntax.getId`
    pub(crate) fn tsyntax_get_id(stx: &Syntax) -> Name = "l_Lean_TSyntax_getId";
    /// `Lean.Syntax.getHeadInfo`
    fn get_head_info(stx: &Syntax) -> lean_types::init::prelude::SourceInfo = "l_Lean_Syntax_getHeadInfo";
}

/// `m₁ ++ m₂` of messages (`MessageData.compose`, constructor 7).
fn compose(a: MessageData, b: MessageData) -> MessageData {
    MessageData::from_obj(Obj::new_ctor(7, [a.into_obj(), b.into_obj()], 0).finish())
}

pub(crate) fn msg(s: &str) -> MessageData {
    string_to_message_data(LString::new(s))
}

/// `Lake.DSL.packageDeclName`: `` `_package ``.
#[lean_obj::lean_export("Lake.DSL.packageDeclName", module = "Lake.DSL.DeclUtil")]
pub fn package_decl_name() -> Name {
    lean_name!("_package")
}

/// `TSepArray.getElems`: every other element.
fn sep_elems(xs: &[Syntax]) -> Vec<Syntax> {
    xs.iter().step_by(2).cloned().collect()
}

/// `Lake.DSL.expandAttrs attrs?`: the attribute instances of `@[...]`, none for anything else.
#[lean_obj::lean_export("Lake.DSL.expandAttrs")]
pub fn expand_attrs(attrs: lean_types::Option<TSyntax>) -> LArray<TSyntax> {
    LArray::from_obj(expand_attrs_s(lean_types::Option::from_obj(attrs.into_obj())).into_obj())
}

/// [`expand_attrs`] on untyped syntax.
pub(crate) fn expand_attrs_s(attrs: lean_types::Option<Syntax>) -> LArray<Syntax> {
    use lean_types::containers::OptionApi;
    let Some(attrs) = attrs.get() else {
        return LArray::new();
    };
    if !quote::is_of_kind(attrs, &lean_name!("Lean.Parser.Term.attributes")) {
        return LArray::new();
    }
    LArray::from_vec(sep_elems(&quote::args(&quote::arg(attrs, 1))))
}

/// `Lake.DSL.expandIdentOrStrAsIdent stx`: the identifier, or the string as a one-component
/// identifier (`missing` for anything else).
#[lean_obj::lean_export("Lake.DSL.expandIdentOrStrAsIdent")]
pub fn expand_ident_or_str_as_ident(stx: TSyntax) -> TSyntax {
    TSyntax::from_obj(expand_ident_or_str_as_ident_s(Syntax::from_obj(stx.into_obj())).into_obj())
}

/// [`expand_ident_or_str_as_ident`] on untyped syntax.
pub(crate) fn expand_ident_or_str_as_ident_s(stx: Syntax) -> Syntax {
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.identOrStr")) {
        return Syntax::missing();
    }
    let x = quote::arg(&stx, 0);
    if quote::is_of_kind(&x, &lean_name!("ident")) {
        return x;
    }
    if quote::is_of_kind(&x, &lean_name!("str")) {
        use lean_types::init::prelude::NameApi;
        let s = tsyntax_get_string(&x);
        return mk_ident_from(&x, Name::str(Name::anonymous(), s), false);
    }
    Syntax::missing()
}

/// `Lake.DSL.expandIdentOrStrAsStrLit stx` (new in v4.37): the string, or the identifier's name
/// (unescaped) as a string literal at the identifier's position (`missing` for anything else).
#[lean_obj::lean_export("Lake.DSL.expandIdentOrStrAsStrLit")]
pub fn expand_ident_or_str_as_str_lit(stx: TSyntax) -> TSyntax {
    TSyntax::from_obj(expand_ident_or_str_as_str_lit_s(Syntax::from_obj(stx.into_obj())).into_obj())
}

/// [`expand_ident_or_str_as_str_lit`] on untyped syntax.
pub(crate) fn expand_ident_or_str_as_str_lit_s(stx: Syntax) -> Syntax {
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.identOrStr")) {
        return Syntax::missing();
    }
    let x = quote::arg(&stx, 0);
    if quote::is_of_kind(&x, &lean_name!("ident")) {
        let val = slean_init::core_data::init::data::to_string::name::name_to_string(
            tsyntax_get_id(&x),
            false,
        );
        let info = slean_init::core_data::init::prelude::source_info_from_ref(&x, false);
        return Syntax::from_obj(
            slean_init::core_data::init::meta::defs::syntax_mk_str_lit(val, info).into_obj(),
        );
    }
    if quote::is_of_kind(&x, &lean_name!("str")) {
        return x;
    }
    Syntax::missing()
}

/// The `MacroM` context's reference, main module and macro scope (`Macro.Context`'s fields 5, 1
/// and 2).
fn macro_quot(ctx: &Obj) -> Quot {
    let c = ctx.ctor().expect("a Macro.Context");
    Quot::new(
        Syntax::cast_ref(c.field(5)),
        Name::cast_ref(c.field(1)).clone(),
        lean_obj::Nat::cast_ref(c.field(2)).clone(),
    )
}

/// The namespaces open where `expandOptSimpleBinder`'s quotations are.
const OPEN_BINDER: &[NameLit] = &[
    name!("Lake.DSL"),
    name!("Lean.Parser.Term"),
    name!("Lean.Parser.Command"),
    name!("Lean.Parser"),
    name!("Lean"),
];

/// `` `(funBinder| _) ``: a hole.
fn hole(q: &Quot) -> Syntax {
    q.node(&lean_name!("Lean.Parser.Term.hole"), vec![q.atom("_")])
}

/// `Lake.DSL.expandOptSimpleBinder stx?` (`MacroM`): the binder of a script or hook function,
/// `($id : $ty)` (`_` without a type), `$id`, or `_`.
#[lean_obj::lean_export("Lake.DSL.expandOptSimpleBinder", boxed)]
pub fn expand_opt_simple_binder(
    stx: lean_types::Option<TSyntax>,
    ctx: &lean_types::init::prelude::Context,
    state: lean_types::init::prelude::State,
) -> lean_types::init::prelude::Result<Exception, lean_types::init::prelude::State, TSyntax> {
    let r = expand_opt_simple_binder_s(
        lean_types::Option::from_obj(stx.into_obj()),
        ctx.as_obj(),
        state.into_obj(),
    );
    lean_types::init::prelude::Result::from_obj(r)
}

/// [`expand_opt_simple_binder`] on untyped syntax and `MacroM` objects.
pub(crate) fn expand_opt_simple_binder_s(
    stx: lean_types::Option<Syntax>,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    use lean_types::containers::OptionApi;
    let q = macro_quot(ctx);
    let ok = |s: Syntax, st: Obj| Obj::new_ctor(0, [s.into_obj(), st], 0).finish();
    let Some(stx) = stx.get() else {
        return ok(hole(&q), state);
    };
    if !quote::is_of_kind(stx, &lean_name!("Lake.DSL.simpleBinder")) {
        return ok(hole(&q), state);
    }
    let b = quote::arg(stx, 0);
    if quote::is_of_kind(&b, &lean_name!("ident")) {
        // `(funBinder| $id)`
        return ok(b, state);
    }
    if !quote::is_of_kind(&b, &lean_name!("Lake.DSL.bracketedSimpleBinder")) {
        return ok(hole(&q), state);
    }
    let id = quote::arg(&b, 1);
    // `$[: $ty?]?`: none, or `:` and the type; anything else is no match (a hole).
    let opt = quote::arg(&b, 2);
    let ty = if slean_init::core_data::init::meta::defs::syntax_is_none(&opt) {
        hole(&q)
    } else if matches_null(&opt, 2) {
        quote::arg(&opt, 1)
    } else {
        return ok(hole(&q), state);
    };
    // `(funBinder| ($id : $ty))`
    let lparen = q.node(
        &lean_name!("Lean.Parser.Term.hygienicLParen"),
        vec![q.atom("("), q.hygiene_info(OPEN_BINDER)],
    );
    let stx = q.node(
        &lean_name!("Lean.Parser.Term.typeAscription"),
        vec![lparen, id, q.atom(":"), q.null(vec![ty]), q.atom(")")],
    );
    ok(stx, state)
}

/// `Lake.DSL.mkConfigFields tyName infos fs` (private): the fields of a configuration as
/// structure instance fields, each under its real name (aliases and duplicates warned about,
/// unknown fields warned about and dropped), in name order.
#[lean_obj::lean_export("_private.Lake.DSL.DeclUtil.0.Lake.DSL.mkConfigFields", boxed)]
pub fn mk_config_fields(
    m: &mut CommandM<'_>,
    ty_name: Name,
    infos: &Obj,
    fs: &LArray<TSyntax>,
) -> R<TSyntax> {
    let fs = LArray::<Syntax>::cast_ref(fs.as_obj());
    mk_config_fields_s(m, ty_name, infos, fs).map(|s| TSyntax::from_obj(s.into_obj()))
}

/// [`mk_config_fields`] on untyped syntax.
pub(crate) fn mk_config_fields_s(
    m: &mut CommandM<'_>,
    ty_name: Name,
    infos: &Obj,
    fs: &LArray<Syntax>,
) -> R<Syntax> {
    use slean_rt::containers::TreeMapExt;
    type NameMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj>;
    let infos = NameMap::from_obj(infos.clone());
    let mut fields = NameMap::empty();
    for x in fs.iter() {
        if !quote::is_of_kind(x, &lean_name!("Lake.DSL.declField")) {
            throw_error_at::<_, ()>(m, x, msg("ill-formed field declaration syntax"))?;
            continue;
        }
        let id = quote::arg(x, 0);
        let val = quote::arg(x, 2);
        let field_name = tsyntax_get_id(&id);
        // `.fieldId x fieldName {} tyName` (constructor 3).
        let info = Obj::new_ctor(
            3,
            [
                x.clone().into_obj(),
                {
                    use lean_types::containers::OptionApi;
                    lean_types::Option::some(field_name.clone()).into_obj()
                },
                slean_lean::lean_globals::lean::local_context::EMPTY
                    .get()
                    .clone()
                    .into_obj(),
                ty_name.clone().into_obj(),
            ],
            0,
        )
        .finish();
        add_completion_info(m, info)?;
        match infos.get(slean_rt::containers::name::quick_cmp, &field_name) {
            Some(info) => {
                let c = info.ctor().expect("a ConfigFieldInfo");
                let real = Name::cast_ref(c.field(1)).clone();
                let canonical = c.u8(0) != 0;
                if !canonical && fields.contains(slean_rt::containers::name::quick_cmp, &real) {
                    let r = of_name(real.clone());
                    let w = compose(msg("redefined field '"), r.clone());
                    let w = compose(w, msg("' ('"));
                    let w = compose(w, of_name(field_name.clone()));
                    let w = compose(w, msg("' is an alias of '"));
                    let w = compose(w, r);
                    let w = compose(w, msg("')"));
                    log_warning_at(m, &id, w)?;
                }
                // `{ref := id, val}` (`Field`: `ref`, `val`).
                let field = Obj::new_ctor(0, [id.into_obj(), val.into_obj()], 0).finish();
                fields = fields.insert(slean_rt::containers::name::quick_cmp, real, field);
            }
            None => {
                let w = compose(msg("unknown '"), of_const_name(ty_name.clone(), false));
                let w = compose(w, msg("' field '"));
                let w = compose(w, of_name(field_name));
                let w = compose(w, msg("'"));
                log_warning_at(m, &id, w)?;
            }
        }
    }
    // An unhygienic quotation: no source info, which would break field completion.
    let q = Quot::unhygienic();
    let entries: Vec<Syntax> = fields.foldl(Vec::new(), |mut a, k, f| {
        let c = f.ctor().expect("a Field");
        let id = mk_ident_from(Syntax::cast_ref(c.field(0)), k.clone(), true);
        let val = Syntax::cast_ref(c.field(1)).clone();
        // `(Term.structInstField| $id:ident := $val)`
        let lval = q.node(
            &lean_name!("Lean.Parser.Term.structInstLVal"),
            vec![id, q.null(vec![])],
        );
        let def = q.node(
            &lean_name!("Lean.Parser.Term.structInstFieldDef"),
            vec![q.atom(":="), q.null(vec![]), val],
        );
        let rest = q.null(vec![q.null(vec![]), q.null(vec![]), def]);
        a.push(q.node(
            &lean_name!("Lean.Parser.Term.structInstField"),
            vec![lval, rest],
        ));
        a
    });
    Ok(quote::mk_node(
        &lean_name!("Lean.Parser.Term.structInstFields"),
        vec![quote::mk_sep(&entries, quote::mk_null_node(vec![]))],
    ))
}

/// `Lake.DSL.mkConfigDeclIdent stx?`: the declaration's identifier, a fresh one without a name.
#[lean_obj::lean_export("Lake.DSL.mkConfigDeclIdent", boxed)]
pub fn mk_config_decl_ident(m: &mut CommandM<'_>, stx: lean_types::Option<TSyntax>) -> R<TSyntax> {
    mk_config_decl_ident_s(m, lean_types::Option::from_obj(stx.into_obj()))
        .map(|s| TSyntax::from_obj(s.into_obj()))
}

/// [`mk_config_decl_ident`] on untyped syntax.
pub(crate) fn mk_config_decl_ident_s(
    m: &mut CommandM<'_>,
    stx: lean_types::Option<Syntax>,
) -> R<Syntax> {
    use lean_types::containers::OptionApi;
    match stx.get() {
        Some(stx) => Ok(expand_ident_or_str_as_ident_s(stx.clone())),
        None => {
            let r = slean_elab_ref(m);
            mk_fresh_ident(m, &r, false)
        }
    }
}

/// `getRef` in `CommandElabM`.
fn slean_elab_ref(m: &mut CommandM<'_>) -> Syntax {
    use lean_types::lean::elab::command::ContextApi;
    m.ctx().r#ref().clone()
}

/// `Lake.DSL.elabConfig tyName id ty config`: the configuration's definition (`mkConfigDef`),
/// elaborated as the expansion of `config`.
#[lean_obj::lean_export("Lake.DSL.elabConfig", boxed)]
pub fn elab_config(
    m: &mut CommandM<'_>,
    ty_name: Name,
    info: &Obj,
    id: TSyntax,
    ty: TSyntax,
    config: TSyntax,
) -> R<()> {
    let s = |t: TSyntax| Syntax::from_obj(t.into_obj());
    elab_config_s(m, ty_name, info, s(id), s(ty), s(config)).map(drop)
}

/// [`elab_config`] on untyped syntax.
pub(crate) fn elab_config_s(
    m: &mut CommandM<'_>,
    ty_name: Name,
    info: &Obj,
    id: Syntax,
    ty: Syntax,
    config: Syntax,
) -> R<Obj> {
    let cmd = mk_config_def_s(m, ty_name, info, id, ty, config.clone())?;
    let elab = elab_command_pap(cmd.clone());
    slean_lean::elab::command::with_macro_expansion(m, config, cmd, elab.into_obj())
}

/// `Lake.DSL.mkConfigDef tyName id ty config` (new in v4.37, split out of `elabConfig`): `def $id
/// : $ty where ...` of the configuration's fields (the `where` token keeps its original info,
/// which field completion needs).
#[lean_obj::lean_export("Lake.DSL.mkConfigDef", boxed)]
pub fn mk_config_def(
    m: &mut CommandM<'_>,
    ty_name: Name,
    info: &Obj,
    id: TSyntax,
    ty: TSyntax,
    config: TSyntax,
) -> R<TSyntax> {
    let s = |t: TSyntax| Syntax::from_obj(t.into_obj());
    mk_config_def_s(m, ty_name, info, s(id), s(ty), s(config))
        .map(|cmd| TSyntax::from_obj(cmd.into_obj()))
}

/// [`mk_config_def`] on untyped syntax.
pub(crate) fn mk_config_def_s(
    m: &mut CommandM<'_>,
    ty_name: Name,
    info: &Obj,
    id: Syntax,
    ty: Syntax,
    config: Syntax,
) -> R<Syntax> {
    let bad = |m: &mut CommandM<'_>, config: &Syntax| -> R<Syntax> {
        throw_error_at(m, config, msg("ill-formed configuration syntax"))
    };
    if !quote::is_of_kind(&config, &lean_name!("Lake.DSL.optConfig")) {
        return bad(m, &config);
    }
    let opt = quote::arg(&config, 0);
    // `(optConfig| )`
    let (where_info, fs, wds) = if matches_null(&opt, 0) {
        (quote::none_info(), Vec::new(), None)
    } else if matches_null(&opt, 1) {
        let v = quote::arg(&opt, 0);
        let fields_kind = lean_name!("Lean.Parser.Term.structInstFields");
        if quote::is_of_kind(&v, &lean_name!("Lake.DSL.declValWhere")) {
            // `(optConfig| where%$tk $fs;* $[$wds?:whereDecls]?)`
            let fields = quote::arg(&v, 1);
            if !quote::is_of_kind(&fields, &fields_kind) {
                return bad(m, &config);
            }
            let tk = quote::arg(&v, 0);
            let Some(wds) = where_decls(&quote::arg(&v, 2)) else {
                return bad(m, &config);
            };
            let fs = sep_elems(&quote::args(&quote::arg(&fields, 0)));
            (get_head_info(&tk), fs, wds)
        } else if quote::is_of_kind(&v, &lean_name!("Lake.DSL.declValStruct")) {
            // `(optConfig| {%$tk $fs;* } $[$wds?:whereDecls]?)`
            let sv = quote::arg(&v, 0);
            if !quote::is_of_kind(&sv, &lean_name!("Lake.DSL.structVal")) {
                return bad(m, &config);
            }
            let fields = quote::arg(&sv, 1);
            if !quote::is_of_kind(&fields, &fields_kind) {
                return bad(m, &config);
            }
            let tk = quote::arg(&sv, 0);
            let Some(wds) = where_decls(&quote::arg(&v, 1)) else {
                return bad(m, &config);
            };
            let fs = sep_elems(&quote::args(&quote::arg(&fields, 0)));
            (get_head_info(&tk), fs, wds)
        } else {
            return bad(m, &config);
        }
    } else {
        return bad(m, &config);
    };
    // `mkCmd whereInfo fs wds?`
    let where_tk = Syntax::atom(where_info, LString::new("where"));
    let field_map = info.ctor().expect("a ConfigInfo").field(1).clone();
    let fields = mk_config_fields_s(m, ty_name, &field_map, &LArray::from_vec(fs))?;
    let where_stx = quote::mk_node(
        &lean_name!("Lean.Parser.Command.whereStructInst"),
        vec![where_tk, fields, quote::mk_optional_node(wds)],
    );
    // `(def $id : $ty $whereStx:whereStructInst)`
    let r = slean_elab_ref(m);
    let q = Quot::new(&r, Name::anonymous(), lean_obj::Nat::from_u64(0));
    let empty = q.null(vec![]);
    let modifiers = q.node(
        &lean_name!("Lean.Parser.Command.declModifiers"),
        vec![empty.clone(); 7],
    );
    // `$id` as a `declId` (`Coe Ident (TSyntax ``declId)`: `mkNode ``declId #[id, mkNullNode]`).
    let decl_id = quote::mk_node(
        &lean_name!("Lean.Parser.Command.declId"),
        vec![id, quote::mk_null_node(vec![])],
    );
    let type_spec = q.node(
        &lean_name!("Lean.Parser.Term.typeSpec"),
        vec![q.atom(":"), ty],
    );
    let sig = q.node(
        &lean_name!("Lean.Parser.Command.optDeclSig"),
        vec![empty.clone(), q.null(vec![type_spec])],
    );
    let def = q.node(
        &lean_name!("Lean.Parser.Command.definition"),
        vec![q.atom("def"), decl_id, sig, where_stx, empty],
    );
    let cmd = q.node(
        &lean_name!("Lean.Parser.Command.declaration"),
        vec![modifiers, def],
    );
    Ok(cmd)
}

lean_obj::import! {
    /// `elabCommand cmd` as a `CommandElabM` action
    pap fn elab_command_pap(cmd: Syntax) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_elabCommand___boxed" / 4;
}

/// `stx.matchesNull n`: a null node with `n` children.
fn matches_null(stx: &Syntax, n: usize) -> bool {
    quote::is_of_kind(stx, &lean_name!("null")) && quote::args(stx).len() == n
}

/// `$[$wds?:whereDecls]?` matched: `Some(None)` for none, `Some(Some(wds))` for the where
/// declarations, `None` for anything else.
fn where_decls(stx: &Syntax) -> Option<Option<Syntax>> {
    if slean_init::core_data::init::meta::defs::syntax_is_none(stx) {
        return Some(None);
    }
    if !matches_null(stx, 1) {
        return None;
    }
    let w = quote::arg(stx, 0);
    if quote::is_of_kind(&w, &lean_name!("Lean.Parser.Term.whereDecls")) {
        Some(Some(w))
    } else {
        None
    }
}

// ----- The syntax of declarative configurations (`syntax` declarations: parser descriptions)

/// Builders of parser descriptions (`Lean.ParserDescr`).
pub(crate) mod pd {
    use lean_obj::{LString, Nat};
    use lean_types::init::prelude::{ParserDescr, ParserDescrApi};
    use slean_base::names::NameLit;

    pub fn and_then(a: ParserDescr, b: ParserDescr) -> ParserDescr {
        ParserDescr::binary(lean_name!("andthen"), a, b)
    }
    pub fn or_else(a: ParserDescr, b: ParserDescr) -> ParserDescr {
        ParserDescr::binary(lean_name!("orelse"), a, b)
    }
    pub fn unary(f: NameLit, p: ParserDescr) -> ParserDescr {
        ParserDescr::unary(slean_lean::data::names::of(f), p)
    }
    pub fn optional(p: ParserDescr) -> ParserDescr {
        unary(name!("optional"), p)
    }
    pub fn constant(n: NameLit) -> ParserDescr {
        ParserDescr::r#const(slean_lean::data::names::of(n))
    }
    pub fn symbol(s: &str) -> ParserDescr {
        ParserDescr::symbol(LString::new(s))
    }
    pub fn cat(c: NameLit, prec: u64) -> ParserDescr {
        ParserDescr::cat(slean_lean::data::names::of(c), Nat::from_u64(prec))
    }
    pub fn parser(decl: NameLit) -> ParserDescr {
        ParserDescr::parser(slean_lean::data::names::of(decl))
    }
    /// `syntax:prec p : cat`: a node of kind `kind` at precedence `prec`.
    pub fn node(kind: NameLit, prec: u64, p: ParserDescr) -> ParserDescr {
        ParserDescr::node(slean_lean::data::names::of(kind), Nat::from_u64(prec), p)
    }
    /// `&"s"`: a symbol that is not a reserved token.
    pub fn non_reserved_symbol(s: &str, include_ident: bool) -> ParserDescr {
        ParserDescr::non_reserved_symbol(LString::new(s), include_ident)
    }
    /// `syntax name := p`: the node of kind `kind` with its antiquotation `name`.
    pub fn node_aq(n: &str, kind: NameLit, p: ParserDescr) -> ParserDescr {
        ParserDescr::node_with_antiquot(LString::new(n), slean_lean::data::names::of(kind), p)
    }
}

use lean_types::init::prelude::ParserDescr;

/// `Lake.DSL.identOrStr`: `ident <|> str`.
#[lean_obj::lean_export("Lake.DSL.identOrStr", module = "Lake.DSL.DeclUtil")]
pub fn ident_or_str() -> ParserDescr {
    pd::node_aq(
        "identOrStr",
        name!("Lake.DSL.identOrStr"),
        pd::or_else(pd::constant(name!("ident")), pd::constant(name!("str"))),
    )
}

/// `Lake.DSL.declField`: `ident " := " term`, a field assignment.
#[lean_obj::lean_export("Lake.DSL.declField", module = "Lake.DSL.DeclUtil")]
pub fn decl_field() -> ParserDescr {
    pd::node_aq(
        "declField",
        name!("Lake.DSL.declField"),
        pd::and_then(
            pd::and_then(pd::constant(name!("ident")), pd::symbol(" := ")),
            pd::cat(name!("term"), 0),
        ),
    )
}

/// `structInstFields(sepByIndentSemicolon(declField))`.
fn decl_fields() -> ParserDescr {
    pd::unary(
        name!("structInstFields"),
        pd::unary(name!("sepByIndentSemicolon"), decl_field()),
    )
}

/// `Lake.DSL.structVal`: `"{" structInstFields(sepByIndentSemicolon(declField)) "}"`.
#[lean_obj::lean_export("Lake.DSL.structVal", module = "Lake.DSL.DeclUtil")]
pub fn struct_val() -> ParserDescr {
    pd::node_aq(
        "structVal",
        name!("Lake.DSL.structVal"),
        pd::and_then(
            pd::and_then(pd::symbol("{"), decl_fields()),
            pd::symbol("}"),
        ),
    )
}

/// `(Term.whereDecls)?`.
fn opt_where_decls() -> ParserDescr {
    pd::optional(pd::parser(name!("Lean.Parser.Term.whereDecls")))
}

/// `Lake.DSL.declValDo`: `ppSpace Term.do (Term.whereDecls)?`.
#[lean_obj::lean_export("Lake.DSL.declValDo", module = "Lake.DSL.DeclUtil")]
pub fn decl_val_do() -> ParserDescr {
    pd::node_aq(
        "declValDo",
        name!("Lake.DSL.declValDo"),
        pd::and_then(
            pd::and_then(
                pd::constant(name!("ppSpace")),
                pd::parser(name!("Lean.Parser.Term.do")),
            ),
            opt_where_decls(),
        ),
    )
}

/// `Lake.DSL.declValStruct`: `ppSpace structVal (Term.whereDecls)?`.
#[lean_obj::lean_export("Lake.DSL.declValStruct", module = "Lake.DSL.DeclUtil")]
pub fn decl_val_struct() -> ParserDescr {
    pd::node_aq(
        "declValStruct",
        name!("Lake.DSL.declValStruct"),
        pd::and_then(
            pd::and_then(pd::constant(name!("ppSpace")), struct_val()),
            opt_where_decls(),
        ),
    )
}

/// `Lake.DSL.declValWhere`: `" where " structInstFields(sepByIndentSemicolon(declField))
/// (Term.whereDecls)?`.
#[lean_obj::lean_export("Lake.DSL.declValWhere", module = "Lake.DSL.DeclUtil")]
pub fn decl_val_where() -> ParserDescr {
    pd::node_aq(
        "declValWhere",
        name!("Lake.DSL.declValWhere"),
        pd::and_then(
            pd::and_then(pd::symbol(" where "), decl_fields()),
            opt_where_decls(),
        ),
    )
}

/// `Lake.DSL.simpleDeclSig`: `ident Term.typeSpec declValSimple`.
#[lean_obj::lean_export("Lake.DSL.simpleDeclSig", module = "Lake.DSL.DeclUtil")]
pub fn simple_decl_sig() -> ParserDescr {
    pd::node_aq(
        "simpleDeclSig",
        name!("Lake.DSL.simpleDeclSig"),
        pd::and_then(
            pd::and_then(
                pd::constant(name!("ident")),
                pd::parser(name!("Lean.Parser.Term.typeSpec")),
            ),
            pd::parser(name!("Lean.Parser.Command.declValSimple")),
        ),
    )
}

/// `Lake.DSL.optConfig`: `(declValWhere <|> declValStruct)?`.
#[lean_obj::lean_export("Lake.DSL.optConfig", module = "Lake.DSL.DeclUtil")]
pub fn opt_config() -> ParserDescr {
    pd::node_aq(
        "optConfig",
        name!("Lake.DSL.optConfig"),
        pd::optional(pd::or_else(decl_val_where(), decl_val_struct())),
    )
}

/// `Lake.DSL.bracketedSimpleBinder`: `"(" ident (" : " term)? ")"`.
#[lean_obj::lean_export("Lake.DSL.bracketedSimpleBinder", module = "Lake.DSL.DeclUtil")]
pub fn bracketed_simple_binder() -> ParserDescr {
    pd::node_aq(
        "bracketedSimpleBinder",
        name!("Lake.DSL.bracketedSimpleBinder"),
        pd::and_then(
            pd::and_then(
                pd::and_then(pd::symbol("("), pd::constant(name!("ident"))),
                pd::optional(pd::and_then(pd::symbol(" : "), pd::cat(name!("term"), 0))),
            ),
            pd::symbol(")"),
        ),
    )
}

/// `Lake.DSL.simpleBinder`: `ident <|> bracketedSimpleBinder`.
#[lean_obj::lean_export("Lake.DSL.simpleBinder", module = "Lake.DSL.DeclUtil")]
pub fn simple_binder() -> ParserDescr {
    pd::node_aq(
        "simpleBinder",
        name!("Lake.DSL.simpleBinder"),
        pd::or_else(pd::constant(name!("ident")), bracketed_simple_binder()),
    )
}

/// `addCompletionInfo info` in `CommandElabM`.
fn add_completion_info(m: &mut CommandM<'_>, info: Obj) -> Result<Obj, Exception> {
    let info =
        <lean_types::lean::elab::info_tree::types::CompletionInfo as lean_obj::Value>::from_obj(
            info,
        );
    slean_lean::elab::info_tree::main::add_completion_info(m, info);
    Ok(Obj::boxed(0))
}

/// `logWarningAt ref msg` in `CommandElabM`.
fn log_warning_at(m: &mut CommandM<'_>, r: &Syntax, msg: MessageData) -> Result<Obj, Exception> {
    slean_lean::core::rt::log::log_warning_at(m, r, msg).map(|()| Obj::boxed(0))
}

/// `Elab.Term.mkFreshIdent ref canonical` in `CommandElabM`: the generic declaration over
/// `CommandElabM`'s `Monad` and `MonadQuotation` instances.
fn mk_fresh_ident(m: &mut CommandM<'_>, r: &Syntax, canonical: bool) -> Result<Syntax, Exception> {
    use lean_obj::Value as _;
    let act = mk_fresh_ident_generic(
        slean_lean::lean_globals::lean::elab::command::INST_MONAD_COMMAND_ELAB_M
            .get()
            .clone()
            .into_obj(),
        slean_lean::lean_globals::lean::elab::command::INST_MONAD_QUOTATION_COMMAND_ELAB_M
            .get()
            .clone()
            .into_obj(),
        r.clone(),
        canonical as u8,
    );
    lean_obj::closure::Closure::cast_ref(&act)
        .call(m, vec![])
        .map(Syntax::from_obj)
        .map_err(Exception::from_obj)
}

/// `instCoePackageCommandCommand`'s coercion (its `_lam_0`, Lake/DSL/Syntax.lean): the package
/// command is a command as it is.
#[lean_obj::lean_export("Lake.DSL.instCoePackageCommandCommand._lam_0", boxed)]
pub fn inst_coe_package_command_command_lam_0(x: &lean_obj::Obj) -> lean_obj::Obj {
    x.clone()
}
