//! Port of Lake's `Lake.DSL.Targets` (`src/lake/Lake/DSL/Targets.lean`): the target
//! declarations of a `lakefile.lean` (`lean_lib`, `lean_exe`, `input_file`, `input_dir`), each
//! elaborated by `mkConfigDeclDef` into a `family_def`, the declaration's abbreviation and its
//! `configDecl`. Lake code is not under a heartbeat budget.
//!
//! The quotations' kinds, atoms and preresolved names are the compiled closed constants'
//! (`cargo xtask abi-gen --ir-resolve Lake.DSL.Targets mkConfigDeclDef`).

#![forbid(unsafe_code)]

use super::decl_util::tsyntax_get_id;
use super::decl_util::{elab_config_s, expand_attrs_s, mk_config_decl_ident_s, msg};
use super::package::{command_quot, modifiers, quote_from};
use super::quote::{self, Quot};
use super::script::{decl_val_simple, lean_opt, opt_child, simple_attr};
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi, Syntax, TSyntax};
use lean_types::lean::elab::command::ContextApi;
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::{List, ListApi};
use slean_base::names::NameLit;
use slean_lean::core::rt::monad_env::throw_error_at;

lean_obj::global! {
    pub static LEAN_LIB_KEYWORD: Obj = "l_Lake_LeanLib_keyword";
    pub static LEAN_EXE_KEYWORD: Obj = "l_Lake_LeanExe_keyword";
    pub static INPUT_FILE_KEYWORD: Obj = "l_Lake_InputFile_keyword";
    pub static INPUT_DIR_KEYWORD: Obj = "l_Lake_InputDir_keyword";
    pub static LEAN_LIB_CONFIG_INFO: Obj = "l_Lake_LeanLibConfig_instConfigInfo";
    pub static LEAN_EXE_CONFIG_INFO: Obj = "l_Lake_LeanExeConfig_instConfigInfo";
    pub static INPUT_FILE_CONFIG_INFO: Obj = "l_Lake_InputFileConfig_instConfigInfo";
    pub static INPUT_DIR_CONFIG_INFO: Obj = "l_Lake_InputDirConfig_instConfigInfo";
    pub static LEAN_LIB_DECL_TYPE_NAME: Obj = "l_Lake_instTypeNameLeanLibDecl";
    pub static LEAN_EXE_DECL_TYPE_NAME: Obj = "l_Lake_instTypeNameLeanExeDecl";
    pub static INPUT_FILE_DECL_TYPE_NAME: Obj = "l_Lake_instTypeNameInputFileDecl";
    pub static INPUT_DIR_DECL_TYPE_NAME: Obj = "l_Lake_instTypeNameInputDirDecl";
}

lean_obj::import! {
    /// `elabCommand cmd` as a `CommandElabM` action
    pap fn elab_command_pap(cmd: Syntax) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_elabCommand___boxed" / 4;
}

type R<T> = Result<T, Exception>;

fn nil() -> List<Preresolved> {
    List::nil()
}

/// `[.decl n [], .namespace n]`: an identifier the quotation resolved to the declaration and
/// namespace `n`.
pub(crate) fn decl_ns(n: NameLit) -> List<Preresolved> {
    List::from_vec(vec![
        Preresolved::decl(slean_lean::data::names::of(n), List::nil()),
        Preresolved::namespace(slean_lean::data::names::of(n)),
    ])
}

/// `mkIdentFromRef n` (not canonical).
fn mk_ident_from_ref(m: &mut CommandM<'_>, n: Name) -> Syntax {
    let r = m.ctx().r#ref().clone();
    Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_ident_from(&r, n, false).into_obj(),
    )
}

/// `` `(Term.attrInstance| $attrId:ident) ``.
fn ident_attr(q: &Quot, id: Syntax) -> Syntax {
    let empty = q.null(vec![]);
    let kind = q.node(
        &lean_name!("Lean.Parser.Term.attrKind"),
        vec![empty.clone()],
    );
    let simple = q.node(&lean_name!("Lean.Parser.Attr.simple"), vec![id, empty]);
    q.node(
        &lean_name!("Lean.Parser.Term.attrInstance"),
        vec![kind, simple],
    )
}

/// The open namespaces a hygienic parenthesis records in `Lake.DSL.Targets`.
const TARGETS_OPEN: &[NameLit] = &[
    name!("Lake.DSL"),
    name!("Lean.Parser.Command"),
    name!("Lean.Elab.Command"),
    name!("Lean.Elab"),
    name!("Lean.Parser"),
    name!("Lean"),
];

/// `(__name__, $name)`: a tuple opened by a hygienic parenthesis.
fn name_tuple(q: &Quot, name_stx: Syntax) -> Syntax {
    let lparen = q.node(
        &lean_name!("Lean.Parser.Term.hygienicLParen"),
        vec![q.atom("("), q.hygiene_info(TARGETS_OPEN)],
    );
    let name_const = q.node(&lean_name!("Lake.DSL.nameConst"), vec![q.atom("__name__")]);
    let elems = q.null(vec![name_const, q.atom(","), q.null(vec![name_stx])]);
    q.node(
        &lean_name!("Lean.Parser.Term.tuple"),
        vec![lparen, elems, q.atom(")")],
    )
}

/// `_private.Lake.DSL.Targets.0.Lake.DSL.mkConfigDeclDef`: elaborates the configuration
/// (`elabConfig`) and returns the commands declaring the target:
/// `family_def $id : CustomOut (__name__, $name) := ConfigTarget $kind`,
/// `$[$doc?]? abbrev $id : $declTy := Lake.DSL.mkConfigDecl __name__ $name $kind $configId` and
/// `@[$attrs,*] def configDecl : ConfigDecl := $(id).toConfigDecl`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.DSL.Targets.0.Lake.DSL.mkConfigDeclDef", boxed)]
pub fn mk_config_decl_def(
    m: &mut CommandM<'_>,
    ty_name: Name,
    attr: Name,
    kind: Name,
    info_inst: &Obj,
    del_ty_name: lean_types::init::dynamic::TypeName<Obj>,
    doc: lean_types::Option<TSyntax>,
    attrs: lean_types::Option<TSyntax>,
    name_stx: lean_types::Option<TSyntax>,
    cfg: TSyntax,
) -> R<TSyntax> {
    use lean_types::containers::OptionApi;
    let opt =
        |o: lean_types::Option<TSyntax>| o.get().map(|t| Syntax::cast_ref(t.as_obj()).clone());
    mk_config_decl_def_s(
        m,
        ty_name,
        attr,
        kind,
        info_inst,
        Name::cast_ref(del_ty_name.as_obj()).clone(),
        opt(doc),
        opt(attrs),
        opt(name_stx),
        Syntax::from_obj(cfg.into_obj()),
    )
    .map(|s| TSyntax::from_obj(s.into_obj()))
}

/// [`mk_config_decl_def`] on untyped syntax.
#[allow(clippy::too_many_arguments)]
fn mk_config_decl_def_s(
    m: &mut CommandM<'_>,
    ty_name: Name,
    attr: Name,
    kind: Name,
    info_inst: &Obj,
    del_ty_name: Name,
    doc: Option<Syntax>,
    attrs: Option<Syntax>,
    name_stx: Option<Syntax>,
    cfg: Syntax,
) -> R<Syntax> {
    let q = command_quot(m);
    // `(config)`
    let config_id = q.ident("config", &lean_name!("config"), nil());
    let id = mk_config_decl_ident_s(m, lean_opt(name_stx))?;
    let name_q = quote_from(&id, tsyntax_get_id(&id));
    let ty = mk_c_app_name(ty_name.clone(), vec![name_q.clone()]);
    elab_config_s(m, ty_name, info_inst, config_id.clone(), ty, cfg)?;
    let attr_id = mk_ident_from_ref(m, attr);
    let q = command_quot(m);
    let target_attr = simple_attr(&q, name!("target"));
    let q = command_quot(m);
    let kind_attr = ident_attr(&q, attr_id);
    let mut all_attrs = vec![target_attr, kind_attr];
    all_attrs.extend(expand_attrs_s(lean_opt(attrs)).iter().cloned());
    let decl_ty = mk_ident_from_ref(m, del_ty_name);
    let r = m.ctx().r#ref().clone();
    let kind_q = quote_from(&r, kind);
    let q = command_quot(m);
    let empty = q.null(vec![]);
    // `family_def $id : CustomOut (__name__, $name) := ConfigTarget $kind`
    let custom_out = q.ident(
        "CustomOut",
        &lean_name!("CustomOut"),
        List::from_vec(vec![Preresolved::decl(
            lean_name!("Lake.CustomOut"),
            List::nil(),
        )]),
    );
    let tuple = name_tuple(&q, name_q.clone());
    let config_target = q.ident(
        "ConfigTarget",
        &lean_name!("ConfigTarget"),
        decl_ns(name!("Lake.ConfigTarget")),
    );
    let family_val = q.node(
        &lean_name!("Lean.Parser.Term.app"),
        vec![config_target, q.null(vec![kind_q.clone()])],
    );
    let family_def = q.node(
        &lean_name!("Lake.familyDef"),
        vec![
            empty.clone(),
            q.atom("family_def"),
            id.clone(),
            q.atom(":"),
            custom_out,
            tuple,
            q.atom(":="),
            family_val,
        ],
    );
    // `$[$doc?]? abbrev $id : $declTy := Lake.DSL.mkConfigDecl __name__ $name $kind $configId`
    let mk_config_decl = q.ident(
        "Lake.DSL.mkConfigDecl",
        &lean_name!("Lake.DSL.mkConfigDecl"),
        List::from_vec(vec![Preresolved::decl(
            lean_name!("Lake.DSL.mkConfigDecl"),
            List::nil(),
        )]),
    );
    let name_const = q.node(&lean_name!("Lake.DSL.nameConst"), vec![q.atom("__name__")]);
    let abbrev_val = q.node(
        &lean_name!("Lean.Parser.Term.app"),
        vec![
            mk_config_decl,
            q.null(vec![name_const, name_q, kind_q, config_id]),
        ],
    );
    let abbrev = super::package::abbrev(&q, id.clone(), Some(decl_ty), abbrev_val);
    let abbrev_cmd = q.node(
        &lean_name!("Lean.Parser.Command.declaration"),
        vec![modifiers(&q, &doc, None), abbrev],
    );
    // `@[$attrs,*] def configDecl : ConfigDecl := $(id).toConfigDecl`
    let config_decl_id = q.node(
        &lean_name!("Lean.Parser.Command.declId"),
        vec![
            q.ident("configDecl", &lean_name!("configDecl"), nil()),
            empty.clone(),
        ],
    );
    let config_decl_ty = q.ident(
        "ConfigDecl",
        &lean_name!("ConfigDecl"),
        decl_ns(name!("Lake.ConfigDecl")),
    );
    let type_spec = q.node(
        &lean_name!("Lean.Parser.Term.typeSpec"),
        vec![q.atom(":"), config_decl_ty],
    );
    let sig = q.node(
        &lean_name!("Lean.Parser.Command.optDeclSig"),
        vec![empty.clone(), q.null(vec![type_spec])],
    );
    let proj = q.node(
        &lean_name!("Lean.Parser.Term.proj"),
        vec![
            id,
            q.atom("."),
            q.ident("toConfigDecl", &lean_name!("toConfigDecl"), nil()),
        ],
    );
    let def = q.node(
        &lean_name!("Lean.Parser.Command.definition"),
        vec![
            q.atom("def"),
            config_decl_id,
            sig,
            decl_val_simple(&q, proj, &None),
            empty,
        ],
    );
    let def_cmd = q.node(
        &lean_name!("Lean.Parser.Command.declaration"),
        vec![modifiers(&q, &None, Some(&all_attrs)), def],
    );
    Ok(q.null(vec![family_def, abbrev_cmd, def_cmd]))
}

/// `Syntax.mkCApp` of a name.
fn mk_c_app_name(f: Name, args: Vec<Syntax>) -> Syntax {
    let app = slean_init::core_data::init::meta::defs::syntax_mk_c_app(
        f,
        lean_obj::LArray::from_vec(args).into_obj(),
    );
    Syntax::from_obj(app.into_obj())
}

/// The elaboration of a target command (`leanLibCommand` and the like): its children are
/// `docComment?`, `attributes?`, the keyword, `identOrStr?` and an `optConfig`.
#[allow(clippy::too_many_arguments)]
fn elab_target_command(
    m: &mut CommandM<'_>,
    stx: Syntax,
    kind_name: NameLit,
    what: &str,
    ty_name: NameLit,
    attr: &Obj,
    info_inst: &Obj,
    del_ty_name: &Obj,
) -> R<()> {
    let bad = |m: &mut CommandM<'_>| {
        throw_error_at::<_, ()>(m, &stx, msg(&format!("ill-formed {what} declaration")))
    };
    if !quote::is_of_kind(&stx, &slean_lean::data::names::of(kind_name)) {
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
    let r = slean_init::core_data::init::prelude::replace_ref(&kw, m.ctx().r#ref());
    let ctx = m.ctx().clone().with_ref(r);
    m.with_ctx(&ctx, |m| {
        let cmd = mk_config_decl_def_s(
            m,
            slean_lean::data::names::of(ty_name),
            Name::cast_ref(attr).clone(),
            // The target kind (`LeanLib.configKind` and the like) is its keyword.
            Name::cast_ref(attr).clone(),
            info_inst,
            Name::cast_ref(del_ty_name).clone(),
            doc,
            attrs,
            name_stx,
            cfg,
        )?;
        let elab = elab_command_pap(cmd.clone());
        slean_lean::elab::command::with_macro_expansion(m, stx.clone(), cmd, elab.into_obj())
            .map(drop)
    })
}

/// `_private.Lake.DSL.Targets.0.Lake.DSL.elabLeanLibCommand` (`@[builtin_command_elab
/// leanLibCommand]`).
#[lean_obj::builtin_command_elab(
    "Lake.DSL.leanLibCommand",
    decl = "_private.Lake.DSL.Targets.0.Lake.DSL.elabLeanLibCommand",
    lean_src = "Lake/DSL/Targets.lean:175"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Targets.0.Lake.DSL.elabLeanLibCommand", boxed)]
pub fn elab_lean_lib_command(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
    elab_target_command(
        m,
        stx,
        name!("Lake.DSL.leanLibCommand"),
        "lean_lib",
        name!("Lake.LeanLibConfig"),
        LEAN_LIB_KEYWORD.get(),
        LEAN_LIB_CONFIG_INFO.get(),
        LEAN_LIB_DECL_TYPE_NAME.get(),
    )
}

/// `_private.Lake.DSL.Targets.0.Lake.DSL.elabLeanExeCommand` (`@[builtin_command_elab
/// leanExeCommand]`).
#[lean_obj::builtin_command_elab(
    "Lake.DSL.leanExeCommand",
    decl = "_private.Lake.DSL.Targets.0.Lake.DSL.elabLeanExeCommand",
    lean_src = "Lake/DSL/Targets.lean:183"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Targets.0.Lake.DSL.elabLeanExeCommand", boxed)]
pub fn elab_lean_exe_command(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
    elab_target_command(
        m,
        stx,
        name!("Lake.DSL.leanExeCommand"),
        "lean_exe",
        name!("Lake.LeanExeConfig"),
        LEAN_EXE_KEYWORD.get(),
        LEAN_EXE_CONFIG_INFO.get(),
        LEAN_EXE_DECL_TYPE_NAME.get(),
    )
}

/// `_private.Lake.DSL.Targets.0.Lake.DSL.elabInputfileCommand` (`@[builtin_command_elab
/// inputFileCommand]`).
#[lean_obj::builtin_command_elab(
    "Lake.DSL.inputFileCommand",
    decl = "_private.Lake.DSL.Targets.0.Lake.DSL.elabInputfileCommand",
    lean_src = "Lake/DSL/Targets.lean:191"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Targets.0.Lake.DSL.elabInputfileCommand", boxed)]
pub fn elab_inputfile_command(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
    elab_target_command(
        m,
        stx,
        name!("Lake.DSL.inputFileCommand"),
        "input_file",
        name!("Lake.InputFileConfig"),
        INPUT_FILE_KEYWORD.get(),
        INPUT_FILE_CONFIG_INFO.get(),
        INPUT_FILE_DECL_TYPE_NAME.get(),
    )
}

/// `_private.Lake.DSL.Targets.0.Lake.DSL.elabInputDirCommand` (`@[builtin_command_elab
/// inputDirCommand]`).
#[lean_obj::builtin_command_elab(
    "Lake.DSL.inputDirCommand",
    decl = "_private.Lake.DSL.Targets.0.Lake.DSL.elabInputDirCommand",
    lean_src = "Lake/DSL/Targets.lean:199"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Targets.0.Lake.DSL.elabInputDirCommand", boxed)]
pub fn elab_input_dir_command(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
    elab_target_command(
        m,
        stx,
        name!("Lake.DSL.inputDirCommand"),
        "input_dir",
        name!("Lake.InputDirConfig"),
        INPUT_DIR_KEYWORD.get(),
        INPUT_DIR_CONFIG_INFO.get(),
        INPUT_DIR_DECL_TYPE_NAME.get(),
    )
}

/// `n.modifyBase (.str · s)`: `s` appended to the name under its macro scopes.
fn modify_base_str(n: Name, s: &str) -> Name {
    use lean_types::init::prelude::{MacroScopesViewApi, NameApi};
    if slean_init::core_data::init::prelude::name_has_macro_scopes(&n) {
        let view = slean_init::core_data::init::prelude::extract_macro_scopes(n);
        let name = Name::str(view.name().clone(), lean_obj::LString::new(s));
        slean_init::core_data::init::prelude::macro_scopes_view_review(view.with_name(name))
    } else {
        Name::str(n, lean_obj::LString::new(s))
    }
}

/// What distinguishes the module, package and library facet declarations.
struct FacetSpec {
    kind: NameLit,
    what: &'static str,
    sig_error: &'static str,
    attr: NameLit,
    suffix: &'static str,
    data_kind: NameLit,
    data_kw: &'static str,
    mk: NameLit,
    /// The declaration's type annotation (`LibraryFacetDecl`), if any.
    ty: Option<(NameLit, NameLit)>,
}

/// A facet declaration (`moduleFacetDecl` and the like: `docComment?`, `attributes?`, the
/// keyword, a `buildDeclSig`): `$kind_data $id : $ty` and
/// `$[$doc?]? @[$attr, $attrs,*] abbrev $declId := $mk $ty $facet (fun $arg => $defn)`.
fn expand_facet_decl(stx: Syntax, ctx: &Obj, state: Obj, spec: &FacetSpec) -> Obj {
    use super::script::{MacroCtx, macro_ok, macro_throw_error_at, matches_null, opt_where_decls};
    let fail = |r: &Syntax, msg: &str, state: Obj| {
        macro_throw_error_at(r, lean_obj::LString::new(msg), ctx, state)
    };
    if !quote::is_of_kind(&stx, &slean_lean::data::names::of(spec.kind)) {
        return fail(&stx, spec.what, state);
    }
    let doc = quote::get_optional(&quote::arg(&stx, 0));
    let attrs = quote::get_optional(&quote::arg(&stx, 1));
    let kw = quote::arg(&stx, 2);
    let sig = quote::arg(&stx, 3);
    // `(buildDeclSig| $nameStx $[$arg?]? : $ty := $defn $[$wds?:whereDecls]?)`
    let type_spec = quote::arg(&sig, 2);
    if !quote::is_of_kind(&type_spec, &lean_name!("Lean.Parser.Term.typeSpec")) {
        return fail(&sig, spec.sig_error, state);
    }
    let val = quote::arg(&sig, 3);
    if !quote::is_of_kind(&val, &lean_name!("Lean.Parser.Command.declValSimple")) {
        return fail(&sig, spec.sig_error, state);
    }
    let suffix = quote::arg(&val, 2);
    if !quote::is_of_kind(&suffix, &lean_name!("Lean.Parser.Termination.suffix"))
        || !matches_null(&quote::arg(&suffix, 0), 0)
        || !matches_null(&quote::arg(&suffix, 1), 0)
    {
        return fail(&sig, spec.sig_error, state);
    }
    let ty = quote::arg(&type_spec, 1);
    let defn = quote::arg(&val, 1);
    let Some(wds) = opt_where_decls(&quote::arg(&val, 3)) else {
        return fail(&sig, spec.sig_error, state);
    };
    if !quote::is_of_kind(&sig, &lean_name!("Lake.DSL.buildDeclSig")) {
        return fail(&sig, spec.sig_error, state);
    }
    let name_stx = quote::arg(&sig, 0);
    let Some(arg) = super::script::opt_child(&quote::arg(&sig, 1)) else {
        return fail(&sig, spec.sig_error, state);
    };
    // `withRef kw`
    let c = MacroCtx(ctx).with_ref(&kw);
    let q = MacroCtx(&c).quot();
    let mut all_attrs = vec![simple_attr(&q, spec.attr)];
    all_attrs.extend(
        super::decl_util::expand_attrs_s(lean_opt(attrs))
            .iter()
            .cloned(),
    );
    let id = super::decl_util::expand_ident_or_str_as_ident_s(name_stx);
    let id_name = tsyntax_get_id(&id);
    let facet = quote_from(&id, id_name.clone());
    let decl_id_name = modify_base_str(id_name, spec.suffix);
    let decl_ident = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_ident_from(&id, decl_id_name, false).into_obj(),
    );
    let r = super::decl_util::expand_opt_simple_binder_s(lean_opt(arg), &c, state);
    let rc = r.ctor().expect("an EStateM.Result");
    if rc.tag() != 0 {
        return r;
    }
    let arg = Syntax::cast_ref(rc.field(0)).clone();
    let state = rc.field(1).clone();
    let empty = q.null(vec![]);
    // `$kind_data $id : $ty`
    let data = q.node(
        &slean_lean::data::names::of(spec.data_kind),
        vec![
            empty.clone(),
            q.atom(spec.data_kw),
            id,
            q.atom(":"),
            ty.clone(),
        ],
    );
    // `(fun $arg => $defn)`
    let lparen = q.node(
        &lean_name!("Lean.Parser.Term.hygienicLParen"),
        vec![q.atom("("), q.hygiene_info(TARGETS_OPEN)],
    );
    let basic_fun = q.node(
        &lean_name!("Lean.Parser.Term.basicFun"),
        vec![q.null(vec![arg]), empty.clone(), q.atom("=>"), defn],
    );
    let fun = q.node(
        &lean_name!("Lean.Parser.Term.fun"),
        vec![q.atom("fun"), basic_fun],
    );
    let paren = q.node(
        &lean_name!("Lean.Parser.Term.paren"),
        vec![lparen, fun, q.atom(")")],
    );
    let mk = q.ident(
        spec.mk.text(),
        &slean_lean::data::names::of(spec.mk),
        List::from_vec(vec![Preresolved::decl(
            slean_lean::data::names::of(spec.mk),
            List::nil(),
        )]),
    );
    let val = q.node(
        &lean_name!("Lean.Parser.Term.app"),
        vec![mk, q.null(vec![ty, facet, paren])],
    );
    let ty_spec = match spec.ty {
        Some((raw, decl)) => q.null(vec![q.node(
            &lean_name!("Lean.Parser.Term.typeSpec"),
            vec![
                q.atom(":"),
                q.ident(
                    raw.text(),
                    &slean_lean::data::names::of(raw),
                    List::from_vec(vec![Preresolved::decl(
                        slean_lean::data::names::of(decl),
                        List::nil(),
                    )]),
                ),
            ],
        )]),
        None => empty.clone(),
    };
    let sig = q.node(
        &lean_name!("Lean.Parser.Command.optDeclSig"),
        vec![empty.clone(), ty_spec],
    );
    let abbrev = q.node(
        &lean_name!("Lean.Parser.Command.abbrev"),
        vec![
            q.atom("abbrev"),
            super::script::decl_id(decl_ident),
            sig,
            decl_val_simple(&q, val, &wds),
        ],
    );
    let decl = q.node(
        &lean_name!("Lean.Parser.Command.declaration"),
        vec![modifiers(&q, &doc, Some(&all_attrs)), abbrev],
    );
    macro_ok(q.null(vec![data, decl]), state)
}

/// `_private.Lake.DSL.Targets.0.Lake.DSL.expandModuleFacetDecl` (`@[builtin_macro
/// moduleFacetDecl]`).
#[lean_obj::builtin_macro(
    "Lake.DSL.moduleFacetDecl",
    decl = "_private.Lake.DSL.Targets.0.Lake.DSL.expandModuleFacetDecl",
    lean_src = "Lake/DSL/Targets.lean:38"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Targets.0.Lake.DSL.expandModuleFacetDecl", boxed)]
pub fn expand_module_facet_decl(
    stx: Syntax,
    ctx: &super::script::MacroContext,
    state: super::script::MacroState,
) -> super::script::MacroResult {
    let spec = FacetSpec {
        kind: name!("Lake.DSL.moduleFacetDecl"),
        what: "ill-formed module facet declaration",
        sig_error: "ill-formed module facet declaration",
        attr: name!("module_facet"),
        suffix: "_modFacet",
        data_kind: name!("Lake.moduleDataDecl"),
        data_kw: "module_data",
        mk: name!("Lake.DSL.mkModuleFacetDecl"),
        ty: None,
    };
    super::script::MacroResult::from_obj(expand_facet_decl(
        stx,
        ctx.as_obj(),
        state.into_obj(),
        &spec,
    ))
}

/// `_private.Lake.DSL.Targets.0.Lake.DSL.expandPackageFacetDecl` (`@[builtin_macro
/// packageFacetDecl]`).
#[lean_obj::builtin_macro(
    "Lake.DSL.packageFacetDecl",
    decl = "_private.Lake.DSL.Targets.0.Lake.DSL.expandPackageFacetDecl",
    lean_src = "Lake/DSL/Targets.lean:64"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Targets.0.Lake.DSL.expandPackageFacetDecl", boxed)]
pub fn expand_package_facet_decl(
    stx: Syntax,
    ctx: &super::script::MacroContext,
    state: super::script::MacroState,
) -> super::script::MacroResult {
    let spec = FacetSpec {
        kind: name!("Lake.DSL.packageFacetDecl"),
        what: "ill-formed package facet declaration",
        sig_error: "ill-formed package facet signature",
        attr: name!("package_facet"),
        suffix: "_pkgFacet",
        data_kind: name!("Lake.packageDataDecl"),
        data_kw: "package_data",
        mk: name!("Lake.DSL.mkPackageFacetDecl"),
        ty: None,
    };
    super::script::MacroResult::from_obj(expand_facet_decl(
        stx,
        ctx.as_obj(),
        state.into_obj(),
        &spec,
    ))
}

/// `_private.Lake.DSL.Targets.0.Lake.DSL.expandLibraryFacetDecl` (`@[builtin_macro
/// libraryFacetDecl]`).
#[lean_obj::builtin_macro(
    "Lake.DSL.libraryFacetDecl",
    decl = "_private.Lake.DSL.Targets.0.Lake.DSL.expandLibraryFacetDecl",
    lean_src = "Lake/DSL/Targets.lean:90"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Targets.0.Lake.DSL.expandLibraryFacetDecl", boxed)]
pub fn expand_library_facet_decl(
    stx: Syntax,
    ctx: &super::script::MacroContext,
    state: super::script::MacroState,
) -> super::script::MacroResult {
    let spec = FacetSpec {
        kind: name!("Lake.DSL.libraryFacetDecl"),
        what: "ill-formed library facet declaration",
        sig_error: "ill-formed library facet signature",
        attr: name!("library_facet"),
        suffix: "_libFacet",
        data_kind: name!("Lake.libraryDataDecl"),
        data_kw: "library_data",
        mk: name!("Lake.DSL.mkLibraryFacetDecl"),
        ty: Some((name!("LibraryFacetDecl"), name!("Lake.LibraryFacetDecl"))),
    };
    super::script::MacroResult::from_obj(expand_facet_decl(
        stx,
        ctx.as_obj(),
        state.into_obj(),
        &spec,
    ))
}

/// `_private.Lake.DSL.Targets.0.Lake.DSL.expandTargetCommand` (`@[builtin_macro
/// targetCommand]`): `target $id $[$pkg?]? : $ty := $defn` as
/// `family_def $id : CustomOut (__name__, $name) := $ty`,
/// `$[$doc?]? abbrev $id := Lake.DSL.mkTargetDecl $ty __name__ $name (fun $pkg => $defn)` and
/// `@[target, $attrs,*] def configDecl : ConfigDecl := $(id).toConfigDecl`.
#[lean_obj::builtin_macro(
    "Lake.DSL.targetCommand",
    decl = "_private.Lake.DSL.Targets.0.Lake.DSL.expandTargetCommand",
    lean_src = "Lake/DSL/Targets.lean:123"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Targets.0.Lake.DSL.expandTargetCommand", boxed)]
pub fn expand_target_command(
    stx: Syntax,
    ctx: &super::script::MacroContext,
    state: super::script::MacroState,
) -> super::script::MacroResult {
    super::script::MacroResult::from_obj(expand_target_command_s(
        stx,
        ctx.as_obj(),
        state.into_obj(),
    ))
}

/// [`expand_target_command`] on `MacroM` objects.
fn expand_target_command_s(stx: Syntax, ctx: &Obj, state: Obj) -> Obj {
    use super::script::{MacroCtx, macro_ok, macro_throw_error_at, matches_null, opt_where_decls};
    let fail = |r: &Syntax, msg: &str, state: Obj| {
        macro_throw_error_at(r, lean_obj::LString::new(msg), ctx, state)
    };
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.targetCommand")) {
        return fail(&stx, "ill-formed target declaration", state);
    }
    let doc = quote::get_optional(&quote::arg(&stx, 0));
    let attrs = quote::get_optional(&quote::arg(&stx, 1));
    let kw = quote::arg(&stx, 2);
    let sig = quote::arg(&stx, 3);
    let bad = |state: Obj| fail(&sig, "ill-formed target signature", state);
    // `(buildDeclSig|$id:ident $[$pkg?]? : $ty := $defn $[$wds?:whereDecls]?)`
    let type_spec = quote::arg(&sig, 2);
    if !quote::is_of_kind(&type_spec, &lean_name!("Lean.Parser.Term.typeSpec")) {
        return bad(state);
    }
    let val = quote::arg(&sig, 3);
    if !quote::is_of_kind(&val, &lean_name!("Lean.Parser.Command.declValSimple")) {
        return bad(state);
    }
    let suffix = quote::arg(&val, 2);
    if !quote::is_of_kind(&suffix, &lean_name!("Lean.Parser.Termination.suffix"))
        || !matches_null(&quote::arg(&suffix, 0), 0)
        || !matches_null(&quote::arg(&suffix, 1), 0)
    {
        return bad(state);
    }
    let ty = quote::arg(&type_spec, 1);
    let defn = quote::arg(&val, 1);
    let Some(wds) = opt_where_decls(&quote::arg(&val, 3)) else {
        return bad(state);
    };
    if !quote::is_of_kind(&sig, &lean_name!("Lake.DSL.buildDeclSig")) {
        return bad(state);
    }
    let name_stx = quote::arg(&sig, 0);
    if !quote::is_of_kind(&name_stx, &lean_name!("Lake.DSL.identOrStr")) {
        return bad(state);
    }
    let id = quote::arg(&name_stx, 0);
    if !quote::is_of_kind(&id, &lean_name!("ident")) {
        return bad(state);
    }
    let Some(pkg) = super::script::opt_child(&quote::arg(&sig, 1)) else {
        return bad(state);
    };
    // `withRef kw`
    let c = MacroCtx(ctx).with_ref(&kw);
    let q = MacroCtx(&c).quot();
    let mut all_attrs = vec![simple_attr(&q, name!("target"))];
    all_attrs.extend(
        super::decl_util::expand_attrs_s(lean_opt(attrs))
            .iter()
            .cloned(),
    );
    let name_q = quote_from(&id, tsyntax_get_id(&id));
    let r = super::decl_util::expand_opt_simple_binder_s(lean_opt(pkg), &c, state);
    let rc = r.ctor().expect("an EStateM.Result");
    if rc.tag() != 0 {
        return r;
    }
    let pkg = Syntax::cast_ref(rc.field(0)).clone();
    let state = rc.field(1).clone();
    let empty = q.null(vec![]);
    // `family_def $id : CustomOut (__name__, $name) := $ty`
    let custom_out = q.ident(
        "CustomOut",
        &lean_name!("CustomOut"),
        List::from_vec(vec![Preresolved::decl(
            lean_name!("Lake.CustomOut"),
            List::nil(),
        )]),
    );
    let family_def = q.node(
        &lean_name!("Lake.familyDef"),
        vec![
            empty.clone(),
            q.atom("family_def"),
            id.clone(),
            q.atom(":"),
            custom_out,
            name_tuple(&q, name_q.clone()),
            q.atom(":="),
            ty.clone(),
        ],
    );
    // `$[$doc?]? abbrev $id := Lake.DSL.mkTargetDecl $ty __name__ $name (fun $pkg => $defn)`
    let mk = q.ident(
        "Lake.DSL.mkTargetDecl",
        &lean_name!("Lake.DSL.mkTargetDecl"),
        List::from_vec(vec![Preresolved::decl(
            lean_name!("Lake.DSL.mkTargetDecl"),
            List::nil(),
        )]),
    );
    let lparen = q.node(
        &lean_name!("Lean.Parser.Term.hygienicLParen"),
        vec![q.atom("("), q.hygiene_info(TARGETS_OPEN)],
    );
    let basic_fun = q.node(
        &lean_name!("Lean.Parser.Term.basicFun"),
        vec![q.null(vec![pkg]), empty.clone(), q.atom("=>"), defn],
    );
    let fun = q.node(
        &lean_name!("Lean.Parser.Term.fun"),
        vec![q.atom("fun"), basic_fun],
    );
    let paren = q.node(
        &lean_name!("Lean.Parser.Term.paren"),
        vec![lparen, fun, q.atom(")")],
    );
    let name_const = q.node(&lean_name!("Lake.DSL.nameConst"), vec![q.atom("__name__")]);
    let val = q.node(
        &lean_name!("Lean.Parser.Term.app"),
        vec![mk, q.null(vec![ty, name_const, name_q, paren])],
    );
    let abbrev = q.node(
        &lean_name!("Lean.Parser.Command.abbrev"),
        vec![
            q.atom("abbrev"),
            super::script::decl_id(id.clone()),
            q.node(
                &lean_name!("Lean.Parser.Command.optDeclSig"),
                vec![empty.clone(), empty.clone()],
            ),
            decl_val_simple(&q, val, &wds),
        ],
    );
    let abbrev_cmd = q.node(
        &lean_name!("Lean.Parser.Command.declaration"),
        vec![modifiers(&q, &doc, None), abbrev],
    );
    // `@[$attrs,*] def configDecl : ConfigDecl := $(id).toConfigDecl`
    let config_decl_id = q.node(
        &lean_name!("Lean.Parser.Command.declId"),
        vec![
            q.ident("configDecl", &lean_name!("configDecl"), nil()),
            empty.clone(),
        ],
    );
    let config_decl_ty = q.ident(
        "ConfigDecl",
        &lean_name!("ConfigDecl"),
        decl_ns(name!("Lake.ConfigDecl")),
    );
    let sig = q.node(
        &lean_name!("Lean.Parser.Command.optDeclSig"),
        vec![
            empty.clone(),
            q.null(vec![q.node(
                &lean_name!("Lean.Parser.Term.typeSpec"),
                vec![q.atom(":"), config_decl_ty],
            )]),
        ],
    );
    let proj = q.node(
        &lean_name!("Lean.Parser.Term.proj"),
        vec![
            id,
            q.atom("."),
            q.ident("toConfigDecl", &lean_name!("toConfigDecl"), nil()),
        ],
    );
    let def = q.node(
        &lean_name!("Lean.Parser.Command.definition"),
        vec![
            q.atom("def"),
            config_decl_id,
            sig,
            decl_val_simple(&q, proj, &None),
            empty,
        ],
    );
    let def_cmd = q.node(
        &lean_name!("Lean.Parser.Command.declaration"),
        vec![modifiers(&q, &None, Some(&all_attrs)), def],
    );
    macro_ok(q.null(vec![family_def, abbrev_cmd, def_cmd]), state)
}

lean_obj::global! {
    pub static EXTERN_LIB_KEYWORD: Obj = "l_Lake_ExternLib_keyword";
}

/// `_private.Lake.DSL.Targets.0.Lake.DSL.expandExternLibCommand` (`@[builtin_macro
/// externLibCommand]`): `extern_lib $name $[$pkg?]? := $defn` as the target
/// `target $name.static $[$pkg?]? : FilePath := $defn`, then
/// `family_def $id : CustomOut (__name__, $name) := ConfigTarget $kind`,
/// `$[$doc?]? def $id : ExternLibDecl := Lake.DSL.mkExternLibDecl __name__ $name` and
/// `@[target, extern_lib, $attrs,*] def configDecl : ConfigDecl := $(id).toConfigDecl`.
#[lean_obj::builtin_macro(
    "Lake.DSL.externLibCommand",
    decl = "_private.Lake.DSL.Targets.0.Lake.DSL.expandExternLibCommand",
    lean_src = "Lake/DSL/Targets.lean:218"
)]
#[lean_obj::lean_export("_private.Lake.DSL.Targets.0.Lake.DSL.expandExternLibCommand", boxed)]
pub fn expand_extern_lib_command(
    stx: Syntax,
    ctx: &super::script::MacroContext,
    state: super::script::MacroState,
) -> super::script::MacroResult {
    super::script::MacroResult::from_obj(expand_extern_lib_command_s(
        stx,
        ctx.as_obj(),
        state.into_obj(),
    ))
}

/// [`expand_extern_lib_command`] on `MacroM` objects.
fn expand_extern_lib_command_s(stx: Syntax, ctx: &Obj, state: Obj) -> Obj {
    use super::script::{MacroCtx, macro_ok, macro_throw_error_at, matches_null, opt_where_decls};
    let fail = |r: &Syntax, msg: &str, state: Obj| {
        macro_throw_error_at(r, lean_obj::LString::new(msg), ctx, state)
    };
    if !quote::is_of_kind(&stx, &lean_name!("Lake.DSL.externLibCommand")) {
        return fail(&stx, "ill-formed external library declaration", state);
    }
    let doc = quote::get_optional(&quote::arg(&stx, 0));
    let attrs = quote::get_optional(&quote::arg(&stx, 1));
    let kw = quote::arg(&stx, 2);
    let spec = quote::arg(&stx, 3);
    let bad = |state: Obj| fail(&spec, "ill-formed external library signature", state);
    // `(externLibDeclSpec| $nameStx $[$pkg?]? := $defn $[$wds?:whereDecls]?)`
    let val = quote::arg(&spec, 2);
    if !quote::is_of_kind(&val, &lean_name!("Lean.Parser.Command.declValSimple")) {
        return bad(state);
    }
    let suffix = quote::arg(&val, 2);
    if !quote::is_of_kind(&suffix, &lean_name!("Lean.Parser.Termination.suffix"))
        || !matches_null(&quote::arg(&suffix, 0), 0)
        || !matches_null(&quote::arg(&suffix, 1), 0)
    {
        return bad(state);
    }
    let defn = quote::arg(&val, 1);
    let Some(wds) = opt_where_decls(&quote::arg(&val, 3)) else {
        return bad(state);
    };
    if !quote::is_of_kind(&spec, &lean_name!("Lake.DSL.externLibDeclSpec")) {
        return bad(state);
    }
    let name_stx = quote::arg(&spec, 0);
    let Some(pkg) = super::script::opt_child(&quote::arg(&spec, 1)) else {
        return bad(state);
    };
    // `withRef kw`
    let c = MacroCtx(ctx).with_ref(&kw);
    let q = MacroCtx(&c).quot();
    let mut all_attrs = vec![
        simple_attr(&q, name!("target")),
        simple_attr(&q, name!("extern_lib")),
    ];
    all_attrs.extend(
        super::decl_util::expand_attrs_s(lean_opt(attrs))
            .iter()
            .cloned(),
    );
    let id = super::decl_util::expand_ident_or_str_as_ident_s(name_stx);
    let id_name = tsyntax_get_id(&id);
    // `id.getId.modifyBase (· ++ `static)`
    let target_id = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_ident_from(
            &id,
            modify_base_str(id_name.clone(), "static"),
            false,
        )
        .into_obj(),
    );
    let name_q = quote_from(&id, id_name);
    let kind_q = quote_from(&kw, Name::cast_ref(EXTERN_LIB_KEYWORD.get()).clone());
    let empty = q.null(vec![]);
    // `target $targetId:ident $[$pkg?]? : FilePath := $defn $[$wds?:whereDecls]?`
    let file_path = q.ident(
        "FilePath",
        &lean_name!("FilePath"),
        List::from_vec(vec![Preresolved::decl(
            lean_name!("System.FilePath"),
            List::nil(),
        )]),
    );
    let sig = q.node(
        &lean_name!("Lake.DSL.buildDeclSig"),
        vec![
            q.node(&lean_name!("Lake.DSL.identOrStr"), vec![target_id]),
            q.null(pkg.into_iter().collect()),
            q.node(
                &lean_name!("Lean.Parser.Term.typeSpec"),
                vec![q.atom(":"), file_path],
            ),
            decl_val_simple(&q, defn, &wds),
        ],
    );
    let target = q.node(
        &lean_name!("Lake.DSL.targetCommand"),
        vec![empty.clone(), empty.clone(), q.atom("target"), sig],
    );
    // `family_def $id : CustomOut (__name__, $name) := ConfigTarget $kind`
    let custom_out = q.ident(
        "CustomOut",
        &lean_name!("CustomOut"),
        List::from_vec(vec![Preresolved::decl(
            lean_name!("Lake.CustomOut"),
            List::nil(),
        )]),
    );
    let config_target = q.ident(
        "ConfigTarget",
        &lean_name!("ConfigTarget"),
        decl_ns(name!("Lake.ConfigTarget")),
    );
    let family_def = q.node(
        &lean_name!("Lake.familyDef"),
        vec![
            empty.clone(),
            q.atom("family_def"),
            id.clone(),
            q.atom(":"),
            custom_out,
            name_tuple(&q, name_q.clone()),
            q.atom(":="),
            q.node(
                &lean_name!("Lean.Parser.Term.app"),
                vec![config_target, q.null(vec![kind_q])],
            ),
        ],
    );
    // `$[$doc?:docComment]? def $id : ExternLibDecl := Lake.DSL.mkExternLibDecl __name__ $name`
    let decl_ty = q.ident(
        "ExternLibDecl",
        &lean_name!("ExternLibDecl"),
        List::from_vec(vec![Preresolved::decl(
            lean_name!("Lake.ExternLibDecl"),
            List::nil(),
        )]),
    );
    let mk = q.ident(
        "Lake.DSL.mkExternLibDecl",
        &lean_name!("Lake.DSL.mkExternLibDecl"),
        List::from_vec(vec![Preresolved::decl(
            lean_name!("Lake.DSL.mkExternLibDecl"),
            List::nil(),
        )]),
    );
    let name_const = q.node(&lean_name!("Lake.DSL.nameConst"), vec![q.atom("__name__")]);
    let val = q.node(
        &lean_name!("Lean.Parser.Term.app"),
        vec![mk, q.null(vec![name_const, name_q])],
    );
    let sig = q.node(
        &lean_name!("Lean.Parser.Command.optDeclSig"),
        vec![
            empty.clone(),
            q.null(vec![q.node(
                &lean_name!("Lean.Parser.Term.typeSpec"),
                vec![q.atom(":"), decl_ty],
            )]),
        ],
    );
    let def = q.node(
        &lean_name!("Lean.Parser.Command.definition"),
        vec![
            q.atom("def"),
            super::script::decl_id(id.clone()),
            sig,
            decl_val_simple(&q, val, &None),
            empty.clone(),
        ],
    );
    let def_cmd = q.node(
        &lean_name!("Lean.Parser.Command.declaration"),
        vec![modifiers(&q, &doc, None), def],
    );
    // `@[$attrs,*] def configDecl : ConfigDecl := $(id).toConfigDecl`
    let config_decl_id = q.node(
        &lean_name!("Lean.Parser.Command.declId"),
        vec![
            q.ident("configDecl", &lean_name!("configDecl"), nil()),
            empty.clone(),
        ],
    );
    let config_decl_ty = q.ident(
        "ConfigDecl",
        &lean_name!("ConfigDecl"),
        decl_ns(name!("Lake.ConfigDecl")),
    );
    let sig = q.node(
        &lean_name!("Lean.Parser.Command.optDeclSig"),
        vec![
            empty.clone(),
            q.null(vec![q.node(
                &lean_name!("Lean.Parser.Term.typeSpec"),
                vec![q.atom(":"), config_decl_ty],
            )]),
        ],
    );
    let proj = q.node(
        &lean_name!("Lean.Parser.Term.proj"),
        vec![
            id,
            q.atom("."),
            q.ident("toConfigDecl", &lean_name!("toConfigDecl"), nil()),
        ],
    );
    let config_def = q.node(
        &lean_name!("Lean.Parser.Command.definition"),
        vec![
            q.atom("def"),
            config_decl_id,
            sig,
            decl_val_simple(&q, proj, &None),
            empty,
        ],
    );
    let config_cmd = q.node(
        &lean_name!("Lean.Parser.Command.declaration"),
        vec![modifiers(&q, &None, Some(&all_attrs)), config_def],
    );
    macro_ok(q.null(vec![target, family_def, def_cmd, config_cmd]), state)
}

// ----- The declaration builders the declarations' abbreviations unfold to (`mkModuleFacetDecl`,
// `mkPackageFacetDecl`, `mkLibraryFacetDecl`, `mkTargetDecl`, `mkConfigDecl`,
// `mkExternLibDecl`). Their fetch functions are the ported `_redArg._lam_0`s, closed over as
// Lean does (paps of their boxed forms, spec 002 FR16).

lean_obj::import! {
    pap fn module_facet_fetch(facet: Obj, f: Obj, kind: Obj) -> lean_obj::closure::Closure = "l_Lake_DSL_mkModuleFacetDecl___redArg___lam__0___boxed" / 11;
    pap fn package_facet_fetch(facet: Obj, f: Obj, kind: Obj) -> lean_obj::closure::Closure = "l_Lake_DSL_mkPackageFacetDecl___redArg___lam__0___boxed" / 11;
    pap fn library_facet_fetch(facet: Obj, f: Obj, kind: Obj) -> lean_obj::closure::Closure = "l_Lake_DSL_mkLibraryFacetDecl___redArg___lam__0___boxed" / 11;
    pap fn target_fetch(f: Obj, kind: Obj, target: Obj) -> lean_obj::closure::Closure = "l_Lake_DSL_mkTargetDecl___redArg___lam__0___boxed" / 11;
    pap fn format_query(erased: Obj, inst: Obj) -> lean_obj::closure::Closure = "l_Lake_formatQuery___boxed" / 4;
    pap fn extern_lib_get_path() -> lean_obj::closure::Closure = "l_Lake_DSL_mkExternLibDecl___redArg___lam__0___boxed" / 1;
}

fn fld(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `withRegisterJob (info.key.toSimpleString) (f arg)` in `FetchM` (`optional := false`).
#[allow(clippy::too_many_arguments)]
fn register_fetch(
    kind: Obj,
    info: Obj,
    f: &Obj,
    arg: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let caption = crate::build::key::to_simple_string(crate::build::fetch::build_info_key(&info));
    let x = lean_obj::closure::Closure::cast_ref(f).apply1(arg);
    crate::build::register::with_register_job(
        kind,
        caption,
        x.into_obj(),
        false,
        fetch,
        lean_types::Option::<Obj>::cast_ref(pkg),
        stack,
        crate::build::job_m::Store::cast_ref(store),
        ctx,
        log,
    )
}

/// `BuildInfo.facet key kind data (kind ++ facet)`.
fn facet_info(key: Obj, kind_name: Name, data: Obj, facet: Obj) -> Obj {
    let facet_name =
        slean_init::core_data::init::prelude::name_append(kind_name.clone(), Name::from_obj(facet));
    Obj::new_ctor(
        1,
        [key, kind_name.into_obj(), data, facet_name.into_obj()],
        0,
    )
    .finish()
}

/// `mkModuleFacetDecl._redArg._lam_0 facet f kind mod`: `withRegisterJob (mod.facet facet
/// |>.key.toSimpleString) (f mod)` (the key `packageModule pkg.keyName mod.name`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.DSL.mkModuleFacetDecl._redArg._lam_0", world, boxed)]
pub fn module_facet_fetch_lam(
    facet: Obj,
    f: Obj,
    kind: Obj,
    m: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let key_name = fld(fld(fld(&m, 0), 0), 2).clone();
    let key = Obj::new_ctor(2, [key_name, fld(&m, 1).clone()], 0).finish();
    let kw = crate::build::infos::MODULE_KEYWORD.get().clone();
    let info = facet_info(key, kw, m.clone(), facet);
    register_fetch(kind, info, &f, m, fetch, pkg, stack, store, ctx, log)
}

/// `mkPackageFacetDecl._redArg._lam_0 facet f kind pkg`: the key `package pkg.keyName`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.DSL.mkPackageFacetDecl._redArg._lam_0", world, boxed)]
pub fn package_facet_fetch_lam(
    facet: Obj,
    f: Obj,
    kind: Obj,
    p: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let key = Obj::new_ctor(1, [fld(&p, 2).clone()], 0).finish();
    let kw = crate::build::infos::PACKAGE_KEYWORD.get().clone();
    let info = facet_info(key, kw, p.clone(), facet);
    register_fetch(kind, info, &f, p, fetch, pkg, stack, store, ctx, log)
}

/// `` `lean_lib `` (`LeanLib.facetKind`, the lambdas' closed constant).
fn lean_lib_kind() -> Name {
    use lean_types::init::prelude::NameApi as _;
    Name::str(Name::anonymous(), lean_obj::LString::new("lean_lib"))
}

/// `mkLibraryFacetDecl._redArg._lam_0 facet f kind lib`: the key `packageTarget
/// lib.pkg.keyName lib.name`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.DSL.mkLibraryFacetDecl._redArg._lam_0", world, boxed)]
pub fn library_facet_fetch_lam(
    facet: Obj,
    f: Obj,
    kind: Obj,
    lib: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let key_name = fld(fld(&lib, 0), 2).clone();
    let key = Obj::new_ctor(3, [key_name, fld(&lib, 1).clone()], 0).finish();
    let info = facet_info(key, lean_lib_kind(), lib.clone(), facet);
    register_fetch(kind, info, &f, lib, fetch, pkg, stack, store, ctx, log)
}

/// `mkTargetDecl._redArg._lam_0 f kind target pkg` (v4.34.1's capture order): `withRegisterJob
/// (pkg.target target |>.key.toSimpleString) (f pkg)`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.DSL.mkTargetDecl._redArg._lam_0", world, boxed)]
pub fn target_fetch_lam(
    f: Obj,
    kind: Obj,
    target: Obj,
    p: Obj,
    fetch: Obj,
    pkg: &Obj,
    stack: &Obj,
    store: &Obj,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let info = Obj::new_ctor(0, [p.clone(), target], 0).finish();
    register_fetch(kind, info, &f, p, fetch, pkg, stack, store, ctx, log)
}

/// `mkExternLibDecl._redArg._lam_0 job`: `cast _ job`, the job itself.
#[lean_obj::lean_export("Lake.DSL.mkExternLibDecl._redArg._lam_0", boxed)]
pub fn extern_lib_get_path_lam(job: &Obj) -> Obj {
    job.clone()
}

/// A facet declaration: `.mk (kind ++ facet) (mkFacetJobConfig fetch)` (`NamedConfigDecl.mk`
/// over `FacetConfig.mk kind fetch optDataKind (formatQuery ·)`, `buildable` and `memoize` set).
fn facet_decl(
    kind_name: Name,
    facet: Name,
    fetch: lean_obj::closure::Closure,
    kind: Obj,
    fq: Obj,
) -> Obj {
    let cfg = Obj::new_ctor(
        0,
        [
            kind_name.clone().into_obj(),
            fetch.into_obj(),
            kind,
            format_query(Obj::boxed(0), fq).into_obj(),
        ],
        2,
    )
    .u8(0, 1)
    .u8(1, 1)
    .finish();
    let name = slean_init::core_data::init::prelude::name_append(kind_name, facet);
    Obj::new_ctor(0, [name.into_obj(), cfg], 0).finish()
}

/// `Lake.DSL.mkModuleFacetDecl α facet f`.
#[lean_obj::lean_export("Lake.DSL.mkModuleFacetDecl", erased = [0, 4], red_arg(x1, x2, x3, x5))]
pub fn mk_module_facet_decl(facet: Name, kind: Obj, fq: Obj, f: Obj) -> Obj {
    let fetch = module_facet_fetch(facet.clone().into_obj(), f, kind.clone());
    facet_decl(
        crate::build::infos::MODULE_KEYWORD.get().clone(),
        facet,
        fetch,
        kind,
        fq,
    )
}

/// `Lake.DSL.mkPackageFacetDecl α facet f`.
#[lean_obj::lean_export("Lake.DSL.mkPackageFacetDecl", erased = [0, 4], red_arg(x1, x2, x3, x5))]
pub fn mk_package_facet_decl(facet: Name, kind: Obj, fq: Obj, f: Obj) -> Obj {
    let fetch = package_facet_fetch(facet.clone().into_obj(), f, kind.clone());
    facet_decl(
        crate::build::infos::PACKAGE_KEYWORD.get().clone(),
        facet,
        fetch,
        kind,
        fq,
    )
}

/// `Lake.DSL.mkLibraryFacetDecl α facet f`.
#[lean_obj::lean_export("Lake.DSL.mkLibraryFacetDecl", erased = [0, 4], red_arg(x1, x2, x3, x5))]
pub fn mk_library_facet_decl(facet: Name, kind: Obj, fq: Obj, f: Obj) -> Obj {
    let fetch = library_facet_fetch(facet.clone().into_obj(), f, kind.clone());
    facet_decl(lean_lib_kind(), facet, fetch, kind, fq)
}

/// `Lake.DSL.mkTargetDecl α pkgName target f`: `ConfigDecl.mk pkgName target .anonymous
/// (TargetConfig.mk fetch (formatQuery ·))`.
#[lean_obj::lean_export("Lake.DSL.mkTargetDecl", erased = [0, 5], red_arg(x1, x2, x3, x4, x6))]
pub fn mk_target_decl(pkg_name: Name, target: Name, kind: Obj, fq: Obj, f: Obj) -> Obj {
    use lean_types::init::prelude::NameApi as _;
    let fetch = target_fetch(f, kind, target.clone().into_obj());
    let cfg = Obj::new_ctor(
        0,
        [fetch.into_obj(), format_query(Obj::boxed(0), fq).into_obj()],
        0,
    )
    .finish();
    Obj::new_ctor(
        0,
        [
            pkg_name.into_obj(),
            target.into_obj(),
            Name::anonymous().into_obj(),
            cfg,
        ],
        0,
    )
    .finish()
}

/// `Lake.DSL.mkConfigDecl pkg name kind config`: `ConfigDecl.mk pkg name kind config` (the
/// well-formedness proofs erased).
#[lean_obj::lean_export("Lake.DSL.mkConfigDecl", erased = [4, 5], red_arg(x0, x1, x2, x3))]
pub fn mk_config_decl(pkg: Name, name: Name, kind: Name, config: Obj) -> Obj {
    Obj::new_ctor(
        0,
        [pkg.into_obj(), name.into_obj(), kind.into_obj(), config],
        0,
    )
    .finish()
}

/// `Lake.DSL.mkExternLibDecl pkgName name`: `mkConfigDecl pkgName name ExternLib.configKind
/// {getPath := cast _}` (the configuration is its `getPath` closure).
#[lean_obj::lean_export("Lake.DSL.mkExternLibDecl", erased = [2, 3], red_arg(x0, x1))]
pub fn mk_extern_lib_decl(pkg_name: Name, name: Name) -> Obj {
    mk_config_decl(
        pkg_name,
        name,
        crate::build::infos::EXTERN_LIB_KEYWORD.get().clone(),
        extern_lib_get_path().into_obj(),
    )
}
