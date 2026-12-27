//! Port of Lean v4.36.0's `Lean.Parser.Tactic.Doc` startup code that registers attributes and a
//! parser attribute hook (src/Lean/Parser/Tactic/Doc.lean, Copyright Lean FRO, LLC, Apache 2.0):
//! the `tactic_alt`, `tactic_tag` and `tactic_name` attributes and `tacticDocsOnTactics`. The
//! module's extensions and lookups are slean-parser's `safe::tactic_doc`.

use crate::core::rt::names::name;
use crate::parser::safe::tactic_doc as doc;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::attributes::AttributeKind;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::lean::parser::extension::StateApi;
use lean_types::monad::{CoreFamily, CoreM};
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt as _;

type R<T> = Result<T, Exception>;
type IoResult = Result<Obj, lean_types::init::system::io_error::Error>;

fn s(t: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
}

fn cat(parts: Vec<MessageData>) -> MessageData {
    parts
        .into_iter()
        .reduce(MessageData::compose)
        .expect("a message")
}

fn of_name(n: &Name) -> MessageData {
    crate::data::vocab::message::message_of_name(n.clone())
}

fn of_const_name(n: &Name) -> MessageData {
    crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
}

fn env(c: &CoreM<'_>) -> LeanEnvironment {
    use lean_types::lean::core_m::StateApi as _;
    c.with_state(|st| st.env().clone())
}

/// `throwError msg` at `CoreM` (its `AddErrorMessageContext`: the message in its context).
fn throw_core<T>(c: &mut CoreM<'_>, msg: MessageData) -> R<T> {
    use crate::core::rt::trace::TraceM as _;
    use lean_types::lean::core_m::ContextApi as _;
    let r = c.ctx().r#ref().clone();
    let msg = c.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `throwErrorAt stx msg` at `CoreM`: `withRef stx (throwError msg)`.
fn throw_core_at<T>(c: &mut CoreM<'_>, stx: &Syntax, msg: MessageData) -> R<T> {
    use crate::core::rt::trace::TraceM as _;
    use lean_types::lean::core_m::ContextApi as _;
    let r = slean_init::core_data::init::prelude::replace_ref(stx, c.ctx().r#ref());
    let msg = c.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `throwAttrMustBeGlobal name kind`: `Invalid attribute scope: Attribute `[{name}]` must be
/// global, not `{kind}``.
fn throw_attr_must_be_global<T>(c: &mut CoreM<'_>, attr: &Name, kind: AttributeKind) -> R<T> {
    let k = match kind {
        AttributeKind::Global => "global",
        AttributeKind::Local => "local",
        AttributeKind::Scoped => "scoped",
    };
    throw_core(
        c,
        cat(vec![
            s("Invalid attribute scope: Attribute `["),
            of_name(attr),
            s("]` must be global, not `"),
            s(k),
            s("`"),
        ]),
    )
}

/// `PersistentEnvExtension.addEntry` with its defaults (the extension's async mode, no
/// declaration, `.missing` log), at `modifyEnv`.
fn add_entry(c: &mut CoreM<'_>, ext: &Obj, entry: Obj) {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext.clone());
    let mode = ext.to_env_extension().async_mode().clone();
    c.modify_env(|env| {
        crate::env::environment::add_entry(
            ext,
            env,
            entry,
            &mode,
            Name::anonymous(),
            lean_types::compat::write_log_missing(),
        )
    });
}

/// `stx[1]` when `stx` is of kind `Lean.Parser.Attr.<attr>`.
fn attr_arg(stx: &Syntax, attr: &str) -> Option<Syntax> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &name(&["Lean", "Parser", "Attr", attr]),
    ) {
        return None;
    }
    Some(slean_init::core_data::init::prelude::syntax_get_arg(
        stx,
        &Nat::small(1),
    ))
}

fn invalid_syntax<T>(c: &mut CoreM<'_>, attr: &Name) -> R<T> {
    throw_core(
        c,
        cat(vec![
            s("Invalid `["),
            of_name(attr),
            s("]` attribute syntax"),
        ]),
    )
}

/// `{ name, ref := by exact decl_name%, add, descr, applicationTime }` registered with the default
/// `erase` (tactic_alt's `_lam_0`, the attribute's name captured): `add` is a pap of the
/// attribute's initFn lambda (an exported entry) with the compiled closed term's values (spec 002
/// FR26: the environment keeps the implementation, so no Rust closure).
fn register(
    attr: Name,
    hash: u64,
    descr: &str,
    time: lean_types::lean::attributes::AttributeApplicationTime,
    add: lean_obj::closure::Closure,
) -> IoResult {
    let r#ref = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Parser", "Tactic", "Doc"],
        &["Lean", "Parser", "Tactic", "Doc", "initFn"],
        hash,
        2,
    );
    crate::meta::startup::register_builtin_attribute(
        r#ref,
        attr.clone(),
        descr,
        time,
        add,
        imports::attr_erase(lean_obj::Shared::new(attr).into_inner().into_obj()),
    )
}

/// A `Shared` string, a closed term's value.
fn shared_str(s: &str) -> Obj {
    lean_obj::Shared::new(LString::new(s))
        .into_inner()
        .into_obj()
}

/// A `Shared` name, a closed term's value.
fn shared_name(parts: &[&str]) -> Obj {
    lean_obj::Shared::new(name(parts)).into_inner().into_obj()
}

/// The attributes' default `erase` (tactic_alt's `_lam_0`; the attribute's name captured).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.initFn._lam_0._@.Lean.Parser.Tactic.Doc.710499956._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn attr_erase(c: &mut CoreM<'_>, attr: Obj, _decl: &Obj) -> R<Obj> {
    crate::meta::startup::attr_cannot_be_erased(c, &attr)
}

/// `tactic_alt`'s `add` (`_lam_3`; seven hoisted values first).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.initFn._lam_3._@.Lean.Parser.Tactic.Doc.710499956._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn tactic_alt_attr_add(
    c: &mut CoreM<'_>,
    _x0: Obj,
    _x1: &Obj,
    _x2: &Obj,
    _x3: Obj,
    _x4: Obj,
    _x5: Obj,
    _x6: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> R<Obj> {
    tactic_alt_add(
        c,
        Name::from_obj(decl),
        Syntax::from_obj(stx),
        AttributeKind::from_repr(kind),
    )
    .map(|()| Obj::boxed(0))
}

/// `tactic_tag`'s `add` (`_lam_1`; four hoisted values first).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.initFn._lam_1._@.Lean.Parser.Tactic.Doc.1176478476._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn tactic_tag_attr_add(
    c: &mut CoreM<'_>,
    _x0: Obj,
    _x1: Obj,
    _x2: Obj,
    _x3: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> R<Obj> {
    tactic_tag_add(
        c,
        Name::from_obj(decl),
        Syntax::from_obj(stx),
        AttributeKind::from_repr(kind),
    )
    .map(|()| Obj::boxed(0))
}

/// `tactic_name`'s `add` (`_lam_0`; five hoisted values first).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.initFn._lam_0._@.Lean.Parser.Tactic.Doc.3374007381._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn tactic_name_attr_add(
    c: &mut CoreM<'_>,
    _x0: Obj,
    _x1: Obj,
    _x2: Obj,
    _x3: Obj,
    _x4: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> R<Obj> {
    tactic_name_add(
        c,
        Name::from_obj(decl),
        Syntax::from_obj(stx),
        AttributeKind::from_repr(kind),
    )
    .map(|()| Obj::boxed(0))
}

mod imports {
    lean_obj::import! {
        pub pap fn attr_erase(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Parser_Tactic_Doc_0__Lean_Parser_Tactic_Doc_initFn___lam__0_00___x40_Lean_Parser_Tactic_Doc_710499956____hygCtx___hyg_2____boxed" / 5;
        pub pap fn tactic_alt_add(x0: lean_obj::Obj, x1: lean_obj::Obj, x2: lean_obj::Obj, x3: lean_obj::Obj, x4: lean_obj::Obj, x5: lean_obj::Obj, x6: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Parser_Tactic_Doc_0__Lean_Parser_Tactic_Doc_initFn___lam__3_00___x40_Lean_Parser_Tactic_Doc_710499956____hygCtx___hyg_2____boxed" / 13;
        pub pap fn tactic_tag_add(x0: lean_obj::Obj, x1: lean_obj::Obj, x2: lean_obj::Obj, x3: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Parser_Tactic_Doc_0__Lean_Parser_Tactic_Doc_initFn___lam__1_00___x40_Lean_Parser_Tactic_Doc_1176478476____hygCtx___hyg_2____boxed" / 10;
        pub pap fn tactic_name_add(x0: lean_obj::Obj, x1: lean_obj::Obj, x2: lean_obj::Obj, x3: lean_obj::Obj, x4: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Parser_Tactic_Doc_0__Lean_Parser_Tactic_Doc_initFn___lam__0_00___x40_Lean_Parser_Tactic_Doc_3374007381____hygCtx___hyg_2____boxed" / 11;
    }
}

/// `tactic_alt`'s `add decl stx kind`.
fn tactic_alt_add(c: &mut CoreM<'_>, decl: Name, stx: Syntax, kind: AttributeKind) -> R<()> {
    let attr = name(&["tactic_alt"]);
    if kind != AttributeKind::Global {
        return throw_attr_must_be_global(c, &attr, kind);
    }
    if crate::env::environment::get_module_idx_for_q(&env(c), &decl)
        .get()
        .is_some()
    {
        // `throwAttrDeclInImportedModule name decl`
        return throw_core(
            c,
            cat(vec![
                s("Cannot add attribute `["),
                of_name(&attr),
                s("]` to declaration `"),
                of_const_name(&decl),
                s("` because it is in an imported module"),
            ]),
        );
    }
    // `(«tactic_alt»|tactic_alt $tgt)`
    let Some(tgt) = attr_arg(&stx, "tactic_alt") else {
        return invalid_syntax(c, &attr);
    };
    let tgt_name =
        crate::elab::info_tree::main::realize_global_const_no_overload_with_info(c, &tgt, None)?;
    crate::env::extra_mod_uses::record_extra_mod_use_from_decl(c, &tgt_name, false)?;
    if !doc::is_tactic(&env(c), &tgt_name) {
        return throw_core_at(
            c,
            &tgt,
            cat(vec![s("`"), of_name(&tgt_name), s("` is not a tactic")]),
        );
    }
    // The syntax categories `decl` is a kind of, in the categories map's order.
    let cats: Vec<Name> = crate::parser::safe::extension::ext_state(&env(c))
        .categories()
        .foldl(
            Vec::new(),
            |mut v: Vec<Name>,
             cat_name: &Name,
             cat: &lean_types::lean::parser::basic::ParserCategory| {
                use lean_types::lean::parser::basic::ParserCategoryApi as _;
                if cat.kinds().contains(&decl) {
                    v.push(cat_name.clone());
                }
                v
            },
        );
    let tactic = name(&["tactic"]);
    if !cats.is_empty() && cats.iter().all(|n| *n != tactic) {
        let cat_names: Vec<MessageData> = cats
            .iter()
            .map(|n| cat(vec![s("`"), of_name(n), s("`")]))
            .collect();
        let suffix = if cat_names.len() > 1 { "ies" } else { "y" };
        return throw_core(
            c,
            cat(vec![
                s("`"),
                of_name(&decl),
                s("` is not a tactic (it is in the categor"),
                s(suffix),
                s(" "),
                crate::data::vocab::message::message_and_list(List::from_vec(cat_names)),
                s(")"),
            ]),
        );
    }
    if let Some(tgt2) = doc::alternative_of_tactic(env(c), tgt_name.clone())
        .get()
        .cloned()
    {
        return throw_core(
            c,
            cat(vec![
                s("`"),
                of_name(&tgt_name),
                s("` is itself an alternative for `"),
                of_name(&tgt2),
                s("`"),
            ]),
        );
    }
    add_entry(
        c,
        doc::TACTIC_ALTERNATIVE_EXT.get(),
        lean_types::Prod::<Name, Name>::new(decl, tgt_name).into_obj(),
    );
    Ok(())
}

/// `tactic_tag`'s `add decl stx kind`.
fn tactic_tag_add(c: &mut CoreM<'_>, decl: Name, stx: Syntax, kind: AttributeKind) -> R<()> {
    let attr = name(&["tactic_tag"]);
    if kind != AttributeKind::Global {
        return throw_attr_must_be_global(c, &attr, kind);
    }
    // `(«tactic_tag»|tactic_tag $tags*)`
    let Some(tags) = attr_arg(&stx, "tactic_tag") else {
        return invalid_syntax(c, &attr);
    };
    let tags: Vec<Syntax> = slean_init::core_data::init::prelude::syntax_get_args(&tags)
        .iter()
        .cloned()
        .collect();
    if crate::env::environment::find_q(env(c), decl.clone(), false)
        .get()
        .is_some()
        && !doc::is_tactic(&env(c), &decl)
    {
        return throw_core_at(
            c,
            &stx,
            cat(vec![s("`"), of_const_name(&decl), s("` is not a tactic")]),
        );
    }
    if let Some(tgt2) = doc::alternative_of_tactic(env(c), decl.clone())
        .get()
        .cloned()
    {
        return throw_core_at(
            c,
            &stx,
            cat(vec![
                s("`"),
                of_const_name(&decl),
                s("` is an alternative form of `"),
                of_const_name(&tgt2),
                s("`"),
            ]),
        );
    }
    for t in &tags {
        let tag_name = slean_init::core_data::init::prelude::syntax_get_id(t);
        if doc::tag_info_in(env(c), &tag_name).is_some() {
            add_entry(
                c,
                crate::lean_globals::lean::parser::tactic::doc::TACTIC_TAG_EXT
                    .get()
                    .as_obj(),
                lean_types::Prod::<Name, Name>::new(decl.clone(), tag_name).into_obj(),
            );
        } else {
            let all = doc::enumerate_entries::all_tags_in(env(c));
            let tick = |n: &Name| cat(vec![s("`"), of_name(n), s("`")]);
            let join = |ns: &[Name]| {
                crate::data::vocab::message::message_join_sep(
                    List::from_vec(ns.iter().map(tick).collect()),
                    s(", "),
                )
            };
            let suggestions = match all.len() {
                0 => s("(no tags defined)"),
                1 => join(&all),
                n if n < 10 => MessageData::compose(s("one of "), join(&all)),
                _ => cat(vec![s("one of "), join(&all[..10]), s(", ...")]),
            };
            let extra = cat(vec![s("(expected "), suggestions, s(")")]);
            return throw_core_at(
                c,
                t,
                MessageData::compose(
                    cat(vec![s("Unknown tag `"), of_name(&tag_name), s("` ")]),
                    extra,
                ),
            );
        }
    }
    Ok(())
}

/// `tactic_name`'s `add decl stx kind`.
fn tactic_name_add(c: &mut CoreM<'_>, decl: Name, stx: Syntax, kind: AttributeKind) -> R<()> {
    let attr = name(&["tactic_name"]);
    if kind != AttributeKind::Global {
        return throw_attr_must_be_global(c, &attr, kind);
    }
    // `(«tactic_name»|tactic_name $name:str)` or `(«tactic_name»|tactic_name $name:ident)`
    let custom: LString = match attr_arg(&stx, "tactic_name") {
        Some(arg)
            if slean_init::core_data::init::prelude::syntax_is_of_kind(
                arg.clone(),
                &name(&["str"]),
            ) =>
        {
            // `name.getString`: `s.raw.isStrLit?.getD ""`
            slean_init::core_data::init::meta::defs::syntax_is_str_lit_q(&arg)
                .get()
                .cloned()
                .unwrap_or_else(|| LString::new(""))
        }
        Some(arg)
            if slean_init::core_data::init::prelude::syntax_is_of_kind(
                arg.clone(),
                &name(&["ident"]),
            ) =>
        {
            slean_init::core_data::init::data::to_string::name::name_to_string(
                slean_init::core_data::init::prelude::syntax_get_id(&arg),
                false,
            )
        }
        _ => return invalid_syntax(c, &attr),
    };
    if crate::env::environment::find_q(env(c), decl.clone(), false)
        .get()
        .is_some()
    {
        if !doc::is_tactic(&env(c), &decl) {
            return throw_core_at(
                c,
                &stx,
                cat(vec![s("`"), of_const_name(&decl), s("` is not a tactic")]),
            );
        }
        if let Some(idx) = crate::env::environment::get_module_idx_for_q(&env(c), &decl)
            .get()
            .cloned()
        {
            let mods = crate::env::environment::all_imported_module_names(&env(c));
            let m = idx
                .to_u64()
                .and_then(|i| mods.iter().nth(i as usize).cloned());
            return match m {
                Some(m) => throw_core_at(
                    c,
                    &stx,
                    cat(vec![
                        s("`"),
                        of_const_name(&decl),
                        s("` is defined in `"),
                        of_name(&m),
                        s("`, but custom names can only be added in the tactic's defining module."),
                    ]),
                ),
                None => throw_core_at(
                    c,
                    &stx,
                    cat(vec![
                        s("`"),
                        of_const_name(&decl),
                        s(
                            "` is defined in an imported module, but custom names can only be added in the tactic's defining module.",
                        ),
                    ]),
                ),
            };
        }
    }
    if let Some(tgt2) = doc::alternative_of_tactic(env(c), decl.clone())
        .get()
        .cloned()
    {
        return throw_core_at(
            c,
            &stx,
            cat(vec![
                s("`"),
                of_const_name(&decl),
                s("` is an alternative form of `"),
                of_const_name(&tgt2),
                s("`"),
            ]),
        );
    }
    if let Some(n) = doc::custom_tactic_name_in(env(c), &decl) {
        return throw_core(
            c,
            cat(vec![
                s("The tactic `"),
                of_const_name(&decl),
                s("` already has the custom name `"),
                crate::data::vocab::message_format::string_to_message_data_port(n),
                s("`"),
            ]),
        );
    }
    add_entry(
        c,
        doc::TACTIC_NAME_EXT.get(),
        lean_types::Prod::<Name, LString>::new(decl, custom).into_obj(),
    );
    Ok(())
}

/// The `tactic_alt` attribute's `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.initFn._@.Lean.Parser.Tactic.Doc.710499956._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_tactic_alt_attr() -> IoResult {
    use lean_types::lean::attributes::AttributeApplicationTime;
    register(
        name(&["tactic_alt"]),
        710499956,
        "Register a tactic parser as an alternative form of an existing tactic, so they can be grouped together in documentation.",
        AttributeApplicationTime::AfterCompilation,
        imports::tactic_alt_add(
            Obj::boxed(0),
            Obj::boxed(0),
            crate::lean_globals::lean::parser::extension::INST_INHABITED_STATE_DEFAULT
                .get()
                .clone()
                .into_obj(),
            shared_str("Lean"),
            shared_str("Parser"),
            shared_str("tactic_alt"),
            shared_name(&["tactic_alt"]),
        ),
    )
}

/// The `tactic_tag` attribute's `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.initFn._@.Lean.Parser.Tactic.Doc.1176478476._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_tactic_tag_attr() -> IoResult {
    use lean_types::lean::attributes::AttributeApplicationTime;
    register(
        name(&["tactic_tag"]),
        1176478476,
        "Register a tactic parser as an alternative of an existing tactic, so they can be grouped together in documentation.",
        AttributeApplicationTime::BeforeElaboration,
        imports::tactic_tag_add(
            shared_str("Lean"),
            shared_str("Parser"),
            shared_str("tactic_tag"),
            shared_name(&["tactic_tag"]),
        ),
    )
}

/// The `tactic_name` attribute's `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.initFn._@.Lean.Parser.Tactic.Doc.3374007381._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_tactic_name_attr() -> IoResult {
    use lean_types::lean::attributes::AttributeApplicationTime;
    register(
        name(&["tactic_name"]),
        3374007381,
        "Registers a custom name for a tactic. This custom name should be a prefix of the tactic's syntax, because it is used in completion.",
        AttributeApplicationTime::BeforeElaboration,
        imports::tactic_name_add(
            Obj::boxed(0),
            shared_str("Lean"),
            shared_str("Parser"),
            shared_str("tactic_name"),
            shared_name(&["tactic_name"]),
        ),
    )
}

/// `tacticDocsOnTactics.postAdd catName declName _builtIn`: a parser added outside the `tactic`
/// category must not be a tactic alternative, tagged or named.
fn tactic_docs_on_tactics(c: &mut CoreM<'_>, cat_name: &Name, decl_name: &Name) -> R<()> {
    if *cat_name == name(&["tactic"]) {
        return Ok(());
    }
    let not_a_tactic = || {
        cat(vec![
            s("`"),
            of_const_name(decl_name),
            s("` is not a tactic"),
        ])
    };
    if doc::alternative_of_tactic(env(c), decl_name.clone())
        .get()
        .is_some()
    {
        return throw_core(c, not_a_tactic());
    }
    if let Some(tags) = doc::name_map_state_find(
        crate::lean_globals::lean::parser::tactic::doc::TACTIC_TAG_EXT
            .get()
            .as_obj(),
        env(c),
        decl_name,
    ) {
        use slean_rt::containers::tree_set::TreeSetExt as _;
        if !lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::cast_ref(&tags).is_empty()
        {
            return throw_core(c, not_a_tactic());
        }
    }
    if let Some(n) = doc::name_map_state_find(doc::TACTIC_NAME_EXT.get(), env(c), decl_name) {
        return throw_core(
            c,
            cat(vec![
                s("`"),
                of_const_name(decl_name),
                s("` is not a tactic, but it was assigned a tactic name `"),
                crate::data::vocab::message_format::string_to_message_data_port(LString::from_obj(
                    n,
                )),
                s("`"),
            ]),
        );
    }
    Ok(())
}

/// `builtin_initialize registerParserAttributeHook tacticDocsOnTactics`: its `initFn`
/// (`ParserAttributeHook` is represented by its only field, `postAdd`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.initFn._@.Lean.Parser.Tactic.Doc.2735967850._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_tactic_docs_on_tactics() -> Result<(), lean_types::init::system::io_error::Error> {
    let post_add = Closure::from_monadic_fn::<CoreFamily>(3, |c, mut args| {
        let _built_in = args.pop();
        let decl_name = Name::from_obj(args.pop().expect("three arguments"));
        let cat_name = Name::from_obj(args.pop().expect("three arguments"));
        tactic_docs_on_tactics(c, &cat_name, &decl_name)
            .map(|()| Obj::boxed(0))
            .map_err(Value::into_obj)
    });
    let hook =
        lean_types::lean::parser::extension::ParserAttributeHook::from_obj(post_add.into_obj());
    crate::parser::safe::extension::alias_entries::register_parser_attribute_hook(hook).map(|_| ())
}
